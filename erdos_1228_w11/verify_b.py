#!/usr/bin/env python3
"""verify_b.py -- Method B verifier for the erdos_1228_w11 witness bundle.

Standalone: Python 3.10+, standard library only, integer arithmetic only,
no assert statements (safe under ``python3 -O``).

    python3 -O verify_b.py manifest.json

Method B represents every combinatorial object as Python integer bitmasks.

  #142  S in [1, N] with no 3-term arithmetic progression.
        M_S = sum(1 << x), M_R = sum(1 << (N - x)).  For b in S, bit j of
        (M_S >> b) says b + j is in S and bit j of (M_R >> (N - b)) says
        b - j is in S, so a common bit j >= 1 is a progression b-j, b, b+j.
  #272  t distinct non-empty subsets of [1, N], every pairwise intersection
        a non-empty arithmetic progression.  An intersection mask with c >= 3
        bits, lowest bit p0 and second lowest p1 (d = p1 - p0) is a
        progression iff it equals ((2^(c*d) - 1) / (2^d - 1)) << p0.
  #555  k-colouring of the edges of K_M with no monochromatic 4-cycle.
        adj[c][v] is the colour-c neighbourhood of v; a monochromatic C_4
        exists iff two vertices share two colour-c neighbours.

Witness file formats (canonical bytes: digits, single spaces, LF only):

  #142  "N k\\n"  then one line with the k elements, strictly increasing.
  #272  "N t\\n"  then t lines, each a strictly increasing set, the lines in
        strictly increasing ASCII order.
  #555  "k M\\n"  then M(M-1)/2 lines "u v c" with 0 <= u < v < M in
        lexicographic order and 0 <= c < k.

Every file is read through one directory file descriptor with O_NOFOLLOW at
each path component.  Every run also executes the built-in control suite.

Exit status: 0 all good, 1 verification or control failure, 2 usage/internal.
"""

import errno
import hashlib
import os
import shutil
import socket
import stat
import sys
import tempfile
import time

WITNESS_CEILING = 1 << 20  # 1 MiB
MANIFEST_CEILING = 1 << 18  # 256 KiB
MAX_TOKEN_DIGITS = 7  # witness integers
MAX_JSON_DIGITS = 12  # manifest integers
MAX_JSON_DEPTH = 6
MAX_JSON_STRING = 256
MAX_PATH = 255
MIN_NEGATIVE_CONTROLS = 1000
MIN_POSITIVE_CONTROLS = 60

WAVE = "erdos_1228_w11"
PROBLEMS = ["142", "272", "555"]
WITNESS_COUNT = 15
TOP_KEYS = ("wave", "problems", "witness_count", "witnesses")
ENTRY_KEYS = {
    "142": ("problem", "path", "bytes", "sha256", "n", "k", "lower_bound"),
    "272": ("problem", "path", "bytes", "sha256", "n", "t", "lower_bound"),
    "555": ("problem", "path", "bytes", "sha256", "colors", "vertices", "edges", "ramsey_lb"),
}


def _build_catalog():
    out = []
    for n, k in ((250, 48), (300, 56), (350, 63), (400, 67), (450, 74)):
        out.append(("142", "witnesses/e142_n%d_k%d.txt" % (n, k),
                    (("n", n), ("k", k), ("lower_bound", k))))
    for n, t in ((16, 124), (17, 141), (18, 158), (19, 176), (20, 195)):
        out.append(("272", "witnesses/e272_n%d_t%d.txt" % (n, t),
                    (("n", n), ("t", t), ("lower_bound", t))))
    for k, m in ((5, 26), (6, 36), (7, 50), (8, 65), (9, 82)):
        out.append(("555", "witnesses/e555_k%d_v%d.txt" % (k, m),
                    (("colors", k), ("vertices", m), ("edges", m * (m - 1) // 2),
                     ("ramsey_lb", m + 1))))
    return tuple(out)


CATALOG = _build_catalog()


class VerifyError(Exception):
    """A rejected input.  ``code`` is a stable machine-readable reason."""

    def __init__(self, code, detail):
        super().__init__("%s: %s" % (code, detail))
        self.code = code
        self.detail = detail


# --------------------------------------------------------------------------
# Paths and file descriptors
# --------------------------------------------------------------------------

_SAFE_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-")


def split_relpath(path):
    """Validate a relative POSIX path and return its components."""
    if type(path) is not str:
        raise VerifyError("PATH_TYPE", "path is not a string")
    if path == "":
        raise VerifyError("PATH_EMPTY", "empty path")
    if "\x00" in path:
        raise VerifyError("PATH_NUL", "null byte in path")
    if "\\" in path:
        raise VerifyError("PATH_BACKSLASH", "backslash in path")
    if path[0] == "/":
        raise VerifyError("PATH_ABSOLUTE", "absolute path")
    if len(path) > MAX_PATH:
        raise VerifyError("PATH_LENGTH", "path too long")
    comps = path.split("/")
    for comp in comps:
        if comp == "":
            raise VerifyError("PATH_EMPTY_COMPONENT", "empty path component")
        if comp == ".":
            raise VerifyError("PATH_DOT", "'.' path component")
        if comp == "..":
            raise VerifyError("PATH_DOTDOT", "'..' path component")
        for ch in comp:
            if ch not in _SAFE_CHARS:
                raise VerifyError("PATH_CHAR", "character not permitted in path")
    return comps


def classify_mode(mode, want_dir):
    """Reject every file type except the one wanted."""
    if stat.S_ISLNK(mode):
        raise VerifyError("FS_SYMLINK", "symbolic link")
    if want_dir:
        if not stat.S_ISDIR(mode):
            raise VerifyError("FS_NOT_DIRECTORY", "not a directory")
        return
    if stat.S_ISDIR(mode):
        raise VerifyError("FS_DIRECTORY", "is a directory")
    if stat.S_ISFIFO(mode):
        raise VerifyError("FS_FIFO", "is a FIFO")
    if stat.S_ISSOCK(mode):
        raise VerifyError("FS_SOCKET", "is a socket")
    if stat.S_ISCHR(mode) or stat.S_ISBLK(mode):
        raise VerifyError("FS_DEVICE", "is a device")
    if not stat.S_ISREG(mode):
        raise VerifyError("FS_NOT_REGULAR", "not a regular file")


def _os_error(exc, name):
    if exc.errno == errno.ENOENT:
        return VerifyError("FS_MISSING", "%r does not exist" % (name,))
    if exc.errno in (errno.ELOOP, errno.EMLINK):
        return VerifyError("FS_SYMLINK", "%r is a symbolic link" % (name,))
    if exc.errno == errno.ENOTDIR:
        return VerifyError("FS_NOT_DIRECTORY", "%r: not a directory" % (name,))
    return VerifyError("FS_OS", "%r: %s" % (name, os.strerror(exc.errno or 0)))


def _open_checked(name, dir_fd, want_dir):
    """lstat, open with O_NOFOLLOW, fstat, and require the same inode."""
    if not hasattr(os, "O_NOFOLLOW") or os.open not in os.supports_dir_fd:
        raise VerifyError("FS_PLATFORM", "O_NOFOLLOW / dir_fd not supported here")
    try:
        pre = os.stat(name, dir_fd=dir_fd, follow_symlinks=False)
    except OSError as exc:
        raise _os_error(exc, name) from None
    except ValueError:
        raise VerifyError("PATH_NUL", "null byte in path") from None
    classify_mode(pre.st_mode, want_dir)
    flags = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_CLOEXEC", 0)
    if want_dir:
        flags |= getattr(os, "O_DIRECTORY", 0)
    else:
        flags |= getattr(os, "O_NONBLOCK", 0)  # never block on a raced-in FIFO
    try:
        fd = os.open(name, flags, dir_fd=dir_fd)
    except OSError as exc:
        raise _os_error(exc, name) from None
    try:
        post = os.fstat(fd)
        classify_mode(post.st_mode, want_dir)
        if post.st_dev != pre.st_dev or post.st_ino != pre.st_ino:
            raise VerifyError("FS_RACE", "%r changed while being opened" % (name,))
    except BaseException:
        os.close(fd)
        raise
    return fd, post


def read_anchored(root_fd, comps, ceiling):
    """Read comps (already validated) below root_fd, never following links."""
    cur = root_fd
    owned = False
    try:
        for name in comps[:-1]:
            nfd, _ = _open_checked(name, cur, True)
            if owned:
                os.close(cur)
            cur = nfd
            owned = True
        fd, st = _open_checked(comps[-1], cur, False)
    finally:
        if owned:
            os.close(cur)
    try:
        if st.st_size > ceiling:
            raise VerifyError("FS_SIZE", "%r exceeds %d bytes" % (comps[-1], ceiling))
        chunks = []
        total = 0
        while True:
            chunk = os.read(fd, min(65536, ceiling + 1 - total))
            if not chunk:
                break
            total += len(chunk)
            if total > ceiling:
                raise VerifyError("FS_SIZE", "%r exceeds %d bytes" % (comps[-1], ceiling))
            chunks.append(chunk)
    except OSError as exc:
        raise _os_error(exc, comps[-1]) from None
    finally:
        os.close(fd)
    return b"".join(chunks)


# --------------------------------------------------------------------------
# Strict ASCII JSON subset: objects, arrays, plain strings, small integers
# --------------------------------------------------------------------------

class JObj:
    """A JSON object kept as an ordered list of [key, value] pairs."""

    __slots__ = ("pairs",)

    def __init__(self, pairs):
        self.pairs = pairs

    def keys(self):
        return tuple(p[0] for p in self.pairs)

    def get(self, key):
        for p in self.pairs:
            if p[0] == key:
                return p[1]
        raise KeyError(key)

    def set(self, key, value):
        for p in self.pairs:
            if p[0] == key:
                p[1] = value
                return
        raise KeyError(key)


_JSON_ALLOWED = bytes(range(0x20, 0x7F)) + b"\n"
_DIGITS = b"0123456789"


class _JsonParser:
    def __init__(self, raw):
        self.b = raw
        self.i = 0
        self.n = len(raw)

    def ws(self):
        b = self.b
        n = self.n
        i = self.i
        while i < n and (b[i] == 0x20 or b[i] == 0x0A):
            i += 1
        self.i = i

    def fail(self, code, what):
        raise VerifyError(code, "%s at byte %d" % (what, self.i))

    def value(self, depth):
        self.ws()
        if self.i >= self.n:
            self.fail("MANIFEST_SYNTAX", "unexpected end of input")
        c = self.b[self.i]
        if c == 0x7B or c == 0x5B:
            if depth >= MAX_JSON_DEPTH:
                self.fail("MANIFEST_DEPTH", "nesting too deep")
            if c == 0x7B:
                return self.obj(depth)
            return self.arr(depth)
        if c == 0x22:
            return self.string()
        if c == 0x2D or c in _DIGITS:
            return self.number()
        if c in b"tfnNI":
            self.fail("MANIFEST_LITERAL", "true/false/null/NaN/Infinity not permitted")
        self.fail("MANIFEST_SYNTAX", "unexpected character")

    def string(self):
        b = self.b
        start = self.i + 1
        i = start
        while True:
            if i >= self.n:
                self.fail("MANIFEST_SYNTAX", "unterminated string")
            c = b[i]
            if c == 0x22:
                break
            if c == 0x5C:
                self.i = i
                self.fail("MANIFEST_ESCAPE", "escape sequence in string")
            if c == 0x0A:
                self.i = i
                self.fail("MANIFEST_SYNTAX", "newline in string")
            i += 1
        if i - start > MAX_JSON_STRING:
            self.fail("MANIFEST_STRING", "string too long")
        self.i = i + 1
        return b[start:i].decode("ascii")

    def number(self):
        b = self.b
        if b[self.i] == 0x2D:
            self.fail("MANIFEST_INT", "negative number")
        start = self.i
        i = start
        while i < self.n and b[i] in _DIGITS:
            i += 1
        if i < self.n and b[i] in b".eE":
            self.fail("MANIFEST_FLOAT", "non-integer number")
        if i - start > 1 and b[start] == 0x30:
            self.fail("MANIFEST_INT", "leading zero")
        if i - start > MAX_JSON_DIGITS:
            self.fail("MANIFEST_INT_OVERSIZE", "integer too large")
        self.i = i
        return int(b[start:i])

    def obj(self, depth):
        self.i += 1
        pairs = []
        seen = set()
        self.ws()
        if self.i < self.n and self.b[self.i] == 0x7D:
            self.i += 1
            return JObj(pairs)
        while True:
            self.ws()
            if self.i >= self.n or self.b[self.i] != 0x22:
                self.fail("MANIFEST_SYNTAX", "expected object key")
            key = self.string()
            if key in seen:
                self.fail("MANIFEST_DUP_KEY", "duplicate key %r" % (key,))
            seen.add(key)
            self.ws()
            if self.i >= self.n or self.b[self.i] != 0x3A:
                self.fail("MANIFEST_SYNTAX", "expected ':'")
            self.i += 1
            pairs.append([key, self.value(depth + 1)])
            self.ws()
            if self.i < self.n and self.b[self.i] == 0x2C:
                self.i += 1
                continue
            if self.i < self.n and self.b[self.i] == 0x7D:
                self.i += 1
                return JObj(pairs)
            self.fail("MANIFEST_SYNTAX", "expected ',' or '}'")

    def arr(self, depth):
        self.i += 1
        items = []
        self.ws()
        if self.i < self.n and self.b[self.i] == 0x5D:
            self.i += 1
            return items
        while True:
            items.append(self.value(depth + 1))
            self.ws()
            if self.i < self.n and self.b[self.i] == 0x2C:
                self.i += 1
                continue
            if self.i < self.n and self.b[self.i] == 0x5D:
                self.i += 1
                return items
            self.fail("MANIFEST_SYNTAX", "expected ',' or ']'")


def parse_json(raw):
    if type(raw) is not bytes:
        raise VerifyError("MANIFEST_TYPE", "manifest is not bytes")
    if len(raw) > MANIFEST_CEILING:
        raise VerifyError("FS_SIZE", "manifest exceeds %d bytes" % MANIFEST_CEILING)
    bad = raw.translate(None, _JSON_ALLOWED)
    if bad:
        raise VerifyError("MANIFEST_BYTE", "byte 0x%02x not permitted (printable ASCII and LF only)"
                          % bad[0])
    parser = _JsonParser(raw)
    value = parser.value(0)
    parser.ws()
    if parser.i != parser.n:
        parser.fail("MANIFEST_TRAILING", "data after the top-level value")
    return value


def _need_int(value, lo, hi, what):
    if type(value) is not int:
        raise VerifyError("MANIFEST_TYPE", "%s is not an integer" % what)
    if value < lo or value > hi:
        raise VerifyError("MANIFEST_RANGE", "%s out of range" % what)
    return value


def _need_str(value, what):
    if type(value) is not str:
        raise VerifyError("MANIFEST_TYPE", "%s is not a string" % what)
    return value


_HEX = frozenset("0123456789abcdef")


def load_manifest(raw):
    """Parse, schema-check and catalog-pin the manifest.

    Returns a list of (problem, path, components, bytes, sha256, params)."""
    top = parse_json(raw)
    if type(top) is not JObj:
        raise VerifyError("MANIFEST_TYPE", "top level is not an object")
    if top.keys() != TOP_KEYS:
        raise VerifyError("MANIFEST_KEYS", "top-level keys must be exactly %r" % (TOP_KEYS,))
    if _need_str(top.get("wave"), "wave") != WAVE:
        raise VerifyError("MANIFEST_VALUE", "wave is not %r" % WAVE)
    problems = top.get("problems")
    if type(problems) is not list:
        raise VerifyError("MANIFEST_TYPE", "problems is not an array")
    for p in problems:
        _need_str(p, "problems[]")
    if problems != PROBLEMS:
        raise VerifyError("MANIFEST_VALUE", "problems is not %r" % (PROBLEMS,))
    if _need_int(top.get("witness_count"), 0, 10 ** 9, "witness_count") != WITNESS_COUNT:
        raise VerifyError("MANIFEST_COUNT", "witness_count is not %d" % WITNESS_COUNT)
    witnesses = top.get("witnesses")
    if type(witnesses) is not list:
        raise VerifyError("MANIFEST_TYPE", "witnesses is not an array")
    if len(witnesses) != WITNESS_COUNT:
        raise VerifyError("MANIFEST_COUNT", "expected %d witnesses, found %d"
                          % (WITNESS_COUNT, len(witnesses)))
    entries = []
    for idx, ent in enumerate(witnesses):
        where = "witnesses[%d]" % idx
        if type(ent) is not JObj:
            raise VerifyError("MANIFEST_TYPE", "%s is not an object" % where)
        keys = ent.keys()
        if len(keys) == 0 or keys[0] != "problem":
            raise VerifyError("MANIFEST_KEYS", "%s: first key must be 'problem'" % where)
        problem = _need_str(ent.pairs[0][1], where + ".problem")
        if problem not in ENTRY_KEYS:
            raise VerifyError("MANIFEST_PROBLEM", "%s: unknown problem %r" % (where, problem))
        if keys != ENTRY_KEYS[problem]:
            raise VerifyError("MANIFEST_KEYS", "%s: keys must be exactly %r"
                              % (where, ENTRY_KEYS[problem]))
        path = _need_str(ent.get("path"), where + ".path")
        comps = split_relpath(path)
        nbytes = _need_int(ent.get("bytes"), 1, WITNESS_CEILING, where + ".bytes")
        sha = _need_str(ent.get("sha256"), where + ".sha256")
        if len(sha) != 64:
            raise VerifyError("MANIFEST_SHA_FORMAT", "%s: sha256 is not 64 characters" % where)
        for ch in sha:
            if ch not in _HEX:
                raise VerifyError("MANIFEST_SHA_FORMAT", "%s: sha256 is not lowercase hex" % where)
        params = tuple((key, _need_int(ent.get(key), 0, 10 ** 9, "%s.%s" % (where, key)))
                       for key in keys[4:])
        pd = dict(params)
        if problem == "142":
            related = pd["lower_bound"] == pd["k"]
        elif problem == "272":
            related = pd["lower_bound"] == pd["t"]
        else:
            m = pd["vertices"]
            related = pd["edges"] == m * (m - 1) // 2 and pd["ramsey_lb"] == m + 1
        if not related:
            raise VerifyError("MANIFEST_RELATION", "%s: parameters are inconsistent" % where)
        if (problem, path, params) != CATALOG[idx]:
            raise VerifyError("MANIFEST_CATALOG", "%s does not match the pinned catalog entry %r"
                              % (where, CATALOG[idx][1]))
        entries.append((problem, path, comps, nbytes, sha, params))
    return entries


# --------------------------------------------------------------------------
# Witness parsing
# --------------------------------------------------------------------------

def parse_rows(data):
    """Canonical text -> (raw lines, rows of non-negative ints)."""
    if type(data) is not bytes:
        raise VerifyError("FMT_TYPE", "witness is not bytes")
    if len(data) == 0:
        raise VerifyError("FMT_EMPTY", "empty witness")
    if len(data) > WITNESS_CEILING:
        raise VerifyError("FS_SIZE", "witness exceeds %d bytes" % WITNESS_CEILING)
    bad = data.translate(None, b"0123456789 \n")
    if bad:
        raise VerifyError("FMT_BYTE", "byte 0x%02x not permitted (digits, space, LF only)" % bad[0])
    if data[-1] != 0x0A:
        raise VerifyError("FMT_FINAL_NEWLINE", "missing final newline")
    lines = data[:-1].split(b"\n")
    rows = []
    for idx, line in enumerate(lines):
        if not line:
            raise VerifyError("FMT_BLANK_LINE", "blank line %d" % (idx + 1))
        row = []
        for tok in line.split(b" "):
            if not tok:
                raise VerifyError("FMT_SPACING", "stray space on line %d" % (idx + 1))
            if len(tok) > MAX_TOKEN_DIGITS:
                raise VerifyError("FMT_INT_OVERSIZE", "integer too large on line %d" % (idx + 1))
            if tok[0] == 0x30 and len(tok) > 1:
                raise VerifyError("FMT_LEADING_ZERO", "leading zero on line %d" % (idx + 1))
            row.append(int(tok))
        rows.append(row)
    return lines, rows


def _check_header(rows, a, b):
    if len(rows[0]) != 2:
        raise VerifyError("FMT_HEADER", "header must have exactly two integers")
    if rows[0][0] != a or rows[0][1] != b:
        raise VerifyError("HEADER_MISMATCH", "header %d %d does not match expected %d %d"
                          % (rows[0][0], rows[0][1], a, b))


def _check_params(values, bounds):
    for value, (lo, hi) in zip(values, bounds):
        if type(value) is not int or value < lo or value > hi:
            raise VerifyError("PARAM", "parameter out of range")


# --------------------------------------------------------------------------
# #142: no 3-term arithmetic progression
# --------------------------------------------------------------------------

def verify_142(data, n, k):
    _check_params((n, k), ((1, 10 ** 6), (1, 10 ** 6)))
    if k > n:
        raise VerifyError("PARAM", "k exceeds N")
    _, rows = parse_rows(data)
    _check_header(rows, n, k)
    if len(rows) != 2:
        raise VerifyError("FMT_LINE_COUNT", "expected 2 lines, found %d" % len(rows))
    s = rows[1]
    if len(s) != k:
        raise VerifyError("E142_COUNT", "expected %d elements, found %d" % (k, len(s)))
    ms = 0
    mr = 0
    prev = 0
    for x in s:
        if x < 1 or x > n:
            raise VerifyError("E142_RANGE", "element %d outside [1, %d]" % (x, n))
        if x <= prev:
            raise VerifyError("E142_ORDER", "elements not strictly increasing at %d" % x)
        prev = x
        ms |= 1 << x
        mr |= 1 << (n - x)
    if ms.bit_count() != k or mr.bit_count() != k:
        raise VerifyError("E142_COUNT", "set does not have %d distinct elements" % k)
    for b in s:
        hit = ((ms >> b) & (mr >> (n - b))) >> 1
        if hit != 0:
            j = (hit & -hit).bit_length()
            raise VerifyError("E142_AP", "3-term progression %d, %d, %d" % (b - j, b, b + j))


# --------------------------------------------------------------------------
# #272: pairwise intersections are non-empty arithmetic progressions
# --------------------------------------------------------------------------

def verify_272(data, n, t):
    _check_params((n, t), ((1, 4096), (1, 10 ** 5)))
    lines, rows = parse_rows(data)
    _check_header(rows, n, t)
    if len(rows) != t + 1:
        raise VerifyError("E272_COUNT", "expected %d sets, found %d" % (t, len(rows) - 1))
    masks = []
    for i in range(1, t + 1):
        m = 0
        prev = 0
        for x in rows[i]:
            if x < 1 or x > n:
                raise VerifyError("E272_RANGE", "line %d: element %d outside [1, %d]"
                                  % (i + 1, x, n))
            if x <= prev:
                raise VerifyError("E272_ROW_ORDER", "line %d: elements not strictly increasing"
                                  % (i + 1))
            prev = x
            m |= 1 << x
        if m == 0:
            raise VerifyError("E272_EMPTY", "line %d: empty set" % (i + 1))
        if i > 1 and not lines[i - 1] < lines[i]:
            raise VerifyError("E272_ORDER", "line %d: lines not in strictly increasing ASCII order"
                              % (i + 1))
        masks.append(m)
    for i in range(t):
        mi = masks[i]
        for j in range(i + 1, t):
            mj = masks[j]
            if mi == mj:
                raise VerifyError("E272_DUPLICATE", "sets %d and %d are equal" % (i + 1, j + 1))
            inter = mi & mj
            if inter == 0:
                raise VerifyError("E272_DISJOINT", "sets %d and %d are disjoint" % (i + 1, j + 1))
            c = inter.bit_count()
            if c >= 3:
                low = inter & -inter
                p0 = low.bit_length() - 1
                rest = inter ^ low
                p1 = (rest & -rest).bit_length() - 1
                d = p1 - p0
                if inter != (((1 << (c * d)) - 1) // ((1 << d) - 1)) << p0:
                    raise VerifyError("E272_NOT_AP", "sets %d and %d: intersection is not an "
                                      "arithmetic progression" % (i + 1, j + 1))


# --------------------------------------------------------------------------
# #555: no monochromatic C_4
# --------------------------------------------------------------------------

def verify_555(data, k, m, edges):
    _check_params((k, m, edges), ((1, 64), (2, 2048), (1, 10 ** 7)))
    if edges != m * (m - 1) // 2:
        raise VerifyError("PARAM", "edge count is not M(M-1)/2")
    _, rows = parse_rows(data)
    _check_header(rows, k, m)
    if len(rows) != edges + 1:
        raise VerifyError("E555_COUNT", "expected %d edges, found %d" % (edges, len(rows) - 1))
    adj = [[0] * m for _ in range(k)]
    cov = [0] * m
    eu = 0
    ev = 1
    for idx in range(1, edges + 1):
        row = rows[idx]
        if len(row) != 3:
            raise VerifyError("E555_ROW", "line %d: expected 'u v c'" % (idx + 1))
        u = row[0]
        v = row[1]
        c = row[2]
        if u != eu or v != ev:
            raise VerifyError("E555_ORDER", "line %d: expected edge %d %d, found %d %d"
                              % (idx + 1, eu, ev, u, v))
        if c >= k:
            raise VerifyError("E555_COLOR", "line %d: colour %d outside [0, %d)" % (idx + 1, c, k))
        if (cov[u] >> v) & 1 or (cov[v] >> u) & 1:
            raise VerifyError("E555_DUPLICATE", "line %d: edge %d %d repeated" % (idx + 1, u, v))
        cov[u] |= 1 << v
        cov[v] |= 1 << u
        adj[c][u] |= 1 << v
        adj[c][v] |= 1 << u
        ev += 1
        if ev == m:
            eu += 1
            ev = eu + 1
    full = (1 << m) - 1
    for u in range(m):
        if cov[u] != full ^ (1 << u):
            raise VerifyError("E555_COVERAGE", "vertex %d: not every pair is coloured" % u)
        union = 0
        degree = 0
        for c in range(k):
            union |= adj[c][u]
            degree += adj[c][u].bit_count()
        if union != cov[u] or degree != m - 1:
            raise VerifyError("E555_COVERAGE", "vertex %d: colour classes do not partition "
                              "the edges" % u)
    for c in range(k):
        row = adj[c]
        for u in range(m):
            au = row[u]
            if au == 0:
                continue
            for v in range(u + 1, m):
                if (au & row[v]).bit_count() > 1:
                    raise VerifyError("E555_C4", "colour %d: vertices %d and %d share two "
                                      "neighbours (monochromatic C_4)" % (c, u, v))


# --------------------------------------------------------------------------
# Bundle verification
# --------------------------------------------------------------------------

def verify_bundle(reader, manifest_name):
    """reader(components, ceiling) -> bytes.  Returns one report line per witness."""
    raw = reader([manifest_name], MANIFEST_CEILING)
    entries = load_manifest(raw)
    report = []
    for problem, path, comps, nbytes, sha, params in entries:
        data = reader(comps, WITNESS_CEILING)
        if len(data) != nbytes:
            raise VerifyError("WITNESS_BYTES", "%s: %d bytes on disk, manifest says %d"
                              % (path, len(data), nbytes))
        if hashlib.sha256(data).hexdigest() != sha:
            raise VerifyError("WITNESS_SHA256", "%s: SHA-256 differs from the manifest" % path)
        pd = dict(params)
        try:
            if problem == "142":
                verify_142(data, pd["n"], pd["k"])
            elif problem == "272":
                verify_272(data, pd["n"], pd["t"])
            else:
                verify_555(data, pd["colors"], pd["vertices"], pd["edges"])
        except VerifyError as exc:
            raise VerifyError(exc.code, "%s: %s" % (path, exc.detail)) from None
        report.append("PASS #%s %s %s sha256=%s" % (
            problem, path, " ".join("%s=%d" % kv for kv in params), sha))
    return report


def split_manifest_arg(arg):
    """Split a manifest path into (immediate parent directory, file name).

    Redundant separators and '.' components at the end of the parent are
    collapsed lexically first, so that 'link//manifest.json',
    'link///manifest.json' and 'link/./manifest.json' all name the parent
    'link' exactly as 'link/manifest.json' does.  A parent spelled with a
    trailing '/' or '/.' would otherwise make lstat and O_NOFOLLOW resolve
    through a symbolic link instead of refusing it."""
    cut = arg.rfind("/")
    if cut < 0:
        return ".", arg
    parent = arg[:cut]
    while True:
        parent = parent.rstrip("/")
        if parent == "":
            return "/", arg[cut + 1:]
        if parent.endswith("/."):
            parent = parent[:-1]
            continue
        return parent, arg[cut + 1:]


def verify_path(arg, record=None):
    """Verify the bundle whose manifest is at ``arg``.

    The manifest's parent directory is opened once; the manifest and every
    witness are then read relative to that descriptor only."""
    if type(arg) is not str:
        raise VerifyError("PATH_TYPE", "manifest path is not a string")
    if "\x00" in arg:
        raise VerifyError("PATH_NUL", "null byte in manifest path")
    if arg == "":
        raise VerifyError("PATH_EMPTY", "empty manifest path")
    parent, name = split_manifest_arg(arg)
    if len(split_relpath(name)) != 1:
        raise VerifyError("PATH_CHAR", "bad manifest file name")
    root_fd, _ = _open_checked(parent, None, True)
    try:
        def reader(comps, ceiling):
            data = read_anchored(root_fd, comps, ceiling)
            if record is not None:
                record["/".join(comps)] = data
            return data
        return verify_bundle(reader, name)
    finally:
        os.close(root_fd)


# ==========================================================================
# Built-in control suite (runs on every invocation)
# ==========================================================================

class Controls:
    def __init__(self):
        self.neg = 0
        self.pos = 0
        self.duplicates = 0
        self.failures = []
        self.skipped = []
        self._seen = set()

    def _fresh(self, kind, fn, args, key):
        if key is None:
            key = repr((fn.__name__, args))
        digest = hashlib.sha256((kind + "|" + key).encode("utf-8", "backslashreplace")).digest()
        if digest in self._seen:
            self.duplicates += 1
            return False
        self._seen.add(digest)
        return True

    def negative(self, label, codes, fn, *args, key=None):
        """fn(*args) must raise VerifyError with a code in ``codes``."""
        if not self._fresh("neg", fn, args, key):
            return
        try:
            fn(*args)
        except VerifyError as exc:
            if exc.code in codes:
                self.neg += 1
            else:
                self.failures.append("negative %s: rejected with %s, expected %s"
                                     % (label, exc.code, "/".join(codes)))
        except Exception as exc:  # a crash is a verifier bug, not a rejection
            self.failures.append("negative %s: crashed with %s: %s"
                                 % (label, type(exc).__name__, exc))
        else:
            self.failures.append("negative %s: ACCEPTED" % label)

    def positive(self, label, fn, *args, key=None):
        if not self._fresh("pos", fn, args, key):
            return
        try:
            fn(*args)
        except VerifyError as exc:
            self.failures.append("positive %s: rejected with %s" % (label, exc))
        except Exception as exc:
            self.failures.append("positive %s: crashed with %s: %s"
                                 % (label, type(exc).__name__, exc))
        else:
            self.pos += 1


def _v555(data, k, m):
    verify_555(data, k, m, m * (m - 1) // 2)


def _ser142(n, s, k=None):
    return ("%d %d\n%s\n" % (n, len(s) if k is None else k,
                             " ".join(str(x) for x in s))).encode("ascii")


def _ser272(n, fam, t=None):
    lines = sorted(" ".join(str(x) for x in a).encode("ascii") for a in fam)
    head = ("%d %d\n" % (n, len(fam) if t is None else t)).encode("ascii")
    return head + b"\n".join(lines) + b"\n"


def _ser_rows(rows):
    return b"".join((" ".join(str(x) for x in r) + "\n").encode("ascii") for r in rows)


def _ser555(k, m, colour):
    rows = [[k, m]]
    for u in range(m):
        for v in range(u + 1, m):
            rows.append([u, v, colour(u, v)])
    return _ser_rows(rows)


def _rows(data):
    return [[int(tok) for tok in line.split()] for line in data.decode("ascii").splitlines()]


# ---- oracles: deliberately different techniques from the bitmask methods ----

def _oracle142_slow(s):
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            for l in range(j + 1, len(s)):
                if s[i] + s[l] == 2 * s[j]:
                    return True
    return False


def _oracle142_fast(s):
    members = set(s)
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            if 2 * s[j] - s[i] in members:
                return True
    return False


def _oracle272_pair(a, b):
    common = [x for x in a if x in b]
    if not common:
        return "E272_DISJOINT"
    for i in range(2, len(common)):
        if common[i] - common[i - 1] != common[1] - common[0]:
            return "E272_NOT_AP"
    return ""


def _oracle272(fam):
    codes = set()
    for i in range(len(fam)):
        for j in range(i + 1, len(fam)):
            code = _oracle272_pair(fam[i], fam[j])
            if code:
                codes.add(code)
    return codes


def _oracle272_new(fam, cand):
    codes = set()
    for a in fam:
        code = _oracle272_pair(a, cand)
        if code:
            codes.add(code)
    return codes


def _oracle555(m, col):
    def c(a, b):
        return col[(a, b)] if a < b else col[(b, a)]
    for a in range(m):
        for b in range(a + 1, m):
            for d in range(b + 1, m):
                for e in range(d + 1, m):
                    for w, x, y, z in ((a, b, d, e), (a, b, e, d), (a, d, b, e)):
                        if c(w, x) == c(x, y) == c(y, z) == c(z, w):
                            return True
    return False


def _oracle555_recolour(nb, u, v, c2):
    """Base colouring is C_4-free; does recolouring edge uv to c2 create one?"""
    for x in nb[c2][u]:
        if x == v:
            continue
        for y in nb[c2][v]:
            if y != u and y != x and y in nb[c2][x]:
                return True
    return False


def _subsets(lo, hi):
    """All non-empty subsets of [lo, hi] as sorted lists."""
    width = hi - lo + 1
    for mask in range(1, 1 << width):
        yield [lo + i for i in range(width) if (mask >> i) & 1]


# ---- generic byte-level format attacks ----

def _format_attacks(ctl, tag, fn, data, a, b, count_codes):
    cut = data.index(b"\n")
    hdr = data[:cut]
    body = data[cut + 1:]
    sp = data.index(b" ")
    last = data[:-1].rfind(b"\n")
    attacks = [
        ("no-final-newline", data[:-1], ("FMT_FINAL_NEWLINE",)),
        ("extra-final-newline", data + b"\n", ("FMT_BLANK_LINE",)),
        ("crlf-header", hdr + b"\r\n" + body, ("FMT_BYTE",)),
        ("crlf-everywhere", data.replace(b"\n", b"\r\n"), ("FMT_BYTE",)),
        ("cr-only", data.replace(b"\n", b"\r"), ("FMT_BYTE",)),
        ("tab-separator", data[:sp] + b"\t" + data[sp + 1:], ("FMT_BYTE",)),
        ("vertical-tab", data[:sp] + b"\x0b" + data[sp + 1:], ("FMT_BYTE",)),
        ("nbsp-separator", data[:sp] + b"\xc2\xa0" + data[sp + 1:], ("FMT_BYTE",)),
        ("double-space", data[:sp] + b"  " + data[sp + 1:], ("FMT_SPACING",)),
        ("trailing-space-header", hdr + b" \n" + body, ("FMT_SPACING",)),
        ("trailing-space-last", data[:-1] + b" \n", ("FMT_SPACING",)),
        ("leading-space", b" " + data, ("FMT_SPACING",)),
        ("leading-zero", b"0" + data, ("FMT_LEADING_ZERO",)),
        ("leading-zero-second", data[:sp + 1] + b"0" + data[sp + 1:], ("FMT_LEADING_ZERO",)),
        ("plus-sign", b"+" + data, ("FMT_BYTE",)),
        ("minus-sign", b"-" + data, ("FMT_BYTE",)),
        ("utf8-tail", data + b"\xc3\xa9\n", ("FMT_BYTE",)),
        ("nul-tail", data + b"\x00", ("FMT_BYTE",)),
        ("nul-head", b"\x00" + data, ("FMT_BYTE",)),
        ("bom", b"\xef\xbb\xbf" + data, ("FMT_BYTE",)),
        ("leading-blank-line", b"\n" + data, ("FMT_BLANK_LINE",)),
        ("blank-after-header", hdr + b"\n\n" + body, ("FMT_BLANK_LINE",)),
        ("header-3-tokens", hdr + b" 1\n" + body, ("FMT_HEADER",)),
        ("header-1-token", data[:sp] + b"\n" + body, ("FMT_HEADER",)),
        ("header-oversize", b"12345678" + data[sp:], ("FMT_INT_OVERSIZE",)),
        ("header-first+1", ("%d %d\n" % (a + 1, b)).encode("ascii") + body, ("HEADER_MISMATCH",)),
        ("header-second+1", ("%d %d\n" % (a, b + 1)).encode("ascii") + body, ("HEADER_MISMATCH",)),
        ("header-swapped", ("%d %d\n" % (b, a)).encode("ascii") + body,
         ("HEADER_MISMATCH",) if a != b else None),
        ("decimal-point", data[:sp] + b".0" + data[sp:], ("FMT_BYTE",)),
        ("hex-prefix", b"0x" + data, ("FMT_BYTE",)),
        ("letter-token", data[:-1] + b" x\n", ("FMT_BYTE",)),
        ("comma-separator", data[:sp] + b"," + data[sp + 1:], ("FMT_BYTE",)),
        ("empty", b"", ("FMT_EMPTY",)),
        ("only-newline", b"\n", ("FMT_BLANK_LINE",)),
        ("header-only", hdr + b"\n", count_codes),
        ("last-line-removed", data[:last + 1], count_codes),
        ("last-line-doubled", data + data[last + 1:], count_codes),
    ]
    for name, payload, codes in attacks:
        if codes is not None:
            ctl.negative("%s:fmt:%s" % (tag, name), codes, fn, payload, a, b)
    ctl.negative("%s:param-first+1" % tag, ("HEADER_MISMATCH", "PARAM"), fn, data, a + 1, b)
    ctl.negative("%s:param-second+1" % tag, ("HEADER_MISMATCH", "PARAM"), fn, data, a, b + 1)
    ctl.negative("%s:param-bool" % tag, ("PARAM",), fn, data, True, b)
    ctl.negative("%s:param-zero" % tag, ("PARAM",), fn, data, a, 0)


# ---- self-contained controls ----

def _self_142(ctl):
    # Exhaustive differential test on every non-empty subset of [1, 10].
    for s in _subsets(1, 10):
        payload = _ser142(10, s)
        if _oracle142_slow(s):
            ctl.negative("142:exhaustive", ("E142_AP",), verify_142, payload, 10, len(s))
        else:
            ctl.positive("142:exhaustive", verify_142, payload, 10, len(s))
    # Base-3 digit sets (no digit 2) are progression-free.
    for n in (1, 2, 20, 50, 100, 200, 500, 1000, 5000):
        s = []
        for x in range(1, n + 1):
            y = x - 1
            ok = True
            while y:
                if y % 3 == 2:
                    ok = False
                    break
                y //= 3
            if ok:
                s.append(x)
        ctl.positive("142:ternary", verify_142, _ser142(n, s), n, len(s))
        if len(s) >= 3:
            for step in (1, 7):
                # a, b in s; add 2b - a when it is new and in range.
                for i in range(0, len(s) - 1, step):
                    c = 2 * s[i + 1] - s[i]
                    if c <= n and c not in s:
                        bad = sorted(s + [c])
                        ctl.negative("142:ternary+ap", ("E142_AP",), verify_142,
                                     _ser142(n, bad), n, len(bad))
                        break
    # Long-range progressions at the edges of the interval.
    for n in (3, 9, 101, 999, 4001):
        mid = (n + 1) // 2
        ctl.negative("142:edge-ap", ("E142_AP",), verify_142, _ser142(n, [1, mid, n]), n, 3)
        ctl.positive("142:edge-pair", verify_142, _ser142(n, [1, n]), n, 2)
    base = _ser142(9, [1, 2, 4, 5])
    _format_attacks(ctl, "142:small", verify_142, base, 9, 4, ("FMT_LINE_COUNT",))
    ctl.negative("142:order", ("E142_ORDER",), verify_142, _ser142(9, [1, 4, 2, 5]), 9, 4)
    ctl.negative("142:repeat", ("E142_ORDER",), verify_142, _ser142(9, [1, 2, 2, 5]), 9, 4)
    ctl.negative("142:zero", ("E142_RANGE",), verify_142, _ser142(9, [0, 2, 4, 5]), 9, 4)
    ctl.negative("142:above-n", ("E142_RANGE",), verify_142, _ser142(9, [1, 2, 4, 10]), 9, 4)
    ctl.negative("142:short", ("E142_COUNT",), verify_142, _ser142(9, [1, 2, 4], 4), 9, 4)
    ctl.negative("142:long", ("E142_COUNT",), verify_142, _ser142(9, [1, 2, 4, 5, 9], 4), 9, 4)
    ctl.negative("142:k>n", ("PARAM",), verify_142, b"2 3\n1 2 3\n", 2, 3)
    ctl.negative("142:not-bytes", ("FMT_TYPE",), verify_142, "9 4\n1 2 4 5\n", 9, 4)


def _self_272(ctl):
    # Every pair of distinct non-empty subsets of [1, 5].
    subs = list(_subsets(1, 5))
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            fam = [subs[i], subs[j]]
            codes = _oracle272(fam)
            payload = _ser272(5, fam)
            if codes:
                ctl.negative("272:pairs", tuple(codes), verify_272, payload, 5, 2)
            else:
                ctl.positive("272:pairs", verify_272, payload, 5, 2)
    # Every triple of distinct non-empty subsets of [1, 4].
    subs = list(_subsets(1, 4))
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            for l in range(j + 1, len(subs)):
                fam = [subs[i], subs[j], subs[l]]
                codes = _oracle272(fam)
                payload = _ser272(4, fam)
                if codes:
                    ctl.negative("272:triples", tuple(codes), verify_272, payload, 4, 3)
                else:
                    ctl.positive("272:triples", verify_272, payload, 4, 3)
    # Closed-form progression test: T + {8} and T + {9} intersect exactly in T,
    # for every non-empty T in [1, 7], also shifted and dilated.
    for core in _subsets(1, 7):
        for shift, scale, n in ((0, 1, 9), (40, 1, 64), (0, 9, 100)):
            t_set = [shift + scale * x for x in core]
            fam = [t_set + [n - 1], t_set + [n]]
            codes = _oracle272(fam)
            payload = _ser272(n, fam)
            if codes:
                ctl.negative("272:closed-form", tuple(codes), verify_272, payload, n, 2)
            else:
                ctl.positive("272:closed-form", verify_272, payload, n, 2)
    # All intervals through a centre point: intersections are intervals.
    for n in range(3, 13):
        centre = (n + 1) // 2
        fam = [list(range(a, b + 1)) for a in range(1, centre + 1) for b in range(centre, n + 1)]
        ctl.positive("272:intervals", verify_272, _ser272(n, fam), n, len(fam))
        ctl.negative("272:intervals+far", ("E272_DISJOINT",), verify_272,
                     _ser272(n, fam + [[1]] if centre > 1 else fam + [[n]]), n, len(fam) + 1)
    fam = [[1], [1, 2], [1, 2, 3]]
    base = _ser272(4, fam)
    _format_attacks(ctl, "272:small", verify_272, base, 4, 3, ("E272_COUNT",))
    ctl.negative("272:line-order", ("E272_ORDER",), verify_272, b"4 3\n1 2\n1\n1 2 3\n", 4, 3)
    ctl.negative("272:duplicate-line", ("E272_ORDER",), verify_272, b"4 3\n1\n1 2\n1 2\n", 4, 3)
    ctl.negative("272:row-order", ("E272_ROW_ORDER",), verify_272, b"4 3\n1\n1 2\n2 1 3\n", 4, 3)
    ctl.negative("272:row-repeat", ("E272_ROW_ORDER",), verify_272, b"4 3\n1\n1 1\n1 2\n", 4, 3)
    ctl.negative("272:zero", ("E272_RANGE",), verify_272, b"4 3\n0 1\n1\n1 2\n", 4, 3)
    ctl.negative("272:above-n", ("E272_RANGE",), verify_272, b"4 3\n1\n1 2\n1 5\n", 4, 3)
    ctl.negative("272:numeric-not-ascii-order", ("E272_ORDER",), verify_272,
                 b"12 2\n1 9\n1 10\n", 12, 2)
    ctl.positive("272:ascii-order", verify_272, b"12 2\n1 10\n1 9\n", 12, 2)
    ctl.positive("272:single", verify_272, b"1 1\n1\n", 1, 1)


def _self_555(ctl):
    # Exhaustive differential tests over all colourings of small complete graphs.
    for k, m in ((2, 4), (3, 4), (2, 5)):
        pairs = [(u, v) for u in range(m) for v in range(u + 1, m)]
        total = 1
        for _ in pairs:
            total *= k
        for code in range(total):
            col = {}
            rest = code
            for p in pairs:
                col[p] = rest % k
                rest //= k
            payload = _ser_rows([[k, m]] + [[u, v, col[(u, v)]] for u, v in pairs])
            if _oracle555(m, col):
                ctl.negative("555:exhaustive", ("E555_C4",), _v555, payload, k, m)
            else:
                ctl.positive("555:exhaustive", _v555, payload, k, m)
    # Round-robin 1-factorisations: every colour class is a perfect matching.
    for m in (4, 6, 8, 10, 16, 30):
        def rr(u, v, m=m):
            return u if v == m - 1 else ((u + v) * (m // 2)) % (m - 1)
        ctl.positive("555:round-robin", _v555, _ser555(m - 1, m, rr), m - 1, m)
        ctl.negative("555:round-robin-merged", ("E555_C4",), _v555,
                     _ser555(m - 1, m, lambda u, v: rr(u, v) % 2), m - 1, m)
    # Stars plus one residual clique: C_4-free iff the clique has at most 3 vertices.
    for k in range(1, 10):
        def star(u, v, k=k):
            return u if u < k - 1 else k - 1
        ctl.positive("555:stars", _v555, _ser555(k, k + 2, star), k, k + 2)
        ctl.negative("555:stars+K4", ("E555_C4",), _v555, _ser555(k, k + 3, star), k, k + 3)
    base = _ser555(3, 5, lambda u, v: min(u, 2))
    _format_attacks(ctl, "555:small", _v555, base, 3, 5, ("E555_COUNT",))
    rows = _rows(base.decode("ascii").encode("ascii"))

    def variant(label, codes, edit):
        r = [list(x) for x in rows]
        edit(r)
        ctl.negative("555:" + label, codes, _v555, _ser_rows(r), 3, 5)

    variant("colour-out-of-range", ("E555_COLOR",), lambda r: r[1].__setitem__(2, 3))
    variant("swapped-lines", ("E555_ORDER",), lambda r: r.__setitem__(slice(1, 3), [r[2], r[1]]))
    variant("repeated-edge", ("E555_ORDER",), lambda r: r.__setitem__(2, list(r[1])))
    variant("self-loop", ("E555_ORDER",), lambda r: r[1].__setitem__(1, 0))
    variant("reversed-edge", ("E555_ORDER",), lambda r: r.__setitem__(1, [1, 0, r[1][2]]))
    variant("vertex-out-of-range", ("E555_ORDER",), lambda r: r[4].__setitem__(1, 5))
    variant("two-tokens", ("E555_ROW",), lambda r: r.__setitem__(3, r[3][:2]))
    variant("four-tokens", ("E555_ROW",), lambda r: r.__setitem__(3, r[3] + [0]))
    variant("missing-edge-replaced", ("E555_ORDER",), lambda r: r.__setitem__(10, list(r[9])))
    ctl.negative("555:edges-param", ("PARAM",), verify_555, base, 3, 5, 9)
    ctl.negative("555:one-vertex", ("PARAM",), verify_555, b"1 1\n", 1, 1, 0)


# ---- live-witness mutations ----

def _live_142(ctl, tag, data, n, k):
    ctl.positive(tag, verify_142, data, n, k)
    _format_attacks(ctl, tag, verify_142, data, n, k, ("FMT_LINE_COUNT",))
    s = _rows(data)[1]
    members = set(s)
    # Insert every missing element in turn; the oracle decides the verdict.
    for x in range(1, n + 1):
        if x in members:
            continue
        s2 = sorted(s + [x])
        if _oracle142_fast(s2):
            ctl.negative(tag + ":insert", ("E142_AP",), verify_142, _ser142(n, s2), n, k + 1)
        else:
            ctl.positive(tag + ":insert", verify_142, _ser142(n, s2), n, k + 1)
    for i in (0, 1, len(s) // 2, len(s) - 2):
        t = list(s)
        t[i], t[i + 1] = t[i + 1], t[i]
        ctl.negative(tag + ":swap", ("E142_ORDER",), verify_142, _ser142(n, t), n, k)
        t = list(s)
        t[i + 1] = t[i]
        ctl.negative(tag + ":repeat", ("E142_ORDER",), verify_142, _ser142(n, t), n, k)
    ctl.negative(tag + ":above-n", ("E142_RANGE",), verify_142,
                 _ser142(n, s[:-1] + [n + 1]), n, k)
    ctl.negative(tag + ":zero", ("E142_RANGE",), verify_142, _ser142(n, [0] + s[1:]), n, k)
    ctl.negative(tag + ":short", ("E142_COUNT",), verify_142, _ser142(n, s[:-1], k), n, k)
    ctl.negative(tag + ":long", ("E142_COUNT", "E142_RANGE"), verify_142,
                 _ser142(n, s + [s[-1] + 1], k), n, k)


def _tamper_142(data):
    """Same N and k, one element replaced so that a progression appears."""
    rows = _rows(data)
    n = rows[0][0]
    s = rows[1]
    members = set(s)
    for i in range(len(s)):
        for j in range(i + 1, len(s)):
            c = 2 * s[j] - s[i]
            if c <= n and c not in members:
                drop = [x for x in s if x != s[i] and x != s[j]][-1]
                return _ser142(n, sorted([x for x in s if x != drop] + [c]))
    return None


def _live_272(ctl, tag, data, n, t):
    ctl.positive(tag, verify_272, data, n, t)
    _format_attacks(ctl, tag, verify_272, data, n, t, ("E272_COUNT",))
    fam = _rows(data)[1:]
    present = set(tuple(a) for a in fam)
    cands = [[x] for x in range(1, n + 1)]
    cands += [[x, x + 1] for x in range(1, n)]
    cands += [[x, x + 2, x + 3] for x in range(1, n - 2)]
    cands += [list(range(1, n + 1)), list(range(1, n, 2)), [1, 2, 4], [1, n]]
    for cand in cands:
        if tuple(cand) in present:
            continue
        codes = _oracle272_new(fam, cand)
        payload = _ser272(n, fam + [cand])
        if codes:
            ctl.negative(tag + ":add-set", tuple(codes), verify_272, payload, n, t + 1)
        else:
            ctl.positive(tag + ":add-set", verify_272, payload, n, t + 1)
    lines = data.split(b"\n")[:-1]
    for i in (1, t // 2, t - 1):
        sw = list(lines)
        sw[i], sw[i + 1] = sw[i + 1], sw[i]
        ctl.negative(tag + ":swap-lines", ("E272_ORDER",), verify_272,
                     b"\n".join(sw) + b"\n", n, t)
        dup = list(lines)
        dup[i + 1] = dup[i]
        ctl.negative(tag + ":duplicate-line", ("E272_ORDER",), verify_272,
                     b"\n".join(dup) + b"\n", n, t)
    for i in range(1, t + 1):
        if len(fam[i - 1]) >= 2:
            rev = list(lines)
            a = fam[i - 1]
            rev[i] = " ".join(str(x) for x in [a[1], a[0]] + a[2:]).encode("ascii")
            ctl.negative(tag + ":row-order", ("E272_ROW_ORDER", "E272_ORDER"), verify_272,
                         b"\n".join(rev) + b"\n", n, t)
            break
    big = list(lines)
    big[t] = big[t] + (" %d" % (n + 1)).encode("ascii")
    ctl.negative(tag + ":above-n", ("E272_RANGE",), verify_272, b"\n".join(big) + b"\n", n, t)
    zero = list(lines)
    zero[1] = b"0 " + zero[1]
    ctl.negative(tag + ":zero", ("E272_RANGE",), verify_272, b"\n".join(zero) + b"\n", n, t)


def _tamper_272(data):
    """Same N and t, one set replaced by one that breaks the family."""
    rows = _rows(data)
    n = rows[0][0]
    fam = rows[1:]
    present = set(tuple(a) for a in fam)
    rest = fam[:-1]
    for x in range(1, n + 1):
        if (x,) not in present and _oracle272_new(rest, [x]):
            return _ser272(n, rest + [[x]])
    return None


def _colour_tables(rows):
    k, m = rows[0]
    col = {}
    nb = [[set() for _ in range(m)] for _ in range(k)]
    for u, v, c in rows[1:]:
        col[(u, v)] = c
        nb[c][u].add(v)
        nb[c][v].add(u)
    return col, nb


def _live_555(ctl, tag, data, k, m, exhaustive):
    ctl.positive(tag, _v555, data, k, m)
    _format_attacks(ctl, tag, _v555, data, k, m, ("E555_COUNT",))
    rows = _rows(data)
    _, nb = _colour_tables(rows)
    edges = len(rows) - 1
    step = 1 if exhaustive else max(1, edges // 12)
    for idx in range(1, edges + 1, step):
        u, v, c = rows[idx]
        for c2 in range(k):
            if c2 == c or (not exhaustive and c2 not in ((c + 1) % k, (c + 2) % k)):
                continue
            mutated = list(rows)
            mutated[idx] = [u, v, c2]
            payload = _ser_rows(mutated)
            if _oracle555_recolour(nb, u, v, c2):
                ctl.negative(tag + ":recolour", ("E555_C4",), _v555, payload, k, m)
            else:
                ctl.positive(tag + ":recolour", _v555, payload, k, m)

    def variant(label, codes, edit):
        r = [list(x) for x in rows]
        edit(r)
        ctl.negative("%s:%s" % (tag, label), codes, _v555, _ser_rows(r), k, m)

    mid = edges // 2
    variant("one-colour", ("E555_C4",), lambda r: [x.__setitem__(2, 0) for x in r[1:]])
    variant("two-colours", ("E555_C4",), lambda r: [x.__setitem__(2, x[2] % 2) for x in r[1:]])
    variant("colour-out-of-range", ("E555_COLOR",), lambda r: r[mid].__setitem__(2, k))
    variant("swapped-lines", ("E555_ORDER",),
            lambda r: r.__setitem__(slice(mid, mid + 2), [r[mid + 1], r[mid]]))
    variant("repeated-edge", ("E555_ORDER",), lambda r: r.__setitem__(mid + 1, list(r[mid])))
    variant("self-loop", ("E555_ORDER",), lambda r: r[1].__setitem__(1, 0))
    variant("reversed-edge", ("E555_ORDER",), lambda r: r.__setitem__(1, [1, 0, r[1][2]]))
    variant("vertex-out-of-range", ("E555_ORDER",), lambda r: r[m - 1].__setitem__(1, m))
    variant("two-tokens", ("E555_ROW",), lambda r: r.__setitem__(mid, r[mid][:2]))
    variant("four-tokens", ("E555_ROW",), lambda r: r.__setitem__(mid, r[mid] + [0]))


def _tamper_555(data):
    """Same k and M, one edge recoloured so that a monochromatic C_4 appears."""
    rows = _rows(data)
    k = rows[0][0]
    _, nb = _colour_tables(rows)
    for idx in range(1, len(rows)):
        u, v, c = rows[idx]
        for c2 in range(k):
            if c2 != c and _oracle555_recolour(nb, u, v, c2):
                mutated = list(rows)
                mutated[idx] = [u, v, c2]
                return _ser_rows(mutated)
    return None


# ---- manifest tampering (in memory, same verify_bundle code path) ----

class _Raw:
    """Literal JSON text injected by a test."""

    def __init__(self, text):
        self.text = text


def _clone(v):
    if type(v) is JObj:
        return JObj([[k, _clone(x)] for k, x in v.pairs])
    if type(v) is list:
        return [_clone(x) for x in v]
    return v


def _render(v, pretty=True, ind=0):
    if type(v) is _Raw:
        return v.text
    if type(v) is int:
        return str(v)
    if type(v) is str:
        return '"' + v + '"'
    nl = "\n" + "  " * (ind + 1) if pretty else ""
    end = "\n" + "  " * ind if pretty else ""
    if type(v) is JObj:
        sep = ": " if pretty else ":"
        items = ['"' + k + '"' + sep + _render(x, pretty, ind + 1) for k, x in v.pairs]
        return "{" + nl + ("," + nl).join(items) + end + "}"
    items = [_render(x, pretty, ind + 1) for x in v]
    return "[" + nl + ("," + nl).join(items) + end + "]"


_LIVE = {}


def _mem_run(raw, overrides=()):
    files = dict(_LIVE)
    for path, data in overrides:
        if data is None:
            files.pop(path, None)
        else:
            files[path] = data
    files["manifest.json"] = raw

    def reader(comps, ceiling):
        key = "/".join(comps)
        if key not in files:
            raise VerifyError("FS_MISSING", "%r does not exist" % key)
        if len(files[key]) > ceiling:
            raise VerifyError("FS_SIZE", "%r exceeds %d bytes" % (key, ceiling))
        return files[key]

    report = verify_bundle(reader, "manifest.json")
    if len(report) != WITNESS_COUNT:
        raise VerifyError("INTERNAL", "short report")


def _doc(model, pretty=True):
    return (_render(model, pretty) + "\n").encode("latin-1")


class _Anchors:
    """Byte offsets of structural tokens of a valid manifest.

    The raw mutation controls are placed relative to these tokens, never
    relative to indentation, spaces or line breaks, so each one is a real
    mutation for any valid serialization of the manifest (pretty-printed,
    compact, or anything in between)."""

    def __init__(self, raw):
        self.raw = raw
        self.open = raw.index(b"{")                 # top-level '{'
        self.close = raw.rindex(b"}")               # top-level '}'
        self.colon = raw.index(b":", self.open)     # ':' after the first key
        self.arr_close = raw.rindex(b"]")           # ']' of the witness list
        self.obj_close = raw.rindex(b"}", 0, self.arr_close)  # last witness '}'
        key = raw.index(b'"witness_count"')
        self.num = raw.index(b":", key) + 1
        while raw[self.num:self.num + 1] in (b" ", b"\n"):
            self.num += 1
        self.num_end = self.num
        while raw[self.num_end:self.num_end + 1].isdigit():
            self.num_end += 1

    def ins(self, pos, token):
        return self.raw[:pos] + token + self.raw[pos:]

    def back(self, pos):
        """Skip JSON whitespace backwards from pos."""
        while pos > 0 and self.raw[pos - 1:pos] in (b" ", b"\n"):
            pos -= 1
        return pos

    def number(self, token):
        return self.raw[:self.num] + token + self.raw[self.num_end:]

    def crlf(self):
        """Every line break as CRLF, with at least one guaranteed to exist."""
        return self.ins(self.open + 1, b"\n").replace(b"\n", b"\r\n")


def _canonical_manifest(supplied):
    """The one serialization every manifest control is generated from.

    The supplied bytes are parsed and re-rendered (two-space indent, one
    final LF), so the controls, their offsets, their truncation points and
    their number are a function of the manifest's content alone and not of
    how the supplied file happened to be indented, padded or terminated."""
    return _doc(parse_json(supplied))


def _supplied_manifest_check(ctl, supplied):
    """The supplied bytes through the in-memory path.  Not a counted control:
    whether they coincide with a generated control depends on formatting."""
    try:
        _mem_run(supplied)
    except VerifyError as exc:
        ctl.failures.append("supplied manifest (in memory): rejected with %s" % exc)
    except Exception as exc:
        ctl.failures.append("supplied manifest (in memory): crashed with %s: %s"
                            % (type(exc).__name__, exc))


def _manifest_controls(ctl, raw):
    """``raw`` is the canonical serialization (see _canonical_manifest)."""
    base = parse_json(raw)
    T = "manifest"
    if raw != _doc(base):
        ctl.failures.append("manifest controls were not given the canonical serialization")
        return
    ctl.positive(T + ":canonical", _mem_run, raw)
    ctl.positive(T + ":compact", _mem_run, _doc(base, False))
    ctl.positive(T + ":padded-to-ceiling", _mem_run,
                 raw + b"\n" * (MANIFEST_CEILING - len(raw)))
    ctl.positive(T + ":leading-whitespace", _mem_run, b" \n \n" + raw)
    ctl.negative(T + ":ceiling+1", ("FS_SIZE",), _mem_run,
                 raw + b"\n" * (MANIFEST_CEILING + 1 - len(raw)))

    text = raw.decode("ascii")
    at = _Anchors(raw)
    raw_attacks = [
        ("non-ascii-latin1", raw.replace(b"erdos", b"erd\xf6s"), "MANIFEST_BYTE"),
        ("non-ascii-utf8", raw.replace(b"erdos", b"erd\xc5\x91s"), "MANIFEST_BYTE"),
        ("tab-indent", at.ins(at.open + 1, b"\t"), "MANIFEST_BYTE"),
        ("tab-after-colon", at.ins(at.colon + 1, b"\t"), "MANIFEST_BYTE"),
        ("tab-before-close", at.ins(at.close, b"\t"), "MANIFEST_BYTE"),
        ("crlf", at.crlf(), "MANIFEST_BYTE"),
        ("single-crlf", at.ins(at.open + 1, b"\r\n"), "MANIFEST_BYTE"),
        ("crlf-before-close", at.ins(at.close, b"\r\n"), "MANIFEST_BYTE"),
        ("bare-cr", at.ins(at.open + 1, b"\r"), "MANIFEST_BYTE"),
        ("bom", b"\xef\xbb\xbf" + raw, "MANIFEST_BYTE"),
        ("nul", raw + b"\x00", "MANIFEST_BYTE"),
        ("del", raw + b"\x7f", "MANIFEST_BYTE"),
        ("form-feed", raw + b"\x0c", "MANIFEST_BYTE"),
        ("utf16", text.encode("utf-16"), "MANIFEST_BYTE"),
        ("trailing-garbage", raw + b"x\n", "MANIFEST_TRAILING"),
        ("second-document", raw + raw, "MANIFEST_TRAILING"),
        ("trailing-comma-object", at.ins(at.back(at.obj_close), b","), "MANIFEST_SYNTAX"),
        ("trailing-comma-array", at.ins(at.back(at.arr_close), b","), "MANIFEST_SYNTAX"),
        ("single-quotes", raw.replace(b'"wave"', b"'wave'"), "MANIFEST_SYNTAX"),
        ("comment", b"// c\n" + raw, "MANIFEST_SYNTAX"),
        ("empty", b"", "MANIFEST_SYNTAX"),
        ("whitespace-only", b" \n", "MANIFEST_SYNTAX"),
        ("truncated", raw[:len(raw) // 2], "MANIFEST_SYNTAX"),
        ("missing-close", raw[:at.back(at.close)], "MANIFEST_SYNTAX"),
        ("missing-colon", raw[:at.colon] + raw[at.colon + 1:], "MANIFEST_SYNTAX"),
        ("unterminated-string", raw.replace(b'w11"', b"w11"), "MANIFEST_SYNTAX"),
        ("newline-in-string", raw.replace(b"erdos_", b"erdos_\n"), "MANIFEST_SYNTAX"),
        ("top-array", b"[" + raw + b"]", "MANIFEST_TYPE"),
        ("top-string", b'"manifest"\n', "MANIFEST_TYPE"),
        ("top-int", b"15\n", "MANIFEST_TYPE"),
        ("top-null", b"null\n", "MANIFEST_LITERAL"),
        ("deep-nesting", b"[" * 5000, "MANIFEST_DEPTH"),
        ("deep-objects", b'{"a":' * 5000, "MANIFEST_DEPTH"),
        ("nan", at.number(b"NaN"), "MANIFEST_LITERAL"),
        ("infinity", at.number(b"Infinity"), "MANIFEST_LITERAL"),
        ("top-dup-key", at.ins(at.open + 1, b'"wave":"erdos_1228_w11",'), "MANIFEST_DUP_KEY"),
        ("top-dup-key-last", raw[:at.back(at.close)] + b',\n  "wave": "erdos_1228_w11"\n}\n',
         "MANIFEST_DUP_KEY"),
        ("top-escaped-key", raw.replace(b'"wave"', b'"\\u0077ave"'), "MANIFEST_ESCAPE"),
        ("top-escaped-value", raw.replace(b"erdos_", b"\\u0065rdos_"), "MANIFEST_ESCAPE"),
        ("escaped-solidus", raw.replace(b"witnesses/", b"witnesses\\/"), "MANIFEST_ESCAPE"),
        ("escaped-quote", raw.replace(b"erdos_", b'erdos\\"_'), "MANIFEST_ESCAPE"),
        ("escaped-newline", raw.replace(b"erdos_", b"erdos\\n_"), "MANIFEST_ESCAPE"),
        ("long-string", raw.replace(b"erdos_", b"e" * 300), "MANIFEST_STRING"),
    ]
    for name, payload, code in raw_attacks:
        if payload == raw:  # a mutation that changed nothing tests nothing
            ctl.failures.append("negative %s:%s: mutation left the manifest unchanged" % (T, name))
            continue
        ctl.negative("%s:%s" % (T, name), (code,), _mem_run, payload)

    def top(label, codes, edit):
        m = _clone(base)
        edit(m)
        ctl.negative("%s:%s" % (T, label), codes, _mem_run, _doc(m))

    top("wave-wrong", ("MANIFEST_VALUE",), lambda m: m.set("wave", "erdos_1228_w12"))
    top("wave-int", ("MANIFEST_TYPE",), lambda m: m.set("wave", 11))
    top("wave-bool", ("MANIFEST_LITERAL",), lambda m: m.set("wave", _Raw("true")))
    top("problems-reordered", ("MANIFEST_VALUE",), lambda m: m.set("problems", ["272", "142", "555"]))
    top("problems-short", ("MANIFEST_VALUE",), lambda m: m.set("problems", ["142", "272"]))
    top("problems-ints", ("MANIFEST_TYPE",), lambda m: m.set("problems", [142, 272, 555]))
    top("problems-string", ("MANIFEST_TYPE",), lambda m: m.set("problems", "142"))
    top("count-string", ("MANIFEST_TYPE",), lambda m: m.set("witness_count", "15"))
    top("count-bool", ("MANIFEST_LITERAL",), lambda m: m.set("witness_count", _Raw("true")))
    top("count-float", ("MANIFEST_FLOAT",), lambda m: m.set("witness_count", _Raw("15.0")))
    top("count-exp", ("MANIFEST_FLOAT",), lambda m: m.set("witness_count", _Raw("15e0")))
    top("count-16", ("MANIFEST_COUNT",), lambda m: m.set("witness_count", 16))
    top("count-0", ("MANIFEST_COUNT",), lambda m: m.set("witness_count", 0))
    top("count-negative", ("MANIFEST_INT",), lambda m: m.set("witness_count", _Raw("-15")))
    top("count-oversize", ("MANIFEST_INT_OVERSIZE",),
        lambda m: m.set("witness_count", _Raw("15" + "0" * 40)))
    top("count-array", ("MANIFEST_TYPE",), lambda m: m.set("witness_count", [15]))
    top("extra-top-key", ("MANIFEST_KEYS",), lambda m: m.pairs.append(["note", "x"]))
    top("missing-top-key", ("MANIFEST_KEYS",), lambda m: m.pairs.pop(0))
    top("top-keys-reordered", ("MANIFEST_KEYS",), lambda m: m.pairs.reverse())
    top("witnesses-object", ("MANIFEST_TYPE",), lambda m: m.set("witnesses", JObj([])))
    top("witnesses-empty", ("MANIFEST_COUNT",), lambda m: m.set("witnesses", []))
    top("witnesses-null", ("MANIFEST_LITERAL",), lambda m: m.set("witnesses", _Raw("null")))
    top("entry-array", ("MANIFEST_TYPE",), lambda m: m.get("witnesses").__setitem__(0, [1]))
    top("entry-string", ("MANIFEST_TYPE",), lambda m: m.get("witnesses").__setitem__(0, "x"))
    top("entry-empty-object", ("MANIFEST_KEYS",),
        lambda m: m.get("witnesses").__setitem__(0, JObj([])))
    top("all-reversed", ("MANIFEST_CATALOG",), lambda m: m.get("witnesses").reverse())

    tampers = {"142": _tamper_142, "272": _tamper_272, "555": _tamper_555}
    math_codes = {"142": ("E142_AP",), "272": ("E272_DISJOINT", "E272_NOT_AP"), "555": ("E555_C4",)}
    count = len(base.get("witnesses"))
    for i in range(count):
        ent0 = base.get("witnesses")[i]
        path = ent0.get("path")
        sha = ent0.get("sha256")
        nbytes = ent0.get("bytes")
        problem = ent0.get("problem")
        pkeys = ent0.keys()[4:]
        other = base.get("witnesses")[(i + 1) % count]
        tag = "%s[%d]" % (T, i)

        def ent(label, codes, edit, overrides=()):
            m = _clone(base)
            edit(m.get("witnesses")[i], m)
            ctl.negative("%s:%s" % (tag, label), codes, _mem_run, _doc(m), overrides)

        def setter(key, value):
            return lambda e, m: e.set(key, value)

        ent("dup-key-bytes", ("MANIFEST_DUP_KEY",), lambda e, m: e.pairs.insert(3, ["bytes", nbytes]))
        ent("dup-key-path-evil", ("MANIFEST_DUP_KEY",),
            lambda e, m: e.pairs.append(["path", "witnesses/evil.txt"]))
        ent("escaped-key", ("MANIFEST_ESCAPE",),
            lambda e, m: e.pairs.__setitem__(1, ["p\\u0061th", path]))
        ent("escaped-key-dup", ("MANIFEST_ESCAPE",),
            lambda e, m: e.pairs.insert(2, ["\\u0070ath", path]))
        ent("escaped-path", ("MANIFEST_ESCAPE",), setter("path", path.replace("e", "\\u0065", 1)))
        flipped = ("1" if sha[0] != "1" else "2") + sha[1:]
        ent("sha-wrong", ("WITNESS_SHA256",), setter("sha256", flipped))
        ent("sha-of-other", ("WITNESS_SHA256",), setter("sha256", other.get("sha256")))
        ent("sha-uppercase", ("MANIFEST_SHA_FORMAT",), setter("sha256", sha.upper()))
        ent("sha-short", ("MANIFEST_SHA_FORMAT",), setter("sha256", sha[:63]))
        ent("sha-long", ("MANIFEST_SHA_FORMAT",), setter("sha256", sha + "0"))
        ent("sha-non-hex", ("MANIFEST_SHA_FORMAT",), setter("sha256", "g" + sha[1:]))
        ent("sha-int", ("MANIFEST_TYPE",), setter("sha256", 0))
        ent("sha-null", ("MANIFEST_LITERAL",), setter("sha256", _Raw("null")))
        ent("bytes+1", ("WITNESS_BYTES",), setter("bytes", nbytes + 1))
        ent("bytes-1", ("WITNESS_BYTES",), setter("bytes", nbytes - 1))
        ent("bytes-0", ("MANIFEST_RANGE",), setter("bytes", 0))
        ent("bytes-over-ceiling", ("MANIFEST_RANGE",), setter("bytes", WITNESS_CEILING + 1))
        ent("bytes-true", ("MANIFEST_LITERAL",), setter("bytes", _Raw("true")))
        ent("bytes-false", ("MANIFEST_LITERAL",), setter("bytes", _Raw("false")))
        ent("bytes-null", ("MANIFEST_LITERAL",), setter("bytes", _Raw("null")))
        ent("bytes-float", ("MANIFEST_FLOAT",), setter("bytes", _Raw("%d.0" % nbytes)))
        ent("bytes-exp", ("MANIFEST_FLOAT",), setter("bytes", _Raw("%de0" % nbytes)))
        ent("bytes-string", ("MANIFEST_TYPE",), setter("bytes", str(nbytes)))
        ent("bytes-oversize", ("MANIFEST_INT_OVERSIZE",),
            setter("bytes", _Raw(str(nbytes) + "0" * 30)))
        ent("bytes-negative", ("MANIFEST_INT",), setter("bytes", _Raw("-%d" % nbytes)))
        ent("bytes-leading-zero", ("MANIFEST_INT",), setter("bytes", _Raw("0%d" % nbytes)))
        ent("bytes-array", ("MANIFEST_TYPE",), setter("bytes", [nbytes]))
        for key in pkeys:
            val = ent0.get(key)
            ent(key + "-true", ("MANIFEST_LITERAL",), setter(key, _Raw("true")))
            ent(key + "-float", ("MANIFEST_FLOAT",), setter(key, _Raw("%d.0" % val)))
            ent(key + "-string", ("MANIFEST_TYPE",), setter(key, str(val)))
            ent(key + "-oversize", ("MANIFEST_INT_OVERSIZE",),
                setter(key, _Raw(str(val) + "0" * 20)))
            ent(key + "+1", ("MANIFEST_CATALOG", "MANIFEST_RELATION"), setter(key, val + 1))
            ent(key + "-huge", ("MANIFEST_RANGE",), setter(key, 10 ** 9 + 1))
        v0 = ent0.get(pkeys[0])
        v1 = ent0.get(pkeys[1])
        if v0 != v1:
            def swap_params(e, m):
                e.set(pkeys[0], v1)
                e.set(pkeys[1], v0)
            ent("params-swapped", ("MANIFEST_CATALOG", "MANIFEST_RELATION"), swap_params)
        ent("params-of-other", ("MANIFEST_CATALOG", "MANIFEST_KEYS"),
            lambda e, m: e.pairs.__setitem__(slice(4, None), _clone(other).pairs[4:]))
        ent("entry-removed", ("MANIFEST_COUNT",), lambda e, m: m.get("witnesses").pop(i))

        def removed_and_recounted(e, m):
            m.get("witnesses").pop(i)
            m.set("witness_count", count - 1)
        ent("entry-removed-recounted", ("MANIFEST_COUNT",), removed_and_recounted)

        def duplicated(e, m):
            m.get("witnesses").append(_clone(e))
            m.set("witness_count", count + 1)
        ent("entry-extra-copy", ("MANIFEST_COUNT",), duplicated)

        def extra_new(e, m):
            x = _clone(e)
            x.set("path", "witnesses/extra_%d.txt" % i)
            m.get("witnesses").append(x)
        ent("entry-extra-new", ("MANIFEST_COUNT",), extra_new)
        ent("entry-replaced-by-other", ("MANIFEST_CATALOG",),
            lambda e, m: m.get("witnesses").__setitem__(i, _clone(other)))
        if i + 1 < count:
            def swap_next(e, m):
                w = m.get("witnesses")
                w[i], w[i + 1] = w[i + 1], w[i]
            ent("entry-swapped-with-next", ("MANIFEST_CATALOG",), swap_next)
        ent("path-absolute", ("PATH_ABSOLUTE",), setter("path", "/" + path))
        ent("path-etc", ("PATH_ABSOLUTE",), setter("path", "/etc/passwd"))
        ent("path-dot", ("PATH_DOT",), setter("path", "./" + path))
        ent("path-dotdot", ("PATH_DOTDOT",), setter("path", "witnesses/../" + path))
        ent("path-dotdot-up", ("PATH_DOTDOT",), setter("path", "../" + path))
        ent("path-double-slash", ("PATH_EMPTY_COMPONENT",), setter("path", path.replace("/", "//")))
        ent("path-trailing-slash", ("PATH_EMPTY_COMPONENT",), setter("path", path + "/"))
        ent("path-backslash", ("MANIFEST_ESCAPE",), setter("path", path.replace("/", "\\")))
        ent("path-empty", ("PATH_EMPTY",), setter("path", ""))
        ent("path-space", ("PATH_CHAR",), setter("path", path + " "))
        ent("path-colon", ("PATH_CHAR",), setter("path", "C:" + path))
        ent("path-uppercase", ("MANIFEST_CATALOG",), setter("path", path.upper()))
        ent("path-basename", ("MANIFEST_CATALOG",), setter("path", path.split("/")[1]))
        ent("path-of-other", ("MANIFEST_CATALOG",), setter("path", other.get("path")))
        ent("path-renamed", ("MANIFEST_CATALOG",), setter("path", path[:-4] + "_v2.txt"),
            ((path[:-4] + "_v2.txt", _LIVE[path]),))
        ent("path-int", ("MANIFEST_TYPE",), setter("path", 7))
        ent("path-array", ("MANIFEST_TYPE",), setter("path", [path]))
        ent("problem-unknown", ("MANIFEST_PROBLEM",), setter("problem", "999"))
        ent("problem-int", ("MANIFEST_TYPE",), setter("problem", int(problem)))
        ent("problem-other", ("MANIFEST_KEYS", "MANIFEST_CATALOG"),
            setter("problem", PROBLEMS[(PROBLEMS.index(problem) + 1) % 3]))
        ent("extra-key", ("MANIFEST_KEYS",), lambda e, m: e.pairs.append(["note", 1]))
        ent("missing-sha", ("MANIFEST_KEYS",), lambda e, m: e.pairs.pop(3))
        ent("missing-param", ("MANIFEST_KEYS",), lambda e, m: e.pairs.pop())
        ent("keys-reordered", ("MANIFEST_KEYS",),
            lambda e, m: e.pairs.__setitem__(slice(1, 3), [e.pairs[2], e.pairs[1]]))
        ent("problem-not-first", ("MANIFEST_KEYS",),
            lambda e, m: e.pairs.__setitem__(slice(0, 2), [e.pairs[1], e.pairs[0]]))

        # Witness bytes swapped under an untouched manifest.
        data = _LIVE[path]
        same = lambda e, m: None
        ent("witness-missing", ("FS_MISSING",), same, ((path, None),))
        ent("witness-is-other", ("WITNESS_BYTES", "WITNESS_SHA256"), same,
            ((path, _LIVE[other.get("path")]),))
        flip = bytes([data[len(data) // 2] ^ 1])
        ent("witness-bit-flip", ("WITNESS_SHA256",), same,
            ((path, data[:len(data) // 2] + flip + data[len(data) // 2 + 1:]),))
        ent("witness-appended", ("WITNESS_BYTES",), same, ((path, data + b"\n"),))
        ent("witness-truncated", ("WITNESS_BYTES",), same, ((path, data[:-1]),))
        ent("witness-empty", ("WITNESS_BYTES",), same, ((path, b""),))
        ent("witness-ceiling+1", ("FS_SIZE",), same,
            ((path, data + b"\n" * (WITNESS_CEILING + 1 - len(data))),))
        ent("witness-at-ceiling", ("WITNESS_BYTES",), same,
            ((path, data + b"\n" * (WITNESS_CEILING - len(data))),))

        # Mathematically broken witness with a manifest that vouches for it.
        forged = tampers[problem](data)
        if forged is None:
            ctl.skipped.append(tag + ":forged (no mutation found)")
        else:
            def vouch(e, m, forged=forged):
                e.set("bytes", len(forged))
                e.set("sha256", hashlib.sha256(forged).hexdigest())
            ent("forged-with-matching-hash", math_codes[problem], vouch, ((path, forged),))
        crlf = data.replace(b"\n", b"\r\n")

        def vouch_crlf(e, m):
            e.set("bytes", len(crlf))
            e.set("sha256", hashlib.sha256(crlf).hexdigest())
        ent("crlf-with-matching-hash", ("FMT_BYTE",), vouch_crlf, ((path, crlf),))


# ---- path validator and file-type classifier ----

def _path_controls(ctl):
    bad = [
        ("", "PATH_EMPTY"), ("/", "PATH_ABSOLUTE"), ("/etc/passwd", "PATH_ABSOLUTE"),
        ("//server/share", "PATH_ABSOLUTE"), ("a\\b", "PATH_BACKSLASH"),
        ("C:\\x", "PATH_BACKSLASH"), ("\\\\server\\x", "PATH_BACKSLASH"),
        ("a\x00b", "PATH_NUL"), ("\x00", "PATH_NUL"), ("a/b\x00/../c", "PATH_NUL"),
        (".", "PATH_DOT"), ("./a", "PATH_DOT"), ("a/./b", "PATH_DOT"), ("a/.", "PATH_DOT"),
        ("..", "PATH_DOTDOT"), ("../a", "PATH_DOTDOT"), ("a/../b", "PATH_DOTDOT"),
        ("a/..", "PATH_DOTDOT"), ("a/b/../../../c", "PATH_DOTDOT"),
        ("a//b", "PATH_EMPTY_COMPONENT"), ("a/", "PATH_EMPTY_COMPONENT"),
        ("a/b/", "PATH_EMPTY_COMPONENT"), ("a b", "PATH_CHAR"), ("a/b c", "PATH_CHAR"),
        ("C:x", "PATH_CHAR"), ("a\tb", "PATH_CHAR"), ("a\nb", "PATH_CHAR"),
        ("caf\u00e9", "PATH_CHAR"), ("a/\u2025/b", "PATH_CHAR"), ("~root", "PATH_CHAR"),
        ("a*", "PATH_CHAR"), ("%2e%2e/a", "PATH_CHAR"), ("a" * 300, "PATH_LENGTH"),
        ("a/" * 127 + "bb", "PATH_LENGTH"),
    ]
    for path, code in bad:
        ctl.negative("path:%r" % path, (code,), split_relpath, path)
    ctl.negative("path:bytes", ("PATH_TYPE",), split_relpath, b"a/b")
    ctl.negative("path:none", ("PATH_TYPE",), split_relpath, None)
    for path in ("a", "a/b", "witnesses/e142_n250_k48.txt", "...", "a.b-c_d/e", "a" * 255):
        ctl.positive("path:%r" % path, split_relpath, path)
    for name, mode, code in (
            ("symlink", stat.S_IFLNK, "FS_SYMLINK"), ("directory", stat.S_IFDIR, "FS_DIRECTORY"),
            ("fifo", stat.S_IFIFO, "FS_FIFO"), ("socket", stat.S_IFSOCK, "FS_SOCKET"),
            ("char-device", stat.S_IFCHR, "FS_DEVICE"), ("block-device", stat.S_IFBLK, "FS_DEVICE"),
            ("no-type", 0, "FS_NOT_REGULAR")):
        ctl.negative("mode:file:" + name, (code,), classify_mode, mode | 0o644, False)
    for name, mode, code in (
            ("symlink", stat.S_IFLNK, "FS_SYMLINK"), ("regular", stat.S_IFREG, "FS_NOT_DIRECTORY"),
            ("fifo", stat.S_IFIFO, "FS_NOT_DIRECTORY"), ("socket", stat.S_IFSOCK, "FS_NOT_DIRECTORY"),
            ("char-device", stat.S_IFCHR, "FS_NOT_DIRECTORY")):
        ctl.negative("mode:dir:" + name, (code,), classify_mode, mode | 0o755, True)
    ctl.positive("mode:file:regular", classify_mode, stat.S_IFREG | 0o644, False)
    ctl.positive("mode:dir:directory", classify_mode, stat.S_IFDIR | 0o755, True)


# ---- real filesystem tampering in a temporary directory ----

def _write(path, data):
    with open(path, "wb") as fh:
        fh.write(data)


def _fs_controls(ctl, raw):
    """``raw`` is the canonical serialization (see _canonical_manifest)."""
    tmp = tempfile.mkdtemp(prefix="verify_b_")
    serial = [0]
    paths = [e[1] for e in CATALOG]

    def bundle(manifest=None, name="manifest.json"):
        serial[0] += 1
        root = os.path.join(tmp, "b%d" % serial[0])
        os.mkdir(root)
        os.mkdir(os.path.join(root, "witnesses"))
        for p in paths:
            _write(os.path.join(root, p), _LIVE[p])
        _write(os.path.join(root, name), raw if manifest is None else manifest)
        return root

    def run(arg):
        if len(verify_path(arg)) != WITNESS_COUNT:
            raise VerifyError("INTERNAL", "short report")

    def neg(label, codes, arg):
        ctl.negative("fs:" + label, codes, run, arg, key="fs:" + label)

    def pos(label, arg):
        ctl.positive("fs:" + label, run, arg, key="fs:" + label)

    def with_model(edit):
        m = _clone(parse_json(raw))
        edit(m)
        return _doc(m)

    try:
        root = bundle()
        pos("clean-copy", root + "/manifest.json")
        pos("other-manifest-name", bundle(name="bundle-2.json") + "/bundle-2.json")
        pos("manifest-padded-to-ceiling",
            bundle(raw + b"\n" * (MANIFEST_CEILING - len(raw))) + "/manifest.json")
        neg("manifest-ceiling+1", ("FS_SIZE",),
            bundle(raw + b"\n" * (MANIFEST_CEILING + 1 - len(raw))) + "/manifest.json")

        # Symlinked manifest (inside the tree, outside the tree, dangling).
        r = bundle(name="real.json")
        os.symlink("real.json", r + "/manifest.json")
        neg("manifest-symlink-in-tree", ("FS_SYMLINK",), r + "/manifest.json")
        pos("manifest-symlink-target-itself", r + "/real.json")
        r = bundle()
        os.remove(r + "/manifest.json")
        os.symlink(root + "/manifest.json", r + "/manifest.json")
        neg("manifest-symlink-absolute", ("FS_SYMLINK",), r + "/manifest.json")
        r = bundle()
        os.remove(r + "/manifest.json")
        os.symlink("nowhere.json", r + "/manifest.json")
        neg("manifest-symlink-dangling", ("FS_SYMLINK",), r + "/manifest.json")

        # Symlinked directories.
        r = bundle()
        os.rename(r + "/witnesses", r + "/w_real")
        os.symlink("w_real", r + "/witnesses")
        neg("witness-dir-symlink-in-tree", ("FS_SYMLINK",), r + "/manifest.json")
        r = bundle()
        os.rename(r + "/witnesses", r + "/w_real")
        os.symlink(root + "/witnesses", r + "/witnesses")
        neg("witness-dir-symlink-absolute", ("FS_SYMLINK",), r + "/manifest.json")
        os.symlink(root, tmp + "/plink")
        neg("parent-dir-symlink", ("FS_SYMLINK",), tmp + "/plink/manifest.json")
        # Redundant separators must not turn the symlinked parent into
        # 'plink/', which the kernel would resolve through the link.
        neg("parent-dir-symlink-double-slash", ("FS_SYMLINK",), tmp + "/plink//manifest.json")
        neg("parent-dir-symlink-triple-slash", ("FS_SYMLINK",), tmp + "/plink///manifest.json")
        neg("parent-dir-symlink-dot", ("FS_SYMLINK",), tmp + "/plink/./manifest.json")
        neg("parent-dir-symlink-slash-dot-slash", ("FS_SYMLINK",),
            tmp + "/plink//.//manifest.json")
        pos("parent-real-double-slash", root + "//manifest.json")
        pos("parent-real-triple-slash", root + "///manifest.json")
        pos("parent-real-dot", root + "/./manifest.json")
        for arg, want in (("manifest.json", (".", "manifest.json")),
                          ("/manifest.json", ("/", "manifest.json")),
                          ("//manifest.json", ("/", "manifest.json")),
                          ("/./manifest.json", ("/", "manifest.json")),
                          ("./manifest.json", (".", "manifest.json")),
                          (".//manifest.json", (".", "manifest.json")),
                          ("././manifest.json", (".", "manifest.json")),
                          ("link/manifest.json", ("link", "manifest.json")),
                          ("link//manifest.json", ("link", "manifest.json")),
                          ("link///manifest.json", ("link", "manifest.json")),
                          ("link/./manifest.json", ("link", "manifest.json")),
                          ("a/link//./manifest.json", ("a/link", "manifest.json")),
                          ("/a//link//manifest.json", ("/a//link", "manifest.json")),
                          ("link/", ("link", ""))):
            def split_is(arg=arg, want=want):
                got = split_manifest_arg(arg)
                if got != want:
                    raise VerifyError("INTERNAL", "split %r -> %r, wanted %r" % (arg, got, want))
            ctl.positive("fs:split:" + arg, split_is, key="fs:split:" + arg)

        # Every witness in turn replaced by a symlink to an identical copy.
        r = bundle()
        for p in paths:
            full = os.path.join(r, p)
            os.rename(full, full + ".real")
            os.symlink(os.path.basename(p) + ".real", full)
            neg("witness-symlink:" + p, ("FS_SYMLINK",), r + "/manifest.json")
            os.remove(full)
            os.rename(full + ".real", full)
        pos("restored-after-symlinks", r + "/manifest.json")

        # Wrong file types.
        first = paths[0]
        last = paths[-1]
        for p in (first, last):
            r = bundle()
            os.remove(os.path.join(r, p))
            os.mkdir(os.path.join(r, p))
            neg("witness-directory:" + p, ("FS_DIRECTORY",), r + "/manifest.json")
            r = bundle()
            os.remove(os.path.join(r, p))
            os.mkfifo(os.path.join(r, p))
            neg("witness-fifo:" + p, ("FS_FIFO",), r + "/manifest.json")
            r = bundle()
            os.remove(os.path.join(r, p))
            sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            try:
                sock.bind(os.path.join(r, p))
            except OSError as exc:
                ctl.skipped.append("fs:witness-socket:%s (%s)" % (p, exc))
            else:
                neg("witness-socket:" + p, ("FS_SOCKET",), r + "/manifest.json")
            finally:
                sock.close()
            r = bundle()
            os.remove(os.path.join(r, p))
            neg("witness-missing:" + p, ("FS_MISSING",), r + "/manifest.json")
            r = bundle()
            _write(os.path.join(r, p), _LIVE[p] + b"\n" * (WITNESS_CEILING + 1 - len(_LIVE[p])))
            neg("witness-ceiling+1:" + p, ("FS_SIZE",), r + "/manifest.json")
            _write(os.path.join(r, p), _LIVE[p] + b"\n" * (WITNESS_CEILING - len(_LIVE[p])))
            neg("witness-at-ceiling:" + p, ("WITNESS_BYTES",), r + "/manifest.json")
            data = _LIVE[p]
            _write(os.path.join(r, p), data[:-2] + bytes([data[-2] ^ 1]) + data[-1:])
            neg("witness-bit-flip:" + p, ("WITNESS_SHA256",), r + "/manifest.json")
            _write(os.path.join(r, p), data[:-1])
            neg("witness-truncated:" + p, ("WITNESS_BYTES",), r + "/manifest.json")
            _write(os.path.join(r, p), b"")
            neg("witness-empty:" + p, ("WITNESS_BYTES",), r + "/manifest.json")
        r = bundle()
        os.remove(r + "/manifest.json")
        os.mkdir(r + "/manifest.json")
        neg("manifest-directory", ("FS_DIRECTORY",), r + "/manifest.json")
        r = bundle()
        os.remove(r + "/manifest.json")
        os.mkfifo(r + "/manifest.json")
        neg("manifest-fifo", ("FS_FIFO",), r + "/manifest.json")
        r = bundle()
        os.remove(r + "/manifest.json")
        neg("manifest-missing", ("FS_MISSING",), r + "/manifest.json")
        neg("parent-missing", ("FS_MISSING",), tmp + "/absent/manifest.json")
        neg("parent-is-file", ("FS_NOT_DIRECTORY",), root + "/manifest.json/manifest.json")
        r = bundle()
        shutil.rmtree(r + "/witnesses")
        neg("witness-dir-missing", ("FS_MISSING",), r + "/manifest.json")
        _write(r + "/witnesses", b"x")
        neg("witness-dir-is-file", ("FS_NOT_DIRECTORY",), r + "/manifest.json")
        os.remove(r + "/witnesses")
        os.mkfifo(r + "/witnesses")
        neg("witness-dir-is-fifo", ("FS_NOT_DIRECTORY",), r + "/manifest.json")

        # Traversal and absolute paths declared by an on-disk manifest that
        # point at perfectly valid witness bytes elsewhere.
        def first_path(value):
            return lambda m: m.get("witnesses")[0].set("path", value)
        r = bundle()
        base_name = os.path.basename(r)
        for label, value, code in (
                ("traversal-sibling", "../%s/%s" % (os.path.basename(root), first), "PATH_DOTDOT"),
                ("traversal-self", "../%s/%s" % (base_name, first), "PATH_DOTDOT"),
                ("traversal-inner", "witnesses/../" + first, "PATH_DOTDOT"),
                ("dot-prefix", "./" + first, "PATH_DOT"),
                ("absolute", root + "/" + first, "PATH_ABSOLUTE"),
                ("double-slash", first.replace("/", "//"), "PATH_EMPTY_COMPONENT")):
            _write(r + "/manifest.json", with_model(first_path(value)))
            neg("manifest-path-" + label, (code,), r + "/manifest.json")
        _write(r + "/manifest.json", raw.replace(b"witnesses/e142_n250", b"witnesses\\e142_n250"))
        neg("manifest-path-backslash", ("MANIFEST_ESCAPE",), r + "/manifest.json")
        _write(r + "/manifest.json", raw.replace(b"witnesses/e142_n250", b"witnesses\\\\e142_n250"))
        neg("manifest-path-escaped-backslash", ("MANIFEST_ESCAPE",), r + "/manifest.json")
        _write(r + "/manifest.json", raw.replace(b"e142_n250", b"e142\\u0000_n250"))
        neg("manifest-path-escaped-nul", ("MANIFEST_ESCAPE",), r + "/manifest.json")
        _write(r + "/manifest.json", raw.replace(b"e142_n250", b"e142\x00_n250"))
        neg("manifest-path-raw-nul", ("MANIFEST_BYTE",), r + "/manifest.json")
        at = _Anchors(raw)
        for label, payload in (
                ("crlf", at.crlf()),
                ("single-crlf", at.ins(at.open + 1, b"\r\n")),
                ("crlf-before-close", at.ins(at.close, b"\r\n")),
                ("tab", at.ins(at.open + 1, b"\t")),
                ("tab-before-close", at.ins(at.close, b"\t"))):
            if payload == raw:
                ctl.failures.append("negative fs:manifest-%s-on-disk: mutation left the "
                                    "manifest unchanged" % label)
                continue
            _write(r + "/manifest.json", payload)
            neg("manifest-%s-on-disk" % label, ("MANIFEST_BYTE",), r + "/manifest.json")

        # Command-line path attacks.
        neg("arg-nul", ("PATH_NUL",), root + "/manifest.json\x00.txt")
        neg("arg-empty", ("PATH_EMPTY",), "")
        neg("arg-trailing-slash", ("PATH_EMPTY",), root + "/")
        neg("arg-dot", ("PATH_DOT",), root + "/.")
        neg("arg-dotdot", ("PATH_DOTDOT",), root + "/witnesses/..")
        neg("arg-backslash", ("PATH_BACKSLASH",), root + "/witnesses\\manifest.json")
        neg("arg-is-directory", ("FS_DIRECTORY",), root + "/witnesses")
        neg("arg-is-witness", ("MANIFEST_SYNTAX", "MANIFEST_TRAILING", "MANIFEST_TYPE"),
            root + "/" + first)

        # The anchored reader on its own: exact size boundary and devices.
        def anchored(directory, comps, ceiling, want):
            fd, _ = _open_checked(directory, None, True)
            try:
                got = len(read_anchored(fd, comps, ceiling))
            finally:
                os.close(fd)
            if got != want:
                raise VerifyError("INTERNAL", "read %d bytes, wanted %d" % (got, want))

        _write(tmp + "/exact.bin", b"7" * WITNESS_CEILING)
        _write(tmp + "/over.bin", b"7" * (WITNESS_CEILING + 1))
        _write(tmp + "/zero.bin", b"")
        ctl.positive("fs:read-exactly-1MiB", anchored, tmp, ["exact.bin"], WITNESS_CEILING,
                     WITNESS_CEILING, key="fs:read-exact")
        ctl.negative("fs:read-1MiB+1", ("FS_SIZE",), anchored, tmp, ["over.bin"],
                     WITNESS_CEILING, 0, key="fs:read-over")
        ctl.positive("fs:read-empty", anchored, tmp, ["zero.bin"], WITNESS_CEILING, 0,
                     key="fs:read-zero")
        ctl.positive("fs:read-nested", anchored, tmp, [os.path.basename(root), "witnesses",
                     os.path.basename(first)], WITNESS_CEILING, len(_LIVE[first]),
                     key="fs:read-nested")
        ctl.negative("fs:read-through-symlinked-dir", ("FS_SYMLINK",), anchored, tmp,
                     ["plink", "manifest.json"], MANIFEST_CEILING, 0, key="fs:read-plink")
        if os.path.exists("/dev/null"):
            ctl.negative("fs:device-dev-null", ("FS_DEVICE",), anchored, "/dev", ["null"],
                         WITNESS_CEILING, 0, key="fs:dev-null")
        else:
            ctl.skipped.append("fs:device-dev-null (/dev/null not present)")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def run_controls(ctl, live):
    _self_142(ctl)
    _self_272(ctl)
    _self_555(ctl)
    _path_controls(ctl)
    if live is None:
        return
    _LIVE.clear()
    _LIVE.update(live)
    supplied = _LIVE.pop("manifest.json")
    raw = _canonical_manifest(supplied)
    for i, (problem, path, params) in enumerate(CATALOG):
        pd = dict(params)
        data = _LIVE[path]
        if problem == "142":
            _live_142(ctl, "live:" + path, data, pd["n"], pd["k"])
        elif problem == "272":
            _live_272(ctl, "live:" + path, data, pd["n"], pd["t"])
        else:
            _live_555(ctl, "live:" + path, data, pd["colors"], pd["vertices"], i == 10)
    _supplied_manifest_check(ctl, supplied)
    _manifest_controls(ctl, raw)
    _fs_controls(ctl, raw)


def _elapsed(t0):
    ms = (time.perf_counter_ns() - t0) // 1000000
    return "%d.%03d s" % (ms // 1000, ms % 1000)


def main(argv):
    t0 = time.perf_counter_ns()
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2
    print("verify_b.py: Method B (integer bitmasks), wave %s" % WAVE)
    record = {}
    report = []
    live_error = None
    try:
        report = verify_path(argv[1], record)
    except VerifyError as exc:
        live_error = str(exc)
    for line in report:
        print(line)
    live = None
    if live_error is None:
        name = argv[1][argv[1].rfind("/") + 1:]
        live = dict(record)
        live["manifest.json"] = live.pop(name)
    else:
        print("FAIL %s" % live_error)

    ctl = Controls()
    run_controls(ctl, live)
    for line in ctl.failures[:50]:
        print("CONTROL FAILURE: %s" % line)
    if len(ctl.failures) > 50:
        print("... and %d more control failures" % (len(ctl.failures) - 50))
    for line in ctl.skipped:
        print("CONTROL SKIPPED: %s" % line)

    ok = live_error is None and len(report) == WITNESS_COUNT and not ctl.failures
    if live_error is None:
        if ctl.neg < MIN_NEGATIVE_CONTROLS:
            print("FAIL only %d distinct negative controls (minimum %d)"
                  % (ctl.neg, MIN_NEGATIVE_CONTROLS))
            ok = False
        if ctl.pos < MIN_POSITIVE_CONTROLS:
            print("FAIL only %d distinct positive controls (minimum %d)"
                  % (ctl.pos, MIN_POSITIVE_CONTROLS))
            ok = False
    print("witnesses verified: %d/%d" % (len(report), WITNESS_COUNT))
    print("negative controls passed: %d (distinct inputs, each rejected with the expected reason)"
          % ctl.neg)
    print("positive controls passed: %d (distinct inputs, each accepted)" % ctl.pos)
    print("control failures: %d   skipped: %d   duplicate inputs not counted: %d"
          % (len(ctl.failures), len(ctl.skipped), ctl.duplicates))
    print("runtime: %s" % _elapsed(t0))
    print("RESULT: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Exception as exc:  # never report success on an internal error
        print("INTERNAL ERROR: %s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        sys.exit(2)
