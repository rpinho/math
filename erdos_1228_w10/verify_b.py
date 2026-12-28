#!/usr/bin/env python3
"""verify_b.py -- standalone verifier, Method B (integer bitmask / shift /
direct include-exclude branching) for wave erdos_1228_w10.

Usage:  python3 -O verify_b.py manifest.json

Standard library only, integer arithmetic only, no assert statements, no
shared code with any other verifier.  POSIX only (needs O_NOFOLLOW, symlinks
and FIFOs for the built-in controls); it fails closed elsewhere.

What is certified, per witness file (read from raw disk bytes):
  #155  x_1 < ... < x_k in [1, N] with all sums x_i + x_j (i <= j) distinct.
        Checked with two big-integer masks (elements, sums) and shifts.
  #552  a graph on M vertices, C_4-free (every pair of vertices has at most
        one common neighbour) with minimum degree >= M - n, i.e. the
        complement has no star K_{1,n}.  Adjacency rows are integers.
  #165  a triangle-free graph on N vertices whose independence number is
        EXACTLY alpha: exhaustive memoized include/exclude branching on the
        graph itself (degree-0 / degree-1 reductions, no colouring or clique
        cover bound), plus an explicit check of an independent set of size
        alpha read back from the search.

The manifest must match the catalogue pinned below (wave, problems, count,
the 15 file names and all parameters, in order).  Byte lengths and SHA-256
digests are taken from the manifest and checked against the files.

Every run first executes a self-test: several hundred distinct negative
controls (each must be rejected with the expected reason code) and positive
controls (each must be accepted).
"""

import hashlib
import json
import os
import stat
import sys
import tempfile
import time

MAX_MANIFEST_BYTES = 1 << 16
MAX_WITNESS_BYTES = 1 << 20
MAX_INT = 10 ** 9
MAX_DIGITS = 20
MAX_PATH_CHARS = 255
LIMIT_155_N = 2000000
LIMIT_552_M = 2000
LIMIT_165_N = 400
MIN_NEGATIVE_CONTROLS = 550
MIN_POSITIVE_CONTROLS = 55

COMMON_FIELDS = ("problem", "path", "bytes", "sha256")
PARAM_FIELDS = {
    "155": ("n", "k", "lower_bound"),
    "552": ("star_n", "vertices", "edges", "min_deg_req", "ramsey_lb"),
    "165": ("n", "m", "alpha", "ramsey_k", "ramsey_lb"),
}
TOP_FIELDS = ("wave", "problems", "witness_count", "witnesses")


def _e155(path, n, k):
    return {"problem": "155", "path": path, "n": n, "k": k, "lower_bound": k}


def _e552(path, star_n, vertices, edges):
    return {"problem": "552", "path": path, "star_n": star_n,
            "vertices": vertices, "edges": edges,
            "min_deg_req": vertices - star_n, "ramsey_lb": vertices + 1}


def _e165(path, n, m, alpha):
    return {"problem": "165", "path": path, "n": n, "m": m, "alpha": alpha,
            "ramsey_k": alpha + 1, "ramsey_lb": n + 1}


# The pinned catalogue.  Written out in full; the helper constructors above
# are used only by the self-test's synthetic catalogue.
PIN = {
    "wave": "erdos_1228_w10",
    "problems": ["155", "552", "165"],
    "witness_count": 15,
    "witnesses": [
        {"problem": "155", "path": "witnesses/e155_n650_k29.txt",
         "n": 650, "k": 29, "lower_bound": 29},
        {"problem": "155", "path": "witnesses/e155_n750_k31.txt",
         "n": 750, "k": 31, "lower_bound": 31},
        {"problem": "155", "path": "witnesses/e155_n850_k32.txt",
         "n": 850, "k": 32, "lower_bound": 32},
        {"problem": "155", "path": "witnesses/e155_n950_k34.txt",
         "n": 950, "k": 34, "lower_bound": 34},
        {"problem": "155", "path": "witnesses/e155_n1050_k36.txt",
         "n": 1050, "k": 36, "lower_bound": 36},
        {"problem": "552", "path": "witnesses/e552_n39_v45.txt",
         "star_n": 39, "vertices": 45, "edges": 138,
         "min_deg_req": 6, "ramsey_lb": 46},
        {"problem": "552", "path": "witnesses/e552_n40_v46.txt",
         "star_n": 40, "vertices": 46, "edges": 139,
         "min_deg_req": 6, "ramsey_lb": 47},
        {"problem": "552", "path": "witnesses/e552_n41_v47.txt",
         "star_n": 41, "vertices": 47, "edges": 143,
         "min_deg_req": 6, "ramsey_lb": 48},
        {"problem": "552", "path": "witnesses/e552_n42_v48.txt",
         "star_n": 42, "vertices": 48, "edges": 162,
         "min_deg_req": 6, "ramsey_lb": 49},
        {"problem": "552", "path": "witnesses/e552_n43_v50.txt",
         "star_n": 43, "vertices": 50, "edges": 175,
         "min_deg_req": 7, "ramsey_lb": 51},
        {"problem": "165", "path": "witnesses/e165_n39_a9.txt",
         "n": 39, "m": 173, "alpha": 9, "ramsey_k": 10, "ramsey_lb": 40},
        {"problem": "165", "path": "witnesses/e165_n45_a10.txt",
         "n": 45, "m": 225, "alpha": 10, "ramsey_k": 11, "ramsey_lb": 46},
        {"problem": "165", "path": "witnesses/e165_n51_a11.txt",
         "n": 51, "m": 275, "alpha": 11, "ramsey_k": 12, "ramsey_lb": 52},
        {"problem": "165", "path": "witnesses/e165_n58_a12.txt",
         "n": 58, "m": 348, "alpha": 12, "ramsey_k": 13, "ramsey_lb": 59},
        {"problem": "165", "path": "witnesses/e165_n64_a13.txt",
         "n": 64, "m": 414, "alpha": 13, "ramsey_k": 14, "ramsey_lb": 65},
    ],
}


class Reject(Exception):
    """A verification failure with a short machine-readable reason code."""

    def __init__(self, code, msg=""):
        Exception.__init__(self, code + (": " + msg if msg else ""))
        self.code = code
        self.msg = msg


# --------------------------------------------------------------------------
# Raw file access
# --------------------------------------------------------------------------

def require_platform():
    """Fail closed unless descriptor-relative, no-follow access exists."""
    if not hasattr(os, "O_NOFOLLOW"):
        raise Reject("FS_PLATFORM", "O_NOFOLLOW is not available")
    if not hasattr(os, "O_DIRECTORY"):
        raise Reject("FS_PLATFORM", "O_DIRECTORY is not available")
    if (os.open not in os.supports_dir_fd
            or os.stat not in os.supports_dir_fd
            or os.stat not in os.supports_follow_symlinks):
        raise Reject("FS_PLATFORM", "dir_fd-relative access is not available")


def read_regular(path, limit, dir_fd=None, shown=None):
    """Return the bytes of a regular file, never following a final symlink.

    Rejects symlinks, directories, FIFOs and every other non-regular file,
    and anything longer than `limit` bytes.  With `dir_fd`, `path` must be a
    single name and is looked up in that already-open directory, so the
    lookup cannot be redirected by how the directory was reached.  `shown`
    is the name used in messages.
    """
    require_platform()
    lookup = path
    if shown is not None:
        path = shown
    try:
        st = os.stat(lookup, dir_fd=dir_fd, follow_symlinks=False)
    except (OSError, ValueError) as exc:
        raise Reject("FS_MISSING", "cannot stat %r (%s)" % (path, exc))
    mode = st.st_mode
    if stat.S_ISLNK(mode):
        raise Reject("FS_SYMLINK", "%r is a symlink" % (path,))
    if stat.S_ISDIR(mode):
        raise Reject("FS_DIR", "%r is a directory" % (path,))
    if stat.S_ISFIFO(mode):
        raise Reject("FS_FIFO", "%r is a FIFO" % (path,))
    if not stat.S_ISREG(mode):
        raise Reject("FS_NOTREG", "%r is not a regular file" % (path,))
    if st.st_size > limit:
        raise Reject("TOOBIG", "%r has %d bytes, limit %d"
                     % (path, st.st_size, limit))
    flags = (os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0)
             | getattr(os, "O_CLOEXEC", 0))
    try:
        fd = os.open(lookup, flags, dir_fd=dir_fd)
    except (OSError, ValueError) as exc:
        raise Reject("FS_OPEN", "cannot open %r (%s)" % (path, exc))
    try:
        fst = os.fstat(fd)
        if (not stat.S_ISREG(fst.st_mode)
                or fst.st_dev != st.st_dev or fst.st_ino != st.st_ino):
            raise Reject("FS_RACE", "%r changed while opening" % (path,))
        chunks = []
        total = 0
        while total <= limit:
            block = os.read(fd, min(65536, limit + 1 - total))
            if not block:
                break
            chunks.append(block)
            total += len(block)
    finally:
        os.close(fd)
    if total > limit:
        raise Reject("TOOBIG", "%r exceeds %d bytes" % (path, limit))
    data = b"".join(chunks)
    if len(data) != fst.st_size:
        raise Reject("FS_RACE", "%r changed while reading" % (path,))
    return data


_PATH_CHARS = frozenset(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-/")


def validate_relpath(p):
    """Accept only plain relative paths made of [A-Za-z0-9._-] segments."""
    if type(p) is not str:
        raise Reject("PATH", "path is not a string")
    if p == "":
        raise Reject("PATH", "empty path")
    if len(p) > MAX_PATH_CHARS:
        raise Reject("PATH", "path too long")
    for ch in p:
        if ch == "\\":
            raise Reject("PATH", "backslash in path")
        if ch == "\x00":
            raise Reject("PATH", "null byte in path")
        if ord(ch) < 32 or ord(ch) == 127:
            raise Reject("PATH", "control character in path")
        if ord(ch) > 126:
            raise Reject("PATH", "non-ASCII character in path")
        if ch not in _PATH_CHARS:
            raise Reject("PATH", "character %r not allowed in path" % (ch,))
    if p[0] == "/":
        raise Reject("PATH", "absolute path")
    for seg in p.split("/"):
        if seg == "":
            raise Reject("PATH", "empty path segment")
        if seg == "." or seg == "..":
            raise Reject("PATH", "'.' or '..' path segment")
    return p


def open_subdir(dir_fd, name, shown):
    """Open the directory `name` inside the open directory `dir_fd`.

    The entry itself must be a real directory: a symlink is rejected, not
    followed.  The caller closes the returned descriptor.
    """
    require_platform()
    try:
        st = os.stat(name, dir_fd=dir_fd, follow_symlinks=False)
    except (OSError, ValueError) as exc:
        raise Reject("FS_MISSING", "cannot stat %r (%s)" % (shown, exc))
    if stat.S_ISLNK(st.st_mode):
        raise Reject("FS_SYMLINK", "directory %r is a symlink" % (shown,))
    if not stat.S_ISDIR(st.st_mode):
        raise Reject("FS_NOTDIR", "%r is not a directory" % (shown,))
    flags = (os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
             | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_CLOEXEC", 0))
    try:
        fd = os.open(name, flags, dir_fd=dir_fd)
    except (OSError, ValueError) as exc:
        raise Reject("FS_OPEN", "cannot open directory %r (%s)"
                     % (shown, exc))
    try:
        fst = os.fstat(fd)
        if (not stat.S_ISDIR(fst.st_mode)
                or fst.st_dev != st.st_dev or fst.st_ino != st.st_ino):
            raise Reject("FS_RACE", "%r changed while opening" % (shown,))
    except BaseException:
        os.close(fd)
        raise
    return fd


def open_manifest_dir(manifest_path):
    """Open the directory that the OS says holds the manifest.

    Returns (descriptor, manifest file name).  The directory part of the
    path is resolved by the kernel exactly once, here; the manifest and
    every witness are then looked up relative to the returned descriptor.
    No lexical path normalisation is done anywhere (it disagrees with the
    kernel when a symlink is followed by '..').  The caller closes the
    descriptor.
    """
    require_platform()
    if type(manifest_path) is not str:
        raise Reject("FS_MISSING", "manifest path is not a string")
    parent, name = os.path.split(manifest_path)
    if parent == "":
        parent = os.curdir
    flags = os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(parent, flags)
    except (OSError, ValueError) as exc:
        raise Reject("FS_MISSING", "cannot open the directory of %r (%s)"
                     % (manifest_path, exc))
    if name == "" or name == os.curdir or name == os.pardir:
        os.close(fd)
        raise Reject("FS_DIR", "%r names a directory" % (manifest_path,))
    return fd, name


def read_witness(base_fd, rel, declared_bytes):
    """Read a witness below the open directory base_fd.

    Every component is opened relative to the descriptor of the one before
    it, with O_NOFOLLOW; no component may be a symlink.
    """
    validate_relpath(rel)
    segs = rel.split("/")
    opened = []
    try:
        cur = base_fd
        for i, seg in enumerate(segs[:-1]):
            cur = open_subdir(cur, seg, "/".join(segs[:i + 1]))
            opened.append(cur)
        data = read_regular(segs[-1], MAX_WITNESS_BYTES, dir_fd=cur,
                            shown=rel)
    finally:
        for fd in opened:
            os.close(fd)
    if len(data) != declared_bytes:
        raise Reject("SIZE", "%s: %d bytes on disk, manifest says %d"
                     % (rel, len(data), declared_bytes))
    return data


# --------------------------------------------------------------------------
# Strict manifest parsing
# --------------------------------------------------------------------------

def _json_pairs(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise Reject("J_DUP", "duplicate key %r" % (key,))
        out[key] = value
    return out


def _json_float(text):
    raise Reject("J_FLOAT", "float literal %r" % (text[:40],))


def _json_const(text):
    raise Reject("J_CONST", "constant %r" % (text,))


def _json_int(text):
    if text[:1] == "-":
        raise Reject("J_INT", "negative integer")
    if len(text) > MAX_DIGITS:
        raise Reject("J_INT", "integer with more than %d digits" % MAX_DIGITS)
    value = int(text)
    if value > MAX_INT:
        raise Reject("J_INT", "integer above 10^9")
    return value


def _is_int(x):
    return type(x) is int


_HEX = frozenset("0123456789abcdef")


def parse_manifest(raw, pin):
    """Parse and validate manifest bytes against a pinned catalogue.

    Returns the list of witness entries (dicts).
    """
    if type(raw) is not bytes:
        raise Reject("S_TYPE", "manifest is not bytes")
    if len(raw) > MAX_MANIFEST_BYTES:
        raise Reject("TOOBIG", "manifest exceeds %d bytes" % MAX_MANIFEST_BYTES)
    for b in raw:
        if b >= 128:
            raise Reject("J_ASCII", "non-ASCII byte in manifest")
        if (b < 32 and b != 10) or b == 127:
            raise Reject("J_CTRL", "control byte %d in manifest" % b)
    text = raw.decode("ascii")
    try:
        doc = json.loads(text, object_pairs_hook=_json_pairs,
                         parse_float=_json_float, parse_int=_json_int,
                         parse_constant=_json_const)
    except Reject:
        raise
    except (ValueError, RecursionError) as exc:
        raise Reject("J_SYNTAX", "invalid JSON (%s)" % (str(exc)[:80],))
    if 92 in raw:
        raise Reject("J_ESC", "backslash escape in manifest")

    if type(doc) is not dict:
        raise Reject("S_TYPE", "top level is not an object")
    if sorted(doc.keys()) != sorted(TOP_FIELDS):
        raise Reject("S_KEYS", "top-level keys %r" % (sorted(doc.keys()),))
    if type(doc["wave"]) is not str:
        raise Reject("S_TYPE", "wave is not a string")
    probs = doc["problems"]
    if type(probs) is not list:
        raise Reject("S_TYPE", "problems is not a list")
    for p in probs:
        if type(p) is not str:
            raise Reject("S_TYPE", "problems entry is not a string")
    if not _is_int(doc["witness_count"]):
        raise Reject("S_TYPE", "witness_count is not an integer")
    entries = doc["witnesses"]
    if type(entries) is not list:
        raise Reject("S_TYPE", "witnesses is not a list")

    for idx, ent in enumerate(entries):
        where = "witnesses[%d]" % idx
        if type(ent) is not dict:
            raise Reject("S_TYPE", where + " is not an object")
        if "problem" not in ent:
            raise Reject("S_KEYS", where + " has no problem field")
        prob = ent["problem"]
        if type(prob) is not str:
            raise Reject("S_TYPE", where + ".problem is not a string")
        if prob not in PARAM_FIELDS:
            raise Reject("S_PROBLEM", where + " unknown problem %r" % (prob,))
        want = sorted(COMMON_FIELDS + PARAM_FIELDS[prob])
        if sorted(ent.keys()) != want:
            raise Reject("S_KEYS", where + " has fields %r"
                         % (sorted(ent.keys()),))
        if type(ent["path"]) is not str:
            raise Reject("S_TYPE", where + ".path is not a string")
        validate_relpath(ent["path"])
        if not _is_int(ent["bytes"]):
            raise Reject("S_TYPE", where + ".bytes is not an integer")
        if ent["bytes"] < 1 or ent["bytes"] > MAX_WITNESS_BYTES:
            raise Reject("S_RANGE", where + ".bytes out of range")
        digest = ent["sha256"]
        if type(digest) is not str:
            raise Reject("S_TYPE", where + ".sha256 is not a string")
        if len(digest) != 64:
            raise Reject("S_SHA", where + ".sha256 is not 64 characters")
        for ch in digest:
            if ch not in _HEX:
                raise Reject("S_SHA", where + ".sha256 is not lowercase hex")
        for field in PARAM_FIELDS[prob]:
            if not _is_int(ent[field]):
                raise Reject("S_TYPE", "%s.%s is not an integer"
                             % (where, field))

    if doc["wave"] != pin["wave"]:
        raise Reject("PIN", "wave %r, expected %r" % (doc["wave"], pin["wave"]))
    if probs != pin["problems"]:
        raise Reject("PIN", "problems %r, expected %r"
                     % (probs, pin["problems"]))
    if doc["witness_count"] != pin["witness_count"]:
        raise Reject("PIN", "witness_count %d, expected %d"
                     % (doc["witness_count"], pin["witness_count"]))
    if len(entries) != len(pin["witnesses"]):
        raise Reject("PIN", "%d witness entries, expected %d"
                     % (len(entries), len(pin["witnesses"])))
    for idx, ent in enumerate(entries):
        want = pin["witnesses"][idx]
        if ent["problem"] != want["problem"]:
            raise Reject("PIN", "witnesses[%d] problem mismatch" % idx)
        if ent["path"] != want["path"]:
            raise Reject("PIN", "witnesses[%d] path %r, expected %r"
                         % (idx, ent["path"], want["path"]))
        for field in PARAM_FIELDS[ent["problem"]]:
            if ent[field] != want[field]:
                raise Reject("PIN", "witnesses[%d].%s is %d, expected %d"
                             % (idx, field, ent[field], want[field]))
        check_entry_consistency(ent)
    return entries


def check_entry_consistency(ent):
    prob = ent["problem"]
    if prob == "155":
        ok = ent["lower_bound"] == ent["k"]
    elif prob == "552":
        ok = (ent["min_deg_req"] == ent["vertices"] - ent["star_n"]
              and ent["ramsey_lb"] == ent["vertices"] + 1)
    else:
        ok = (ent["ramsey_k"] == ent["alpha"] + 1
              and ent["ramsey_lb"] == ent["n"] + 1)
    if not ok:
        raise Reject("CONSIST", "derived fields of %s disagree" % ent["path"])


def validate_pin(pin):
    """Sanity-check a pinned catalogue itself (internal consistency)."""
    if pin["witness_count"] != len(pin["witnesses"]):
        raise Reject("CONSIST", "pin count")
    seen = set()
    for ent in pin["witnesses"]:
        validate_relpath(ent["path"])
        if ent["path"] in seen:
            raise Reject("CONSIST", "pin has a repeated path")
        seen.add(ent["path"])
        if ent["problem"] not in pin["problems"]:
            raise Reject("CONSIST", "pin problem")
        if sorted(ent.keys()) != sorted(("problem", "path")
                                        + PARAM_FIELDS[ent["problem"]]):
            raise Reject("CONSIST", "pin fields")
        check_entry_consistency(ent)


# --------------------------------------------------------------------------
# Strict witness text parsing
# --------------------------------------------------------------------------

def parse_int_lines(data):
    """Split witness bytes into lines of canonical non-negative integers.

    Allowed bytes: ASCII digits, single spaces between tokens, and one '\n'
    ending every line.  No sign, no leading zero, at most 20 digits, value at
    most 10^9, no blank line, no trailing space, no CR, no tab.
    """
    if len(data) == 0:
        raise Reject("F_EMPTY", "empty witness file")
    for b in data:
        if 48 <= b <= 57 or b == 32 or b == 10:
            continue
        if b == 13:
            raise Reject("F_CR", "carriage return in witness")
        if b == 9:
            raise Reject("F_TAB", "tab in witness")
        raise Reject("F_BYTE", "byte %d not allowed in witness" % b)
    if data[-1] != 10:
        raise Reject("F_EOF", "missing trailing newline")
    rows = []
    for line in data[:-1].split(b"\n"):
        if len(line) == 0:
            raise Reject("F_BLANK", "blank line")
        if line[0] == 32 or line[-1] == 32 or b"  " in line:
            raise Reject("F_SPACE", "leading, trailing or repeated space")
        row = []
        for tok in line.split(b" "):
            if len(tok) > MAX_DIGITS:
                raise Reject("F_INT", "integer with more than %d digits"
                             % MAX_DIGITS)
            if len(tok) > 1 and tok[0] == 48:
                raise Reject("F_INT", "leading zero")
            value = int(tok)
            if value > MAX_INT:
                raise Reject("F_INT", "integer above 10^9")
            row.append(value)
        rows.append(row)
    return rows


# --------------------------------------------------------------------------
# Problem #155: Sidon set by element / sum bitmasks
# --------------------------------------------------------------------------

def check_155(params, data):
    rows = parse_int_lines(data)
    if len(rows) != 2 or len(rows[0]) != 2:
        raise Reject("SHAPE", "#155 needs a header 'N k' and one line of x")
    n_top, k = rows[0]
    if n_top != params["n"] or k != params["k"]:
        raise Reject("HEADER", "#155 header %d %d, manifest %d %d"
                     % (n_top, k, params["n"], params["k"]))
    if params["lower_bound"] != k:
        raise Reject("CONSIST", "#155 lower_bound differs from k")
    if n_top < 1 or k < 1:
        raise Reject("RANGE", "#155 N and k must be positive")
    if n_top > LIMIT_155_N:
        raise Reject("LIMIT", "#155 N above the verifier limit")
    xs = rows[1]
    if len(xs) != k:
        raise Reject("COUNT", "#155 has %d elements, header says %d"
                     % (len(xs), k))
    prev = 0
    for x in xs:
        if x < 1 or x > n_top:
            raise Reject("RANGE", "#155 element %d outside [1, %d]"
                         % (x, n_top))
        if x <= prev:
            raise Reject("ORDER", "#155 elements not strictly increasing")
        prev = x
    elem_mask = 0
    sum_mask = 0
    for x in xs:
        if (sum_mask & ((elem_mask | (1 << x)) << x)) != 0:
            raise Reject("SIDON", "#155 repeated pairwise sum involving %d"
                         % x)
        elem_mask |= (1 << x)
        sum_mask |= (elem_mask << x)
    want_sums = k * (k + 1) // 2
    if sum_mask.bit_count() != want_sums or elem_mask.bit_count() != k:
        raise Reject("SIDON", "#155 sum count is not k(k+1)/2")
    return "N=%d k=%d, %d distinct sums" % (n_top, k, want_sums)


# --------------------------------------------------------------------------
# Graph witnesses (#552, #165): header 'a b c', then sorted edges 'u v'
# --------------------------------------------------------------------------

def parse_graph_rows(rows, n_vertices, n_edges, tag):
    if len(rows) - 1 != n_edges:
        raise Reject("COUNT", "%s has %d edge lines, header says %d"
                     % (tag, len(rows) - 1, n_edges))
    mask = [0] * n_vertices
    prev_u = -1
    prev_v = -1
    for row in rows[1:]:
        if len(row) != 2:
            raise Reject("SHAPE", "%s edge line needs exactly two integers"
                         % tag)
        u, v = row
        if not (0 <= u and u < v and v < n_vertices):
            raise Reject("EDGE", "%s edge %d %d violates 0 <= u < v < %d"
                         % (tag, u, v, n_vertices))
        if u < prev_u or (u == prev_u and v <= prev_v):
            raise Reject("ORDER", "%s edges not strictly lex-sorted at %d %d"
                         % (tag, u, v))
        prev_u = u
        prev_v = v
        mask[u] |= (1 << v)
        mask[v] |= (1 << u)
    return mask


def check_552(params, data):
    rows = parse_int_lines(data)
    if len(rows[0]) != 3:
        raise Reject("SHAPE", "#552 header needs 'n M E'")
    star_n, m_vert, n_edges = rows[0]
    if (star_n != params["star_n"] or m_vert != params["vertices"]
            or n_edges != params["edges"]):
        raise Reject("HEADER", "#552 header %d %d %d differs from manifest"
                     % (star_n, m_vert, n_edges))
    if (params["min_deg_req"] != m_vert - star_n
            or params["ramsey_lb"] != m_vert + 1):
        raise Reject("CONSIST", "#552 derived manifest fields disagree")
    if star_n < 1 or m_vert < 1:
        raise Reject("RANGE", "#552 n and M must be positive")
    if m_vert > LIMIT_552_M:
        raise Reject("LIMIT", "#552 M above the verifier limit")
    mask = parse_graph_rows(rows, m_vert, n_edges, "#552")
    need = m_vert - star_n
    min_deg = m_vert
    for v in range(m_vert):
        deg = mask[v].bit_count()
        if deg < need:
            raise Reject("DEGREE", "#552 vertex %d has degree %d < %d"
                         % (v, deg, need))
        if deg < min_deg:
            min_deg = deg
    for u in range(m_vert):
        mu = mask[u]
        for v in range(u + 1, m_vert):
            if (mu & mask[v]).bit_count() > 1:
                raise Reject("C4", "#552 vertices %d and %d share two "
                             "neighbours" % (u, v))
    return ("n=%d M=%d E=%d, C4-free, min degree %d >= %d"
            % (star_n, m_vert, n_edges, min_deg, need))


def alpha_exact(n_vertices, mask):
    """Independence number by exhaustive memoized include/exclude branching.

    f(S) for a vertex set S (an integer):
      * a vertex v of degree 0 or 1 inside S is always taken:
            f(S) = 1 + f(S minus N[v])
      * otherwise branch on a vertex v of maximum degree inside S:
            f(S) = max( f(S minus v), 1 + f(S minus N[v]) )
    No bound is used, so every branch is explored (up to memoization).
    Returns (alpha, one maximum independent set read back from the table).
    """
    memo = {0: 0}

    def pick(s):
        t = s
        best = -1
        best_v = -1
        while t:
            low = t & -t
            v = low.bit_length() - 1
            t ^= low
            d = (mask[v] & s).bit_count()
            if d <= 1:
                return v, True
            if d > best:
                best = d
                best_v = v
        return best_v, False

    def f(s):
        got = memo.get(s)
        if got is not None:
            return got
        v, forced = pick(s)
        bit = 1 << v
        taken = 1 + f(s & ~(mask[v] | bit))
        if forced:
            res = taken
        else:
            skipped = f(s ^ bit)
            res = taken if taken >= skipped else skipped
        memo[s] = res
        return res

    full = (1 << n_vertices) - 1
    alpha = f(full)
    chosen = []
    s = full
    while s:
        v, forced = pick(s)
        bit = 1 << v
        rest = s & ~(mask[v] | bit)
        if forced or 1 + f(rest) >= f(s ^ bit):
            chosen.append(v)
            s = rest
        else:
            s ^= bit
    return alpha, chosen


def verify_independent_set(n_vertices, mask, vertices, alpha):
    """Explicit check that `vertices` is an independent set of size alpha."""
    if len(vertices) != alpha:
        raise Reject("ISET", "set has %d vertices, expected %d"
                     % (len(vertices), alpha))
    acc = 0
    for v in vertices:
        if type(v) is not int or v < 0 or v >= n_vertices:
            raise Reject("ISET", "vertex out of range")
        if (acc >> v) & 1:
            raise Reject("ISET", "vertex %d repeated" % v)
        acc |= (1 << v)
    for v in vertices:
        if mask[v] & acc:
            raise Reject("ISET", "vertex %d has a neighbour in the set" % v)


def check_165(params, data):
    rows = parse_int_lines(data)
    if len(rows[0]) != 3:
        raise Reject("SHAPE", "#165 header needs 'N M alpha'")
    n_vert, n_edges, alpha = rows[0]
    if (n_vert != params["n"] or n_edges != params["m"]
            or alpha != params["alpha"]):
        raise Reject("HEADER", "#165 header %d %d %d differs from manifest"
                     % (n_vert, n_edges, alpha))
    if (params["ramsey_k"] != alpha + 1
            or params["ramsey_lb"] != n_vert + 1):
        raise Reject("CONSIST", "#165 derived manifest fields disagree")
    if n_vert < 1:
        raise Reject("RANGE", "#165 N must be positive")
    if n_vert > LIMIT_165_N:
        raise Reject("LIMIT", "#165 N above the verifier limit")
    mask = parse_graph_rows(rows, n_vert, n_edges, "#165")
    for u in range(n_vert):
        t = mask[u] >> (u + 1)
        v = u + 1
        while t:
            if t & 1:
                if (mask[u] & mask[v]) != 0:
                    raise Reject("TRIANGLE", "#165 edge %d %d lies in a "
                                 "triangle" % (u, v))
            t >>= 1
            v += 1
    found, chosen = alpha_exact(n_vert, mask)
    if found != alpha:
        raise Reject("ALPHA", "#165 independence number is %d, claimed %d"
                     % (found, alpha))
    verify_independent_set(n_vert, mask, chosen, alpha)
    return ("N=%d M=%d, triangle-free, alpha = %d exactly (set %s)"
            % (n_vert, n_edges, alpha, " ".join(str(v) for v in chosen)))


CHECKERS = {"155": check_155, "552": check_552, "165": check_165}


def check_witness(problem, params, data):
    if problem not in CHECKERS:
        raise Reject("S_PROBLEM", "unknown problem %r" % (problem,))
    return CHECKERS[problem](params, data)


def verify_tree(manifest_path, pin):
    """Full verification of a manifest and all its witnesses."""
    base_fd, name = open_manifest_dir(manifest_path)
    try:
        raw = read_regular(name, MAX_MANIFEST_BYTES, dir_fd=base_fd,
                           shown=manifest_path)
        entries = parse_manifest(raw, pin)
        results = []
        for ent in entries:
            data = read_witness(base_fd, ent["path"], ent["bytes"])
            if hashlib.sha256(data).hexdigest() != ent["sha256"]:
                raise Reject("HASH", "%s: SHA-256 differs from manifest"
                             % ent["path"])
            info = check_witness(ent["problem"], ent, data)
            results.append((ent, data, info))
    finally:
        os.close(base_fd)
    return results


# ==========================================================================
# Self-test
# ==========================================================================

class Suite:
    def __init__(self):
        self.seen = set()
        self.pos = 0
        self.neg = 0
        self.skipped = 0
        self.failures = []
        self.by_group = {}

    def _fresh(self, fp):
        key = hashlib.sha256(repr(fp).encode("utf-8", "backslashreplace"))
        key = key.digest()
        if key in self.seen:
            self.skipped += 1
            return False
        self.seen.add(key)
        return True

    def _tally(self, group, sign):
        cur = self.by_group.get(group)
        if cur is None:
            cur = [0, 0]
            self.by_group[group] = cur
        cur[sign] += 1

    def accept(self, group, name, fp, fn):
        if not self._fresh(fp):
            return
        self.pos += 1
        self._tally(group, 0)
        try:
            fn()
        except Reject as exc:
            self.failures.append("positive control rejected: %s [%s] %s"
                                 % (name, exc.code, exc.msg))
        except Exception as exc:
            self.failures.append("positive control crashed: %s (%r)"
                                 % (name, exc))

    def reject(self, group, name, fp, fn, codes):
        if type(codes) is str:
            codes = (codes,)
        if not self._fresh(fp):
            return
        self.neg += 1
        self._tally(group, 1)
        try:
            fn()
        except Reject as exc:
            if exc.code not in codes:
                self.failures.append(
                    "negative control rejected for the wrong reason: %s "
                    "(got %s, expected %s)" % (name, exc.code, "/".join(codes)))
            return
        except Exception as exc:
            self.failures.append("negative control crashed: %s (%r)"
                                 % (name, exc))
            return
        self.failures.append("negative control ACCEPTED: %s" % name)


# ---- independent oracles (sets and plain loops, not the Method B code) ----

def oracle_sidon(xs):
    sums = set()
    for i in range(len(xs)):
        for j in range(i, len(xs)):
            s = xs[i] + xs[j]
            if s in sums:
                return False
            sums.add(s)
    return True


def oracle_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def oracle_c4free(n, edges):
    adj = oracle_adj(n, edges)
    for u in range(n):
        for v in range(u + 1, n):
            if len(adj[u] & adj[v]) > 1:
                return False
    return True


def oracle_trianglefree(n, edges):
    adj = oracle_adj(n, edges)
    for u, v in edges:
        if adj[u] & adj[v]:
            return False
    return True


def oracle_alpha(n, edges):
    """Brute force over all vertex subsets (small n only)."""
    adj = oracle_adj(n, edges)
    best = 0
    indep = [True] * (1 << n)
    for m in range(1, 1 << n):
        v = m.bit_length() - 1
        rest = m ^ (1 << v)
        ok = indep[rest]
        if ok:
            for w in adj[v]:
                if (rest >> w) & 1:
                    ok = False
                    break
        indep[m] = ok
        if ok:
            c = m.bit_count()
            if c > best:
                best = c
    return best


class Lcg:
    def __init__(self, seed):
        self.state = seed

    def below(self, n):
        self.state = (self.state * 6364136223846793005
                      + 1442695040888963407) % (1 << 64)
        return (self.state >> 33) % n


# ---- witness builders ----

def w155(n, k, xs):
    return ("%d %d\n%s\n" % (n, k, " ".join(str(x) for x in xs))).encode()


def wgraph(a, b, c, edges):
    return ("%d %d %d\n" % (a, b, c)
            + "".join("%d %d\n" % (u, v) for u, v in edges)).encode()


def norm_edges(pairs):
    out = set()
    for u, v in pairs:
        if u != v:
            out.add((u, v) if u < v else (v, u))
    return sorted(out)


def g_cycle(n):
    return norm_edges((i, (i + 1) % n) for i in range(n))


def g_path(n):
    return norm_edges((i, i + 1) for i in range(n - 1))


def g_star(leaves):
    return norm_edges((0, i) for i in range(1, leaves + 1))


def g_petersen():
    e = []
    for i in range(5):
        e.append((i, (i + 1) % 5))
        e.append((i, i + 5))
        e.append((5 + i, 5 + (i + 2) % 5))
    return norm_edges(e)


def g_bip(a, b):
    return norm_edges((i, a + j) for i in range(a) for j in range(b))


def g_windmill(t):
    e = []
    for i in range(t):
        e.append((0, 2 * i + 1))
        e.append((0, 2 * i + 2))
        e.append((2 * i + 1, 2 * i + 2))
    return norm_edges(e)


def g_matching(t):
    return norm_edges((2 * i, 2 * i + 1) for i in range(t))


def g_polarity(q):
    pts = []
    for a in range(q):
        for b in range(q):
            pts.append((1, a, b))
    for a in range(q):
        pts.append((0, 1, a))
    pts.append((0, 0, 1))
    e = []
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            dot = (pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1]
                   + pts[i][2] * pts[j][2])
            if dot % q == 0:
                e.append((i, j))
    return len(pts), norm_edges(e)


def g_random(n, tries, seed, mode):
    rng = Lcg(seed)
    adj = [set() for _ in range(n)]
    for _ in range(tries):
        u = rng.below(n)
        v = rng.below(n)
        if u == v or v in adj[u]:
            continue
        if mode == "tri":
            bad = bool(adj[u] & adj[v])
        else:
            bad = False
            for a in adj[u]:
                for b in adj[v]:
                    if a != b and b in adj[a]:
                        bad = True
        if not bad:
            adj[u].add(v)
            adj[v].add(u)
    return norm_edges((u, v) for u in range(n) for v in adj[u])


def mian_chowla(k):
    xs = []
    sums = set()
    x = 1
    while len(xs) < k:
        new = set()
        ok = True
        for y in xs + [x]:
            s = x + y
            if s in sums:
                ok = False
                break
            new.add(s)
        if ok:
            xs.append(x)
            sums |= new
        x += 1
    return xs


def erdos_turan(p):
    return sorted(2 * p * i + (i * i) % p + 1 for i in range(p))


# ---- base (valid) instances ----

def base155(n, xs):
    k = len(xs)
    return {"problem": "155", "params": _e155("x", n, k), "n": n, "xs": xs,
            "data": w155(n, k, xs)}


def base552(star_n, m, edges):
    return {"problem": "552", "params": _e552("x", star_n, m, len(edges)),
            "a": star_n, "m": m, "edges": edges,
            "data": wgraph(star_n, m, len(edges), edges)}


def base165(n, edges, alpha):
    return {"problem": "165", "params": _e165("x", n, len(edges), alpha),
            "n": n, "edges": edges, "alpha": alpha,
            "data": wgraph(n, len(edges), alpha, edges)}


def min_degree(n, edges):
    adj = oracle_adj(n, edges)
    return min(len(a) for a in adj)


def tight552(m, edges):
    return base552(m - min_degree(m, edges), m, edges)


def build_bases():
    b155 = []
    for k in range(1, 14):
        xs = mian_chowla(k)
        b155.append(base155(xs[-1], xs))
    for p in (3, 5, 7, 11, 13):
        xs = erdos_turan(p)
        b155.append(base155(xs[-1], xs))
    for k, slack in ((4, 1), (6, 10), (9, 1000), (12, 12345)):
        xs = mian_chowla(k)
        b155.append(base155(xs[-1] + slack, xs))
    b155.append(base155(100, [1, 2, 5, 11, 22, 41, 100]))

    b552 = []
    for n in (3, 5, 6, 7, 8, 9, 10, 11):
        b552.append(tight552(n, g_cycle(n)))
    b552.append(tight552(10, g_petersen()))
    for n in (2, 3, 4, 5):
        b552.append(tight552(n, g_path(n)))
    for leaves in (2, 3, 4):
        b552.append(tight552(leaves + 1, g_star(leaves)))
    for q in (2, 3, 5, 7):
        m, e = g_polarity(q)
        b552.append(tight552(m, e))
    for t in (2, 3, 4):
        b552.append(tight552(2 * t + 1, g_windmill(t)))
    for i, n in enumerate((9, 11, 13, 15, 17)):
        b552.append(tight552(n, g_random(n, 400, 1000 + i, "c4")))
    b552.append(base552(3, 3, []))
    b552.append(base552(9, 10, g_petersen()))
    b552.append(base552(40, 10, g_petersen()))

    b165 = []
    for n in range(4, 13):
        b165.append(base165(n, g_cycle(n), n // 2))
    for n in range(1, 9):
        b165.append(base165(n, g_path(n), (n + 1) // 2))
    b165.append(base165(10, g_petersen(), 4))
    for a, b in ((1, 1), (2, 3), (3, 3), (4, 2), (5, 6), (1, 7)):
        b165.append(base165(a + b, g_bip(a, b), a if a > b else b))
    for t in (2, 3, 5):
        b165.append(base165(2 * t, g_matching(t), t))
    b165.append(base165(5, [], 5))
    for i, n in enumerate((8, 9, 10, 10, 11, 11, 12, 12)):
        e = g_random(n, 300, 2000 + i, "tri")
        b165.append(base165(n, e, oracle_alpha(n, e)))
    for i, n in enumerate((20, 26, 32)):
        # larger graphs: bipartite double cover style, alpha known = n/2
        # (a perfect matching forces alpha <= n/2, one side attains it)
        half = n // 2
        rng = Lcg(3000 + i)
        pairs = [(j, half + j) for j in range(half)]
        for _ in range(3 * half):
            pairs.append((rng.below(half), half + rng.below(half)))
        b165.append(base165(n, norm_edges(pairs), half))
    return b155, b552, b165


def fp_w(problem, params, data):
    return ("W", problem, sorted(params.items()), data)


def content_accept(suite, group, name, problem, params, data):
    suite.accept(group, name, fp_w(problem, params, data),
                 lambda: check_witness(problem, params, data))


def content_reject(suite, group, name, problem, params, data, codes):
    suite.reject(group, name, fp_w(problem, params, data),
                 lambda: check_witness(problem, params, data), codes)


def first_token_split(d):
    i = 0
    while i < len(d) and 48 <= d[i] <= 57:
        i += 1
    return d[:i], d[i:]


def format_mutants(d):
    """(label, bytes, expected code) defects applied to a valid witness."""
    tok, rest = first_token_split(d)
    sp = d.index(b" ")
    nl = d.index(b"\n")
    out = [
        ("no-final-newline", d[:-1], "F_EOF"),
        ("extra-final-newline", d + b"\n", "F_BLANK"),
        ("leading-newline", b"\n" + d, "F_BLANK"),
        ("blank-after-header", d[:nl] + b"\n" + d[nl:], "F_BLANK"),
        ("crlf", d.replace(b"\n", b"\r\n"), "F_CR"),
        ("final-cr", d[:-1] + b"\r", "F_CR"),
        ("cr-before-final-nl", d[:-1] + b"\r\n", "F_CR"),
        ("tab-separator", d[:sp] + b"\t" + d[sp + 1:], "F_TAB"),
        ("tab-appended", d[:-1] + b"\t\n", "F_TAB"),
        ("double-space", d[:sp] + b"  " + d[sp + 1:], "F_SPACE"),
        ("trailing-space-header", d[:nl] + b" " + d[nl:], "F_SPACE"),
        ("trailing-space-last", d[:-1] + b" \n", "F_SPACE"),
        ("leading-space", b" " + d, "F_SPACE"),
        ("plus-sign", b"+" + d, "F_BYTE"),
        ("minus-sign", b"-" + d, "F_BYTE"),
        ("leading-zero", b"0" + d, "F_INT"),
        ("leading-zeros", b"00" + d, "F_INT"),
        ("fullwidth-digits",
         "".join(chr(0xFF10 + (c - 48)) for c in tok).encode("utf-8") + rest,
         "F_BYTE"),
        ("arabic-indic-digits",
         "".join(chr(0x0660 + (c - 48)) for c in tok).encode("utf-8") + rest,
         "F_BYTE"),
        ("nul-byte", tok + b"\x00" + rest, "F_BYTE"),
        ("bom", b"\xef\xbb\xbf" + d, "F_BYTE"),
        ("21-digits", b"1" + b"0" * 20 + rest, "F_INT"),
        ("20-digits", b"1" + b"0" * 19 + rest, "F_INT"),
        ("above-1e9", b"1000000001" + rest, "F_INT"),
        ("exactly-1e9-wrong-header", b"1000000000" + rest, "HEADER"),
        ("letter-suffix", tok + b"x" + rest, "F_BYTE"),
        ("decimal-point", tok + b".0" + rest, "F_BYTE"),
        ("exponent", tok + b"e0" + rest, "F_BYTE"),
        ("hex-prefix", b"0x" + d, "F_BYTE"),
        ("underscore", tok + b"_" + rest, "F_BYTE"),
        ("underscore-inside", tok[:1] + b"_" + tok[1:] + rest, "F_BYTE"),
        ("vertical-tab", tok + b"\x0b" + rest, "F_BYTE"),
        ("form-feed", tok + b"\x0c" + rest, "F_BYTE"),
        ("nbsp", d[:sp] + b"\xc2\xa0" + d[sp + 1:], "F_BYTE"),
        ("comma-separator", d[:sp] + b"," + d[sp + 1:], "F_BYTE"),
        ("comment-line", b"# c\n" + d, "F_BYTE"),
    ]
    return out


def run_format_controls(suite, bases):
    for idx, b in enumerate(bases):
        for label, data, code in format_mutants(b["data"]):
            content_reject(suite, "format", "format/%s/%d/%s"
                           % (b["problem"], idx, label),
                           b["problem"], b["params"], data, code)
    for prob in ("155", "552", "165"):
        b = [x for x in bases if x["problem"] == prob][0]
        for label, data, code in (("empty", b"", "F_EMPTY"),
                                  ("newline-only", b"\n", "F_BLANK"),
                                  ("space-only", b" \n", "F_SPACE"),
                                  ("two-newlines", b"\n\n", "F_BLANK"),
                                  ("nul-only", b"\x00", "F_BYTE"),
                                  ("crlf-only", b"\r\n", "F_CR")):
            content_reject(suite, "format", "format/%s/%s" % (prob, label),
                           prob, b["params"], data, code)


def run_155_controls(suite, bases):
    g = "math155"
    for idx, b in enumerate(bases):
        n = b["n"]
        xs = b["xs"]
        k = len(xs)
        tag = "155/%d/" % idx
        content_accept(suite, g, tag + "base", "155", b["params"], b["data"])
        # collisions: change one element, keep order and range
        for i in range(k):
            lo = xs[i - 1] if i > 0 else 0
            hi = xs[i + 1] if i + 1 < k else n + 1
            made = 0
            for v in range(lo + 1, hi):
                if v == xs[i]:
                    continue
                ys = xs[:i] + [v] + xs[i + 1:]
                if not oracle_sidon(ys):
                    content_reject(suite, g, tag + "collision-%d-%d" % (i, v),
                                   "155", b["params"], w155(n, k, ys), "SIDON")
                    made += 1
                    if made == 2:
                        break
        if k >= 2:
            ys = xs[:]
            ys[0], ys[1] = ys[1], ys[0]
            content_reject(suite, g, tag + "swap-first", "155", b["params"],
                           w155(n, k, ys), "ORDER")
            ys = xs[:]
            ys[-1], ys[-2] = ys[-2], ys[-1]
            content_reject(suite, g, tag + "swap-last", "155", b["params"],
                           w155(n, k, ys), "ORDER")
            ys = xs[:-1] + [xs[-2]]
            content_reject(suite, g, tag + "repeat-last", "155", b["params"],
                           w155(n, k, ys), "ORDER")
            content_reject(suite, g, tag + "reversed", "155", b["params"],
                           w155(n, k, xs[::-1]), "ORDER")
        content_reject(suite, g, tag + "zero-first", "155", b["params"],
                       w155(n, k, [0] + xs[1:]), "RANGE")
        content_reject(suite, g, tag + "above-N", "155", b["params"],
                       w155(n, k, xs[:-1] + [n + 1]), "RANGE")
        content_reject(suite, g, tag + "far-above-N", "155", b["params"],
                       w155(n, k, xs[:-1] + [2 * n + 7]), "RANGE")
        content_reject(suite, g, tag + "one-short", "155", b["params"],
                       w155(n, k, xs[:-1]) if k > 1 else b"%d 1\n" % n,
                       ("COUNT", "SHAPE"))
        content_reject(suite, g, tag + "one-extra", "155", b["params"],
                       w155(n, k, xs + [n]), "COUNT")
        content_reject(suite, g, tag + "header-k+1", "155", b["params"],
                       w155(n, k + 1, xs), "HEADER")
        content_reject(suite, g, tag + "header-N+1", "155", b["params"],
                       w155(n + 1, k, xs), "HEADER")
        content_reject(suite, g, tag + "header-N-1", "155", b["params"],
                       w155(n - 1, k, xs), "HEADER")
        content_reject(suite, g, tag + "claim-k+1", "155",
                       _e155("x", n, k + 1), w155(n, k + 1, xs), "COUNT")
        content_reject(suite, g, tag + "claim-k+1-header-k", "155",
                       _e155("x", n, k + 1), b["data"], "HEADER")
        bad_lb = dict(b["params"])
        bad_lb["lower_bound"] = k + 1
        content_reject(suite, g, tag + "lower-bound+1", "155", bad_lb,
                       b["data"], "CONSIST")
        body = " ".join(str(x) for x in xs)
        content_reject(suite, g, tag + "header-3-tokens", "155", b["params"],
                       ("%d %d %d\n%s\n" % (n, k, k, body)).encode(), "SHAPE")
        content_reject(suite, g, tag + "header-1-token", "155", b["params"],
                       ("%d\n%s\n" % (n, body)).encode(), "SHAPE")
        content_reject(suite, g, tag + "three-lines", "155", b["params"],
                       b["data"] + b"1\n", "SHAPE")
        content_reject(suite, g, tag + "header-only", "155", b["params"],
                       ("%d %d\n" % (n, k)).encode(), "SHAPE")
        if k >= 2:
            content_reject(suite, g, tag + "split-body", "155", b["params"],
                           ("%d %d\n%s\n%s\n" % (
                               n, k, " ".join(str(x) for x in xs[:1]),
                               " ".join(str(x) for x in xs[1:]))).encode(),
                           "SHAPE")
    classics = [
        (3, [1, 2, 3]), (5, [1, 2, 4, 5]), (5, [1, 3, 5]), (5, [2, 3, 4, 5]),
        (7, [1, 2, 5, 6]), (9, [1, 4, 7]), (10, [1, 2, 4, 8, 10]),
        (12, [1, 2, 5, 7, 12]), (20, [3, 7, 11, 20]), (20, [1, 10, 19]),
        (30, [1, 2, 4, 8, 13, 21, 29, 30]),
        (100, [10, 20, 30]), (100, [1, 50, 51, 100]), (16, [1, 2, 4, 8, 15, 16]),
        (11, [1, 2, 5, 10, 11]), (6, [1, 2, 3, 4, 5, 6]), (4, [2, 3, 4]),
        (13, [1, 5, 9, 13]), (40, [1, 2, 4, 8, 13, 21, 31, 40]),
    ]
    for n, xs in classics:
        xs = sorted(set(xs))
        if oracle_sidon(xs):
            suite.failures.append("internal: classic %r is Sidon" % (xs,))
            continue
        content_reject(suite, g, "155/classic/%s" % "-".join(map(str, xs)),
                       "155", _e155("x", n, len(xs)), w155(n, len(xs), xs),
                       "SIDON")
    content_reject(suite, g, "155/limit", "155", _e155("x", LIMIT_155_N + 1, 1),
                   w155(LIMIT_155_N + 1, 1, [1]), "LIMIT")
    content_accept(suite, g, "155/at-limit", "155", _e155("x", LIMIT_155_N, 2),
                   w155(LIMIT_155_N, 2, [1, LIMIT_155_N]))
    content_reject(suite, g, "155/N-zero", "155", _e155("x", 0, 1),
                   w155(0, 1, [1]), "RANGE")
    content_reject(suite, g, "155/k-zero", "155", _e155("x", 5, 0),
                   b"5 0\n1\n", "RANGE")


def edge_defects(suite, g, tag, problem, params, hdr, nv, edges):
    """Defects common to both graph formats.  hdr = header ints (3)."""
    ne = len(edges)

    def mk(h, es):
        return wgraph(h[0], h[1], h[2], es)

    e_pos = 2 if problem == "552" else 1
    v_pos = 1 if problem == "552" else 0
    e_key = "edges" if problem == "552" else "m"

    h_plus = list(hdr)
    h_plus[e_pos] += 1
    content_reject(suite, g, tag + "header-E+1", problem, params,
                   mk(h_plus, edges), "HEADER")
    h_v = list(hdr)
    h_v[v_pos] += 1
    content_reject(suite, g, tag + "header-V+1", problem, params,
                   mk(h_v, edges), "HEADER")
    p_plus = dict(params)
    p_plus[e_key] += 1
    content_reject(suite, g, tag + "claim-E+1", problem, p_plus,
                   mk(h_plus, edges), "COUNT")
    content_reject(suite, g, tag + "claim-E+1-header-E", problem, p_plus,
                   mk(hdr, edges), "HEADER")
    content_reject(suite, g, tag + "header-2-tokens", problem, params,
                   ("%d %d\n" % (hdr[0], hdr[1])).encode()
                   + mk(hdr, edges).split(b"\n", 1)[1], "SHAPE")
    content_reject(suite, g, tag + "header-4-tokens", problem, params,
                   ("%d %d %d 0\n" % tuple(hdr)).encode()
                   + mk(hdr, edges).split(b"\n", 1)[1], "SHAPE")
    content_reject(suite, g, tag + "extra-line", problem, params,
                   mk(hdr, edges) + b"0 1\n", "COUNT")
    if ne == 0:
        return
    content_reject(suite, g, tag + "drop-last-line", problem, params,
                   mk(hdr, edges[:-1]), "COUNT")
    u, v = edges[0]
    content_reject(suite, g, tag + "reversed-edge", problem, params,
                   mk(hdr, [(v, u)] + edges[1:]), "EDGE")
    content_reject(suite, g, tag + "self-loop", problem, params,
                   mk(hdr, [(u, u)] + edges[1:]), "EDGE")
    lu, lv = edges[-1]
    content_reject(suite, g, tag + "vertex-out-of-range", problem, params,
                   mk(hdr, edges[:-1] + [(lu, nv)]), "EDGE")
    content_reject(suite, g, tag + "vertex-far-out-of-range", problem, params,
                   mk(hdr, edges[:-1] + [(lu, nv + 1000)]), "EDGE")
    body = mk(hdr, edges).split(b"\n")
    content_reject(suite, g, tag + "edge-3-tokens", problem, params,
                   b"\n".join([body[0], body[1] + b" 0"] + body[2:]), "SHAPE")
    content_reject(suite, g, tag + "edge-1-token", problem, params,
                   b"\n".join([body[0], b"%d" % u] + body[2:]), "SHAPE")
    content_reject(suite, g, tag + "duplicate-edge", problem, p_plus,
                   mk(h_plus, [edges[0]] + edges), "ORDER")
    if ne >= 2:
        content_reject(suite, g, tag + "swap-first-two", problem, params,
                       mk(hdr, [edges[1], edges[0]] + edges[2:]), "ORDER")
        content_reject(suite, g, tag + "swap-last-two", problem, params,
                       mk(hdr, edges[:-2] + [edges[-1], edges[-2]]), "ORDER")
        content_reject(suite, g, tag + "last-repeats-previous", problem,
                       params, mk(hdr, edges[:-1] + [edges[-2]]), "ORDER")
        if edges[::-1] != edges:
            content_reject(suite, g, tag + "reversed-list", problem, params,
                           mk(hdr, edges[::-1]), "ORDER")


def run_552_controls(suite, bases):
    g = "math552"
    for idx, b in enumerate(bases):
        a = b["a"]
        m = b["m"]
        edges = b["edges"]
        ne = len(edges)
        tag = "552/%d/" % idx
        content_accept(suite, g, tag + "base", "552", b["params"], b["data"])
        content_accept(suite, g, tag + "slack-n", "552",
                       _e552("x", a + 3, m, ne), wgraph(a + 3, m, ne, edges))
        edge_defects(suite, g, tag, "552", b["params"], [a, m, ne], m, edges)
        mind = min_degree(m, edges)
        tight = m - mind
        if tight - 1 >= 1:
            content_reject(suite, g, tag + "n-below-tight", "552",
                           _e552("x", tight - 1, m, ne),
                           wgraph(tight - 1, m, ne, edges), "DEGREE")
        if tight - 2 >= 1:
            content_reject(suite, g, tag + "n-two-below-tight", "552",
                           _e552("x", tight - 2, m, ne),
                           wgraph(tight - 2, m, ne, edges), "DEGREE")
        if mind < m - 1:
            content_reject(suite, g, tag + "n-is-1", "552",
                           _e552("x", 1, m, ne), wgraph(1, m, ne, edges),
                           "DEGREE")
        # remove an edge so a minimum-degree vertex drops below the bound
        adj = oracle_adj(m, edges)
        made = 0
        for i, (u, v) in enumerate(edges):
            if len(adj[u]) == mind or len(adj[v]) == mind:
                es = edges[:i] + edges[i + 1:]
                content_reject(suite, g, tag + "remove-edge-%d" % i, "552",
                               _e552("x", tight, m, ne - 1),
                               wgraph(tight, m, ne - 1, es), "DEGREE")
                made += 1
                if made == 2:
                    break
        # add an edge that closes a 4-cycle
        present = set(edges)
        made = 0
        for u in range(m):
            for v in range(u + 1, m):
                if made == 3 or (u, v) in present:
                    continue
                es = sorted(edges + [(u, v)])
                if not oracle_c4free(m, es):
                    content_reject(suite, g, tag + "add-edge-%d-%d" % (u, v),
                                   "552", _e552("x", a, m, ne + 1),
                                   wgraph(a, m, ne + 1, es), "C4")
                    made += 1
        bad = dict(b["params"])
        bad["min_deg_req"] += 1
        content_reject(suite, g, tag + "min-deg-req+1", "552", bad, b["data"],
                       "CONSIST")
        bad = dict(b["params"])
        bad["ramsey_lb"] += 1
        content_reject(suite, g, tag + "ramsey-lb+1", "552", bad, b["data"],
                       "CONSIST")
    c4_graphs = [
        ("C4", 4, g_cycle(4)),
        ("K4", 4, norm_edges((i, j) for i in range(4)
                             for j in range(i + 1, 4))),
        ("K23", 5, g_bip(2, 3)), ("K33", 6, g_bip(3, 3)),
        ("K24", 6, g_bip(2, 4)), ("K22+pendant", 5, g_cycle(4) + [(3, 4)]),
        ("K5", 5, norm_edges((i, j) for i in range(5) for j in range(i + 1, 5))),
        ("cube", 8, norm_edges((i, i ^ (1 << t)) for i in range(8)
                               for t in range(3))),
        ("diamond", 4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]),
        ("C4+chord-path", 6, sorted(g_cycle(4) + [(3, 4), (4, 5)])),
        ("wheel5", 6, norm_edges([(0, i) for i in range(1, 6)]
                                 + [(i, i % 5 + 1) for i in range(1, 6)])),
        ("grid2x3", 6, [(0, 1), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (4, 5)]),
    ]
    for name, m, edges in c4_graphs:
        edges = sorted(edges)
        if oracle_c4free(m, edges):
            suite.failures.append("internal: %s is C4-free" % name)
            continue
        content_reject(suite, g, "552/classic/" + name, "552",
                       _e552("x", m, m, len(edges)),
                       wgraph(m, m, len(edges), edges), "C4")
    content_reject(suite, g, "552/limit", "552",
                   _e552("x", LIMIT_552_M + 1, LIMIT_552_M + 1, 0),
                   wgraph(LIMIT_552_M + 1, LIMIT_552_M + 1, 0, []), "LIMIT")
    content_reject(suite, g, "552/n-zero", "552", _e552("x", 0, 3, 0),
                   wgraph(0, 3, 0, []), "RANGE")
    content_reject(suite, g, "552/M-zero", "552", _e552("x", 1, 0, 0),
                   wgraph(1, 0, 0, []), "RANGE")


def run_165_controls(suite, bases):
    g = "math165"
    for idx, b in enumerate(bases):
        n = b["n"]
        edges = b["edges"]
        ne = len(edges)
        al = b["alpha"]
        tag = "165/%d/" % idx
        content_accept(suite, g, tag + "base", "165", b["params"], b["data"])
        edge_defects(suite, g, tag, "165", b["params"], [n, ne, al], n, edges)
        for delta in (-1, 1, -2, 2):
            if al + delta < 0:
                continue
            content_reject(suite, g, tag + "alpha%+d" % delta, "165",
                           _e165("x", n, ne, al + delta),
                           wgraph(n, ne, al + delta, edges), "ALPHA")
        content_reject(suite, g, tag + "header-alpha+1", "165", b["params"],
                       wgraph(n, ne, al + 1, edges), "HEADER")
        bad = dict(b["params"])
        bad["ramsey_k"] += 1
        content_reject(suite, g, tag + "ramsey-k+1", "165", bad, b["data"],
                       "CONSIST")
        bad = dict(b["params"])
        bad["ramsey_lb"] -= 1
        content_reject(suite, g, tag + "ramsey-lb-1", "165", bad, b["data"],
                       "CONSIST")
        # add an edge closing a triangle
        adj = oracle_adj(n, edges)
        present = set(edges)
        made = 0
        for u in range(n):
            for v in range(u + 1, n):
                if made < 3 and (u, v) not in present and adj[u] & adj[v]:
                    es = sorted(edges + [(u, v)])
                    content_reject(suite, g, tag + "triangle-%d-%d" % (u, v),
                                   "165", _e165("x", n, ne + 1, al),
                                   wgraph(n, ne + 1, al, es), "TRIANGLE")
                    made += 1
        # remove an edge that raises alpha; add an edge that lowers it
        if n <= 12:
            made = 0
            for i in range(ne):
                es = edges[:i] + edges[i + 1:]
                if made < 2 and oracle_alpha(n, es) != al:
                    content_reject(suite, g, tag + "remove-edge-%d" % i, "165",
                                   _e165("x", n, ne - 1, al),
                                   wgraph(n, ne - 1, al, es), "ALPHA")
                    made += 1
            made = 0
            for u in range(n):
                for v in range(u + 1, n):
                    if made == 2 or (u, v) in present or adj[u] & adj[v]:
                        continue
                    es = sorted(edges + [(u, v)])
                    if oracle_alpha(n, es) != al:
                        content_reject(suite, g, tag + "add-edge-%d-%d"
                                       % (u, v), "165",
                                       _e165("x", n, ne + 1, al),
                                       wgraph(n, ne + 1, al, es), "ALPHA")
                        made += 1
            # cross-check the Method B search against brute force
            mask = [0] * n
            for u, v in edges:
                mask[u] |= 1 << v
                mask[v] |= 1 << u
            want = oracle_alpha(n, edges)

            def cross(n=n, mask=mask, want=want):
                got, chosen = alpha_exact(n, mask)
                if got != want:
                    raise Reject("ALPHA", "search %d, brute force %d"
                                 % (got, want))
                verify_independent_set(n, mask, chosen, want)

            suite.accept(g, tag + "brute-force-agrees",
                         ("XA", n, tuple(edges)), cross)
    tri_graphs = [
        ("K3", 3, g_cycle(3)),
        ("K4", 4, norm_edges((i, j) for i in range(4) for j in range(i + 1, 4))),
        ("triangle+pendant", 4, [(0, 1), (0, 2), (1, 2), (2, 3)]),
        ("windmill2", 5, g_windmill(2)), ("windmill3", 7, g_windmill(3)),
        ("C5+chord", 5, sorted(g_cycle(5) + [(0, 2)])),
        ("wheel5", 6, norm_edges([(0, i) for i in range(1, 6)]
                                 + [(i, i % 5 + 1) for i in range(1, 6)])),
        ("K5", 5, norm_edges((i, j) for i in range(5) for j in range(i + 1, 5))),
        ("two-triangles", 6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]),
        ("far-triangle", 9, sorted(g_path(6) + [(6, 7), (6, 8), (7, 8)])),
    ]
    for name, n, edges in tri_graphs:
        edges = sorted(edges)
        if oracle_trianglefree(n, edges):
            suite.failures.append("internal: %s is triangle-free" % name)
            continue
        al = oracle_alpha(n, edges)
        content_reject(suite, g, "165/classic/" + name, "165",
                       _e165("x", n, len(edges), al),
                       wgraph(n, len(edges), al, edges), "TRIANGLE")
    content_reject(suite, g, "165/limit", "165",
                   _e165("x", LIMIT_165_N + 1, 0, LIMIT_165_N + 1),
                   wgraph(LIMIT_165_N + 1, 0, LIMIT_165_N + 1, []), "LIMIT")
    content_reject(suite, g, "165/N-zero", "165", _e165("x", 0, 0, 0),
                   wgraph(0, 0, 0, []), "RANGE")
    # explicit independent-set checker
    e = g_petersen()
    mask = [0] * 10
    for u, v in e:
        mask[u] |= 1 << v
        mask[v] |= 1 << u
    good = [0, 2, 8, 9]
    suite.accept(g, "165/iset/good", ("IS", tuple(good), 4),
                 lambda: verify_independent_set(10, mask, good, 4))
    bad_sets = [
        ([0, 1, 8, 9], 4), ([0, 2, 8], 4), ([0, 2, 8, 9, 3], 4),
        ([0, 2, 8, 8], 4), ([0, 2, 8, 10], 4), ([0, 2, 8, -1], 4),
        ([0, 2, 8, 9], 5), ([0, 2, 8, 9], 3), ([], 4), ([0, 5, 2, 8], 4),
        ([0, 2, 7, 9], 4), ([4, 0, 8, 9], 4), ([0, 2, 8, True], 4),
    ]
    for vs, al in bad_sets:
        suite.reject(g, "165/iset/%r" % (vs,), ("IS", repr(vs), al),
                     lambda vs=vs, al=al: verify_independent_set(
                         10, mask, vs, al), "ISET")


# ---- manifest controls ----

SENT = "@@SENTINEL@@"


def fake_meta(i):
    return 100 + i, hashlib.sha256(b"placeholder-%d" % i).hexdigest()


def manifest_obj(pin, metas=None):
    wit = []
    for i, ent in enumerate(pin["witnesses"]):
        size, digest = metas[i] if metas is not None else fake_meta(i)
        d = {"problem": ent["problem"], "path": ent["path"], "bytes": size,
             "sha256": digest}
        for f in PARAM_FIELDS[ent["problem"]]:
            d[f] = ent[f]
        wit.append(d)
    return {"wave": pin["wave"], "problems": list(pin["problems"]),
            "witness_count": pin["witness_count"], "witnesses": wit}


def dump(obj):
    return json.dumps(obj, indent=2) + "\n"


def with_literal(obj, literal):
    """Serialize obj, replacing the SENT string value by a raw JSON literal."""
    return dump(obj).replace(json.dumps(SENT), literal)


def run_manifest_controls(suite, pin, tag):
    g = "manifest"

    def acc(name, text):
        raw = text if type(text) is bytes else text.encode("utf-8")
        suite.accept(g, tag + name, ("M", tag, raw),
                     lambda: parse_manifest(raw, pin))

    def rej(name, text, codes):
        raw = text if type(text) is bytes else text.encode("utf-8")
        suite.reject(g, tag + name, ("M", tag, raw),
                     lambda: parse_manifest(raw, pin), codes)

    base = dump(manifest_obj(pin))
    acc("baseline", base)
    acc("compact", json.dumps(manifest_obj(pin), separators=(",", ":")))
    acc("sorted-keys", json.dumps(manifest_obj(pin), sort_keys=True))
    acc("indent-4", json.dumps(manifest_obj(pin), indent=4))
    acc("no-final-newline", base[:-1])
    acc("padded-to-limit", base + " " * (MAX_MANIFEST_BYTES - len(base)))
    rej("padded-over-limit", base + " " * (MAX_MANIFEST_BYTES + 1 - len(base)),
        "TOOBIG")
    rej("far-over-limit", base + "\n" * MAX_MANIFEST_BYTES, "TOOBIG")
    o = manifest_obj(pin)
    o["witnesses"][0]["bytes"] = MAX_WITNESS_BYTES
    acc("bytes-at-limit", dump(o))
    o = manifest_obj(pin)
    o["witnesses"][0]["bytes"] = 1
    acc("bytes-one", dump(o))

    # whole-document syntax defects
    wave_lit = json.dumps(pin["wave"])
    syntax = [
        ("empty", "", "J_SYNTAX"), ("blank", " ", "J_SYNTAX"),
        ("empty-object", "{}", "S_KEYS"), ("array", "[]", "S_TYPE"),
        ("null", "null", "S_TYPE"), ("string", '"x"', "S_TYPE"),
        ("number", "15", "S_TYPE"), ("true", "true", "S_TYPE"),
        ("float-doc", "1.5", "J_FLOAT"), ("nan-doc", "NaN", "J_CONST"),
        ("doubled", base + base, "J_SYNTAX"),
        ("trailing-garbage", base + "x", "J_SYNTAX"),
        ("trailing-brace", base + "}", "J_SYNTAX"),
        ("truncated", base[:-3], "J_SYNTAX"),
        ("half", base[:len(base) // 2], "J_SYNTAX"),
        ("no-open-brace", base[1:], "J_SYNTAX"),
        ("bom", b"\xef\xbb\xbf" + base.encode(), "J_ASCII"),
        ("latin1-byte", base.encode() + b"\xe9", "J_ASCII"),
        ("invalid-utf8", b"\xff" + base.encode(), "J_ASCII"),
        ("utf8-in-wave", base.replace(wave_lit, wave_lit[:-1] + "\u00e9\"", 1),
         "J_ASCII"),
        ("utf16", base.encode("utf-16"), ("J_ASCII", "J_CTRL")),
        ("tab-indent", base.replace("\n  ", "\n\t", 1), "J_CTRL"),
        ("crlf", base.replace("\n", "\r\n"), "J_CTRL"),
        ("nul-appended", base + "\x00", "J_CTRL"),
        ("del-appended", base + "\x7f", "J_CTRL"),
        ("form-feed", "\x0c" + base, "J_CTRL"),
        ("line-comment", "// c\n" + base, "J_SYNTAX"),
        ("block-comment", "/* c */" + base, "J_SYNTAX"),
        ("single-quotes", base.replace('"wave"', "'wave'"), "J_SYNTAX"),
        ("unquoted-key", base.replace('"wave"', "wave"), "J_SYNTAX"),
        ("trailing-comma-object", base[:-3] + ",\n}\n", "J_SYNTAX"),
        ("double-comma", base.replace(",", ",,", 1), "J_SYNTAX"),
        ("missing-colon", base.replace('"wave":', '"wave"', 1), "J_SYNTAX"),
        ("deep-nesting", "[" * 60000, "J_SYNTAX"),
        ("deep-nesting-objects", '{"a":' * 10000, "J_SYNTAX"),
        ("wrapped-in-array", "[" + base + "]", "S_TYPE"),
    ]
    for name, text, codes in syntax:
        rej("syntax/" + name, text, codes)

    # top-level fields
    cnt = pin["witness_count"]
    for lit, code in (("NaN", "J_CONST"), ("Infinity", "J_CONST"),
                      ("-Infinity", "J_CONST"), ("%d.0" % cnt, "J_FLOAT"),
                      ("%de0" % cnt, "J_FLOAT"), ("1.5e1", "J_FLOAT"),
                      ("%dE0" % cnt, "J_FLOAT"), ("-0.0", "J_FLOAT"),
                      ("true", "S_TYPE"), ("false", "S_TYPE"),
                      ('"%d"' % cnt, "S_TYPE"), ("null", "S_TYPE"),
                      ("[%d]" % cnt, "S_TYPE"), ("{}", "S_TYPE"),
                      (str(cnt - 1), "PIN"), (str(cnt + 1), "PIN"),
                      ("0", "PIN"), ("-%d" % cnt, "J_INT"), ("-0", "J_INT"),
                      ("0%d" % cnt, "J_SYNTAX"), ("+%d" % cnt, "J_SYNTAX"),
                      ("0x0f", "J_SYNTAX"), ("%dL" % cnt, "J_SYNTAX"),
                      ("1_5", "J_SYNTAX"), (".5", "J_SYNTAX"),
                      ("1" + "0" * 20, "J_INT"), ("9" * 5000, "J_INT"),
                      ("1000000001", "J_INT"), ("1000000000", "PIN")):
        o = manifest_obj(pin)
        o["witness_count"] = SENT
        rej("witness_count=" + lit[:24], with_literal(o, lit), code)
    w = pin["wave"]
    for lit, code in ((json.dumps(w + "1"), "PIN"),
                      (json.dumps(w.upper()), "PIN"),
                      (json.dumps(w + " "), "PIN"), (json.dumps(" " + w), "PIN"),
                      (json.dumps(w[:-1]), "PIN"), ('""', "PIN"),
                      (json.dumps(w[:-1] + "9"), "PIN"),
                      ("null", "S_TYPE"), ("1228", "S_TYPE"),
                      ("[" + json.dumps(w) + "]", "S_TYPE"), ("true", "S_TYPE"),
                      (json.dumps(w)[:-2] + "\\u00%02x\"" % ord(w[-1]), "J_ESC"),
                      (json.dumps(w)[:-1] + "\\n\"", "J_ESC")):
        o = manifest_obj(pin)
        o["wave"] = SENT
        rej("wave=" + lit, with_literal(o, lit), code)
    ps = pin["problems"]
    for label, val, code in (
            ("sorted", sorted(ps), "PIN"), ("reversed", ps[::-1], "PIN"),
            ("rotated", ps[1:] + ps[:1], "PIN"), ("short", ps[:-1], "PIN"),
            ("first-only", ps[:1], "PIN"), ("empty", [], "PIN"),
            ("extra", ps + ["1"], "PIN"), ("repeated", ps + ps[:1], "PIN"),
            ("ints", [int(p) for p in ps], "S_TYPE"),
            ("joined", ",".join(ps), "S_TYPE"), ("null", None, "S_TYPE"),
            ("nested", [ps], "S_TYPE"), ("padded", [p + " " for p in ps], "PIN"),
            ("object", {p: 1 for p in ps}, "S_TYPE")):
        o = manifest_obj(pin)
        o["problems"] = val
        rej("problems/" + label, dump(o), code)
    for key in TOP_FIELDS:
        o = manifest_obj(pin)
        del o[key]
        rej("top-missing/" + key, dump(o), "S_KEYS")
        o = manifest_obj(pin)
        o[key.upper()] = o.pop(key)
        rej("top-renamed/" + key, dump(o), "S_KEYS")
    for key in ("note", "", "Wave", "sha256", "version"):
        o = manifest_obj(pin)
        o[key] = 1
        rej("top-extra/" + key, dump(o), "S_KEYS")
    rej("top-dup-wave", base.replace('"wave"', '"wave": "x",\n  "wave"', 1),
        "J_DUP")
    rej("top-dup-wave-same",
        base.replace('"wave"', '"wave": %s,\n  "wave"' % wave_lit, 1), "J_DUP")
    rej("top-dup-wave-escaped",
        base.replace('"wave"', '"\\u0077ave": "x",\n  "wave"', 1), "J_DUP")
    rej("top-dup-count",
        base.replace('"witness_count"', '"witness_count": 1,\n  "witness_count"',
                     1), "J_DUP")
    rej("top-dup-witnesses",
        base.replace('"witnesses"', '"witnesses": [],\n  "witnesses"', 1),
        "J_DUP")
    rej("top-escaped-key", base.replace('"wave"', '"\\u0077ave"', 1), "J_ESC")
    rej("top-escaped-slash", base.replace("/", "\\/", 1), "J_ESC")

    # witness list shape
    nw = len(pin["witnesses"])
    o = manifest_obj(pin)
    o["witnesses"] = []
    rej("witnesses/empty", dump(o), "PIN")
    o = manifest_obj(pin)
    o["witnesses"] = o["witnesses"][:-1]
    rej("witnesses/drop-last", dump(o), "PIN")
    o = manifest_obj(pin)
    o["witnesses"] = o["witnesses"][1:]
    rej("witnesses/drop-first", dump(o), "PIN")
    o = manifest_obj(pin)
    o["witnesses"] = o["witnesses"] + o["witnesses"][-1:]
    rej("witnesses/repeat-last", dump(o), "PIN")
    o = manifest_obj(pin)
    o["witnesses"] = o["witnesses"][::-1]
    rej("witnesses/reversed", dump(o), "PIN")
    for val, label in ((None, "null"), ({}, "object"), ("x", "string"),
                       (nw, "int")):
        o = manifest_obj(pin)
        o["witnesses"] = val
        rej("witnesses/" + label, dump(o), "S_TYPE")
    for i in range(nw):
        j = (i + 1) % nw
        o = manifest_obj(pin)
        o["witnesses"][i], o["witnesses"][j] = (o["witnesses"][j],
                                                o["witnesses"][i])
        rej("witnesses/swap-%d-%d" % (i, j), dump(o), "PIN")
        o = manifest_obj(pin)
        o["witnesses"] = o["witnesses"][:i] + o["witnesses"][i + 1:]
        rej("witnesses/drop-%d-keep-count" % i, dump(o), "PIN")
        for val, label in ((None, "null"), ([], "list"), ("x", "string"),
                           (7, "int")):
            o = manifest_obj(pin)
            o["witnesses"][i] = val
            rej("witnesses/%d-is-%s" % (i, label), dump(o), "S_TYPE")

    # per-entry fields
    for i, ent in enumerate(pin["witnesses"]):
        t = "entry%d/" % i
        prob = ent["problem"]
        path = ent["path"]
        for f in PARAM_FIELDS[prob]:
            v = ent[f]
            lits = [(str(v + 1), "PIN"), (str(v + 2), "PIN"),
                    (str(v * 10), "PIN"),
                    ("%d.0" % v, "J_FLOAT"), ("%de0" % v, "J_FLOAT"),
                    ("%d.5" % v, "J_FLOAT"),
                    ("true", "S_TYPE"), ("false", "S_TYPE"),
                    ('"%d"' % v, "S_TYPE"), ("null", "S_TYPE"),
                    ("[%d]" % v, "S_TYPE"), ("-%d" % v, "J_INT"),
                    ("0%d" % v, "J_SYNTAX"), ("+%d" % v, "J_SYNTAX"),
                    ("NaN", "J_CONST"), ("Infinity", "J_CONST"),
                    ("1" + "0" * 20, "J_INT"), ("1000000001", "J_INT")]
            if v >= 1:
                lits.append((str(v - 1), "PIN"))
            for lit, code in lits:
                o = manifest_obj(pin)
                o["witnesses"][i][f] = SENT
                rej(t + f + "=" + lit, with_literal(o, lit), code)
            o = manifest_obj(pin)
            del o["witnesses"][i][f]
            rej(t + f + "-missing", dump(o), "S_KEYS")
            rej(t + f + "-dup",
                base.replace('"path": %s' % json.dumps(path),
                             '"path": %s,\n      "%s": %d'
                             % (json.dumps(path), f, v), 1), "J_DUP")
            rej(t + f + "-dup-changed",
                base.replace('"path": %s' % json.dumps(path),
                             '"path": %s,\n      "%s": %d'
                             % (json.dumps(path), f, v + 1), 1), "J_DUP")
        for key in COMMON_FIELDS:
            o = manifest_obj(pin)
            del o["witnesses"][i][key]
            rej(t + key + "-missing", dump(o), "S_KEYS")
        for key in ("note", "N", "sha512", ""):
            o = manifest_obj(pin)
            o["witnesses"][i][key] = 1
            rej(t + "extra-" + key, dump(o), "S_KEYS")
        other = [p for p in PARAM_FIELDS if p != prob]
        for lit, code in ((json.dumps(other[0]), "S_KEYS"),
                          (json.dumps(other[1]), "S_KEYS"),
                          (prob, "S_TYPE"), ('"156"', "S_PROBLEM"),
                          ('""', "S_PROBLEM"), ("null", "S_TYPE"),
                          (json.dumps(prob + " "), "S_PROBLEM"),
                          ("[%s]" % json.dumps(prob), "S_TYPE")):
            o = manifest_obj(pin)
            o["witnesses"][i]["problem"] = SENT
            rej(t + "problem=" + lit, with_literal(o, lit), code)
        for lit, code in (("0", "S_RANGE"),
                          (str(MAX_WITNESS_BYTES + 1), "S_RANGE"),
                          ("1000000000", "S_RANGE"), ("-1", "J_INT"),
                          ("115.0", "J_FLOAT"), ("true", "S_TYPE"),
                          ('"115"', "S_TYPE"), ("null", "S_TYPE"),
                          ("1" + "0" * 20, "J_INT"), ("NaN", "J_CONST")):
            o = manifest_obj(pin)
            o["witnesses"][i]["bytes"] = SENT
            rej(t + "bytes=" + lit, with_literal(o, lit), code)
        digest = fake_meta(i)[1]
        for lit, code in ((json.dumps(digest.upper()), "S_SHA"),
                          (json.dumps(digest[:-1]), "S_SHA"),
                          (json.dumps(digest + "0"), "S_SHA"),
                          (json.dumps("g" + digest[1:]), "S_SHA"),
                          (json.dumps(digest[:-1] + " "), "S_SHA"),
                          (json.dumps("0x" + digest[2:]), "S_SHA"),
                          ('""', "S_SHA"), ("0", "S_TYPE"), ("null", "S_TYPE"),
                          ("[%s]" % json.dumps(digest), "S_TYPE")):
            o = manifest_obj(pin)
            o["witnesses"][i]["sha256"] = SENT
            rej(t + "sha256=" + lit[:20], with_literal(o, lit), code)
        key_text = '"path": %s' % json.dumps(path)
        rej(t + "path-dup", base.replace(key_text, key_text + ",\n      "
                                         + key_text, 1), "J_DUP")
        rej(t + "path-dup-escaped-first",
            base.replace(key_text, '"\\u0070ath": "x",\n      ' + key_text, 1),
            "J_DUP")
        rej(t + "path-dup-escaped-second",
            base.replace(key_text, key_text + ',\n      "\\u0070ath": "x"', 1),
            "J_DUP")
        rej(t + "path-dup-escaped-letter",
            base.replace(key_text, key_text + ',\n      "pat\\u0068": %s'
                         % json.dumps(path), 1), "J_DUP")
        rej(t + "path-key-escaped",
            base.replace(key_text, '"\\u0070ath": %s' % json.dumps(path), 1),
            "J_ESC")
        rej(t + "problem-dup",
            base.replace(key_text, key_text + ',\n      "problem": "%s"' % prob,
                         1), "J_DUP")
        other_path = pin["witnesses"][(i + 1) % nw]["path"]
        dirn, _, leaf = path.rpartition("/")
        pre = dirn + "/" if dirn else ""
        path_cases = [
            (other_path, "PIN"), (path + ".bak", "PIN"), (leaf + "x", "PIN"),
            (path.upper(), "PIN"), ("x/" + path, "PIN"),
            ("/" + path, "PATH"), ("/etc/passwd", "PATH"),
            ("//" + path, "PATH"), ("./" + path, "PATH"),
            ("../" + path, "PATH"), (pre + "./" + leaf, "PATH"),
            (pre + "../" + path, "PATH"), (pre + "/" + leaf, "PATH"),
            (path + "/", "PATH"), (path + "/.", "PATH"),
            (path + "/..", "PATH"), ("..", "PATH"), (".", "PATH"),
            ("", "PATH"), (path.replace("/", "\\"), "PATH"),
            (pre + "..\\" + leaf, "PATH"), ("C:\\" + leaf, "PATH"),
            ("C:/" + leaf, "PATH"), ("~/" + leaf, "PATH"),
            (path + "\x00", "PATH"), (path[:3] + "\x00" + path[3:], "PATH"),
            (path + "\n", "PATH"), (path + "\x7f", "PATH"),
            (path + "\x1b", "PATH"), (path + " ", "PATH"), (" " + path, "PATH"),
            (path + "\u00e9", "PATH"), (path.replace("/", "\u2215"), "PATH"),
            (path.replace("/", "\uff0f"), "PATH"), (path + "\u202e", "PATH"),
            (path + "*", "PATH"), (path + "?x", "PATH"), (path + "#x", "PATH"),
            ("%2e%2e/" + path, "PATH"), ("file:" + path, "PATH"),
            (path + ";x", "PATH"), ("$HOME/" + leaf, "PATH"),
            ("a/" * 130 + leaf, "PATH"),
        ]
        for p, code in path_cases:
            lit = json.dumps(p, ensure_ascii=True)
            if "\\" in lit:
                code = "J_ESC"
            o = manifest_obj(pin)
            o["witnesses"][i]["path"] = SENT
            rej(t + "path=" + lit, with_literal(o, lit), code)
        for lit in ("null", "0", "[%s]" % json.dumps(path), "true"):
            o = manifest_obj(pin)
            o["witnesses"][i]["path"] = SENT
            rej(t + "path=" + lit, with_literal(o, lit), "S_TYPE")


def run_path_controls(suite):
    g = "path"
    good = ["witnesses/e155_n650_k29.txt", "a", "a/b/c.txt", "A-b_c.d/e",
            "x..y/z", "...", "a/.b", "0/1/2", "w/-", "a" * MAX_PATH_CHARS]
    for p in good:
        suite.accept(g, "path/ok/" + p[:40], ("P", p),
                     lambda p=p: validate_relpath(p))
    bad = ["", "/", "/a", "//a", "a//b", "a/", "a/b/", ".", "..", "./a",
           "../a", "a/./b", "a/../b", "a/..", "a/.", "..\\a", "a\\b", "\\a",
           "\\\\host\\share", "C:\\a", "C:/a", "a\x00", "\x00", "a\x00b/c",
           "a\nb", "a\rb", "a\tb", "a\x1fb", "a\x7fb", "a b", " a", "a ",
           "a\u00e9", "\u00e9", "a\u2215b", "a\uff0fb", "a\u2024\u2024/b",
           "a\u202eb", "\ufeffa", "a\U0001f600", "a*b", "a?b", "a:b", "a|b",
           "a<b", "a>b", "a\"b", "a'b", "a;b", "a&b", "a$b", "a`b", "a~b",
           "~", "~/a", "a%2fb", "a+b", "a,b", "a=b", "a@b", "a#b", "a!b",
           "a(b)", "a[b]", "a{b}", "a" * (MAX_PATH_CHARS + 1),
           "../../../../etc/passwd", "witnesses/../../x",
           "/Users/x/witnesses/a.txt", "witnesses/../witnesses/a.txt"]
    for p in bad:
        suite.reject(g, "path/bad/%r" % (p[:40],), ("P", p),
                     lambda p=p: validate_relpath(p), "PATH")
    for val in (None, 5, b"a", ["a"], True):
        suite.reject(g, "path/type/%r" % (val,), ("P", repr(val)),
                     lambda val=val: validate_relpath(val), "PATH")


# ---- file-system controls (synthetic tree in a temp directory) ----

def syn_catalogue():
    mc = mian_chowla(6)
    et = erdos_turan(5)
    pet = g_petersen()
    m13, er3 = g_polarity(3)
    c7 = g_cycle(7)
    files = [
        ("155", "w/a155.txt", w155(mc[-1], 6, mc), _e155("", mc[-1], 6)),
        ("155", "w/sub/b155.txt", w155(et[-1], 5, et), _e155("", et[-1], 5)),
        ("552", "w/c552.txt", wgraph(7, 10, 15, pet), _e552("", 7, 10, 15)),
        ("552", "w/sub/d552.txt", wgraph(m13 - 3, m13, len(er3), er3),
         _e552("", m13 - 3, m13, len(er3))),
        ("165", "w/e165.txt", wgraph(10, 15, 4, pet), _e165("", 10, 15, 4)),
        ("165", "w/sub/deep/f165.txt", wgraph(7, 7, 3, c7),
         _e165("", 7, 7, 3)),
    ]
    wit = []
    for prob, path, data, params in files:
        ent = dict(params)
        ent["path"] = path
        wit.append(ent)
    pin = {"wave": "selftest_wave", "problems": ["155", "552", "165"],
           "witness_count": len(files), "witnesses": wit}
    return pin, files


def write_file(path, data):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    try:
        view = memoryview(data)
        while len(view):
            n = os.write(fd, view)
            view = view[n:]
    finally:
        os.close(fd)


def build_tree(root, pin, files, manifest_text=None):
    os.makedirs(root)
    metas = []
    for prob, path, data, params in files:
        full = os.path.join(root, *path.split("/"))
        os.makedirs(os.path.dirname(full), exist_ok=True)
        write_file(full, data)
        metas.append((len(data), hashlib.sha256(data).hexdigest()))
    if manifest_text is None:
        manifest_text = dump(manifest_obj(pin, metas))
    mpath = os.path.join(root, "manifest.json")
    write_file(mpath, manifest_text.encode("ascii"))
    return mpath, metas


def run_fs_controls(suite, tmp):
    g = "filesystem"
    pin, files = syn_catalogue()
    validate_pin(pin)
    counter = [0]

    def fresh():
        counter[0] += 1
        return os.path.join(tmp, "t%04d" % counter[0])

    def tree(mutate):
        """Build a fresh tree, apply mutate(root, mpath, metas) -> manifest
        path to verify (or None for the default)."""
        root = fresh()
        mpath, metas = build_tree(root, pin, files)
        alt = mutate(root, mpath, metas)
        return alt if alt is not None else mpath

    def acc(name, mutate):
        suite.accept(g, "fs/" + name, ("FS", name),
                     lambda: verify_tree(tree(mutate), pin))

    def rej(name, mutate, codes):
        suite.reject(g, "fs/" + name, ("FS", name),
                     lambda: verify_tree(tree(mutate), pin), codes)

    def full(root, rel):
        return os.path.join(root, *rel.split("/"))

    def rewrite_manifest(root, metas, edit):
        o = manifest_obj(pin, metas)
        edit(o)
        write_file(os.path.join(root, "manifest.json"),
                   dump(o).encode("ascii"))

    acc("baseline", lambda r, m, s: None)

    def m_compact(r, m, s):
        write_file(m, json.dumps(manifest_obj(pin, s),
                                 separators=(",", ":")).encode())
    acc("compact-manifest", m_compact)

    def m_padded(r, m, s):
        t = dump(manifest_obj(pin, s))
        write_file(m, (t + " " * (MAX_MANIFEST_BYTES - len(t))).encode())
    acc("manifest-exactly-at-limit", m_padded)

    def m_over(r, m, s):
        t = dump(manifest_obj(pin, s))
        write_file(m, (t + " " * (MAX_MANIFEST_BYTES + 1 - len(t))).encode())
    rej("manifest-one-over-limit", m_over, "TOOBIG")

    def m_extra_files(r, m, s):
        write_file(os.path.join(r, "w", "unlisted.txt"), b"1 1\n1\n")
        os.symlink("a155.txt", os.path.join(r, "w", "unlisted-link"))
    acc("unlisted-neighbours-ignored", m_extra_files)

    def m_hardlink(r, m, s):
        p = full(r, files[0][1])
        os.rename(p, p + ".orig")
        os.link(p + ".orig", p)
    acc("hard-link-is-regular", m_hardlink)

    def m_renamed(r, m, s):
        alt = os.path.join(r, "other-name.json")
        os.rename(m, alt)
        return alt
    acc("manifest-under-another-name", m_renamed)

    def m_symlink(r, m, s):
        os.rename(m, os.path.join(r, "real.json"))
        os.symlink("real.json", m)
    rej("manifest-is-symlink", m_symlink, "FS_SYMLINK")

    def m_symlink_abs(r, m, s):
        os.rename(m, os.path.join(r, "real.json"))
        os.symlink(os.path.join(r, "real.json"), m)
    rej("manifest-is-absolute-symlink", m_symlink_abs, "FS_SYMLINK")

    def m_dangling(r, m, s):
        os.unlink(m)
        os.symlink("nowhere.json", m)
    rej("manifest-is-dangling-symlink", m_dangling, "FS_SYMLINK")

    rej("manifest-is-directory", lambda r, m, s: r, "FS_DIR")

    def m_dir2(r, m, s):
        os.unlink(m)
        os.mkdir(m)
    rej("manifest-replaced-by-directory", m_dir2, "FS_DIR")

    def m_fifo(r, m, s):
        os.unlink(m)
        os.mkfifo(m)
    rej("manifest-is-fifo", m_fifo, "FS_FIFO")

    def m_missing(r, m, s):
        os.unlink(m)
    rej("manifest-missing", m_missing, "FS_MISSING")
    rej("manifest-path-through-file", lambda r, m, s: m + "/x", "FS_MISSING")

    def m_empty(r, m, s):
        write_file(m, b"")
    rej("manifest-empty-file", m_empty, "J_SYNTAX")

    for i, (prob, rel, data, params) in enumerate(files):
        t = "w%d/" % i

        def w_symlink(r, m, s, rel=rel):
            p = full(r, rel)
            os.rename(p, p + ".real")
            os.symlink(os.path.basename(p) + ".real", p)
        rej(t + "symlink", w_symlink, "FS_SYMLINK")

        def w_symlink_abs(r, m, s, rel=rel):
            p = full(r, rel)
            os.rename(p, p + ".real")
            os.symlink(p + ".real", p)
        rej(t + "absolute-symlink", w_symlink_abs, "FS_SYMLINK")

        def w_dangling(r, m, s, rel=rel):
            p = full(r, rel)
            os.unlink(p)
            os.symlink("gone", p)
        rej(t + "dangling-symlink", w_dangling, "FS_SYMLINK")

        def w_dir(r, m, s, rel=rel):
            p = full(r, rel)
            os.unlink(p)
            os.mkdir(p)
        rej(t + "directory", w_dir, "FS_DIR")

        def w_fifo(r, m, s, rel=rel):
            p = full(r, rel)
            os.unlink(p)
            os.mkfifo(p)
        rej(t + "fifo", w_fifo, "FS_FIFO")

        def w_missing(r, m, s, rel=rel):
            os.unlink(full(r, rel))
        rej(t + "missing", w_missing, "FS_MISSING")

        def w_append(r, m, s, rel=rel, data=data):
            write_file(full(r, rel), data + b"\n")
        rej(t + "one-byte-appended", w_append, "SIZE")

        def w_trunc(r, m, s, rel=rel, data=data):
            write_file(full(r, rel), data[:-1])
        rej(t + "one-byte-truncated", w_trunc, "SIZE")

        def w_empty(r, m, s, rel=rel):
            write_file(full(r, rel), b"")
        rej(t + "emptied", w_empty, "SIZE")

        def w_flip(r, m, s, rel=rel, data=data):
            c = b"8" if data[-2:-1] != b"8" else b"9"
            write_file(full(r, rel), data[:-2] + c + b"\n")
        rej(t + "same-size-different-byte", w_flip, "HASH")

        def w_flip_first(r, m, s, rel=rel, data=data):
            c = b"8" if data[:1] != b"8" else b"9"
            write_file(full(r, rel), c + data[1:])
        rej(t + "first-byte-changed", w_flip_first, "HASH")

        def w_sha(r, m, s, i=i):
            def edit(o):
                d = o["witnesses"][i]["sha256"]
                o["witnesses"][i]["sha256"] = (
                    d[:-1] + ("0" if d[-1] != "0" else "1"))
            rewrite_manifest(r, s, edit)
        rej(t + "manifest-sha-changed", w_sha, "HASH")

        def w_bytes_plus(r, m, s, i=i):
            def edit(o):
                o["witnesses"][i]["bytes"] += 1
            rewrite_manifest(r, s, edit)
        rej(t + "manifest-bytes+1", w_bytes_plus, "SIZE")

        def w_bytes_minus(r, m, s, i=i):
            def edit(o):
                o["witnesses"][i]["bytes"] -= 1
            rewrite_manifest(r, s, edit)
        rej(t + "manifest-bytes-1", w_bytes_minus, "SIZE")

        def w_big(r, m, s, rel=rel, data=data):
            write_file(full(r, rel),
                       data + b"\n" * (MAX_WITNESS_BYTES + 1 - len(data)))
        rej(t + "oversized-file", w_big, "TOOBIG")

        def w_big_declared(r, m, s, rel=rel, data=data, i=i):
            blob = data + b"\n" * (MAX_WITNESS_BYTES + 1 - len(data))
            write_file(full(r, rel), blob)

            def edit(o):
                o["witnesses"][i]["bytes"] = len(blob)
                o["witnesses"][i]["sha256"] = hashlib.sha256(blob).hexdigest()
            rewrite_manifest(r, s, edit)
        rej(t + "oversized-file-declared", w_big_declared, "S_RANGE")

        j = (i + 1) % len(files)

        def w_swap(r, m, s, rel=rel, j=j, data=data):
            write_file(full(r, rel), files[j][2])
            write_file(full(r, files[j][1]), data)
        rej(t + "contents-swapped-with-next", w_swap, ("SIZE", "HASH"))

        def w_traversal(r, m, s, rel=rel, i=i):
            d, _, leaf = rel.rpartition("/")

            def edit(o):
                o["witnesses"][i]["path"] = d + "/../" + rel
            rewrite_manifest(r, s, edit)
        rej(t + "manifest-path-traversal", w_traversal, "PATH")

        def w_abs(r, m, s, rel=rel, i=i):
            def edit(o):
                o["witnesses"][i]["path"] = "/" + rel
            rewrite_manifest(r, s, edit)
        rej(t + "manifest-absolute-path", w_abs, "PATH")

        def w_moved(r, m, s, rel=rel, i=i):
            os.rename(full(r, rel), full(r, rel) + "2")

            def edit(o):
                o["witnesses"][i]["path"] = rel + "2"
            rewrite_manifest(r, s, edit)
        rej(t + "renamed-file-and-manifest", w_moved, "PIN")

        # broken mathematics behind a correct size and digest
        if prob == "155":
            bad = data.replace(b" 4 ", b" 3 ", 1)
            code = "SIDON"
            if bad == data:
                bad = data[:-2] + (b"9" if data[-2:-1] != b"9" else b"8") + b"\n"
                code = ("SIDON", "RANGE")
        elif prob == "552":
            rows = data.split(b"\n")
            bad = b"\n".join(rows[:1] + rows[2:])
            code = "COUNT"
        else:
            hdr = data.split(b"\n", 1)
            toks = hdr[0].split(b" ")
            bad = b" ".join(toks[:2] + [b"%d" % (int(toks[2]) - 1)]) + b"\n"
            bad += hdr[1]
            code = "HEADER"

        def w_math(r, m, s, rel=rel, bad=bad, i=i):
            write_file(full(r, rel), bad)

            def edit(o):
                o["witnesses"][i]["bytes"] = len(bad)
                o["witnesses"][i]["sha256"] = hashlib.sha256(bad).hexdigest()
            rewrite_manifest(r, s, edit)
        rej(t + "broken-content-correct-digest", w_math, code)

        def w_crlf(r, m, s, rel=rel, data=data, i=i):
            blob = data.replace(b"\n", b"\r\n")
            write_file(full(r, rel), blob)

            def edit(o):
                o["witnesses"][i]["bytes"] = len(blob)
                o["witnesses"][i]["sha256"] = hashlib.sha256(blob).hexdigest()
            rewrite_manifest(r, s, edit)
        rej(t + "crlf-content-correct-digest", w_crlf, "F_CR")

    for sub in ("w", "w/sub", "w/sub/deep"):
        def d_symlink(r, m, s, sub=sub):
            p = full(r, sub)
            os.rename(p, p + "_real")
            os.symlink(os.path.basename(p) + "_real", p)
        rej("dir-symlink/" + sub, d_symlink, "FS_SYMLINK")

        def d_symlink_abs(r, m, s, sub=sub):
            p = full(r, sub)
            os.rename(p, p + "_real")
            os.symlink(p + "_real", p)
        rej("dir-absolute-symlink/" + sub, d_symlink_abs, "FS_SYMLINK")

        def d_file(r, m, s, sub=sub):
            p = full(r, sub)
            os.rename(p, p + "_real")
            write_file(p, b"x")
        rej("dir-replaced-by-file/" + sub, d_file, "FS_NOTDIR")

        def d_fifo(r, m, s, sub=sub):
            p = full(r, sub)
            os.rename(p, p + "_real")
            os.mkfifo(p)
        rej("dir-replaced-by-fifo/" + sub, d_fifo, "FS_NOTDIR")

        def d_gone(r, m, s, sub=sub):
            p = full(r, sub)
            os.rename(p, p + "_real")
        rej("dir-missing/" + sub, d_gone, "FS_MISSING")

    def d_outside(r, m, s):
        outside = r + "_outside"
        os.rename(os.path.join(r, "w"), outside)
        os.symlink(outside, os.path.join(r, "w"))
    rej("dir-symlink-to-outside-tree", d_outside, "FS_SYMLINK")

    # Symlink followed by '..' in the manifest path.  The kernel resolves
    # <lex>/link/../manifest.json to <actual>/manifest.json, while lexical
    # normalisation would point at <lex>.  The manifest and the witnesses
    # must both come from the directory the kernel resolves to.
    def dotdot_layout(r):
        """Return (lex, actual, path): lex/link -> ../<actual>/pivot."""
        actual = r + "_actual"
        os.makedirs(os.path.join(actual, "pivot"))
        os.symlink(os.path.join(os.pardir, os.path.basename(actual), "pivot"),
                   os.path.join(r, "link"))
        return actual, os.path.join(r, "link", os.pardir, "manifest.json")

    def corrupt_witnesses(root):
        for prob, rel, data, params in files:
            c = b"8" if data[-2:-1] != b"8" else b"9"
            write_file(full(root, rel), data[:-2] + c + b"\n")

    def copy_witnesses(root):
        for prob, rel, data, params in files:
            os.makedirs(os.path.dirname(full(root, rel)), exist_ok=True)
            write_file(full(root, rel), data)

    def p_dd_neg(r, m, s):
        # manifest only in actual/, witnesses only in lex/
        actual, via = dotdot_layout(r)
        os.rename(m, os.path.join(actual, "manifest.json"))
        return via
    rej("symlink-dotdot/witnesses-only-in-lexical-dir", p_dd_neg,
        "FS_MISSING")

    def p_dd_neg_decoy(r, m, s):
        # as above, and lex/ also keeps its own valid manifest as a decoy
        actual, via = dotdot_layout(r)
        write_file(os.path.join(actual, "manifest.json"),
                   dump(manifest_obj(pin, s)).encode("ascii"))
        return via
    rej("symlink-dotdot/witnesses-and-decoy-manifest-in-lexical-dir",
        p_dd_neg_decoy, "FS_MISSING")

    def p_dd_neg_bad(r, m, s):
        # good witnesses in lex/, same-size corrupted witnesses in actual/
        actual, via = dotdot_layout(r)
        os.rename(m, os.path.join(actual, "manifest.json"))
        copy_witnesses(actual)
        corrupt_witnesses(actual)
        return via
    rej("symlink-dotdot/good-in-lexical-dir-corrupt-in-real-dir",
        p_dd_neg_bad, "HASH")

    def p_dd_neg_link(r, m, s):
        # the manifest reached through link/.. is itself a symlink
        actual, via = dotdot_layout(r)
        copy_witnesses(actual)
        os.symlink(m, os.path.join(actual, "manifest.json"))
        return via
    rej("symlink-dotdot/manifest-in-real-dir-is-symlink", p_dd_neg_link,
        "FS_SYMLINK")

    def p_dd_pos(r, m, s):
        # manifest (regular file) and witnesses both in actual/, none in lex/
        actual, via = dotdot_layout(r)
        os.rename(m, os.path.join(actual, "manifest.json"))
        os.rename(os.path.join(r, "w"), os.path.join(actual, "w"))
        return via
    acc("symlink-dotdot/manifest-and-witnesses-in-real-dir", p_dd_pos)

    def p_dd_pos_decoy(r, m, s):
        # as above, with corrupted witnesses and a junk manifest left in lex/
        actual, via = dotdot_layout(r)
        os.rename(m, os.path.join(actual, "manifest.json"))
        copy_witnesses(actual)
        corrupt_witnesses(r)
        write_file(m, b"{}")
        return via
    acc("symlink-dotdot/real-dir-good-lexical-dir-corrupt", p_dd_pos_decoy)

    def p_dir_link(r, m, s):
        # the manifest's directory is reached through a symlink, no '..'
        os.symlink(os.path.basename(r), r + "_alias")
        return os.path.join(r + "_alias", "manifest.json")
    acc("manifest-directory-reached-through-symlink", p_dir_link)

    def p_trailing(r, m, s):
        return os.path.join(r, "w") + os.sep
    rej("manifest-path-is-directory-with-trailing-slash", p_trailing,
        "FS_DIR")

    # catalogue tampering end to end
    def c_wave(r, m, s):
        def edit(o):
            o["wave"] = "erdos_1228_w10"
        rewrite_manifest(r, s, edit)
    rej("catalogue/other-wave", c_wave, "PIN")

    def c_drop(r, m, s):
        def edit(o):
            o["witnesses"].pop()
            o["witness_count"] -= 1
        rewrite_manifest(r, s, edit)
    rej("catalogue/witness-dropped-count-adjusted", c_drop, "PIN")

    def c_real_pin_text(r, m, s):
        write_file(m, dump(manifest_obj(PIN)).encode())
    rej("catalogue/manifest-of-another-wave", c_real_pin_text, "PIN")

    def c_dup(r, m, s):
        t = dump(manifest_obj(pin, s))
        write_file(m, t.replace('"wave"', '"wave": "x",\n  "\\u0077ave"',
                                1).encode())
    rej("catalogue/escaped-duplicate-key-on-disk", c_dup, "J_DUP")

    def c_float(r, m, s):
        t = dump(manifest_obj(pin, s))
        write_file(m, t.replace('"witness_count": %d' % len(files),
                                '"witness_count": %d.0' % len(files)).encode())
    rej("catalogue/float-count-on-disk", c_float, "J_FLOAT")

    # reader size boundary
    for lim in (0, 1, 4096, MAX_MANIFEST_BYTES, MAX_WITNESS_BYTES):
        at = os.path.join(tmp, "size_at_%d" % lim)
        over = os.path.join(tmp, "size_over_%d" % lim)
        write_file(at, b"7" * lim)
        write_file(over, b"7" * (lim + 1))

        def at_ok(at=at, lim=lim):
            if len(read_regular(at, lim)) != lim:
                raise Reject("SIZE", "short read")
        suite.accept(g, "fs/reader/exactly-%d" % lim, ("RD", lim, 0), at_ok)
        suite.reject(g, "fs/reader/one-over-%d" % lim, ("RD", lim, 1),
                     lambda over=over, lim=lim: read_regular(over, lim),
                     "TOOBIG")


def self_test():
    suite = Suite()
    validate_pin(PIN)
    b155, b552, b165 = build_bases()
    run_155_controls(suite, b155)
    run_552_controls(suite, b552)
    run_165_controls(suite, b165)
    run_format_controls(suite, b155 + b552 + b165)
    run_path_controls(suite)
    run_manifest_controls(suite, PIN, "real-pin/")
    with tempfile.TemporaryDirectory(prefix="verify_b_selftest_") as tmp:
        run_fs_controls(suite, tmp)
    return suite


def live_controls(suite, results):
    """Negative controls derived in memory from the verified real files."""
    g = "live"
    for ent, data, _info in results:
        prob = ent["problem"]
        tag = "live/" + ent["path"] + "/"
        content_accept(suite, g, tag + "as-read", prob, ent, data)
        for label, bad, code in format_mutants(data)[:8]:
            content_reject(suite, g, tag + label, prob, ent, bad, code)
        rows = [r.split(b" ") for r in data[:-1].split(b"\n")]
        if prob == "155":
            xs = [int(t) for t in rows[1]]
            n = ent["n"]
            k = ent["k"]
            for v in range(xs[-2] + 1, n + 1):
                ys = xs[:-1] + [v]
                if not oracle_sidon(ys):
                    content_reject(suite, g, tag + "collision", prob, ent,
                                   w155(n, k, ys), "SIDON")
                    break
            more = dict(ent)
            more["k"] = k + 1
            more["lower_bound"] = k + 1
            content_reject(suite, g, tag + "claim-k+1", prob, more,
                           w155(n, k + 1, xs), "COUNT")
        elif prob == "552":
            m = ent["vertices"]
            edges = [(int(r[0]), int(r[1])) for r in rows[1:]]
            present = set(edges)
            done = False
            for u in range(m):
                for v in range(u + 1, m):
                    if done or (u, v) in present:
                        continue
                    es = sorted(edges + [(u, v)])
                    if not oracle_c4free(m, es):
                        more = dict(ent)
                        more["edges"] += 1
                        content_reject(
                            suite, g, tag + "added-edge", prob, more,
                            wgraph(ent["star_n"], m, len(es), es), "C4")
                        done = True
            mind = min_degree(m, edges)
            low = m - mind - 1
            if low >= 1:
                more = dict(ent)
                more["star_n"] = low
                more["min_deg_req"] = m - low
                content_reject(suite, g, tag + "smaller-star", prob, more,
                               wgraph(low, m, len(edges), edges), "DEGREE")
        else:
            n = ent["n"]
            edges = [(int(r[0]), int(r[1])) for r in rows[1:]]
            for delta in (-1, 1):
                al = ent["alpha"] + delta
                more = dict(ent)
                more["alpha"] = al
                more["ramsey_k"] = al + 1
                content_reject(suite, g, tag + "alpha%+d" % delta, prob, more,
                               wgraph(n, len(edges), al, edges), "ALPHA")
            adj = oracle_adj(n, edges)
            present = set(edges)
            done = False
            for u in range(n):
                for v in range(u + 1, n):
                    if (not done and (u, v) not in present
                            and adj[u] & adj[v]):
                        es = sorted(edges + [(u, v)])
                        more = dict(ent)
                        more["m"] += 1
                        content_reject(
                            suite, g, tag + "added-edge", prob, more,
                            wgraph(n, len(es), ent["alpha"], es), "TRIANGLE")
                        done = True


def main(argv):
    t0 = time.perf_counter_ns()
    if len(argv) != 2:
        sys.stderr.write("usage: python3 -O verify_b.py manifest.json\n")
        return 2
    if sys.version_info < (3, 10):
        sys.stderr.write("verify_b.py needs Python 3.10 or newer\n")
        return 2
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    out = sys.stdout.write
    out("verify_b.py  Method B (bitmask / shift / include-exclude)\n")

    suite = self_test()
    t1 = time.perf_counter_ns()
    selftest_pos = suite.pos
    selftest_neg = suite.neg
    for group in sorted(suite.by_group):
        p, n = suite.by_group[group]
        out("[self-test] %-10s  %4d positive  %5d negative\n" % (group, p, n))
    out("[self-test] total       %4d positive  %5d negative  "
        "(distinct; %d repeated inputs not counted)  %d ms\n"
        % (selftest_pos, selftest_neg, suite.skipped, (t1 - t0) // 1000000))
    ok = True
    if suite.failures:
        ok = False
    if selftest_neg < MIN_NEGATIVE_CONTROLS:
        suite.failures.append("only %d negative controls" % selftest_neg)
        ok = False
    if selftest_pos < MIN_POSITIVE_CONTROLS:
        suite.failures.append("only %d positive controls" % selftest_pos)
        ok = False
    if not ok:
        for line in suite.failures[:50]:
            sys.stderr.write("SELF-TEST FAILURE: %s\n" % line)
        sys.stderr.write("RESULT: FAIL (self-test, %d failures)\n"
                         % len(suite.failures))
        return 1

    try:
        results = verify_tree(argv[1], PIN)
    except Reject as exc:
        sys.stderr.write("RESULT: FAIL [%s] %s\n" % (exc.code, exc.msg))
        return 1
    for ent, data, info in results:
        out("[witness] OK  #%s  %s  %d bytes  sha256 %s...\n"
            "              %s\n"
            % (ent["problem"], ent["path"], len(data), ent["sha256"][:16],
               info))

    live = Suite()
    live_controls(live, results)
    out("[live]      %4d positive  %5d negative controls on the real "
        "witnesses\n" % (live.pos, live.neg))
    if live.failures:
        for line in live.failures[:50]:
            sys.stderr.write("LIVE CONTROL FAILURE: %s\n" % line)
        sys.stderr.write("RESULT: FAIL (live controls)\n")
        return 1

    t2 = time.perf_counter_ns()
    out("RESULT: PASS  %d/%d witnesses verified; self-test %d negative "
        "rejected, %d positive accepted; live %d negative rejected, "
        "%d positive accepted; %d ms\n"
        % (len(results), PIN["witness_count"], selftest_neg, selftest_pos,
           live.neg, live.pos, (t2 - t0) // 1000000))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
