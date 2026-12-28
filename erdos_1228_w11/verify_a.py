#!/usr/bin/env python3
"""Method A (set / sorted-list) verifier for the erdos_1228_w11 witness bundle.

Usage:  python3 -O verify_a.py [manifest.json]

What a PASS means, for the 15 pinned witness files:
  #142  the k listed integers in [1, N] contain no 3-term arithmetic progression,
        so r_3(N) >= k.
  #272  the t listed subsets of [1, N] have pairwise intersections that are all
        non-empty arithmetic progressions, so the maximum family size is >= t.
        (Sets of size 1 and 2 count as arithmetic progressions.)
  #555  the listed k-colouring of the edges of K_M has no monochromatic C_4,
        so the k-colour Ramsey number R_k(C_4) is >= M + 1.  Every pair of
        vertex-disjoint edges of one colour is tested for the two edges that
        would close it into a 4-cycle; common neighbours are never computed.
It says nothing about whether these bounds are new or optimal.

Design notes:
  * Standard library only, integer arithmetic only, and no assert statements, so
    running under -O removes nothing.  The file audits its own AST on every run.
  * Every file is read once through a directory descriptor with O_NOFOLLOW, and
    all checks run on those bytes, so there is no gap between check and use.
  * Symlinks are refused for the manifest file itself and for every component
    below the manifest's directory.  The directory that holds the manifest is
    chosen by the caller and may be reached through a symlink (as with /tmp on
    macOS).
  * The manifest must be ASCII JSON without a single backslash, so every string
    in it is spelled literally.  Whitespace and key order are free, and the
    controls do not depend on them.
  * Every negative control names the rejection code it expects.  Rejection for
    another reason, or a crash, counts as a failed control.
  * POSIX only (needs O_NOFOLLOW, dir_fd and mkfifo).

Exit status: 0 all checks passed, 1 anything failed, 2 bad command line.
"""

import os
import sys

# Drop the script's own directory from the import path, so that a file such as
# json.py placed next to this script cannot replace a standard library module.
_HERE = os.path.dirname(os.path.realpath(__file__))
sys.path[:] = [p for p in sys.path if p and os.path.realpath(p) != _HERE]

import ast
import errno
import hashlib
import json
import socket
import stat
import tempfile
import time

MAX_MANIFEST_BYTES = 64 * 1024
MAX_WITNESS_BYTES = 64 * 1024
MAX_INT = 10**9
MAX_INT_DIGITS = 18
MIN_NEGATIVE_CONTROLS = 700
MIN_POSITIVE_CONTROLS = 50

WAVE = "erdos_1228_w11"
PROBLEMS = ["142", "272", "555"]

# The pinned catalog: (problem, path, bytes, sha256, first header integer,
# second header integer).  The remaining manifest fields are derived below.
CATALOG_ROWS = (
    ("142", "witnesses/e142_n250_k48.txt", 170,
     "79f5b78ed8fcf7f00e217c238d51c85fb5ae73d0c1a072492d8e45ba702a699d", 250, 48),
    ("142", "witnesses/e142_n300_k56.txt", 202,
     "9e8c5fcfe859e9a6b316a9eda1edbd6131c1ccd91a03ed83bfba61f8e3fc3ab5", 300, 56),
    ("142", "witnesses/e142_n350_k63.txt", 237,
     "235d8baa1cbfcac6e18c1623267be951110e94a2c0c42c702a69ed0e5c38086c", 350, 63),
    ("142", "witnesses/e142_n400_k67.txt", 251,
     "a7976aebbda662d56fee1a67bb0c55ea5af89f71b3a46abf2fd629ea853cc733", 400, 67),
    ("142", "witnesses/e142_n450_k74.txt", 281,
     "fac47e052317de0f3c87c57e767664346f662de9e855243566f0736a8758cbeb", 450, 74),
    ("272", "witnesses/e272_n16_t124.txt", 853,
     "23f714e954b5d5402cc99fb6952f01b3e50e454675d074e94547d450467e6f39", 16, 124),
    ("272", "witnesses/e272_n17_t141.txt", 989,
     "98e8cf8c4655a98c7b3426b8137d457841b178e4c8e9b2749e8e2dff66e1aa73", 17, 141),
    ("272", "witnesses/e272_n18_t158.txt", 1114,
     "08fa724cd9ae2ab9da2394c655967f0c48ef1ce92b5e11ec5a8a203d73dd73f1", 18, 158),
    ("272", "witnesses/e272_n19_t176.txt", 1405,
     "3caceb20614146821f4c4f548d34531c0ff15dda1c7cc900b51fb06d253dd01f", 19, 176),
    ("272", "witnesses/e272_n20_t195.txt", 1564,
     "cd36757b36f492ce3fbfc9ebc6d8d65ace2808a691d8c0793416202b331979ac", 20, 195),
    ("555", "witnesses/e555_k5_v26.txt", 2355,
     "14bcab7c9f5abb248958419983a6be39684dd8773d3133d1dbe684f71ec62791", 5, 26),
    ("555", "witnesses/e555_k6_v36.txt", 4695,
     "8fdecd4925457184e4467efed361d0b3a06916241d70e87e7e257e1b5f9991a0", 6, 36),
    ("555", "witnesses/e555_k7_v50.txt", 9315,
     "d6c747acccc133045d789fac6257c0b2342d34714995defbea3fab7f846d44de", 7, 50),
    ("555", "witnesses/e555_k8_v65.txt", 16005,
     "6d18e82850225b8b5746704f0663418373f0ee1c088da35c69f7152161e28d25", 8, 65),
    ("555", "witnesses/e555_k9_v82.txt", 25763,
     "ce8a2466b5bae8dab6393fad03878192eb0d70887e4b314239ff36b65ea37138", 9, 82),
)

ENTRY_INT_KEYS = {
    "142": ("bytes", "n", "k", "lower_bound"),
    "272": ("bytes", "n", "t", "lower_bound"),
    "555": ("bytes", "colors", "vertices", "edges", "ramsey_lb"),
}
HEADER_KEYS = {"142": ("n", "k"), "272": ("n", "t"), "555": ("colors", "vertices")}
BOUND_KEY = {"142": "lower_bound", "272": "lower_bound", "555": "ramsey_lb"}


class VerifyError(Exception):
    """A rejection, carrying a stable machine-readable code."""

    def __init__(self, code, message):
        super().__init__(code + ": " + message)
        self.code = code


def expected_entry(row):
    """Expand a catalog row into the full manifest entry it must match."""
    problem, path, size, digest, a, b = row
    entry = {"problem": problem, "path": path, "bytes": size, "sha256": digest}
    if problem == "142":
        entry.update(n=a, k=b, lower_bound=b)
    elif problem == "272":
        entry.update(n=a, t=b, lower_bound=b)
    else:
        entry.update(colors=a, vertices=b, edges=b * (b - 1) // 2, ramsey_lb=b + 1)
    return entry


CATALOG = [expected_entry(row) for row in CATALOG_ROWS]


# --------------------------------------------------------------------------
# File access
# --------------------------------------------------------------------------

def check_relative_path(path):
    """Return the components of a safe relative path, or reject it."""
    if type(path) is not str or not path:
        raise VerifyError("E_PATH", "path must be a non-empty string")
    if "\x00" in path:
        raise VerifyError("E_PATH", "null byte in path")
    if "\\" in path:
        raise VerifyError("E_PATH", "backslash in path")
    if any(not 0x21 <= ord(ch) <= 0x7E for ch in path):
        raise VerifyError("E_PATH", "path must be printable ASCII without spaces")
    if path.startswith("/"):
        raise VerifyError("E_PATH", "absolute path")
    parts = path.split("/")
    if any(part in ("", ".", "..") for part in parts):
        raise VerifyError("E_PATH", "empty, '.' or '..' path component")
    return parts


def lstat_at(dir_fd, name):
    try:
        info = os.stat(name, dir_fd=dir_fd, follow_symlinks=False)
    except FileNotFoundError:
        raise VerifyError("E_MISSING", repr(name) + " does not exist") from None
    except OSError as exc:
        raise VerifyError("E_IO", repr(name) + ": " + str(exc)) from None
    if stat.S_ISLNK(info.st_mode):
        raise VerifyError("E_SYMLINK", repr(name) + " is a symlink")
    return info


def open_at(dir_fd, name, flags):
    try:
        return os.open(name, flags | os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
    except OSError as exc:
        code = "E_SYMLINK" if exc.errno == errno.ELOOP else "E_IO"
        raise VerifyError(code, repr(name) + ": " + str(exc)) from None


def open_subdir(dir_fd, name):
    info = lstat_at(dir_fd, name)
    if not stat.S_ISDIR(info.st_mode):
        raise VerifyError("E_NOT_DIRECTORY", repr(name) + " is not a directory")
    return open_at(dir_fd, name, os.O_DIRECTORY)


def read_regular(dir_fd, name, limit):
    """Read one regular file of at most `limit` bytes from an open directory."""
    before = lstat_at(dir_fd, name)
    if not stat.S_ISREG(before.st_mode):
        raise VerifyError("E_NOT_REGULAR", repr(name) + " is not a regular file")
    # O_NONBLOCK: never hang if the file is swapped for a FIFO after the lstat.
    fd = open_at(dir_fd, name, os.O_NONBLOCK)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise VerifyError("E_NOT_REGULAR", repr(name) + " is not a regular file")
        if (info.st_dev, info.st_ino) != (before.st_dev, before.st_ino):
            raise VerifyError("E_IO", repr(name) + " was replaced while being opened")
        if info.st_size > limit:
            raise VerifyError("E_SIZE", repr(name) + " exceeds " + str(limit) + " bytes")
        chunks = []
        total = 0
        while total <= limit:
            chunk = os.read(fd, limit + 1 - total)
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except OSError as exc:
        raise VerifyError("E_IO", repr(name) + ": " + str(exc)) from None
    finally:
        os.close(fd)
    if total > limit:
        raise VerifyError("E_SIZE", repr(name) + " exceeds " + str(limit) + " bytes")
    return b"".join(chunks)


def read_witness(root_fd, path):
    """Read a witness, refusing a symlink at every component below the root."""
    parts = check_relative_path(path)
    fd = os.dup(root_fd)
    try:
        for part in parts[:-1]:
            child = open_subdir(fd, part)
            os.close(fd)
            fd = child
        return read_regular(fd, parts[-1], MAX_WITNESS_BYTES)
    finally:
        os.close(fd)


def check_digest(entry, data):
    if len(data) != entry["bytes"]:
        raise VerifyError(
            "E_BYTES",
            entry["path"] + ": " + str(len(data)) + " bytes, manifest says " + str(entry["bytes"]),
        )
    if hashlib.sha256(data).hexdigest() != entry["sha256"]:
        raise VerifyError("E_SHA256", entry["path"] + ": SHA-256 mismatch")


# --------------------------------------------------------------------------
# Manifest
# --------------------------------------------------------------------------

def _object_without_duplicates(pairs):
    # parse_manifest has refused every escape, so equal keys have equal spellings.
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerifyError("E_DUPKEY", "duplicate JSON key " + ascii(key))
        result[key] = value
    return result


def _manifest_int(text):
    if text.startswith("-"):
        raise VerifyError("E_NUMBER", "negative integer in manifest")
    if len(text) > MAX_INT_DIGITS or int(text) > MAX_INT:
        raise VerifyError("E_NUMBER", "oversized integer in manifest")
    return int(text)


def _reject_number(text):
    raise VerifyError("E_NUMBER", "non-integer number in manifest: " + text[:32])


def _require_keys(obj, keys, what):
    if type(obj) is not dict:
        raise VerifyError("E_SCHEMA", what + " must be an object")
    if set(obj) != set(keys):
        raise VerifyError("E_SCHEMA", what + " has missing or unknown keys")


def _require_type(value, wanted, what):
    # Exact type comparison: bool is a subclass of int and must not pass as one.
    if type(value) is not wanted:
        raise VerifyError("E_SCHEMA", what + " must have type " + wanted.__name__)


def parse_manifest(raw):
    """Parse manifest bytes and require an exact match with the pinned catalog."""
    if len(raw) > MAX_MANIFEST_BYTES:
        raise VerifyError("E_SIZE", "manifest exceeds " + str(MAX_MANIFEST_BYTES) + " bytes")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise VerifyError("E_JSON", "manifest is not ASCII") from None
    # In JSON a backslash can only start an escape sequence inside a string, so
    # refusing the byte refuses every escape, whether valid or malformed.
    if "\\" in text:
        raise VerifyError("E_ESCAPE", "backslash escape in manifest")
    try:
        doc = json.loads(
            text,
            object_pairs_hook=_object_without_duplicates,
            parse_int=_manifest_int,
            parse_float=_reject_number,
            parse_constant=_reject_number,
        )
    except (ValueError, RecursionError) as exc:
        raise VerifyError("E_JSON", "invalid JSON: " + type(exc).__name__) from None

    _require_keys(doc, ("wave", "problems", "witness_count", "witnesses"), "manifest")
    _require_type(doc["wave"], str, "wave")
    _require_type(doc["problems"], list, "problems")
    for problem in doc["problems"]:
        _require_type(problem, str, "problem id")
    _require_type(doc["witness_count"], int, "witness_count")
    _require_type(doc["witnesses"], list, "witnesses")

    for index, entry in enumerate(doc["witnesses"]):
        what = "witness " + str(index)
        _require_type(entry, dict, what)
        problem = entry.get("problem")
        if type(problem) is not str or problem not in ENTRY_INT_KEYS:
            raise VerifyError("E_SCHEMA", what + " has an unknown problem id")
        int_keys = ENTRY_INT_KEYS[problem]
        _require_keys(entry, ("problem", "path", "sha256") + int_keys, what)
        for key in int_keys:
            _require_type(entry[key], int, what + " " + key)
        _require_type(entry["sha256"], str, what + " sha256")
        check_relative_path(entry["path"])

    if doc["wave"] != WAVE or doc["problems"] != PROBLEMS:
        raise VerifyError("E_CATALOG", "wave or problem list differs from the pinned catalog")
    if len(doc["witnesses"]) != len(CATALOG) or doc["witness_count"] != len(CATALOG):
        raise VerifyError("E_CATALOG", "witness count differs from the pinned catalog")
    for index, (entry, pinned) in enumerate(zip(doc["witnesses"], CATALOG)):
        if entry != pinned:
            raise VerifyError("E_CATALOG", "witness " + str(index) + " differs from the pinned catalog")
    return doc["witnesses"]


def load_bundle(manifest_path):
    """Read and authenticate the manifest and all witnesses.

    Returns (manifest bytes, entries, witness bytes in catalog order).
    """
    if not manifest_path or "\x00" in manifest_path:
        raise VerifyError("E_PATH", "empty manifest path or null byte in it")
    directory, name = os.path.split(manifest_path)
    if name in ("", ".", ".."):
        raise VerifyError("E_PATH", "manifest path does not name a file")
    try:
        root_fd = os.open(directory or ".", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    except OSError as exc:
        raise VerifyError("E_IO", "manifest directory: " + str(exc)) from None
    try:
        raw = read_regular(root_fd, name, MAX_MANIFEST_BYTES)
        entries = parse_manifest(raw)
        blobs = []
        for entry in entries:
            data = read_witness(root_fd, entry["path"])
            check_digest(entry, data)
            blobs.append(data)
    finally:
        os.close(root_fd)
    return raw, entries, blobs


# --------------------------------------------------------------------------
# Canonical witness text
# --------------------------------------------------------------------------

def parse_canonical(data):
    """Return (raw lines, integer rows) or reject any non-canonical byte.

    Canonical text is one or more lines, each ending in a single LF and holding
    decimal integers separated by single spaces.
    """
    if not data:
        raise VerifyError("E_EMPTY", "empty witness")
    if len(data) > MAX_WITNESS_BYTES:
        raise VerifyError("E_SIZE", "witness exceeds " + str(MAX_WITNESS_BYTES) + " bytes")
    illegal = data.translate(None, b"0123456789 \n")
    if b"\r" in illegal:
        raise VerifyError("E_CR", "carriage return")
    if b"\t" in illegal:
        raise VerifyError("E_TAB", "tab")
    if b"+" in illegal or b"-" in illegal:
        raise VerifyError("E_SIGN", "signed integer")
    if illegal:
        raise VerifyError("E_CHAR", "illegal byte " + hex(illegal[0]))
    if not data.endswith(b"\n"):
        raise VerifyError("E_NEWLINE", "missing final newline")
    lines = data[:-1].split(b"\n")
    rows = []
    for number, line in enumerate(lines, 1):
        where = "line " + str(number)
        if not line:
            raise VerifyError("E_BLANK", where + " is blank")
        row = []
        for token in line.split(b" "):
            if not token:
                raise VerifyError("E_SPACE", where + " has a leading, trailing or repeated space")
            if len(token) > 1 and token.startswith(b"0"):
                raise VerifyError("E_LEADING_ZERO", where + " has a leading zero")
            if len(token) > MAX_INT_DIGITS or int(token) > MAX_INT:
                raise VerifyError("E_OVERSIZED", where + " has an oversized integer")
            row.append(int(token))
        rows.append(row)
    return lines, rows


def check_shape(rows, header, body_lines):
    """The first line must equal the declared header; the line count is exact."""
    if rows[0] != list(header):
        raise VerifyError("E_HEADER", "header is " + str(rows[0][:4]) + ", expected " + str(list(header)))
    if len(rows) != body_lines + 1:
        raise VerifyError("E_LINE_COUNT", str(len(rows)) + " lines, expected " + str(body_lines + 1))


def check_increasing(row, top, where):
    if any(not 1 <= x <= top for x in row):
        raise VerifyError("E_RANGE", where + " has an element outside [1, " + str(top) + "]")
    if any(x >= y for x, y in zip(row, row[1:])):
        raise VerifyError("E_NOT_INCREASING", where + " is not strictly increasing")


# --------------------------------------------------------------------------
# Method A: the mathematics.  Each function returns the lower bound it proves.
# --------------------------------------------------------------------------

def find_ap_by_extension(values, members):
    """Look for i < j whose next term 2*S[j] - S[i] is also in S."""
    for j, middle in enumerate(values):
        for first in values[:j]:
            if 2 * middle - first in members:
                return first, middle, 2 * middle - first
    return None


def find_ap_by_midpoint(values, members):
    """Look for a < c whose exact integer midpoint is in S."""
    for j, last in enumerate(values):
        for first in values[:j]:
            total = first + last
            if total % 2 == 0 and total // 2 in members:
                return first, total // 2, last
    return None


def verify_142(data, n, k):
    if n < 1 or k < 1:
        raise VerifyError("E_HEADER", "N and k must be positive")
    _, rows = parse_canonical(data)
    check_shape(rows, (n, k), 1)
    values = rows[1]
    if len(values) != k:
        raise VerifyError("E_COUNT", str(len(values)) + " elements, expected " + str(k))
    check_increasing(values, n, "line 2")
    members = set(values)
    by_extension = find_ap_by_extension(values, members)
    by_midpoint = find_ap_by_midpoint(values, members)
    if (by_extension is None) != (by_midpoint is None):
        raise VerifyError("E_INTERNAL", "the two progression searches disagree")
    if by_extension is not None:
        raise VerifyError("E_AP3", "3-term progression " + str(by_extension))
    return k


def intersect_sorted(left, right):
    """Intersection of two strictly increasing lists, by merging."""
    common = []
    i = j = 0
    while i < len(left) and j < len(right):
        x, y = left[i], right[j]
        if x == y:
            common.append(x)
            i += 1
            j += 1
        elif x < y:
            i += 1
        else:
            j += 1
    return common


def is_progression(values):
    """True if a strictly increasing list has constant consecutive difference."""
    if len(values) <= 2:
        return True
    step = values[1] - values[0]
    return all(y - x == step for x, y in zip(values, values[1:]))


def verify_272(data, n, t):
    if n < 1 or t < 1:
        raise VerifyError("E_HEADER", "N and t must be positive")
    lines, rows = parse_canonical(data)
    check_shape(rows, (n, t), t)
    subsets = rows[1:]
    seen = set()
    for number, subset in enumerate(subsets, 2):
        check_increasing(subset, n, "line " + str(number))
        if tuple(subset) in seen:
            raise VerifyError("E_DUPLICATE", "line " + str(number) + " repeats a subset")
        seen.add(tuple(subset))
    for number in range(2, len(lines)):
        if lines[number - 1] >= lines[number]:
            raise VerifyError("E_ORDER", "line " + str(number + 1) + " is out of ASCII order")
    for i in range(t):
        left = subsets[i]
        for j in range(i + 1, t):
            common = intersect_sorted(left, subsets[j])
            if not common:
                raise VerifyError("E_DISJOINT", "subsets " + str(i) + " and " + str(j) + " are disjoint")
            if not is_progression(common):
                raise VerifyError(
                    "E_NOT_AP", "subsets " + str(i) + " and " + str(j) + " meet in " + str(common)
                )
    return t


def find_c4_by_edge_pairs(m, class_edges):
    """Look for a 4-cycle by testing every pair of vertex-disjoint edges.

    A 4-cycle has two opposite pairs of edges.  So the class holds a 4-cycle
    exactly when it has disjoint edges ab and pq for which ap and bq, or aq and
    bp, are edges of the class too.  All four edges are looked up directly.
    """
    # is_edge[x][y] is 1 exactly when xy is an edge of the class, in either order.
    is_edge = [bytearray(m) for _ in range(m)]
    for u, v in class_edges:
        is_edge[u][v] = is_edge[v][u] = 1
    for i, (a, b) in enumerate(class_edges):
        from_a, from_b = is_edge[a], is_edge[b]
        for p, q in class_edges[i + 1:]:
            if (from_a[p] and from_b[q]) or (from_a[q] and from_b[p]):
                # Two edges with a common vertex are not opposite edges of a cycle.
                # This test comes second only because it rarely has to run.
                if a != p and a != q and b != p and b != q:
                    return (a, b, q, p) if from_a[p] and from_b[q] else (a, b, p, q)
    return None


def verify_555(data, k, m):
    if k < 1 or m < 2:
        raise VerifyError("E_HEADER", "need k >= 1 and M >= 2")
    _, rows = parse_canonical(data)
    edges = m * (m - 1) // 2
    check_shape(rows, (k, m), edges)
    wanted = ((u, v) for u in range(m) for v in range(u + 1, m))
    classes = [[] for _ in range(k)]
    seen = set()
    for number, (row, edge) in enumerate(zip(rows[1:], wanted), 2):
        where = "line " + str(number)
        if len(row) != 3:
            raise VerifyError("E_COUNT", where + " must hold exactly 'u v c'")
        u, v, colour = row
        if not 0 <= u < v < m:
            raise VerifyError("E_RANGE", where + " violates 0 <= u < v < M")
        if not 0 <= colour < k:
            raise VerifyError("E_COLOUR", where + " has a colour outside [0, k)")
        if (u, v) in seen:
            raise VerifyError("E_DUPLICATE", where + " repeats an edge")
        if (u, v) != edge:
            raise VerifyError("E_ORDER", where + " is out of lexicographic order")
        seen.add((u, v))
        classes[colour].append((u, v))
    if len(seen) != edges or sum(len(class_edges) for class_edges in classes) != edges:
        raise VerifyError("E_INTERNAL", "edges are not covered exactly once")
    for colour, class_edges in enumerate(classes):
        cycle = find_c4_by_edge_pairs(m, class_edges)
        if cycle is not None:
            raise VerifyError("E_C4", "colour " + str(colour) + ": 4-cycle " + str(cycle))
    return m + 1


VERIFIERS = {"142": verify_142, "272": verify_272, "555": verify_555}


def verify_entry(entry, data):
    """Check one authenticated witness and that it proves the declared bound."""
    problem = entry["problem"]
    a, b = (entry[key] for key in HEADER_KEYS[problem])
    bound = VERIFIERS[problem](data, a, b)
    if bound != entry[BOUND_KEY[problem]]:
        raise VerifyError("E_BOUND", entry["path"] + " proves " + str(bound) + ", not the declared bound")
    return bound


# --------------------------------------------------------------------------
# Control bookkeeping
# --------------------------------------------------------------------------

class Controls:
    """Runs controls, requiring each to be distinct from all earlier ones."""

    def __init__(self):
        self.negative = {}
        self.positive = {}
        self.failures = []
        self.skipped = []
        self._keys = set()

    def _register(self, name, key):
        digest = hashlib.sha256(repr(key).encode("utf-8", "backslashreplace")).digest()
        if digest in self._keys:
            self.failures.append(name + ": repeats an earlier control")
            return False
        self._keys.add(digest)
        return True

    def reject(self, group, name, code, key, func, *args):
        """The call must raise VerifyError with exactly this code."""
        name = group + " / " + name
        if not self._register(name, key):
            return
        try:
            func(*args)
        except VerifyError as exc:
            if exc.code == code:
                self.negative[group] = self.negative.get(group, 0) + 1
            else:
                self.failures.append(name + ": expected " + code + ", got " + str(exc))
        except Exception as exc:  # a crash is not a clean rejection
            self.failures.append(name + ": crashed with " + repr(exc))
        else:
            self.failures.append(name + ": accepted, expected " + code)

    def accept(self, group, name, key, func, *args):
        """The call must return without raising."""
        name = group + " / " + name
        if not self._register(name, key):
            return
        try:
            func(*args)
        except Exception as exc:
            self.failures.append(name + ": rejected with " + repr(exc))
        else:
            self.positive[group] = self.positive.get(group, 0) + 1

    def reject_witness(self, group, name, code, problem, data, a, b):
        self.reject(group, name, code, (problem, a, b, data), VERIFIERS[problem], data, a, b)

    def accept_witness(self, group, name, problem, data, a, b):
        self.accept(group, name, (problem, a, b, data), VERIFIERS[problem], data, a, b)

    def reject_manifest(self, name, code, raw):
        self.reject("manifest tampering", name, code, ("manifest", raw), parse_manifest, raw)


def encode(rows):
    return b"".join(b" ".join(b"%d" % x for x in row) + b"\n" for row in rows)


def encode_142(n, values):
    return encode([[n, len(values)], values])


def encode_272(n, subsets):
    body = sorted(encode([sorted(s)])[:-1] for s in subsets)
    return b"\n".join([b"%d %d" % (n, len(body))] + body) + b"\n"


def encode_555(k, m, colour):
    return encode([[k, m]] + [[u, v, colour(u, v)] for u in range(m) for v in range(u + 1, m)])


def rows_of(data):
    return [[int(x) for x in line.split()] for line in data.splitlines()]


def spread(items, count):
    """At most `count` items, evenly spaced through the sequence."""
    if len(items) <= count:
        return list(items)
    return [items[i * len(items) // count] for i in range(count)]


# --------------------------------------------------------------------------
# Negative controls
# --------------------------------------------------------------------------

def format_controls(ctl, entry, data):
    """Byte-level damage to a live witness that leaves its header parameters alone."""
    problem = entry["problem"]
    a, b = (entry[key] for key in HEADER_KEYS[problem])
    head, body = data.split(b"\n", 1)
    first, second = head.split(b" ")
    stem = data[:-1]
    before_last, last = stem.rsplit(b" ", 1)
    huge = b"9" * 19
    cases = (
        ("CRLF everywhere", "E_CR", data.replace(b"\n", b"\r\n")),
        ("CRLF on header", "E_CR", head + b"\r\n" + body),
        ("CRLF on last line", "E_CR", stem + b"\r\n"),
        ("CR-only line ends", "E_CR", data.replace(b"\n", b"\r")),
        ("tab in header", "E_TAB", first + b"\t" + second + b"\n" + body),
        ("tab in last line", "E_TAB", before_last + b"\t" + last + b"\n"),
        ("trailing tab", "E_TAB", stem + b"\t\n"),
        ("leading zero, first header integer", "E_LEADING_ZERO", b"0" + data),
        ("leading zero, second header integer", "E_LEADING_ZERO", first + b" 0" + second + b"\n" + body),
        ("leading zero, last integer", "E_LEADING_ZERO", before_last + b" 0" + last + b"\n"),
        ("double zero", "E_LEADING_ZERO", before_last + b" 00\n"),
        ("plus sign in header", "E_SIGN", b"+" + data),
        ("plus sign on last integer", "E_SIGN", before_last + b" +" + last + b"\n"),
        ("minus sign on last integer", "E_SIGN", before_last + b" -" + last + b"\n"),
        ("trailing space on header", "E_SPACE", head + b" \n" + body),
        ("trailing space on last line", "E_SPACE", stem + b" \n"),
        ("leading space", "E_SPACE", b" " + data),
        ("double space in header", "E_SPACE", first + b"  " + second + b"\n" + body),
        ("double space in last line", "E_SPACE", before_last + b"  " + last + b"\n"),
        ("missing final newline", "E_NEWLINE", stem),
        ("extra final newline", "E_BLANK", data + b"\n"),
        ("blank first line", "E_BLANK", b"\n" + data),
        ("blank line after header", "E_BLANK", head + b"\n\n" + body),
        ("UTF-8 byte order mark", "E_CHAR", b"\xef\xbb\xbf" + data),
        ("null byte", "E_CHAR", stem + b"\x00\n"),
        ("vertical tab", "E_CHAR", first + b"\x0b" + second + b"\n" + body),
        ("non-breaking space", "E_CHAR", first + b"\xc2\xa0" + second + b"\n" + body),
        ("Arabic-Indic digit", "E_CHAR", before_last + b" " + "\u0661".encode() + b"\n"),
        ("comment line", "E_CHAR", b"# note\n" + data),
        ("digit separator", "E_CHAR", before_last + b" 1_0\n"),
        ("hexadecimal integer", "E_CHAR", before_last + b" 0x1\n"),
        ("decimal point", "E_CHAR", before_last + b" " + last + b".0\n"),
        ("integer 10**9 + 1", "E_OVERSIZED", before_last + b" 1000000001\n"),
        ("19-digit integer", "E_OVERSIZED", before_last + b" " + huge + b"\n"),
        ("header 1 too large in first integer", "E_HEADER", b"%d %d\n" % (a + 1, b) + body),
        ("header 1 too large in second integer", "E_HEADER", b"%d %d\n" % (a, b + 1) + body),
        ("header integers swapped", "E_HEADER", second + b" " + first + b"\n" + body),
        ("header has a third integer", "E_HEADER", head + b" 1\n" + body),
        ("header has one integer", "E_HEADER", first + b"\n" + body),
        ("header missing", "E_HEADER", body),
        ("header repeated", "E_LINE_COUNT", head + b"\n" + data),
        ("extra last line", "E_LINE_COUNT", data + b"1 2 3\n"),
        ("only the header", "E_LINE_COUNT", head + b"\n"),
        ("padded to 64 KiB + 1", "E_SIZE", data + b"1\n" * MAX_WITNESS_BYTES),
    )
    for name, code, bad in cases:
        if name.startswith("padded"):
            bad = bad[: MAX_WITNESS_BYTES + 1]
        ctl.reject_witness("format, live witness", entry["path"] + ": " + name, code, problem, bad, a, b)


def math_controls_142(ctl, entry, data):
    group = "#142 mathematics, live witness"
    n, k, path = entry["n"], entry["k"], entry["path"]
    values = rows_of(data)[1]

    def completes_progression(x):
        return any(2 * y - x in values or 2 * x - y in values
                   or ((x + y) % 2 == 0 and (x + y) // 2 in values) for y in values)

    outside = [x for x in range(1, n + 1) if x not in values and completes_progression(x)]
    for x in spread(outside, 16):
        bad = encode_142(n, sorted(values + [x]))
        ctl.reject_witness(group, path + ": add " + str(x), "E_AP3", "142", bad, n, k + 1)
    for name, code, changed, size in (
        ("first two swapped", "E_NOT_INCREASING", [values[1], values[0]] + values[2:], k),
        ("reversed", "E_NOT_INCREASING", values[::-1], k),
        ("repeated element", "E_NOT_INCREASING", values[:5] + [values[4]] + values[5:], k + 1),
        ("element 0", "E_RANGE", [0] + values[1:], k),
        ("element N + 1", "E_RANGE", values[:-1] + [n + 1], k),
        ("one element missing", "E_COUNT", values[:-1], k),
        ("one element too many", "E_COUNT", values + [n + 1], k),
    ):
        bad = encode([[n, size], changed])
        ctl.reject_witness(group, path + ": " + name, code, "142", bad, n, size)


def math_controls_272(ctl, entry, data):
    group = "#272 mathematics, live witness"
    n, t, path = entry["n"], entry["t"], entry["path"]
    subsets = rows_of(data)[1:]
    centre = set(subsets[0]).intersection(*subsets[1:])
    if not centre:
        ctl.failures.append(path + ": no common element, so these controls need another design")
        return

    # {x} misses every subset without x.  It meets the others in {x}, a progression.
    singles = [x for x in range(1, n + 1) if x not in centre]
    for x in spread(singles, 8):
        bad = encode_272(n, subsets + [[x]])
        ctl.reject_witness(group, path + ": add {" + str(x) + "}", "E_DISJOINT", "272", bad, n, t + 1)

    # A proper superset of a non-progression A in the family meets A in A itself.
    # It contains the common element, so no pair is disjoint.
    supersets = [
        sorted(s + [x]) for s in subsets if len(s) >= 3 and s[1] - s[0] != s[2] - s[1]
        for x in range(1, n + 1) if x not in s
    ]
    unique = sorted(set(map(tuple, supersets)))
    for extra in spread(unique, 12) + [tuple(range(1, n + 1))]:
        bad = encode_272(n, subsets + [list(extra)])
        ctl.reject_witness(group, path + ": add " + str(extra), "E_NOT_AP", "272", bad, n, t + 1)

    rows = [[n, t]] + subsets
    for i in spread(range(1, t), 4):
        doubled = [[n, t + 1]] + rows[1 : i + 1] + rows[i:]
        ctl.reject_witness(group, path + ": subset repeated at line " + str(i + 1),
                           "E_DUPLICATE", "272", encode(doubled), n, t + 1)
        replaced = rows[:i + 1] + [rows[i]] + rows[i + 2:]
        ctl.reject_witness(group, path + ": subset overwritten after line " + str(i + 1),
                           "E_DUPLICATE", "272", encode(replaced), n, t)
        swapped = rows[:i] + [rows[i + 1], rows[i]] + rows[i + 2:]
        ctl.reject_witness(group, path + ": lines swapped at " + str(i + 1),
                           "E_ORDER", "272", encode(swapped), n, t)
    ctl.reject_witness(group, path + ": subsets in reverse order",
                       "E_ORDER", "272", encode([[n, t]] + subsets[::-1]), n, t)
    ctl.reject_witness(group, path + ": one subset missing",
                       "E_LINE_COUNT", "272", encode(rows[:-1]), n, t)
    for name, code, first in (
        ("elements swapped", "E_NOT_INCREASING", [subsets[0][1], subsets[0][0]] + subsets[0][2:]),
        ("element repeated", "E_NOT_INCREASING", [subsets[0][0]] + subsets[0]),
        ("element 0", "E_RANGE", [0] + subsets[0]),
        ("element N + 1", "E_RANGE", subsets[0] + [n + 1]),
    ):
        ctl.reject_witness(group, path + ": " + name, code, "272",
                           encode([[n, t], first] + subsets[1:]), n, t)


def math_controls_555(ctl, entry, data):
    group = "#555 mathematics, live witness"
    k, m, path = entry["colors"], entry["vertices"], entry["path"]
    rows = rows_of(data)
    colour_of = {}
    for u, v, c in rows[1:]:
        colour_of[u, v] = colour_of[v, u] = c

    def closes_cycle(u, v, c):
        """Is there a path u - x - y - v entirely in colour c?"""
        near_u = [x for x in range(m) if x not in (u, v) and colour_of[u, x] == c]
        near_v = [y for y in range(m) if y not in (u, v) and colour_of[v, y] == c]
        return any(x != y and colour_of[x, y] == c for x in near_u for y in near_v)

    for i in spread(range(1, len(rows)), 24):
        u, v, old = rows[i]
        for step in range(1, k):
            new = (old + step) % k
            if closes_cycle(u, v, new):
                bad = encode(rows[:i] + [[u, v, new]] + rows[i + 1:])
                ctl.reject_witness(group, path + ": edge " + str((u, v)) + " recoloured " + str(new),
                                   "E_C4", "555", bad, k, m)
                break
    for i in spread(range(1, len(rows) - 1), 4):
        u, v, c = rows[i]
        for name, code, changed in (
            ("missing edge", "E_LINE_COUNT", rows[:i] + rows[i + 1:]),
            ("edge listed twice", "E_LINE_COUNT", rows[:i] + [rows[i]] + rows[i:]),
            ("edge overwritten by its predecessor", "E_DUPLICATE", rows[:i + 1] + [rows[i]] + rows[i + 2:]),
            ("edges out of order", "E_ORDER", rows[:i] + [rows[i + 1], rows[i]] + rows[i + 2:]),
            ("colour equal to k", "E_COLOUR", rows[:i] + [[u, v, k]] + rows[i + 1:]),
            ("endpoints reversed", "E_RANGE", rows[:i] + [[v, u, c]] + rows[i + 1:]),
            ("self-loop", "E_RANGE", rows[:i] + [[u, u, c]] + rows[i + 1:]),
            ("vertex equal to M", "E_RANGE", rows[:i] + [[u, m, c]] + rows[i + 1:]),
            ("colour missing", "E_COUNT", rows[:i] + [[u, v]] + rows[i + 1:]),
            ("fourth integer on a line", "E_COUNT", rows[:i] + [[u, v, c, 0]] + rows[i + 1:]),
        ):
            ctl.reject_witness(group, path + ": " + name + ", line " + str(i + 1),
                               code, "555", encode(changed), k, m)
    ctl.reject_witness(group, path + ": all edges one colour", "E_C4", "555",
                       encode_555(k, m, lambda u, v: 0), k, m)


def small_negative_controls(ctl):
    group = "small hand-made witness"
    for n in (3, 5, 7, 9):
        for d in range(1, (n - 1) // 2 + 1):
            triple = [n - 2 * d, n - d, n]
            ctl.reject_witness(group, "#142 progression " + str(triple), "E_AP3", "142",
                               encode_142(n, triple), n, 3)
    for text, a, b, code in (
        (b"", 5, 4, "E_EMPTY"),
        (b"\n", 5, 4, "E_BLANK"),
        (b"5 4\n1 2 4 5\n1\n", 5, 4, "E_LINE_COUNT"),
        (b"5 4\n1 2\n4 5\n", 5, 4, "E_LINE_COUNT"),
        (b"5 0\n1\n", 5, 0, "E_HEADER"),
        (b"0 1\n1\n", 0, 1, "E_HEADER"),
        (b"9 5\n1 2 4 5 9\n", 9, 5, "E_AP3"),
        (b"9 6\n1 2 4 6 8 9\n", 9, 6, "E_AP3"),
    ):
        ctl.reject_witness(group, "#142 " + repr(text), code, "142", text, a, b)
    for text, a, b, code in (
        (b"", 2, 2, "E_EMPTY"),
        (b"2 2\n1\n2\n", 2, 2, "E_DISJOINT"),
        (b"4 2\n1 2\n3 4\n", 4, 2, "E_DISJOINT"),
        (b"3 3\n1 2\n1 3\n2 3\n1 2 3\n", 3, 3, "E_LINE_COUNT"),
        (b"3 3\n1 2\n1 3\n2\n", 3, 3, "E_DISJOINT"),
        (b"4 2\n1 2 3 4\n1 2 4\n", 4, 2, "E_NOT_AP"),
        (b"4 2\n1 2 3 4\n1 3 4\n", 4, 2, "E_NOT_AP"),
        (b"5 2\n1 2 3 4 5\n1 2 4 5\n", 5, 2, "E_NOT_AP"),
        (b"6 2\n1 2 3 4 6\n1 2 3 5 6\n", 6, 2, "E_NOT_AP"),
        (b"3 2\n1 2\n1 2\n", 3, 2, "E_DUPLICATE"),
        (b"3 2\n1 3\n1 2\n", 3, 2, "E_ORDER"),
        (b"10 2\n2 10\n10\n", 10, 2, "E_ORDER"),
        (b"3 2\n1 2\n1 4\n", 3, 2, "E_RANGE"),
        (b"3 2\n1 2\n\n", 3, 2, "E_BLANK"),
        (b"3 0\n", 3, 0, "E_HEADER"),
    ):
        ctl.reject_witness(group, "#272 " + repr(text), code, "272", text, a, b)
    # The three 4-cycles on K_4, each as colour 0 and as colour 1.
    for missing in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for cycle_colour in (0, 1):
            bad = encode_555(2, 4, lambda u, v: 1 - cycle_colour if (u, v) in missing else cycle_colour)
            ctl.reject_witness(group, "#555 4-cycle avoiding " + str(missing) + " in colour "
                               + str(cycle_colour), "E_C4", "555", bad, 2, 4)
    for m in range(4, 9):
        ctl.reject_witness(group, "#555 one-coloured K_" + str(m), "E_C4", "555",
                           encode_555(1, m, lambda u, v: 0), 1, m)
    for text, a, b, code in (
        (b"", 1, 2, "E_EMPTY"),
        (b"1 2\n", 1, 2, "E_LINE_COUNT"),
        (b"1 2\n0 1 1\n", 1, 2, "E_COLOUR"),
        (b"1 3\n0 1 0\n1 2 0\n0 2 0\n", 1, 3, "E_ORDER"),
        (b"1 3\n0 1 0\n0 1 0\n1 2 0\n", 1, 3, "E_DUPLICATE"),
        (b"1 3\n0 1 0\n0 2 0\n2 1 0\n", 1, 3, "E_RANGE"),
        (b"1 1\n", 1, 1, "E_HEADER"),
        (b"0 2\n0 1 0\n", 0, 2, "E_HEADER"),
    ):
        ctl.reject_witness(group, "#555 " + repr(text), code, "555", text, a, b)


BAD_PATHS = (
    "", ".", "..", "/", "/etc/hosts", "//witnesses/a.txt", "../witnesses/a.txt",
    "witnesses/../witnesses/a.txt", "witnesses/..", "./witnesses/a.txt",
    "witnesses/./a.txt", "witnesses//a.txt", "witnesses/", "witnesses\\a.txt",
    "..\\a.txt", "C:\\a.txt", "witnesses/a.txt\x00", "\x00", "witnesses\x00/a.txt",
    "witnesses/a.txt\n", "witnesses/a b.txt", "witnesses/\u00e9.txt", "witnesses/\ud800.txt",
)


def fresh():
    """A new copy of the one valid manifest document, built from the catalog.

    Manifest controls start here and not from the text of the file under test, so
    its whitespace and key order cannot change, void or duplicate a control.
    """
    return {"wave": WAVE, "problems": list(PROBLEMS), "witness_count": len(CATALOG),
            "witnesses": [dict(entry) for entry in CATALOG]}


def dump(doc):
    return json.dumps(doc, indent=2).encode("ascii") + b"\n"


def escape_all(text):
    return "".join("\\u%04x" % ord(ch) for ch in text)


def escape_controls(ctl):
    """Backslash escapes in the manifest, most of them perfectly valid JSON."""
    def respelled(name, old, new, place=None):
        """Respell one string token without changing the document it decodes to."""
        doc = fresh()
        if place is None:
            text = dump(doc).decode("ascii").replace(old, new, 1)
        else:
            index, key = place
            doc["witnesses"][index][key] = "@TOKEN@"
            text = dump(doc).decode("ascii").replace('"@TOKEN@"', new)
        # The escape must be the only thing wrong with the text.
        if "\\" not in text or json.loads(text) != fresh():
            ctl.failures.append("manifest tampering / " + name + ": not an equivalent spelling")
            return
        ctl.reject_manifest(name, "E_ESCAPE", text.encode("ascii"))

    for index, pinned in enumerate(CATALOG):
        path, digest, problem = pinned["path"], pinned["sha256"], pinned["problem"]
        for name, key, token in (
            ("path with escaped first letter", "path", escape_all(path[0]) + path[1:]),
            ("path with escaped slash", "path", path.replace("/", "\\/")),
            ("path with \\u002f for the slash", "path", path.replace("/", "\\u002f")),
            ("path with \\u002F for the slash", "path", path.replace("/", "\\u002F")),
            ("path escaped throughout", "path", escape_all(path)),
            ("SHA-256 with escaped last digit", "sha256", digest[:-1] + escape_all(digest[-1])),
            ("SHA-256 escaped throughout", "sha256", escape_all(digest)),
            ("problem id with escaped first digit", "problem", escape_all(problem[0]) + problem[1:]),
        ):
            respelled(path + ": " + name, None, '"' + token + '"', (index, key))
    for key in ("wave", "problems", "witness_count", "witnesses", "problem", "path", "bytes",
                "sha256", "n", "k", "t", "lower_bound", "colors", "vertices", "edges", "ramsey_lb"):
        respelled("escaped first letter of key " + key, '"' + key + '"',
                  '"' + escape_all(key[0]) + key[1:] + '"')
    respelled("escaped last letter of wave", WAVE, WAVE[:-1] + escape_all(WAVE[-1]))
    respelled("wave escaped throughout", WAVE, escape_all(WAVE))

    # Every escape in the JSON grammar, then malformed ones, inside one string.
    for escape, valid in (
        ('\\"', True), ("\\\\", True), ("\\/", True), ("\\b", True), ("\\f", True), ("\\n", True),
        ("\\r", True), ("\\t", True), ("\\u0000", True), ("\\u0041", True), ("\\u00e9", True),
        ("\\ud800", True), ("\\ud83d\\ude00", True),
        ("\\x41", False), ("\\'", False), ("\\0", False), ("\\u12", False), ("\\U0041", False),
    ):
        text = dump(fresh()).decode("ascii").replace(WAVE, WAVE + escape, 1)
        try:
            json.loads(text)
            parses = True
        except ValueError:
            parses = False
        name = "wave followed by " + escape
        if parses != valid:
            ctl.failures.append("manifest tampering / " + name + ": wrong idea of JSON validity")
            continue
        ctl.reject_manifest(name, "E_ESCAPE", text.encode("ascii"))
    for name, bad in (
        ("backslash before the document", b"\\" + dump(fresh())),
        ("backslash after the document", dump(fresh()) + b"\\"),
        ("only an escaped string", b'"\\u0041"'),
    ):
        ctl.reject_manifest(name, "E_ESCAPE", bad)


def manifest_controls(ctl):
    base = dump(fresh())

    def with_entry(index, **changes):
        doc = fresh()
        doc["witnesses"][index].update(changes)
        return dump(doc)

    def with_token(index, key, token):
        """Put a raw JSON token in place of one value."""
        return with_entry(index, **{key: "@TOKEN@"}).replace(b'"@TOKEN@"', token)

    def with_second(index, key, spelling):
        """Repeat one member of a witness entry under the given raw key token."""
        return with_entry(index, **{"@KEY@": CATALOG[index][key]}).replace(b'"@KEY@"', spelling)

    def top_token(key, token):
        doc = fresh()
        doc[key] = "@TOKEN@"
        return dump(doc).replace(b'"@TOKEN@"', token)

    for index, pinned in enumerate(CATALOG):
        path = pinned["path"]
        digest = pinned["sha256"]
        flipped = digest[:-1] + ("0" if digest[-1] != "0" else "1")
        other = CATALOG[(index + 1) % len(CATALOG)]
        first, second = HEADER_KEYS[pinned["problem"]]
        for name, code, bad in (
            ("last SHA-256 digit changed", "E_CATALOG", with_entry(index, sha256=flipped)),
            ("SHA-256 in upper case", "E_CATALOG", with_entry(index, sha256=digest.upper())),
            ("SHA-256 truncated", "E_CATALOG", with_entry(index, sha256=digest[:-1])),
            ("SHA-256 of another witness", "E_CATALOG", with_entry(index, sha256=other["sha256"])),
            ("path of another witness", "E_CATALOG", with_entry(index, path=other["path"])),
            ("path renamed", "E_CATALOG", with_entry(index, path=path + ".bak")),
            ("path in upper case", "E_CATALOG", with_entry(index, path=path.upper())),
            ("path climbs out and back", "E_PATH", with_entry(index, path="witnesses/../" + path)),
            ("path absolute", "E_PATH", with_entry(index, path="/" + path)),
            ("path with backslash", "E_ESCAPE", with_entry(index, path=path.replace("/", "\\"))),
            ("path with escaped null byte", "E_ESCAPE", with_entry(index, path=path + "\x00")),
            ("path with raw null byte", "E_JSON",
             with_token(index, "path", b'"' + path.encode("ascii") + b'\x00"')),
            ("parameters swapped", "E_CATALOG",
             with_entry(index, **{first: pinned[second], second: pinned[first]})),
            ("unknown problem", "E_SCHEMA", with_entry(index, problem="143")),
            ("problem as integer", "E_SCHEMA", with_entry(index, problem=int(pinned["problem"]))),
            ("extra key", "E_SCHEMA", with_entry(index, note="x")),
            ("bytes 10**9 + 1", "E_NUMBER", with_token(index, "bytes", b"1000000001")),
            ("bytes with 5000 digits", "E_NUMBER", with_token(index, "bytes", b"9" * 5000)),
            ("bytes as string", "E_SCHEMA", with_entry(index, bytes=str(pinned["bytes"]))),
            ("bytes null", "E_SCHEMA", with_entry(index, bytes=None)),
            ("bytes negative", "E_NUMBER", with_entry(index, bytes=-pinned["bytes"])),
            ("bytes in exponent form", "E_NUMBER", with_token(index, "bytes", b"%de0" % pinned["bytes"])),
            ("bytes NaN", "E_NUMBER", with_token(index, "bytes", b"NaN")),
            ("bytes Infinity", "E_NUMBER", with_token(index, "bytes", b"Infinity")),
        ):
            ctl.reject_manifest(path + ": " + name, code, bad)
        for key in ENTRY_INT_KEYS[pinned["problem"]]:
            value = pinned[key]
            for name, code, bad in (
                (key + " off by one", "E_CATALOG", with_entry(index, **{key: value + 1})),
                (key + " as bool", "E_SCHEMA", with_token(index, key, b"true")),
                (key + " as float", "E_NUMBER", with_token(index, key, b"%d.0" % value)),
            ):
                ctl.reject_manifest(path + ": " + name, code, bad)

        doc = fresh()
        del doc["witnesses"][index]
        ctl.reject_manifest(path + ": removed", "E_CATALOG", dump(doc))
        doc["witness_count"] -= 1
        ctl.reject_manifest(path + ": removed, count adjusted", "E_CATALOG", dump(doc))
        doc = fresh()
        doc["witnesses"].insert(index, dict(pinned))
        ctl.reject_manifest(path + ": listed twice", "E_CATALOG", dump(doc))
        doc["witness_count"] += 1
        ctl.reject_manifest(path + ": listed twice, count adjusted", "E_CATALOG", dump(doc))
        if index + 1 < len(CATALOG):
            doc = fresh()
            pair = doc["witnesses"][index : index + 2]
            doc["witnesses"][index : index + 2] = pair[::-1]
            ctl.reject_manifest(path + ": swapped with the next entry", "E_CATALOG", dump(doc))

        # The second spelling is a duplicate only after decoding, and is refused earlier.
        for key in ("path", "sha256"):
            plain = b'"' + key.encode("ascii") + b'"'
            escaped = b'"' + (escape_all(key[0]) + key[1:]).encode("ascii") + b'"'
            ctl.reject_manifest(path + ": duplicate plain key " + key, "E_DUPKEY",
                                with_second(index, key, plain))
            ctl.reject_manifest(path + ": duplicate escaped key " + key, "E_ESCAPE",
                                with_second(index, key, escaped))

    for key in ENTRY_INT_KEYS["142"] + ("problem", "path", "sha256"):
        doc = fresh()
        del doc["witnesses"][0][key]
        ctl.reject_manifest("first witness without " + key, "E_SCHEMA", dump(doc))
    for bad_path in BAD_PATHS:
        # A path that JSON can only spell with an escape never reaches the path rule
        # here.  filesystem_controls gives each of these to the path rule itself.
        bad = with_entry(0, path=bad_path)
        ctl.reject_manifest("path " + ascii(bad_path), "E_ESCAPE" if b"\\" in bad else "E_PATH", bad)
    ctl.reject_manifest("path as list", "E_PATH", with_entry(0, path=["witnesses"]))

    for key in ("wave", "problems", "witness_count", "witnesses"):
        doc = fresh()
        del doc[key]
        ctl.reject_manifest("no " + key, "E_SCHEMA", dump(doc))
        ctl.reject_manifest(key + " null", "E_SCHEMA", top_token(key, b"null"))
        ctl.reject_manifest("duplicate " + key, "E_DUPKEY",
                            base.replace(b"{", b'{"' + key.encode() + b'": 0, ', 1))
        ctl.reject_manifest("duplicate escaped " + key, "E_ESCAPE",
                            base.replace(b"{", b'{"\\u%04x' % ord(key[0]) + key[1:].encode() + b'": 0, ', 1))
    for name, code, bad in (
        ("extra top-level key", "E_SCHEMA", base.replace(b"{", b'{"x": 0, ', 1)),
        ("wrong wave", "E_CATALOG", top_token("wave", b'"erdos_1228_w12"')),
        ("problems reordered", "E_CATALOG", top_token("problems", b'["272", "142", "555"]')),
        ("problems as integers", "E_SCHEMA", top_token("problems", b"[142, 272, 555]")),
        ("witness_count true", "E_SCHEMA", top_token("witness_count", b"true")),
        ("witness_count float", "E_NUMBER", top_token("witness_count", b"15.0")),
        ("witness_count string", "E_SCHEMA", top_token("witness_count", b'"15"')),
        ("witness_count 14", "E_CATALOG", top_token("witness_count", b"14")),
        ("witness_count 16", "E_CATALOG", top_token("witness_count", b"16")),
        ("witness_count 19 digits", "E_NUMBER", top_token("witness_count", b"1" * 19)),
        ("witness_count leading zero", "E_JSON", top_token("witness_count", b"015")),
        ("witness_count plus sign", "E_JSON", top_token("witness_count", b"+15")),
        ("witness_count -Infinity", "E_NUMBER", top_token("witness_count", b"-Infinity")),
        ("witness_count minus zero", "E_NUMBER", top_token("witness_count", b"-0")),
        ("witnesses empty", "E_CATALOG", top_token("witnesses", b"[]")),
        ("witnesses an object", "E_SCHEMA", top_token("witnesses", b"{}")),
        ("witness a string", "E_SCHEMA", top_token("witnesses", b'["x"]')),
        ("empty file", "E_JSON", b""),
        ("only whitespace", "E_JSON", b" \n"),
        ("top-level list", "E_SCHEMA", b"[" + base + b"]"),
        ("top-level null", "E_SCHEMA", b"null"),
        ("truncated", "E_JSON", base.rstrip()[:-1]),
        ("trailing data", "E_JSON", base + b"{}"),
        ("trailing comma", "E_JSON", base.rstrip()[:-1] + b",}"),
        ("comment", "E_JSON", b"// x\n" + base),
        ("byte order mark", "E_JSON", b"\xef\xbb\xbf" + base),
        ("UTF-16", "E_JSON", base.decode("ascii").encode("utf-16")),
        ("trailing null byte", "E_JSON", base + b"\x00"),
        ("deep nesting", "E_JSON", b"[" * MAX_MANIFEST_BYTES),
        ("64 KiB + 1", "E_SIZE", base.ljust(MAX_MANIFEST_BYTES + 1)),
    ):
        ctl.reject_manifest(name, code, bad)


def write_file(path, data):
    with open(path, "wb") as handle:
        handle.write(data)


def filesystem_controls(ctl, raw, blobs):
    """Tamper with one real copy of the bundle at a time, then restore it."""
    group = "filesystem tampering"
    with tempfile.TemporaryDirectory(prefix="va_") as tmp:
        root = os.path.join(tmp, "b")
        shadow = os.path.join(tmp, "s")
        for directory in (root, shadow, os.path.join(root, "witnesses"), os.path.join(shadow, "witnesses")):
            os.mkdir(directory)
        manifest = os.path.join(root, "manifest.json")
        for base in (root, shadow):
            write_file(os.path.join(base, "manifest.json"), raw)
            for entry, data in zip(CATALOG, blobs):
                write_file(os.path.join(base, entry["path"]), data)

        def load(name, code, path):
            ctl.reject(group, name, code, ("fs", name), load_bundle, path)

        ctl.accept("bundle copy on disk", "untouched copy", ("fs", "untouched"), verify_bundle, manifest)

        for entry, data in zip(CATALOG, blobs):
            target = os.path.join(root, entry["path"])
            twin = os.path.join(shadow, entry["path"])
            middle = len(data) // 2
            changed = data[:middle] + bytes([data[middle] ^ 1]) + data[middle + 1:]
            for name, code, place in (
                ("symlink to an identical file", "E_SYMLINK", lambda: os.symlink(twin, target)),
                ("dangling symlink", "E_SYMLINK", lambda: os.symlink(twin + ".none", target)),
                ("directory", "E_NOT_REGULAR", lambda: os.mkdir(target)),
                ("named pipe", "E_NOT_REGULAR", lambda: os.mkfifo(target)),
                ("missing", "E_MISSING", lambda: None),
                ("empty", "E_BYTES", lambda: write_file(target, b"")),
                ("one byte short", "E_BYTES", lambda: write_file(target, data[:-1])),
                ("one byte long", "E_BYTES", lambda: write_file(target, data + b"\n")),
                ("one bit flipped", "E_SHA256", lambda: write_file(target, changed)),
                ("64 KiB exactly", "E_BYTES", lambda: write_file(target, data.ljust(MAX_WITNESS_BYTES))),
                ("64 KiB + 1", "E_SIZE", lambda: write_file(target, data.ljust(MAX_WITNESS_BYTES + 1))),
            ):
                os.unlink(target)
                place()
                load(entry["path"] + ": " + name, code, manifest)
                if os.path.isdir(target):
                    os.rmdir(target)
                elif os.path.lexists(target):
                    os.unlink(target)
                write_file(target, data)

        folder = os.path.join(root, "witnesses")
        moved = os.path.join(root, "moved")
        os.rename(folder, moved)
        for name, code, place in (
            ("witness directory is a symlink inside the bundle", "E_SYMLINK",
             lambda: os.symlink("moved", folder)),
            ("witness directory is a symlink outside the bundle", "E_SYMLINK",
             lambda: os.symlink(os.path.join(shadow, "witnesses"), folder)),
            ("witness directory is a regular file", "E_NOT_DIRECTORY", lambda: write_file(folder, b"x")),
            ("witness directory is a named pipe", "E_NOT_DIRECTORY", lambda: os.mkfifo(folder)),
            ("witness directory missing", "E_MISSING", lambda: None),
        ):
            place()
            load(name, code, manifest)
            if os.path.lexists(folder):
                os.unlink(folder)
        os.rename(moved, folder)

        twin = os.path.join(shadow, "manifest.json")
        for name, code, place in (
            ("manifest is a symlink to an identical file", "E_SYMLINK", lambda: os.symlink(twin, manifest)),
            ("manifest is a dangling symlink", "E_SYMLINK", lambda: os.symlink(twin + ".none", manifest)),
            ("manifest is a directory", "E_NOT_REGULAR", lambda: os.mkdir(manifest)),
            ("manifest is a named pipe", "E_NOT_REGULAR", lambda: os.mkfifo(manifest)),
            ("manifest missing", "E_MISSING", lambda: None),
            ("manifest empty", "E_JSON", lambda: write_file(manifest, b"")),
            ("manifest with one escaped slash", "E_ESCAPE",
             lambda: write_file(manifest, dump(fresh()).replace(b"/", b"\\/", 1))),
            ("manifest 64 KiB + 1", "E_SIZE",
             lambda: write_file(manifest, raw.ljust(MAX_MANIFEST_BYTES + 1))),
        ):
            os.unlink(manifest)
            place()
            load(name, code, manifest)
            if os.path.isdir(manifest):
                os.rmdir(manifest)
            elif os.path.lexists(manifest):
                os.unlink(manifest)
            write_file(manifest, raw)

        load("manifest is a device", "E_NOT_REGULAR", os.devnull)
        load("manifest path empty", "E_PATH", "")
        load("manifest path with trailing slash", "E_PATH", manifest + "/")
        load("manifest path ends in ..", "E_PATH", os.path.join(root, ".."))
        load("manifest path with null byte", "E_PATH", manifest + "\x00")
        load("manifest directory missing", "E_IO", os.path.join(tmp, "none", "manifest.json"))

        # A socket needs a short path and may be forbidden by a sandbox.
        endpoint = os.path.join(tmp, "k")
        server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            server.bind(endpoint)
        except OSError as exc:
            ctl.skipped.append("manifest is a socket (" + str(exc) + ")")
        else:
            load("manifest is a socket", "E_NOT_REGULAR", endpoint)
        finally:
            server.close()

        # The reader checks paths itself and does not rely on the manifest parser.
        # Each traversal target below exists, so only the path rule can refuse it.
        root_fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
        try:
            sample = CATALOG[0]["path"]
            for path in BAD_PATHS + (
                "../s/" + sample, "witnesses/../" + sample, "./" + sample,
                os.path.join(root, sample), sample + "/", sample.replace("/", "//"),
            ):
                ctl.reject(group, "reader given " + ascii(path[-60:]), "E_PATH", ("reader", path),
                           read_witness, root_fd, path)
        finally:
            os.close(root_fd)

        # If this passes, each rejection above came from the tampering alone.
        ctl.accept("bundle copy on disk", "restored copy", ("fs", "restored"), verify_bundle, manifest)


# --------------------------------------------------------------------------
# Positive controls
# --------------------------------------------------------------------------

def small_positive_controls(ctl):
    group = "#142 small valid witness"
    for n, values in (
        (1, [1]), (2, [1, 2]), (4, [1, 2, 4]), (5, [1, 2, 4, 5]), (9, [1, 2, 4, 8, 9]),
        (11, [1, 2, 4, 5, 10, 11]), (13, [1, 2, 4, 5, 10, 11, 13]),
        (14, [1, 2, 4, 5, 10, 11, 13, 14]), (100, [1, 100]), (10**9, [1, 2, 10**9]),
    ):
        ctl.accept_witness(group, "[1, " + str(n) + "] " + str(values), "142",
                           encode_142(n, values), n, len(values))
    # 1 + (numbers whose base-3 digits are all 0 or 1) never contains a 3-term AP.
    for digits in range(4, 8):
        values = [1]
        for power in range(digits):
            values += [x + 3**power for x in values]
        ctl.accept_witness(group, "base-3 set with " + str(digits) + " digits", "142",
                           encode_142(values[-1], values), values[-1], len(values))

    group = "#272 small valid witness"
    for n in range(1, 13):
        centre = (n + 1) // 2
        star = [{centre, x} for x in range(1, n + 1)]
        ctl.accept_witness(group, "pairs through the centre, N = " + str(n), "272",
                           encode_272(n, star), n, n)
    for n in range(3, 9):
        centre = (n + 1) // 2
        intervals = [range(a, b + 1) for a in range(1, centre + 1) for b in range(centre, n + 1)]
        ctl.accept_witness(group, "intervals through the centre, N = " + str(n), "272",
                           encode_272(n, intervals), n, len(intervals))
    ctl.accept_witness(group, "intersection {1, 3, 5}", "272", b"6 2\n1 2 3 5\n1 3 4 5 6\n", 6, 2)

    group = "#555 small valid witness"
    for m in (2, 3):
        ctl.accept_witness(group, "one-coloured K_" + str(m), "555",
                           encode_555(1, m, lambda u, v: 0), 1, m)
    ctl.accept_witness(group, "K_5 as two 5-cycles", "555",
                       encode_555(2, 5, lambda u, v: 0 if v - u in (1, 4) else 1), 2, 5)
    # With M = k, colour (u + v) mod k makes every colour class a matching.
    for m in range(3, 13):
        ctl.accept_witness(group, "sum colouring of K_" + str(m), "555",
                           encode_555(m, m, lambda u, v: (u + v) % m), m, m)


def derived_positive_controls(ctl, entry, data):
    """Changes to a live witness that must keep it valid."""
    group = "live witness transformed"
    problem, path = entry["problem"], entry["path"]
    a, b = (entry[key] for key in HEADER_KEYS[problem])
    rows = rows_of(data)
    if problem == "142":
        values = rows[1]
        cases = (
            ("shifted by 1", encode_142(a + 1, [x + 1 for x in values]), a + 1, b),
            ("tripled", encode_142(3 * a, [3 * x for x in values]), 3 * a, b),
            ("every second element", encode_142(a, values[::2]), a, len(values[::2])),
        )
    elif problem == "272":
        subsets = rows[1:]
        # Mirrored inside [1, N + 2]: a family can be its own mirror image in [1, N].
        mirrored = [[a + 3 - x for x in s] for s in subsets]
        cases = (
            ("reflected", encode_272(a + 2, mirrored), a + 2, b),
            ("shifted by 1", encode_272(a + 1, [[x + 1 for x in s] for s in subsets]), a + 1, b),
            ("every second subset", encode_272(a, subsets[::2]), a, len(subsets[::2])),
        )
    else:
        colour = {(u, v): c for u, v, c in rows[1:]}
        cases = (
            ("colours rotated", encode_555(a, b, lambda u, v: (colour[u, v] + 1) % a), a, b),
            ("vertices reversed", encode_555(a, b, lambda u, v: colour[b - 1 - v, b - 1 - u]), a, b),
            ("last vertex removed", encode_555(a, b - 1, lambda u, v: colour[u, v]), a, b - 1),
        )
    for name, good, first, second in cases:
        ctl.accept_witness(group, path + ": " + name, problem, good, first, second)


def manifest_positive_controls(ctl, raw):
    """Different escape-free spellings of the same JSON document."""
    doc = fresh()
    compact = json.dumps(doc, separators=(",", ":")).encode("ascii")
    ctl.accept("manifest", "as shipped", ("manifest", raw), parse_manifest, raw)
    # The file under test may already use one of these spellings.  There is one
    # spare, so four spellings different from the file are always left.
    spellings = [(name, good) for name, good in (
        ("compact", compact + b"\n"),
        ("keys sorted", json.dumps(doc, sort_keys=True).encode("ascii")),
        ("padded to exactly 64 KiB", compact.ljust(MAX_MANIFEST_BYTES)),
        ("indented by 2", dump(doc)),
        ("indented by tabs, CRLF line ends",
         json.dumps(doc, indent="\t").replace("\n", "\r\n").encode("ascii")),
    ) if good != raw]
    for name, good in spellings[:4]:
        ctl.accept("manifest", name, ("manifest", good), parse_manifest, good)


# --------------------------------------------------------------------------
# Main program
# --------------------------------------------------------------------------

def verify_bundle(manifest_path):
    """Authenticate everything first, then check every witness."""
    raw, entries, blobs = load_bundle(manifest_path)
    bounds = [verify_entry(entry, data) for entry, data in zip(entries, blobs)]
    return raw, entries, blobs, bounds


def audit_own_source():
    """Count constructs that must not occur in this file."""
    with open(os.path.realpath(__file__), "rb") as handle:
        tree = ast.parse(handle.read())
    counts = {"ast.Assert": 0, "float constant": 0, "true division": 0, "float name": 0,
              "non-stdlib import": 0}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            counts["ast.Assert"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            counts["float constant"] += 1
        elif isinstance(node, ast.Div):
            counts["true division"] += 1
        elif isinstance(node, ast.Name) and node.id == "float":
            counts["float name"] += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in sys.stdlib_module_names:
                    counts["non-stdlib import"] += 1
        elif isinstance(node, ast.ImportFrom):
            if node.level or node.module.split(".")[0] not in sys.stdlib_module_names:
                counts["non-stdlib import"] += 1
    return counts


def describe(entry, bound):
    a, b = (entry[key] for key in HEADER_KEYS[entry["problem"]])
    if entry["problem"] == "142":
        return "#142  r_3(" + str(a) + ") >= " + str(bound)
    if entry["problem"] == "272":
        return "#272  N = " + str(a) + ", family size >= " + str(bound)
    return "#555  R_" + str(a) + "(C_4) >= " + str(bound) + "  (K_" + str(b) + ")"


def main(argv):
    started = time.perf_counter_ns()
    if len(argv) > 2:
        print("usage: python3 -O verify_a.py [manifest.json]", file=sys.stderr)
        return 2
    manifest_path = argv[1] if len(argv) == 2 else "manifest.json"

    audit = audit_own_source()
    print("Source audit: " + ", ".join(name + " = " + str(n) for name, n in audit.items()))
    if any(audit.values()):
        print("FAIL: forbidden construct in the verifier source")
        return 1

    try:
        raw, entries, blobs, bounds = verify_bundle(manifest_path)
    except VerifyError as exc:
        print("FAIL: " + str(exc))
        return 1
    print("Witnesses:")
    for entry, bound in zip(entries, bounds):
        print("  ok  " + describe(entry, bound))

    ctl = Controls()
    for entry, data in zip(entries, blobs):
        a, b = (entry[key] for key in HEADER_KEYS[entry["problem"]])
        ctl.accept("live witness", entry["path"], (entry["problem"], a, b, data), verify_entry, entry, data)
        derived_positive_controls(ctl, entry, data)
    small_positive_controls(ctl)
    manifest_positive_controls(ctl, raw)

    math_controls = {"142": math_controls_142, "272": math_controls_272, "555": math_controls_555}
    for entry, data in zip(entries, blobs):
        format_controls(ctl, entry, data)
        math_controls[entry["problem"]](ctl, entry, data)
    small_negative_controls(ctl)
    manifest_controls(ctl)
    escape_controls(ctl)
    filesystem_controls(ctl, raw, blobs)

    negative = sum(ctl.negative.values())
    positive = sum(ctl.positive.values())
    if negative < MIN_NEGATIVE_CONTROLS:
        ctl.failures.append("only " + str(negative) + " negative controls passed")
    if positive < MIN_POSITIVE_CONTROLS:
        ctl.failures.append("only " + str(positive) + " positive controls passed")

    for title, groups in (("Negative", ctl.negative), ("Positive", ctl.positive)):
        print(title + " controls passed, by group:")
        for group, count in groups.items():
            print("  " + str(count).rjust(4) + "  " + group)
    for item in ctl.skipped:
        print("SKIPPED (not counted): " + item)
    for item in ctl.failures[:50]:
        print("CONTROL FAILED: " + item)

    elapsed_ms = (time.perf_counter_ns() - started) // 1_000_000
    print("Witnesses verified:       " + str(len(bounds)) + " of " + str(len(CATALOG)))
    print("Negative controls passed: " + str(negative))
    print("Positive controls passed: " + str(positive))
    print("Control failures:         " + str(len(ctl.failures)))
    print("Runtime:                  " + str(elapsed_ms // 1000) + "." + str(elapsed_ms % 1000).zfill(3) + " s")
    print("RESULT: " + ("FAIL" if ctl.failures else "PASS"))
    return 1 if ctl.failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
