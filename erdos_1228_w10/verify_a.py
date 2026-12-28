#!/usr/bin/env python3
"""Method A (set / adjacency-set) verifier for the erdos_1228_w10 witnesses.

Usage:  python3 -O verify_a.py manifest.json
Exit status: 0 = every witness and every control passed, 1 = failure, 2 = usage.

What an accepted witness establishes
  #155  A Sidon set of size k inside {1..N}, hence F(N) >= k.
  #552  A C4-free graph on M vertices with minimum degree >= M - n.  Its
        complement has maximum degree <= n - 1, so it has no K_{1,n}, hence
        R(C4, K_{1,n}) >= M + 1.
  #165  A triangle-free graph on N vertices with independence number exactly
        alpha, hence R(3, alpha + 1) >= N + 1.

Standard library only, integer arithmetic only, no `assert` statements (the
program audits its own syntax tree for this), so `python3 -O` changes nothing.

Run order
  1. source audit          2. self-contained controls (need no witness file)
  3. the real manifest     4. controls made by damaging the real witnesses
Stage 4 needs stage 3 to have passed; the control minimums must be met by
stage 2 alone, so they hold on every run.
"""

import ast
import hashlib
import json
import os
import stat
import sys
import tempfile
import time

MAX_MANIFEST_BYTES = 65536
MAX_WITNESS_BYTES = 65536
MAX_INT = 10 ** 9
MAX_INT_DIGITS = 20
MAX_VERTICES = 4096
MAX_JSON_DEPTH = 8
MAX_PATH_CHARS = 255
MIN_NEGATIVE_CONTROLS = 550
MIN_POSITIVE_CONTROLS = 55

ALLOWED_IMPORTS = {"ast", "hashlib", "json", "os", "stat", "sys", "tempfile", "time"}

CODES = frozenset("""
FS_MISSING FS_SYMLINK FS_DIRECTORY FS_FIFO FS_NOT_REGULAR FS_NOT_DIRECTORY FS_IO
FS_RACE FS_NAME SIZE_LIMIT
MANIFEST_NON_ASCII JSON_SYNTAX JSON_DEPTH JSON_DUPLICATE_KEY JSON_FLOAT JSON_CONSTANT
INT_SIGN INT_SYNTAX INT_LEADING_ZERO INT_OVERSIZED
FIELD_TYPE FIELD_MISSING FIELD_EXTRA FIELD_SHA_FORMAT
PIN_WAVE PIN_PROBLEMS PIN_COUNT PIN_ENTRY ENTRY_PROBLEM DUPLICATE_PATH
PATH_EMPTY PATH_LENGTH PATH_NUL PATH_BACKSLASH PATH_CHAR PATH_ABSOLUTE
PATH_EMPTY_SEGMENT PATH_DOT_SEGMENT
BYTES_MISMATCH SHA_MISMATCH
TEXT_EMPTY TEXT_NON_ASCII TEXT_CR TEXT_TAB TEXT_CONTROL TEXT_NO_FINAL_NEWLINE
TEXT_BLANK_LINE TEXT_LEADING_SPACE TEXT_TRAILING_SPACE TEXT_DOUBLE_SPACE
ROW_COUNT ROW_ARITY HEADER_MISMATCH HEADER_RANGE COUNT_MISMATCH CLAIM_INCONSISTENT
VALUE_RANGE ORDER SIDON_COLLISION
EDGE_LOOP EDGE_ORIENTATION EDGE_DUPLICATE MIN_DEGREE C4_FOUND TRIANGLE_FOUND
ALPHA_NOT_ATTAINED ALPHA_EXCEEDED CERT_SIZE CERT_RANGE CERT_NOT_INDEPENDENT
""".split())

# Needs a file swapped between lstat and open, so no deterministic control exists.
CODES_WITHOUT_CONTROL = frozenset(["FS_RACE"])


class Reject(Exception):
    """The input is not acceptable.  `code` names the check that failed."""

    def __init__(self, code, detail=""):
        if code not in CODES:
            raise ValueError("unknown rejection code " + ascii(code))
        super().__init__(code + (": " + detail if detail else ""))
        self.code = code


# ---------------------------------------------------------------------------
# Pinned catalog
# ---------------------------------------------------------------------------

WAVE = "erdos_1228_w10"
PROBLEMS = ("155", "552", "165")

COMMON_FIELDS = ("problem", "path", "bytes", "sha256")
PARAM_FIELDS = {
    "155": ("n", "k", "lower_bound"),
    "552": ("star_n", "vertices", "edges", "min_deg_req", "ramsey_lb"),
    "165": ("n", "m", "alpha", "ramsey_k", "ramsey_lb"),
}
STRING_FIELDS = ("problem", "path", "sha256")

PINNED_ROWS = (
    ("155", "witnesses/e155_n650_k29.txt", 115,
     "580617626a9ab9071a8659d8ea5daf7291621b466f3e65e9e2e4edd6a1f364c6", 650, 29, 29),
    ("155", "witnesses/e155_n750_k31.txt", 125,
     "c5aae32e78438bc4dab19da2eecde2ea0616d5684c7d1db2b61ace7a4651c0d3", 750, 31, 31),
    ("155", "witnesses/e155_n850_k32.txt", 127,
     "cb5862ea3ee1e6d93b8850e7c79228ba2b9cb7c0e16bc28861317d58bba26701", 850, 32, 32),
    ("155", "witnesses/e155_n950_k34.txt", 136,
     "e5d83fc00f2400447996e0c19a031a43f011b0049c91e3c9d81133d45d9cd0ae", 950, 34, 34),
    ("155", "witnesses/e155_n1050_k36.txt", 145,
     "780fa43352c1bb86e848b8c5cdd8af16e8439915bdb09e7aea95b88ab7b4f490", 1050, 36, 36),
    ("552", "witnesses/e552_n39_v45.txt", 777,
     "3fdf93179e85de797cb31ad446149d8e714f51a5363e9f160853854cdd904584", 39, 45, 138, 6, 46),
    ("552", "witnesses/e552_n40_v46.txt", 784,
     "be1a891d7f1a79e04500f4780993db1c9c3bb4aeef7af5c4b3a3be15c3300589", 40, 46, 139, 6, 47),
    ("552", "witnesses/e552_n41_v47.txt", 806,
     "0a1b06ba08bf4ad74967804cf0320fba88f6d11c0c7635d1916900a6de65eaf1", 41, 47, 143, 6, 48),
    ("552", "witnesses/e552_n42_v48.txt", 915,
     "75c42fda3d6c1111428493c0f88725258eb2ed7f0d17ee11d9dd3a0f79f212e4", 42, 48, 162, 6, 49),
    ("552", "witnesses/e552_n43_v50.txt", 990,
     "968b1413d7297fcf90640d624a585096be7ae49d1680b50b41ee091d6a89436e", 43, 50, 175, 7, 51),
    ("165", "witnesses/e165_n39_a9.txt", 957,
     "3bcd3138b11f4e23354af5e46e42d752ea64a71ede222e98e3bb838810255fbc", 39, 173, 9, 10, 40),
    ("165", "witnesses/e165_n45_a10.txt", 1260,
     "fbf8adaa927ad246c8964b608bcaea162bcc50b74567fc17f37774550875d801", 45, 225, 10, 11, 46),
    ("165", "witnesses/e165_n51_a11.txt", 1550,
     "3143b4145beba2859eba7c3309efcacb877c067146f060ab3433f66219261d24", 51, 275, 11, 12, 52),
    ("165", "witnesses/e165_n58_a12.txt", 1978,
     "9a1fb7ed6efc176f3b07dacbd48442d10b9b5fd058afd79c13f861b5ee711943", 58, 348, 12, 13, 59),
    ("165", "witnesses/e165_n64_a13.txt", 2364,
     "d2e11d23c7e2d87faa0b1b0f087437f386b6a2b200db370f14443a22f566f6c0", 64, 414, 13, 14, 65),
)


def fields_for(problem):
    return COMMON_FIELDS + PARAM_FIELDS[problem]


PINNED_CATALOG = tuple(dict(zip(fields_for(row[0]), row)) for row in PINNED_ROWS)


# ---------------------------------------------------------------------------
# File access: every component below the manifest directory is opened by
# descriptor, without following links.
# ---------------------------------------------------------------------------

def lstat_at(dir_fd, name):
    try:
        return os.stat(name, dir_fd=dir_fd, follow_symlinks=False)
    except FileNotFoundError:
        raise Reject("FS_MISSING", ascii(name)) from None
    except (OSError, ValueError) as exc:
        raise Reject("FS_IO", ascii(name) + " " + type(exc).__name__) from None


def open_at(dir_fd, name, flags, expected):
    """Open `name` and require it to be the same object that lstat reported."""
    try:
        fd = os.open(name, flags | os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
    except OSError as exc:
        raise Reject("FS_IO", ascii(name) + " " + type(exc).__name__) from None
    found = os.fstat(fd)
    if (found.st_dev, found.st_ino, stat.S_IFMT(found.st_mode)) != (
            expected.st_dev, expected.st_ino, stat.S_IFMT(expected.st_mode)):
        os.close(fd)
        raise Reject("FS_RACE", ascii(name))
    return fd


def read_regular_at(dir_fd, name, limit):
    """Raw bytes of a regular, non-symlink file of at most `limit` bytes."""
    info = lstat_at(dir_fd, name)
    if stat.S_ISLNK(info.st_mode):
        raise Reject("FS_SYMLINK", ascii(name))
    if stat.S_ISDIR(info.st_mode):
        raise Reject("FS_DIRECTORY", ascii(name))
    if stat.S_ISFIFO(info.st_mode):
        raise Reject("FS_FIFO", ascii(name))
    if not stat.S_ISREG(info.st_mode):
        raise Reject("FS_NOT_REGULAR", ascii(name))
    if info.st_size > limit:
        raise Reject("SIZE_LIMIT", ascii(name))
    fd = open_at(dir_fd, name, os.O_NONBLOCK, info)
    try:
        chunks = []
        total = 0
        while total <= limit:
            chunk = os.read(fd, limit + 1 - total)
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except OSError as exc:
        raise Reject("FS_IO", ascii(name) + " " + type(exc).__name__) from None
    finally:
        os.close(fd)
    if total > limit:
        raise Reject("SIZE_LIMIT", ascii(name))
    return b"".join(chunks)


def open_subdir_at(dir_fd, name):
    info = lstat_at(dir_fd, name)
    if stat.S_ISLNK(info.st_mode):
        raise Reject("FS_SYMLINK", ascii(name))
    if not stat.S_ISDIR(info.st_mode):
        raise Reject("FS_NOT_DIRECTORY", ascii(name))
    return open_at(dir_fd, name, os.O_DIRECTORY, info)


def read_witness(root_fd, path):
    check_path_syntax(path)
    parts = path.split("/")
    current = os.dup(root_fd)
    try:
        for part in parts[:-1]:
            deeper = open_subdir_at(current, part)
            os.close(current)
            current = deeper
        return read_regular_at(current, parts[-1], MAX_WITNESS_BYTES)
    finally:
        os.close(current)


def check_path_syntax(path):
    if type(path) is not str:
        raise Reject("FIELD_TYPE", "path")
    if not path:
        raise Reject("PATH_EMPTY")
    if len(path) > MAX_PATH_CHARS:
        raise Reject("PATH_LENGTH")
    if "\0" in path:
        raise Reject("PATH_NUL", ascii(path))
    if "\\" in path:
        raise Reject("PATH_BACKSLASH", ascii(path))
    for ch in path:
        if not ("a" <= ch <= "z" or "A" <= ch <= "Z" or "0" <= ch <= "9" or ch in "_-./"):
            raise Reject("PATH_CHAR", ascii(path))
    if path.startswith("/"):
        raise Reject("PATH_ABSOLUTE", ascii(path))
    for part in path.split("/"):
        if not part:
            raise Reject("PATH_EMPTY_SEGMENT", ascii(path))
        if part in (".", ".."):
            raise Reject("PATH_DOT_SEGMENT", ascii(path))


# ---------------------------------------------------------------------------
# Manifest
# ---------------------------------------------------------------------------

def json_pairs(pairs):
    # Keys arrive already unescaped, so "\u0070ath" and "path" collide here.
    out = {}
    for key, value in pairs:
        if key in out:
            raise Reject("JSON_DUPLICATE_KEY", ascii(key))
        out[key] = value
    return out


def json_int(text):
    if text.startswith("-"):
        raise Reject("INT_SIGN", "manifest integer")
    if len(text) > MAX_INT_DIGITS or int(text) > MAX_INT:
        raise Reject("INT_OVERSIZED", "manifest integer")
    return int(text)


def json_float(text):
    raise Reject("JSON_FLOAT", text[:40])


def json_constant(text):
    raise Reject("JSON_CONSTANT", text)


def check_json_depth(text):
    depth = 0
    in_string = False
    escaped = False
    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
        elif ch == '"':
            in_string = True
        elif ch in "[{":
            depth += 1
            if depth > MAX_JSON_DEPTH:
                raise Reject("JSON_DEPTH")
        elif ch in "]}":
            depth -= 1


def check_keys(obj, wanted, where):
    if type(obj) is not dict:
        raise Reject("FIELD_TYPE", where + " is not an object")
    for key in wanted:
        if key not in obj:
            raise Reject("FIELD_MISSING", where + "." + key)
    for key in obj:
        if key not in wanted:
            raise Reject("FIELD_EXTRA", where + "." + ascii(key))


def check_entry_shape(entry, where):
    if type(entry) is not dict:
        raise Reject("FIELD_TYPE", where + " is not an object")
    if "problem" not in entry:
        raise Reject("FIELD_MISSING", where + ".problem")
    problem = entry["problem"]
    if type(problem) is not str:
        raise Reject("FIELD_TYPE", where + ".problem")
    if problem not in PARAM_FIELDS:
        raise Reject("ENTRY_PROBLEM", ascii(problem))
    wanted = fields_for(problem)
    check_keys(entry, wanted, where)
    for key in wanted:
        # `type(...) is` on purpose: bool is a subclass of int.
        if type(entry[key]) is not (str if key in STRING_FIELDS else int):
            raise Reject("FIELD_TYPE", where + "." + key)
    check_path_syntax(entry["path"])
    digest = entry["sha256"]
    if len(digest) != 64 or not set(digest) <= set("0123456789abcdef"):
        raise Reject("FIELD_SHA_FORMAT", where)


def parse_manifest(raw, catalog):
    """Strictly parse manifest bytes and require them to state exactly `catalog`."""
    if len(raw) > MAX_MANIFEST_BYTES:
        raise Reject("SIZE_LIMIT", "manifest")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise Reject("MANIFEST_NON_ASCII") from None
    check_json_depth(text)
    try:
        doc = json.loads(text, object_pairs_hook=json_pairs, parse_int=json_int,
                         parse_float=json_float, parse_constant=json_constant)
    except json.JSONDecodeError as exc:
        raise Reject("JSON_SYNTAX", "offset " + str(exc.pos)) from None

    check_keys(doc, ("wave", "problems", "witness_count", "witnesses"), "manifest")
    if type(doc["wave"]) is not str:
        raise Reject("FIELD_TYPE", "wave")
    if type(doc["problems"]) is not list or any(type(p) is not str for p in doc["problems"]):
        raise Reject("FIELD_TYPE", "problems")
    if type(doc["witness_count"]) is not int:
        raise Reject("FIELD_TYPE", "witness_count")
    if type(doc["witnesses"]) is not list:
        raise Reject("FIELD_TYPE", "witnesses")
    if doc["wave"] != WAVE:
        raise Reject("PIN_WAVE", ascii(doc["wave"]))
    if tuple(doc["problems"]) != PROBLEMS:
        raise Reject("PIN_PROBLEMS")
    if doc["witness_count"] != len(catalog):
        raise Reject("PIN_COUNT", "witness_count")
    entries = doc["witnesses"]
    for index, entry in enumerate(entries):
        check_entry_shape(entry, "witnesses[" + str(index) + "]")
    paths = set()
    for entry in entries:
        if entry["path"] in paths:
            raise Reject("DUPLICATE_PATH", entry["path"])
        paths.add(entry["path"])
    if len(entries) != len(catalog):
        raise Reject("PIN_COUNT", "length of witnesses")
    for entry, pinned in zip(entries, catalog):
        for key in pinned:
            if entry[key] != pinned[key]:
                raise Reject("PIN_ENTRY", pinned["path"] + " field " + key)
    return entries


# ---------------------------------------------------------------------------
# Witness text -> rows of integers
# ---------------------------------------------------------------------------

def parse_int_token(token):
    if token[:1] in (b"+", b"-"):
        raise Reject("INT_SIGN", ascii(token[:24]))
    if not token or not set(token) <= set(b"0123456789"):
        raise Reject("INT_SYNTAX", ascii(token[:24]))
    if len(token) > MAX_INT_DIGITS:
        raise Reject("INT_OVERSIZED", str(len(token)) + " digits")
    if len(token) > 1 and token[:1] == b"0":
        raise Reject("INT_LEADING_ZERO", ascii(token))
    value = int(token)
    if value > MAX_INT:
        raise Reject("INT_OVERSIZED", ascii(token))
    return value


def parse_rows(raw):
    if len(raw) > MAX_WITNESS_BYTES:
        raise Reject("SIZE_LIMIT", "witness")
    if not raw:
        raise Reject("TEXT_EMPTY")
    present = set(raw)
    if any(byte >= 128 for byte in present):
        raise Reject("TEXT_NON_ASCII")
    if 13 in present:
        raise Reject("TEXT_CR")
    if 9 in present:
        raise Reject("TEXT_TAB")
    if any((byte < 32 and byte != 10) or byte == 127 for byte in present):
        raise Reject("TEXT_CONTROL")
    if not raw.endswith(b"\n"):
        raise Reject("TEXT_NO_FINAL_NEWLINE")
    rows = []
    for number, line in enumerate(raw[:-1].split(b"\n"), 1):
        where = "line " + str(number)
        if not line.strip(b" "):
            raise Reject("TEXT_BLANK_LINE", where)
        if line.startswith(b" "):
            raise Reject("TEXT_LEADING_SPACE", where)
        if line.endswith(b" "):
            raise Reject("TEXT_TRAILING_SPACE", where)
        if b"  " in line:
            raise Reject("TEXT_DOUBLE_SPACE", where)
        rows.append([parse_int_token(token) for token in line.split(b" ")])
    return rows


# ---------------------------------------------------------------------------
# Mathematics
# ---------------------------------------------------------------------------

def check_header(row, expected):
    if len(row) != len(expected):
        raise Reject("ROW_ARITY", "header")
    if row != expected:
        raise Reject("HEADER_MISMATCH", str(row) + " but manifest says " + str(expected))


def check_sidon(entry, rows):
    n, k = entry["n"], entry["k"]
    if entry["lower_bound"] != k:
        raise Reject("CLAIM_INCONSISTENT", "lower_bound != k")
    check_header(rows[0], [n, k])
    if n < 1 or k < 1:
        raise Reject("HEADER_RANGE")
    if len(rows) != 2:
        raise Reject("ROW_COUNT", str(len(rows)))
    xs = rows[1]
    if len(xs) != k:
        raise Reject("COUNT_MISMATCH", str(len(xs)) + " elements, expected " + str(k))
    for x in xs:
        if not 1 <= x <= n:
            raise Reject("VALUE_RANGE", str(x))
    for i in range(1, k):
        if xs[i - 1] >= xs[i]:
            raise Reject("ORDER", "elements " + str(i) + " and " + str(i + 1))
    differences = set()
    for j in range(k):
        for i in range(j):
            d = xs[j] - xs[i]
            if d in differences:
                raise Reject("SIDON_COLLISION", "difference " + str(d) + " repeats")
            differences.add(d)
    if len(differences) != k * (k - 1) // 2:
        raise Reject("SIDON_COLLISION", "wrong number of differences")
    return str(len(differences)) + " pairwise differences, all distinct"


def build_adjacency(rows, vertices, edges):
    """Edge rows (strictly lex-sorted, u < v) -> list of neighbour sets."""
    if not 1 <= vertices <= MAX_VERTICES:
        raise Reject("HEADER_RANGE", "vertex count")
    if len(rows) != edges:
        raise Reject("COUNT_MISMATCH", str(len(rows)) + " edges, expected " + str(edges))
    adj = [set() for _ in range(vertices)]
    previous = None
    for row in rows:
        if len(row) != 2:
            raise Reject("ROW_ARITY", "edge " + str(row))
        u, v = row
        if u >= vertices or v >= vertices:
            raise Reject("VALUE_RANGE", "edge " + str(row))
        if u == v:
            raise Reject("EDGE_LOOP", "edge " + str(row))
        if u > v:
            raise Reject("EDGE_ORIENTATION", "edge " + str(row))
        if row == previous:
            raise Reject("EDGE_DUPLICATE", "edge " + str(row))
        if previous is not None and row < previous:
            raise Reject("ORDER", "edge " + str(row))
        previous = row
        adj[u].add(v)
        adj[v].add(u)
    return adj


def check_c4_star(entry, rows):
    n, vertices, edges = entry["star_n"], entry["vertices"], entry["edges"]
    if entry["min_deg_req"] != vertices - n or entry["ramsey_lb"] != vertices + 1:
        raise Reject("CLAIM_INCONSISTENT")
    check_header(rows[0], [n, vertices, edges])
    if n < 1:
        raise Reject("HEADER_RANGE", "star size")
    adj = build_adjacency(rows[1:], vertices, edges)
    smallest = min(len(nbrs) for nbrs in adj)
    if smallest < vertices - n:
        raise Reject("MIN_DEGREE", str(smallest) + " < " + str(vertices - n))
    for v in range(vertices):
        for u in range(v):
            if len(adj[u] & adj[v]) > 1:
                raise Reject("C4_FOUND", "vertices " + str(u) + ", " + str(v))
    return "C4-free, min degree " + str(smallest) + " >= " + str(vertices - n)


def max_clique(adj):
    """Maximum clique by Tomita-style branch and bound.

    Candidates are coloured greedily and sequentially; a clique uses at most
    one vertex per colour, so |R| + colour(v) bounds every clique that extends
    R using v and vertices coloured no higher.  Vertices are tried from the
    highest colour down and the branch stops once that bound cannot beat the
    incumbent.  Returns (clique, nodes searched).
    """
    remaining = set(range(len(adj)))
    order = []
    while remaining:
        v = min(remaining, key=lambda x: (len(adj[x] & remaining), x))
        order.append(v)
        remaining.discard(v)
    order.reverse()

    best = []
    nodes = 0

    def expand(chosen, candidates):
        nonlocal best, nodes
        nodes += 1
        if len(chosen) > len(best):
            best = list(chosen)
        classes = []
        for v in candidates:
            for colour_class in classes:
                if adj[v].isdisjoint(colour_class):
                    colour_class.add(v)
                    break
            else:
                classes.append({v})
        coloured = [(v, colour) for colour, members in enumerate(classes, 1)
                    for v in sorted(members)]
        live = set(candidates)
        while coloured:
            v, colour = coloured.pop()
            if len(chosen) + colour <= len(best):
                return
            live.discard(v)
            inside = live & adj[v]
            expand(chosen + [v], [u for u in candidates if u in inside])

    expand([], order)
    return best, nodes


def check_independent_set(adj, members, size):
    """Direct check, on the original graph, of a claimed independent set."""
    distinct = set(members)
    if len(members) != size or len(distinct) != size:
        raise Reject("CERT_SIZE")
    if not distinct <= set(range(len(adj))):
        raise Reject("CERT_RANGE")
    for v in distinct:
        if not adj[v].isdisjoint(distinct):
            raise Reject("CERT_NOT_INDEPENDENT", "vertex " + str(v))


def independence_number(adj):
    everything = set(range(len(adj)))
    complement = [everything - adj[v] - {v} for v in range(len(adj))]
    members, nodes = max_clique(complement)
    check_independent_set(adj, members, len(members))
    return members, nodes


def check_triangle_free_alpha(entry, rows):
    n, edges, alpha = entry["n"], entry["m"], entry["alpha"]
    if entry["ramsey_k"] != alpha + 1 or entry["ramsey_lb"] != n + 1:
        raise Reject("CLAIM_INCONSISTENT")
    check_header(rows[0], [n, edges, alpha])
    adj = build_adjacency(rows[1:], n, edges)
    for u in range(n):
        for v in adj[u]:
            if u < v and not adj[u].isdisjoint(adj[v]):
                raise Reject("TRIANGLE_FOUND", "edge " + str(u) + " " + str(v))
    members, nodes = independence_number(adj)
    if len(members) < alpha:
        raise Reject("ALPHA_NOT_ATTAINED", "maximum is " + str(len(members)))
    if len(members) > alpha:
        raise Reject("ALPHA_EXCEEDED", "maximum is " + str(len(members)))
    check_independent_set(adj, members, alpha)
    return ("triangle-free, alpha = " + str(alpha) + " exactly (" + str(nodes)
            + " nodes; attained by " + " ".join(str(v) for v in sorted(members)) + ")")


CHECKERS = {"155": check_sidon, "552": check_c4_star, "165": check_triangle_free_alpha}


def check_seal(entry, raw):
    if len(raw) != entry["bytes"]:
        raise Reject("BYTES_MISMATCH", entry["path"])
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        raise Reject("SHA_MISMATCH", entry["path"])


def check_witness(entry, raw):
    check_seal(entry, raw)
    return CHECKERS[entry["problem"]](entry, parse_rows(raw))


def verify_tree(manifest_path, catalog):
    """Verify a manifest file and all witnesses beside it.

    Returns [(entry, raw bytes, summary)].  All files are read and sealed
    before any mathematics runs.
    """
    head, name = os.path.split(manifest_path)
    if name in ("", ".", "..") or "\0" in manifest_path:
        raise Reject("FS_NAME", ascii(manifest_path))
    try:
        root_fd = os.open(head or ".", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    except OSError as exc:
        raise Reject("FS_IO", "manifest directory " + type(exc).__name__) from None
    try:
        entries = parse_manifest(read_regular_at(root_fd, name, MAX_MANIFEST_BYTES), catalog)
        loaded = []
        for entry in entries:
            raw = read_witness(root_fd, entry["path"])
            check_seal(entry, raw)
            loaded.append((entry, raw))
    finally:
        os.close(root_fd)
    return [(entry, raw, check_witness(entry, raw)) for entry, raw in loaded]


# ---------------------------------------------------------------------------
# Control harness
# ---------------------------------------------------------------------------

class Controls:
    """Runs controls.  A control's identity is a digest of its actual input."""

    def __init__(self):
        self.seen = {}
        self.negative = {}
        self.positive = {}
        self.codes = set()
        self.failures = []

    def _register(self, name, identity):
        digest = hashlib.sha256(repr(identity).encode("ascii", "backslashreplace")).digest()
        if digest in self.seen:
            self.failures.append(name + ": same input as " + self.seen[digest])
            return False
        self.seen[digest] = name
        return True

    def reject(self, group, name, code, identity, action):
        """`action` must raise Reject with exactly `code`."""
        name = group + "/" + name
        if code not in CODES:
            raise ValueError("unknown rejection code " + ascii(code))
        if not self._register(name, identity):
            return
        try:
            action()
        except Reject as exc:
            if exc.code == code:
                self.negative[group] = self.negative.get(group, 0) + 1
                self.codes.add(code)
            else:
                self.failures.append(name + ": expected " + code + ", got " + str(exc))
        except Exception as exc:
            self.failures.append(name + ": crashed with " + type(exc).__name__ + " " + ascii(str(exc)))
        else:
            self.failures.append(name + ": ACCEPTED, expected " + code)

    def accept(self, group, name, identity, action):
        name = group + "/" + name
        if not self._register(name, identity):
            return
        try:
            action()
        except Exception as exc:
            self.failures.append(name + ": should pass, got " + type(exc).__name__ + " " + ascii(str(exc)))
        else:
            self.positive[group] = self.positive.get(group, 0) + 1

    # Wrappers for the two byte-level entry points.
    def witness(self, group, name, code, entry, raw):
        identity = ("witness", sorted(entry.items()), raw)
        if code is None:
            self.accept(group, name, identity, lambda: check_witness(entry, raw))
        else:
            self.reject(group, name, code, identity, lambda: check_witness(entry, raw))

    def manifest(self, group, name, code, raw, catalog=PINNED_CATALOG):
        identity = ("manifest", raw)
        if code is None:
            self.accept(group, name, identity, lambda: parse_manifest(raw, catalog))
        else:
            self.reject(group, name, code, identity, lambda: parse_manifest(raw, catalog))

    def negatives(self):
        return sum(self.negative.values())

    def positives(self):
        return sum(self.positive.values())


def render(rows):
    return ("\n".join(" ".join(str(x) for x in row) for row in rows) + "\n").encode("ascii")


def seal(entry, raw):
    """Copy of `entry` whose length and digest match `raw`, so damaged content
    reaches the parser and the mathematics instead of stopping at the hash."""
    out = dict(entry)
    out["bytes"] = len(raw)
    out["sha256"] = hashlib.sha256(raw).hexdigest()
    return out


def make_entry(problem, path, raw, params):
    entry = dict(zip(PARAM_FIELDS[problem], params))
    entry.update(problem=problem, path=path)
    return seal(entry, raw)


def sidon_witness(n, xs, path="s.txt"):
    raw = render([[n, len(xs)], xs])
    return make_entry("155", path, raw, (n, len(xs), len(xs))), raw


def c4_witness(vertices, edges, n, path="c.txt"):
    raw = render([[n, vertices, len(edges)]] + [list(e) for e in edges])
    params = (n, vertices, len(edges), vertices - n, vertices + 1)
    return make_entry("552", path, raw, params), raw


def alpha_witness(vertices, edges, alpha, path="t.txt"):
    raw = render([[vertices, len(edges), alpha]] + [list(e) for e in edges])
    params = (vertices, len(edges), alpha, alpha + 1, vertices + 1)
    return make_entry("165", path, raw, params), raw


def neighbour_sets(vertices, edges):
    adj = [set() for _ in range(vertices)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def spread(items, count):
    """At most `count` items, evenly spaced."""
    items = list(items)
    if len(items) <= count:
        return items
    return [items[i * (len(items) - 1) // (count - 1)] for i in range(count)]


# ---------------------------------------------------------------------------
# Fixtures
# ---------------------------------------------------------------------------

GOLOMB = (
    (0, 1), (0, 1, 3), (0, 1, 4, 6), (0, 1, 4, 9, 11), (0, 2, 7, 8, 11),
    (0, 1, 4, 10, 12, 17), (0, 1, 4, 10, 18, 23, 25), (0, 1, 4, 9, 15, 22, 32, 34),
    (0, 1, 5, 12, 25, 27, 35, 41, 44), (0, 1, 6, 10, 23, 26, 34, 41, 53, 55),
    (0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72),
    (0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85),
)
MIAN_CHOWLA = (1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204)


def sidon_fixtures():
    out = [("singleton", 1, [1])]
    for ruler in GOLOMB:
        label = "golomb" + "-".join(str(m) for m in ruler[:4]) + "/" + str(len(ruler))
        out.append((label, ruler[-1] + 1, [m + 1 for m in ruler]))
        if len(ruler) >= 4:
            out.append((label + " reflected", ruler[-1] + 1,
                        [ruler[-1] - m + 1 for m in reversed(ruler)]))
    out.append(("mian-chowla", 204, list(MIAN_CHOWLA)))
    out.append(("powers of two", 1024, [2 ** i for i in range(11)]))
    for p in (5, 7, 11, 13):
        out.append(("erdos-turan p=" + str(p), 2 * p * p,
                    [2 * p * i + (i * i) % p + 1 for i in range(p)]))
    out.append(("largest allowed integer", MAX_INT, [1, 2, MAX_INT]))
    return out


def circulant(n, jumps):
    return sorted({tuple(sorted((i, (i + j) % n))) for i in range(n) for j in jumps})


def lcf(n, code):
    edges = {tuple(sorted((i, (i + 1) % n))) for i in range(n)}
    edges |= {tuple(sorted((i, (i + code[i % len(code)]) % n))) for i in range(n)}
    return sorted(edges)


def generalized_petersen(n, k):
    edges = set()
    for i in range(n):
        for a, b in ((i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n)):
            edges.add((min(a, b), max(a, b)))
    return sorted(edges)


def complete_bipartite(a, b):
    return [(i, a + j) for i in range(a) for j in range(b)]


def cube(d):
    return sorted((v, v | (1 << b)) for v in range(1 << d) for b in range(d) if not v & (1 << b))


def folded_cube5():
    # Clebsch graph: 4-cube plus antipodal edges.
    return sorted(cube(4) + [(v, 15 - v) for v in range(8)])


def mycielskian(n, edges):
    out = set(edges)
    for u, v in edges:
        out.add((u, n + v))
        out.add((v, n + u))
    out |= {(n + i, 2 * n) for i in range(n)}
    return sorted(out)


def polarity_graph(q):
    """Erdos-Renyi polarity graph of PG(2, q), q prime: C4-free, min degree q."""
    points = [(1, a, b) for a in range(q) for b in range(q)]
    points += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    edges = [(i, j) for j in range(len(points)) for i in range(j)
             if sum(x * y for x, y in zip(points[i], points[j])) % q == 0]
    return len(points), sorted(edges)


def friendship(k):
    return sorted([(0, i) for i in range(1, 2 * k + 1)] + [(2 * i + 1, 2 * i + 2) for i in range(k)])


HEAWOOD = lcf(14, (5, -5))
PAPPUS = lcf(18, (5, 7, -7, 7, -7, -5))
MOBIUS_KANTOR = lcf(16, (5, -5))
PETERSEN = generalized_petersen(5, 2)
DODECAHEDRON = generalized_petersen(10, 2)
DESARGUES = generalized_petersen(10, 3)
GROTZSCH = mycielskian(5, circulant(5, (1,)))


def c4_fixtures():
    """(name, vertices, edges, minimum degree)"""
    out = [("single edge", 2, [(0, 1)], 1), ("two triangles", 6,
           [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)], 2)]
    for n in (3, 5, 6, 7, 11):
        out.append(("cycle " + str(n), n, circulant(n, (1,)), 2))
    for leaves in (3, 7):
        out.append(("star " + str(leaves), leaves + 1, complete_bipartite(1, leaves), 1))
    for k in (2, 3, 5):
        out.append(("friendship " + str(k), 2 * k + 1, friendship(k), 2))
    out += [("petersen", 10, PETERSEN, 3), ("heawood", 14, HEAWOOD, 3),
            ("mobius-kantor", 16, MOBIUS_KANTOR, 3), ("pappus", 18, PAPPUS, 3),
            ("dodecahedron", 20, DODECAHEDRON, 3), ("desargues", 20, DESARGUES, 3)]
    for q in (3, 5, 7):
        vertices, edges = polarity_graph(q)
        out.append(("polarity q=" + str(q), vertices, edges, q))
    return out


def alpha_fixtures():
    """(name, vertices, edges, independence number)"""
    out = [("one vertex", 1, [], 1), ("edgeless 6", 6, [], 6), ("single edge", 2, [(0, 1)], 1)]
    for n in (4, 5, 6, 7, 9, 12):
        out.append(("cycle " + str(n), n, circulant(n, (1,)), n // 2))
    for a, b in ((1, 5), (2, 3), (4, 4), (3, 7)):
        out.append(("K" + str(a) + "," + str(b), a + b, complete_bipartite(a, b), max(a, b)))
    out += [("path 7", 7, [(i, i + 1) for i in range(6)], 4),
            ("wagner, R(3,4)>8", 8, circulant(8, (1, 4)), 3),
            ("cyclic 13, R(3,5)>13", 13, circulant(13, (1, 5)), 4),
            ("petersen", 10, PETERSEN, 4), ("grotzsch", 11, GROTZSCH, 5),
            ("clebsch", 16, folded_cube5(), 5), ("cube 3", 8, cube(3), 4),
            ("cube 4", 16, cube(4), 8), ("heawood", 14, HEAWOOD, 7),
            ("mobius-kantor", 16, MOBIUS_KANTOR, 8), ("pappus", 18, PAPPUS, 9),
            ("dodecahedron", 20, DODECAHEDRON, 8), ("desargues", 20, DESARGUES, 10)]
    return out


# ---------------------------------------------------------------------------
# Generators of damaged witnesses
# ---------------------------------------------------------------------------

def damage_sidon(c, group, label, n, xs):
    base, _ = sidon_witness(n, xs)
    k = len(xs)

    def bad(name, code, ys, header=None, tail=(), entry=base):
        raw = render([header or [n, k], ys] + list(tail))
        c.witness(group, label + ": " + name, code, seal(entry, raw), raw)

    for i in spread(range(k - 1), 3):
        ys = list(xs)
        ys[i], ys[i + 1] = ys[i + 1], ys[i]
        bad("swap at " + str(i), "ORDER", ys)
        ys = list(xs)
        ys[i + 1] = ys[i]
        bad("repeat at " + str(i), "ORDER", ys)
    bad("zero element", "VALUE_RANGE", [0] + list(xs[1:]))
    bad("element N+1", "VALUE_RANGE", list(xs[:-1]) + [n + 1])
    bad("element far beyond N", "VALUE_RANGE", list(xs[:-1]) + [MAX_INT])
    bad("element dropped", "COUNT_MISMATCH", list(xs[:-1]))
    bad("element added", "COUNT_MISMATCH", list(xs) + [n])
    bad("header N+1", "HEADER_MISMATCH", xs, [n + 1, k])
    bad("header k+1", "HEADER_MISMATCH", xs, [n, k + 1])
    bad("header k-1", "HEADER_MISMATCH", xs, [n, k - 1])
    bad("header swapped", "HEADER_MISMATCH", xs, [k, n])
    bad("header short", "ROW_ARITY", xs, [n])
    bad("header long", "ROW_ARITY", xs, [n, k, 1])
    bad("third row", "ROW_COUNT", xs, None, [[1]])
    inflated = dict(base, lower_bound=k + 1)
    bad("claimed bound k+1", "CLAIM_INCONSISTENT", xs, None, (), inflated)
    raw = render([[n, k]])
    c.witness(group, label + ": no element row", "ROW_COUNT", seal(base, raw), raw)

    # Move one element so that some difference repeats; everything else is valid.
    # The repeat is found here through sums (a + d = b + c), not through the
    # difference set that the checker uses.
    found = []
    for i in range(k):
        low = xs[i - 1] + 1 if i else 1
        high = xs[i + 1] - 1 if i + 1 < k else n
        for value in range(low, high + 1):
            ys = list(xs)
            ys[i] = value
            sums = [ys[a] + ys[b] for b in range(k) for a in range(b + 1)]
            if len(set(sums)) < len(sums):
                found.append((i, value, ys))
                break
    for i, value, ys in spread(found, 6):
        bad("collision, element " + str(i) + " -> " + str(value), "SIDON_COLLISION", ys)


def damage_edge_list(c, group, label, problem, header, edges, base):
    """Defects common to both graph formats.  `header` is a list of 3 integers."""
    vertices = base["vertices"] if problem == "552" else base["n"]

    def bad(name, code, rows, head=None, entry=base):
        raw = render([head or header] + [list(r) for r in rows])
        c.witness(group, label + ": " + name, code, seal(entry, raw), raw)

    last = len(edges) - 1
    for i in spread(range(last), 2):
        rows = list(edges)
        rows[i], rows[i + 1] = rows[i + 1], rows[i]
        bad("edges swapped at " + str(i), "ORDER", rows)
        rows = list(edges)
        rows[i + 1] = rows[i]
        bad("edge repeated at " + str(i), "EDGE_DUPLICATE", rows)
    for i in (0, last):
        u, v = edges[i]
        bad("edge " + str(i) + " reversed", "EDGE_ORIENTATION", edges[:i] + [(v, u)] + edges[i + 1:])
        bad("edge " + str(i) + " is a loop", "EDGE_LOOP", edges[:i] + [(u, u)] + edges[i + 1:])
        bad("edge " + str(i) + " hits vertex M", "VALUE_RANGE",
            edges[:i] + [(u, vertices)] + edges[i + 1:])
        bad("edge " + str(i) + " has one end", "ROW_ARITY", edges[:i] + [(u,)] + edges[i + 1:])
        bad("edge " + str(i) + " has three ends", "ROW_ARITY", edges[:i] + [(u, v, v)] + edges[i + 1:])
    bad("last edge missing", "COUNT_MISMATCH", edges[:-1])
    bad("last edge doubled, count not updated", "COUNT_MISMATCH", edges + edges[-1:])
    bad("no edges", "COUNT_MISMATCH", [])
    for i in range(3):
        head = list(header)
        head[i] += 1
        bad("header field " + str(i) + " plus one", "HEADER_MISMATCH", edges, head)
    bad("header short", "ROW_ARITY", edges, header[:2])
    bad("header long", "ROW_ARITY", edges, header + [0])
    bad("ramsey_lb inflated", "CLAIM_INCONSISTENT", edges, None,
        dict(base, ramsey_lb=base["ramsey_lb"] + 1))


def damage_c4(c, group, label, vertices, edges, n):
    base, _ = c4_witness(vertices, edges, n)
    damage_edge_list(c, group, label, "552", [n, vertices, len(edges)], edges, base)
    adj = neighbour_sets(vertices, edges)

    # A new edge uv closes a 4-cycle exactly when a path u-a-b-v exists.
    closing = []
    for u in range(vertices):
        reach = {v for a in adj[u] for b in adj[a] - {u} for v in adj[b] - {a}}
        closing += [(u, v) for v in sorted(reach - adj[u]) if v > u]
    for u, v in spread(closing, 5):
        entry, raw = c4_witness(vertices, sorted(edges + [(u, v)]), n)
        c.witness(group, label + ": C4 through " + str(u) + "-" + str(v), "C4_FOUND", entry, raw)

    tight = [e for e in edges if min(len(adj[e[0]]), len(adj[e[1]])) == vertices - n]
    for edge in spread(tight, 4):
        entry, raw = c4_witness(vertices, [e for e in edges if e != edge], n)
        c.witness(group, label + ": degree lost with " + str(edge), "MIN_DEGREE", entry, raw)
    if n > 1:
        entry, raw = c4_witness(vertices, edges, n - 1)
        c.witness(group, label + ": star size n-1 claimed", "MIN_DEGREE", entry, raw)
    entry, raw = c4_witness(vertices + 1, edges, n + 1)
    c.witness(group, label + ": isolated vertex added", "MIN_DEGREE", entry, raw)
    raw = render([[n, vertices, len(edges)]] + [list(e) for e in edges])
    c.witness(group, label + ": min_deg_req understated", "CLAIM_INCONSISTENT",
              dict(base, min_deg_req=base["min_deg_req"] - 1), raw)


def damage_alpha(c, group, label, vertices, edges, alpha):
    base, _ = alpha_witness(vertices, edges, alpha)
    damage_edge_list(c, group, label, "165", [vertices, len(edges), alpha], edges, base)
    adj = neighbour_sets(vertices, edges)

    closing = [(u, v) for v in range(vertices) for u in range(v)
               if v not in adj[u] and any(w in adj[v] for w in adj[u])]
    for u, v in spread(closing, 5):
        entry, raw = alpha_witness(vertices, sorted(edges + [(u, v)]), alpha)
        c.witness(group, label + ": triangle on " + str(u) + "-" + str(v), "TRIANGLE_FOUND", entry, raw)

    for claim, code in ((alpha - 1, "ALPHA_EXCEEDED"), (alpha + 1, "ALPHA_NOT_ATTAINED"),
                        (vertices, "ALPHA_NOT_ATTAINED"), (0, "ALPHA_EXCEEDED")):
        entry, raw = alpha_witness(vertices, edges, claim)
        c.witness(group, label + ": alpha claimed " + str(claim), code, entry, raw)
    # An isolated vertex joins every independent set, so alpha goes up by one.
    entry, raw = alpha_witness(vertices + 1, edges, alpha)
    c.witness(group, label + ": isolated vertex added", "ALPHA_EXCEEDED", entry, raw)
    # So does a vertex outside a maximum independent set once its edges are gone.
    inside = set(independence_number(adj)[0])
    for v in spread([v for v in range(vertices) if v not in inside], 2):
        entry, raw = alpha_witness(vertices, [e for e in edges if v not in e], alpha)
        c.witness(group, label + ": edges at " + str(v) + " removed", "ALPHA_EXCEEDED", entry, raw)
    raw = render([[vertices, len(edges), alpha]] + [list(e) for e in edges])
    c.witness(group, label + ": ramsey_k inflated", "CLAIM_INCONSISTENT",
              dict(base, ramsey_k=alpha + 2), raw)


def damage_text(c, group, label, entry, raw):
    """Formatting defects: the numbers may be right, the bytes are not canonical."""
    lines = raw[:-1].split(b"\n")
    first, rest = raw.split(b" ", 1)
    mid = len(lines) - 1

    def relined(index, line):
        return b"\n".join(lines[:index] + [line] + lines[index + 1:]) + b"\n"

    last_token = lines[mid].split(b" ")[-1]
    stem = lines[mid][:-len(last_token)]
    cases = [
        ("empty file", "TEXT_EMPTY", b""),
        ("only a newline", "TEXT_BLANK_LINE", b"\n"),
        ("CRLF everywhere", "TEXT_CR", raw.replace(b"\n", b"\r\n")),
        ("CRLF on the last line", "TEXT_CR", raw[:-1] + b"\r\n"),
        ("lone CR separator", "TEXT_CR", raw.replace(b"\n", b"\r", 1)),
        ("tab separator", "TEXT_TAB", raw.replace(b" ", b"\t", 1)),
        ("trailing tab", "TEXT_TAB", raw[:-1] + b"\t\n"),
        ("vertical tab", "TEXT_CONTROL", raw.replace(b" ", b"\x0b", 1)),
        ("form feed", "TEXT_CONTROL", raw + b"\x0c\n"),
        ("NUL byte", "TEXT_CONTROL", raw[:-1] + b"\0\n"),
        ("DEL byte", "TEXT_CONTROL", raw[:-1] + b"\x7f\n"),
        ("no final newline", "TEXT_NO_FINAL_NEWLINE", raw[:-1]),
        ("trailing space before EOF", "TEXT_NO_FINAL_NEWLINE", raw + b" "),
        ("extra final blank line", "TEXT_BLANK_LINE", raw + b"\n"),
        ("leading blank line", "TEXT_BLANK_LINE", b"\n" + raw),
        ("blank line after header", "TEXT_BLANK_LINE", raw.replace(b"\n", b"\n\n", 1)),
        ("line of one space", "TEXT_BLANK_LINE", raw + b" \n"),
        ("trailing space on header", "TEXT_TRAILING_SPACE", relined(0, lines[0] + b" ")),
        ("trailing space on last line", "TEXT_TRAILING_SPACE", raw[:-1] + b" \n"),
        ("leading space on header", "TEXT_LEADING_SPACE", b" " + raw),
        ("leading space on last line", "TEXT_LEADING_SPACE", relined(mid, b" " + lines[mid])),
        ("double space", "TEXT_DOUBLE_SPACE", raw.replace(b" ", b"  ", 1)),
        ("plus sign in header", "INT_SIGN", b"+" + raw),
        ("plus sign in last token", "INT_SIGN", relined(mid, stem + b"+" + last_token)),
        ("minus sign", "INT_SIGN", relined(mid, stem + b"-" + last_token)),
        ("leading zero in header", "INT_LEADING_ZERO", b"0" + raw),
        ("leading zero in last token", "INT_LEADING_ZERO", relined(mid, stem + b"0" + last_token)),
        ("double zero", "INT_LEADING_ZERO", relined(mid, stem + b"00")),
        ("value 10^9+1", "INT_OVERSIZED", b"1000000001 " + rest),
        ("20-digit value", "INT_OVERSIZED", b"9" * 20 + b" " + rest),
        ("21-digit value", "INT_OVERSIZED", b"1" + b"0" * 20 + b" " + rest),
        ("5000-digit value", "INT_OVERSIZED", b"7" * 5000 + b" " + rest),
        ("21 zeros", "INT_OVERSIZED", b"0" * 21 + b" " + rest),
        ("decimal point", "INT_SYNTAX", first + b".0 " + rest),
        ("exponent", "INT_SYNTAX", b"1e3 " + rest),
        ("hexadecimal", "INT_SYNTAX", b"0x1f " + rest),
        ("digit underscore", "INT_SYNTAX", b"1_0 " + rest),
        ("comma separator", "INT_SYNTAX", raw.replace(b" ", b",", 1)),
        ("comment line", "INT_SYNTAX", b"# comment\n" + raw),
        ("arabic-indic digits", "TEXT_NON_ASCII", "\u0663\u0669 ".encode("utf-8") + rest),
        ("fullwidth digit", "TEXT_NON_ASCII", "\uff13 ".encode("utf-8") + rest),
        ("superscript two", "TEXT_NON_ASCII", first + "\u00b2 ".encode("utf-8") + rest),
        ("no-break space", "TEXT_NON_ASCII", raw.replace(b" ", "\u00a0".encode("utf-8"), 1)),
        ("UTF-8 byte order mark", "TEXT_NON_ASCII", b"\xef\xbb\xbf" + raw),
        ("UTF-16", "TEXT_NON_ASCII", raw.decode("ascii").encode("utf-16")),
        ("over the size limit", "SIZE_LIMIT", raw + b"1\n" * (MAX_WITNESS_BYTES // 2)),
    ]
    for name, code, data in cases:
        c.witness(group, label + ": " + name, code, seal(entry, data), data)
    # Seal defects: here the entry is left alone.
    flipped = bytes([raw[0] ^ 1]) + raw[1:]
    c.witness(group, label + ": one bit flipped", "SHA_MISMATCH", entry, flipped)
    c.witness(group, label + ": one byte appended", "BYTES_MISMATCH", entry, raw + b"\n")
    c.witness(group, label + ": one byte cut", "BYTES_MISMATCH", entry, raw[:-1])
    c.witness(group, label + ": manifest length off by one", "BYTES_MISMATCH",
              dict(entry, bytes=entry["bytes"] + 1), raw)
    digest = entry["sha256"]
    c.witness(group, label + ": manifest digest altered", "SHA_MISMATCH",
              dict(entry, sha256=digest[:-1] + ("0" if digest[-1] != "0" else "1")), raw)


# ---------------------------------------------------------------------------
# Manifest controls
# ---------------------------------------------------------------------------

def manifest_doc(catalog=PINNED_CATALOG):
    return {"wave": WAVE, "problems": list(PROBLEMS), "witness_count": len(catalog),
            "witnesses": [dict(entry) for entry in catalog]}


def dump(doc, **options):
    options.setdefault("indent", 2)
    return (json.dumps(doc, **options) + "\n").encode("ascii")


def escape_key(key, positions):
    return "".join("\\u%04x" % ord(ch) if i in positions else ch for i, ch in enumerate(key))


PATH_ATTACKS = (
    ("empty", "", "PATH_EMPTY"),
    ("absolute", "/etc/passwd", "PATH_ABSOLUTE"),
    ("absolute witness", "/witnesses/e155_n650_k29.txt", "PATH_ABSOLUTE"),
    ("double leading slash", "//witnesses/e155_n650_k29.txt", "PATH_ABSOLUTE"),
    ("parent", "../witnesses/e155_n650_k29.txt", "PATH_DOT_SEGMENT"),
    ("parent inside", "witnesses/../witnesses/e155_n650_k29.txt", "PATH_DOT_SEGMENT"),
    ("deep parent", "witnesses/../../../../etc/passwd", "PATH_DOT_SEGMENT"),
    ("only parent", "..", "PATH_DOT_SEGMENT"),
    ("only dot", ".", "PATH_DOT_SEGMENT"),
    ("dot prefix", "./witnesses/e155_n650_k29.txt", "PATH_DOT_SEGMENT"),
    ("dot inside", "witnesses/./e155_n650_k29.txt", "PATH_DOT_SEGMENT"),
    ("dot at end", "witnesses/e155_n650_k29.txt/.", "PATH_DOT_SEGMENT"),
    ("parent at end", "witnesses/..", "PATH_DOT_SEGMENT"),
    ("double slash", "witnesses//e155_n650_k29.txt", "PATH_EMPTY_SEGMENT"),
    ("trailing slash", "witnesses/e155_n650_k29.txt/", "PATH_EMPTY_SEGMENT"),
    ("backslash", "witnesses\\e155_n650_k29.txt", "PATH_BACKSLASH"),
    ("backslash parent", "..\\e155_n650_k29.txt", "PATH_BACKSLASH"),
    ("UNC", "\\\\host\\share", "PATH_BACKSLASH"),
    ("NUL suffix", "witnesses/e155_n650_k29.txt\0", "PATH_NUL"),
    ("NUL inside", "witnesses/e155\0_n650_k29.txt", "PATH_NUL"),
    ("newline", "witnesses/e155_n650_k29.txt\n", "PATH_CHAR"),
    ("carriage return", "witnesses/e155_n650_k29.txt\r", "PATH_CHAR"),
    ("tab", "witnesses/\te155_n650_k29.txt", "PATH_CHAR"),
    ("escape byte", "witnesses/\x1b[31m.txt", "PATH_CHAR"),
    ("DEL", "witnesses/e155\x7f.txt", "PATH_CHAR"),
    ("leading space", " witnesses/e155_n650_k29.txt", "PATH_CHAR"),
    ("drive letter", "C:/witnesses/e155_n650_k29.txt", "PATH_CHAR"),
    ("home", "~/e155_n650_k29.txt", "PATH_CHAR"),
    ("percent escape", "witnesses/%2e%2e/e155_n650_k29.txt", "PATH_CHAR"),
    ("cyrillic e", "witnesses/\u0435155_n650_k29.txt", "PATH_CHAR"),
    ("fullwidth dots", "\uff0e\uff0e/e155_n650_k29.txt", "PATH_CHAR"),
    ("division slash", "witnesses\u2215e155_n650_k29.txt", "PATH_CHAR"),
    ("right-to-left mark", "witnesses/\u200fe155_n650_k29.txt", "PATH_CHAR"),
    ("lone surrogate", "witnesses/\ud800.txt", "PATH_CHAR"),
    ("too long", "a" * 256, "PATH_LENGTH"),
    ("other name", "witnesses/e155_n650_k30.txt", "PIN_ENTRY"),
    ("other case", "witnesses/E155_n650_k29.txt", "PIN_ENTRY"),
    ("other directory", "witness/e155_n650_k29.txt", "PIN_ENTRY"),
    ("no directory", "e155_n650_k29.txt", "PIN_ENTRY"),
    ("three dots", ".../e155_n650_k29.txt", "PIN_ENTRY"),
    ("path of another witness", "witnesses/e155_n750_k31.txt", "DUPLICATE_PATH"),
)


def manifest_controls(c):
    good = dump(manifest_doc())
    text = good.decode("ascii")

    # Accepted: the same document in other JSON spellings.
    c.manifest("manifest", "indented", None, good)
    c.manifest("manifest", "compact", None, dump(manifest_doc(), indent=None, separators=(",", ":")))
    c.manifest("manifest", "keys sorted", None, dump(manifest_doc(), sort_keys=True))
    c.manifest("manifest", "indent 7", None, dump(manifest_doc(), indent=7))
    c.manifest("manifest", "no final newline", None, good[:-1])
    c.manifest("manifest", "single escaped key, no duplicate", None,
               text.replace('"path"', '"\\u0070ath"', 1).encode("ascii"))
    c.manifest("manifest", "escaped slash in value", None,
               text.replace("witnesses/e155_n650", "witnesses\\/e155_n650", 1).encode("ascii"))
    c.manifest("manifest", "padded to exactly the size limit", None,
               good + b" " * (MAX_MANIFEST_BYTES - len(good)))
    c.manifest("size", "manifest one byte over the limit", "SIZE_LIMIT",
               good + b" " * (MAX_MANIFEST_BYTES + 1 - len(good)))

    # Syntax and value-type defects.
    wave_line = '"wave": "' + WAVE + '"'
    for name, code, raw in (
            ("empty", "JSON_SYNTAX", b""),
            ("truncated", "JSON_SYNTAX", good[:-3]),
            ("trailing comma", "JSON_SYNTAX", good.replace(b"\n  ]\n}", b",\n  ]\n}")),
            ("second document", "JSON_SYNTAX", good + b"{}"),
            ("trailing garbage", "JSON_SYNTAX", good + b"x"),
            ("comment", "JSON_SYNTAX", b"// w10\n" + good),
            ("single quotes", "JSON_SYNTAX", good.replace(b'"', b"'")),
            ("raw newline in string", "JSON_SYNTAX", good.replace(b"erdos_1228", b"erdos\n1228")),
            ("bad escape", "JSON_SYNTAX", good.replace(b"erdos_1228", b"erdos\\x5f1228")),
            ("leading zero", "JSON_SYNTAX", good.replace(b'"bytes": 115', b'"bytes": 0115')),
            ("plus sign", "JSON_SYNTAX", good.replace(b'"bytes": 115', b'"bytes": +115')),
            ("hexadecimal", "JSON_SYNTAX", good.replace(b'"bytes": 115', b'"bytes": 0x73')),
            ("capital True", "JSON_SYNTAX", good.replace(b'"bytes": 115', b'"bytes": True')),
            ("NUL after document", "JSON_SYNTAX", good + b"\0"),
            ("byte order mark", "MANIFEST_NON_ASCII", b"\xef\xbb\xbf" + good),
            ("UTF-16", "MANIFEST_NON_ASCII", text.encode("utf-16")),
            ("raw non-ASCII string", "MANIFEST_NON_ASCII", good.replace(b"erdos", "erd\u0151s".encode("utf-8"), 1)),
            ("invalid UTF-8", "MANIFEST_NON_ASCII", good + b"\xff"),
            ("fullwidth digits", "MANIFEST_NON_ASCII",
             good.replace(b'"bytes": 115', '"bytes": \uff11\uff11\uff15'.encode("utf-8"))),
            ("60000 open brackets", "JSON_DEPTH", b"[" * 60000),
            ("nested objects", "JSON_DEPTH", b'{"a":' * 9 + b"1" + b"}" * 9),
            ("deep value in wave", "JSON_DEPTH", text.replace(wave_line, '"wave": ' + "[" * 8 + "]" * 8).encode("ascii"))):
        c.manifest("json", name, code, raw)
    for name, token, code in (
            ("float", "115.0", "JSON_FLOAT"), ("fraction", "114.999", "JSON_FLOAT"),
            ("exponent", "115e0", "JSON_FLOAT"), ("negative exponent", "1150E-1", "JSON_FLOAT"),
            ("overflowing float", "1e999", "JSON_FLOAT"), ("negative zero float", "-0.0", "JSON_FLOAT"),
            ("NaN", "NaN", "JSON_CONSTANT"), ("Infinity", "Infinity", "JSON_CONSTANT"),
            ("-Infinity", "-Infinity", "JSON_CONSTANT"),
            ("negative", "-115", "INT_SIGN"), ("negative zero", "-0", "INT_SIGN"),
            ("10^9+1", "1000000001", "INT_OVERSIZED"), ("20 digits", "9" * 20, "INT_OVERSIZED"),
            ("21 digits", "1" + "0" * 20, "INT_OVERSIZED"), ("5000 digits", "8" * 5000, "INT_OVERSIZED"),
            ("largest integer", "1000000000", "PIN_ENTRY"), ("zero", "0", "PIN_ENTRY"),
            ("true", "true", "FIELD_TYPE"), ("false", "false", "FIELD_TYPE"), ("null", "null", "FIELD_TYPE"),
            ("string", '"115"', "FIELD_TYPE"), ("list", "[115]", "FIELD_TYPE"), ("object", "{}", "FIELD_TYPE")):
        c.manifest("json", "bytes is " + name, code,
                   text.replace('"bytes": 115', '"bytes": ' + token).encode("ascii"))
        c.manifest("json", "witness_count is " + name, "PIN_COUNT" if code == "PIN_ENTRY" else code,
                   text.replace('"witness_count": 15', '"witness_count": ' + token).encode("ascii"))

    # Duplicate keys, spelled plainly and through \u escapes.
    def duplicates(where, start, keys):
        for key in keys:
            at = text.index('"' + key + '":', start)
            for style, spots in (("plain", ()), ("first letter escaped", (0,)),
                                 ("fully escaped", range(len(key)))):
                extra = '"' + escape_key(key, spots) + '": 1, '
                if style == "fully escaped" and len(key) == 1:
                    extra = '"\\u%04X": 2, ' % ord(key)
                raw = (text[:at] + extra + text[at:]).encode("ascii")
                c.manifest("duplicate-key", where + " " + key + ", " + style, "JSON_DUPLICATE_KEY", raw)
        key = keys[0]
        at = text.index('"' + key + '":', start)
        end = text.index(",", at) + 1
        c.manifest("duplicate-key", where + " " + key + ", identical value", "JSON_DUPLICATE_KEY",
                   (text[:end] + text[at:end] + text[end:]).encode("ascii"))

    duplicates("top", 0, ("wave", "problems", "witness_count", "witnesses"))
    for problem in PROBLEMS:
        start = text.index('"problem": "' + problem + '"')
        duplicates("#" + problem, start, fields_for(problem))

    # Shape defects.
    def edited(group, name, code, edit):
        doc = manifest_doc()
        edit(doc)
        c.manifest(group, name, code, dump(doc))

    for name, value in (("list", []), ("string", "x"), ("number", 7), ("null", None), ("true", True)):
        c.manifest("schema", "document is " + name, "FIELD_TYPE", dump(value))
    c.manifest("schema", "document wrapped in a list", "FIELD_TYPE", dump([manifest_doc()]))
    for key in ("wave", "problems", "witness_count", "witnesses"):
        edited("schema", "missing " + key, "FIELD_MISSING", lambda d, key=key: d.pop(key))
        for name, value in (("null", None), ("true", True), ("object", {"a": 1})):
            if key == "witness_count" and name != "object":
                continue  # already covered above, byte for byte
            edited("schema", key + " is " + name, "FIELD_TYPE",
                   lambda d, key=key, value=value: d.update({key: value}))
    for key in ("extra", "Wave", "wave ", "", "__proto__", "witness"):
        edited("schema", "extra top key " + ascii(key), "FIELD_EXTRA", lambda d, key=key: d.update({key: 1}))
    edited("schema", "problems holds integers", "FIELD_TYPE", lambda d: d.update(problems=[155, 552, 165]))
    edited("schema", "wave is a number", "FIELD_TYPE", lambda d: d.update(wave=1228))
    for problem, index in (("155", 0), ("552", 5), ("165", 10)):
        for key in fields_for(problem):
            edited("schema", "#" + problem + " missing " + key, "FIELD_MISSING",
                   lambda d, i=index, key=key: d["witnesses"][i].pop(key))
            wrong = 5 if key in STRING_FIELDS else str(PINNED_CATALOG[index][key])
            for name, value in (("other type", wrong), ("true", True), ("null", None)):
                if index == 0 and key == "bytes":
                    continue  # already covered above, byte for byte
                edited("schema", "#" + problem + " " + key + " is " + name, "FIELD_TYPE",
                       lambda d, i=index, key=key, value=value: d["witnesses"][i].update({key: value}))
        edited("schema", "#" + problem + " extra field", "FIELD_EXTRA",
               lambda d, i=index: d["witnesses"][i].update(note="x"))
        edited("schema", "#" + problem + " entry is a list", "FIELD_TYPE",
               lambda d, i=index: d["witnesses"].__setitem__(i, []))
        edited("schema", "#" + problem + " entry is null", "FIELD_TYPE",
               lambda d, i=index: d["witnesses"].__setitem__(i, None))
        digest = PINNED_CATALOG[index]["sha256"]
        for name, value in (("uppercase", digest.upper()), ("short", digest[:-1]), ("long", digest + "0"),
                            ("empty", ""), ("non-hex", "g" + digest[1:]), ("prefixed", "0x" + digest[2:])):
            edited("schema", "#" + problem + " sha256 " + name, "FIELD_SHA_FORMAT",
                   lambda d, i=index, value=value: d["witnesses"][i].update(sha256=value))
    edited("schema", "#165 field in a #155 entry", "FIELD_EXTRA", lambda d: d["witnesses"][0].update(alpha=9))
    edited("schema", "unknown problem", "ENTRY_PROBLEM", lambda d: d["witnesses"][0].update(problem="156"))
    edited("schema", "problem with a space", "ENTRY_PROBLEM", lambda d: d["witnesses"][0].update(problem="155 "))
    edited("schema", "#155 entry relabelled #165", "FIELD_MISSING", lambda d: d["witnesses"][0].update(problem="165"))

    for name, path, code in PATH_ATTACKS:
        edited("path", name, code, lambda d, path=path: d["witnesses"][0].update(path=path))

    # Catalog tampering: well-formed documents that state something else.
    for wave in ("erdos_1228_w9", "erdos_1228_w11", "ERDOS_1228_W10", "erdos_1228_w10 ", ""):
        edited("catalog", "wave " + ascii(wave), "PIN_WAVE", lambda d, wave=wave: d.update(wave=wave))
    for problems in ([], ["155"], ["155", "552"], ["155", "165", "552"], ["165", "552", "155"],
                     ["155", "552", "165", "165"], ["155", "552", "166"], ["155", "552", "165 "]):
        edited("catalog", "problems " + ",".join(problems), "PIN_PROBLEMS",
               lambda d, problems=problems: d.update(problems=problems))
    for count in (1, 14, 16, 150):
        edited("catalog", "witness_count " + str(count), "PIN_COUNT",
               lambda d, count=count: d.update(witness_count=count))
    for index, pinned in enumerate(PINNED_CATALOG):
        label = pinned["path"].split("/")[1]
        for key in pinned:
            if key in ("problem", "path"):
                continue
            if key == "sha256":
                value = pinned[key][::-1]
            else:
                value = pinned[key] + 1
            edited("catalog", label + " " + key + " altered", "PIN_ENTRY",
                   lambda d, i=index, key=key, value=value: d["witnesses"][i].update({key: value}))
        edited("catalog", label + " renamed", "PIN_ENTRY",
               lambda d, i=index, pinned=pinned: d["witnesses"][i].update(path=pinned["path"] + ".bak"))
        edited("catalog", label + " dropped", "PIN_COUNT", lambda d, i=index: d["witnesses"].pop(i))
        edited("catalog", label + " listed twice", "DUPLICATE_PATH",
               lambda d, i=index: d["witnesses"].insert(i, dict(d["witnesses"][i])))
    for index in range(len(PINNED_CATALOG) - 1):
        def swap(d, i=index):
            w = d["witnesses"]
            w[i], w[i + 1] = w[i + 1], w[i]
        edited("catalog", "entries " + str(index) + " and " + str(index + 1) + " swapped", "PIN_ENTRY", swap)
    edited("catalog", "no witnesses", "PIN_COUNT", lambda d: d.update(witnesses=[]))
    edited("catalog", "sixteenth witness", "PIN_COUNT",
           lambda d: d["witnesses"].append(dict(d["witnesses"][0], path="witnesses/new.txt")))
    edited("catalog", "stronger #155 claim", "PIN_ENTRY", lambda d: d["witnesses"][0].update(k=30, lower_bound=30))


# ---------------------------------------------------------------------------
# File-system controls
# ---------------------------------------------------------------------------

def snapshot(root, manifest_arg):
    """Description of a directory tree: names, file types, contents, link targets."""
    out = [("manifest argument", manifest_arg.replace(root, "ROOT"))]
    for folder, folders, files in os.walk(root):
        folders.sort()
        for name in sorted(folders + files):
            full = os.path.join(folder, name)
            mode = os.lstat(full).st_mode
            if stat.S_ISLNK(mode):
                content = os.readlink(full).replace(root, "ROOT")
            elif stat.S_ISREG(mode):
                with open(full, "rb") as handle:
                    content = hashlib.sha256(handle.read()).hexdigest()
            else:
                content = ""
            out.append((os.path.relpath(full, root), stat.S_IFMT(mode), content))
    return out


def write_file(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as handle:
        handle.write(data)


def filesystem_controls(c, scratch):
    pieces = (sidon_witness(12, [1, 2, 5, 10, 12], "witnesses/a.txt"),
              c4_witness(10, PETERSEN, 7, "witnesses/deep/b.txt"),
              alpha_witness(5, circulant(5, (1,)), 2, "c.txt"))
    catalog = tuple(entry for entry, _ in pieces)
    good_manifest = dump(manifest_doc(catalog))
    counter = [0]

    def scene(name, code, change=None, argument="manifest.json", group="filesystem"):
        counter[0] += 1
        root = os.path.join(scratch, "t" + str(counter[0]))
        tree = os.path.join(root, "tree")
        write_file(os.path.join(tree, "manifest.json"), good_manifest)
        for entry, raw in pieces:
            write_file(os.path.join(tree, entry["path"]), raw)
        if change is not None:
            change(tree)
        arg = argument if argument.startswith("/dev/") else tree + "/" + argument
        identity = ("tree", snapshot(root, arg))
        if code is None:
            c.accept(group, name, identity, lambda: verify_tree(arg, catalog))
        else:
            c.reject(group, name, code, identity, lambda: verify_tree(arg, catalog))

    def move_and_link(relative, target_name, absolute=False):
        def change(tree):
            here = os.path.join(tree, relative)
            away = os.path.join(os.path.dirname(here), target_name)
            os.rename(here, away)
            os.symlink(away if absolute else target_name, here)
        return change

    def replace_with(relative, maker):
        def change(tree):
            here = os.path.join(tree, relative)
            os.rename(here, os.path.join(os.path.dirname(tree), "moved"))
            maker(here)
        return change

    def content(relative, edit):
        def change(tree):
            here = os.path.join(tree, relative)
            with open(here, "rb") as handle:
                data = handle.read()
            write_file(here, edit(data))
        return change

    def link_tree(tree):
        os.symlink("tree", os.path.join(os.path.dirname(tree), "alias"))

    scene("clean tree", None)
    scene("dotted manifest directory", None, None, "./manifest.json")
    scene("manifest directory reached through a link", None, link_tree, "../alias/manifest.json")
    scene("unrelated extra file", None, lambda t: write_file(os.path.join(t, "README"), b"hello\n"))
    scene("manifest under another name", None,
          lambda t: os.rename(os.path.join(t, "manifest.json"), os.path.join(t, "m2.json")), "m2.json")

    files = ("manifest.json",) + tuple(entry["path"] for entry in catalog)
    for relative in files:
        scene(relative + " is a relative symlink", "FS_SYMLINK", move_and_link(relative, "real.txt"))
        scene(relative + " is an absolute symlink", "FS_SYMLINK", move_and_link(relative, "real.txt", True))
        scene(relative + " is a dangling symlink", "FS_SYMLINK",
              replace_with(relative, lambda p: os.symlink("nowhere", p)))
        scene(relative + " links to itself", "FS_SYMLINK",
              replace_with(relative, lambda p: os.symlink(os.path.basename(p), p)))
        scene(relative + " links to /dev/zero", "FS_SYMLINK",
              replace_with(relative, lambda p: os.symlink("/dev/zero", p)))
        scene(relative + " is a directory", "FS_DIRECTORY", replace_with(relative, os.mkdir))
        scene(relative + " is a FIFO", "FS_FIFO", replace_with(relative, os.mkfifo))
        scene(relative + " is missing", "FS_MISSING", replace_with(relative, lambda p: None))
        scene(relative + " is oversized", "SIZE_LIMIT",
              content(relative, lambda data: data + b" " * (MAX_WITNESS_BYTES + 1 - len(data))), group="size")
    for relative in files[1:]:
        scene(relative + " one bit flipped", "SHA_MISMATCH",
              content(relative, lambda data: data[:-2] + bytes([data[-2] ^ 1]) + data[-1:]))
        scene(relative + " truncated", "BYTES_MISMATCH", content(relative, lambda data: data[:-1]))
        scene(relative + " extended", "BYTES_MISMATCH", content(relative, lambda data: data + b"\n"))
        scene(relative + " emptied", "BYTES_MISMATCH", content(relative, lambda data: b""))
        scene(relative + " padded to exactly the size limit", "BYTES_MISMATCH",
              content(relative, lambda data: data + b" " * (MAX_WITNESS_BYTES - len(data))), group="size")
    for folder in ("witnesses", "witnesses/deep"):
        scene(folder + " is a relative symlink", "FS_SYMLINK", move_and_link(folder, "real"))
        scene(folder + " is an absolute symlink", "FS_SYMLINK", move_and_link(folder, "real", True))
        scene(folder + " is a file", "FS_NOT_DIRECTORY", replace_with(folder, lambda p: write_file(p, b"x")))
        scene(folder + " is a FIFO", "FS_NOT_DIRECTORY", replace_with(folder, os.mkfifo))
        scene(folder + " is missing", "FS_MISSING", replace_with(folder, lambda p: None))
    scene("manifest is /dev/null", "FS_NOT_REGULAR", None, "/dev/null")
    scene("manifest argument names a directory", "FS_DIRECTORY", None, "witnesses")
    scene("manifest argument ends in a slash", "FS_NAME", None, "manifest.json/")
    scene("manifest argument ends in ..", "FS_NAME", None, "witnesses/..")
    scene("manifest argument holds NUL", "FS_NAME", None, "manifest.json\0")
    scene("manifest argument does not exist", "FS_MISSING", None, "absent.json")
    scene("manifest directory does not exist", "FS_IO", None, "absent/manifest.json")
    scene("manifest name too long for the system", "FS_IO", None, "m" * 300)

    # Reader size boundary, on both sides.
    folder = os.path.join(scratch, "sizes")
    os.mkdir(folder)
    fd = os.open(folder, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for limit in (1, 100, MAX_WITNESS_BYTES):
            for size in (limit - 1, limit, limit + 1):
                name = str(limit) + "-" + str(size)
                write_file(os.path.join(folder, name), b"1" * size)
                identity = ("size", limit, size)

                def action(name=name, limit=limit, size=size):
                    if read_regular_at(fd, name, limit) != b"1" * size:
                        raise ValueError("short read")
                if size > limit:
                    c.reject("size", "reader limit " + name, "SIZE_LIMIT", identity, action)
                else:
                    c.accept("size", "reader limit " + name, identity, action)
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# Stages
# ---------------------------------------------------------------------------

def self_contained_controls(c, scratch):
    for name, n, xs in sidon_fixtures():
        entry, raw = sidon_witness(n, xs)
        c.witness("#155", name, None, entry, raw)
    for name, vertices, edges, degree in c4_fixtures():
        entry, raw = c4_witness(vertices, edges, vertices - degree)
        c.witness("#552", name, None, entry, raw)
    for name, vertices, edges, alpha in alpha_fixtures():
        entry, raw = alpha_witness(vertices, edges, alpha)
        c.witness("#165", name, None, entry, raw)
    entry, raw = c4_witness(10, PETERSEN, 9)
    c.witness("#552", "petersen with degree to spare", None, entry, raw)

    for ruler in (GOLOMB[5], GOLOMB[7], GOLOMB[9]):
        damage_sidon(c, "#155", "ruler of " + str(len(ruler)) + " marks",
                     ruler[-1] + 1, [m + 1 for m in ruler])
    damage_sidon(c, "#155", "mian-chowla", 210, list(MIAN_CHOWLA))
    for n, xs in ((3, [1, 2, 3]), (9, [1, 5, 9]), (6, [1, 2, 5, 6]), (100, [1, 3, 50, 52])):
        entry, raw = sidon_witness(n, xs)
        c.witness("#155", "not Sidon " + str(xs), "SIDON_COLLISION", entry, raw)
    raw = render([[0, 1], [1]])
    c.witness("#155", "N = 0", "HEADER_RANGE", make_entry("155", "s.txt", raw, (0, 1, 1)), raw)
    raw = render([[5, 0], [1]])
    c.witness("#155", "k = 0", "HEADER_RANGE", make_entry("155", "s.txt", raw, (5, 0, 0)), raw)

    c4 = {item[0]: item[1:] for item in c4_fixtures()}
    for name in ("petersen", "heawood", "friendship 3", "polarity q=5"):
        vertices, edges, degree = c4[name]
        damage_c4(c, "#552", name, vertices, edges, vertices - degree)
    for name, vertices, edges, degree in (
            ("square", 4, circulant(4, (1,)), 2), ("K4", 4, circulant(4, (1, 2)), 3),
            ("K2,3", 5, complete_bipartite(2, 3), 2), ("cube", 8, cube(3), 3),
            ("wagner", 8, circulant(8, (1, 4)), 3), ("K5", 5, circulant(5, (1, 2)), 4)):
        entry, raw = c4_witness(vertices, edges, vertices - degree)
        c.witness("#552", name + " contains C4", "C4_FOUND", entry, raw)
    raw = render([[0, 3, 0]])
    c.witness("#552", "star size 0", "HEADER_RANGE", make_entry("552", "c.txt", raw, (0, 3, 0, 3, 4)), raw)

    graphs = {item[0]: item[1:] for item in alpha_fixtures()}
    for name in ("petersen", "cyclic 13, R(3,5)>13", "clebsch", "grotzsch"):
        vertices, edges, alpha = graphs[name]
        damage_alpha(c, "#165", name, vertices, edges, alpha)
    for name, vertices, edges, alpha in (
            ("triangle", 3, circulant(3, (1,)), 1), ("K4", 4, circulant(4, (1, 2)), 1),
            ("friendship 2", 5, friendship(2), 2), ("cyclic 7 {1,2}", 7, circulant(7, (1, 2)), 2)):
        entry, raw = alpha_witness(vertices, edges, alpha)
        c.witness("#165", name + " has a triangle", "TRIANGLE_FOUND", entry, raw)
    for vertices in (0, MAX_VERTICES + 1, MAX_INT):
        raw = render([[vertices, 0, vertices]])
        entry = make_entry("165", "t.txt", raw, (vertices, 0, vertices, vertices + 1, vertices + 1))
        c.witness("#165", "vertex count " + str(vertices), "HEADER_RANGE", entry, raw)

    # The independent-set certificate check, called directly.
    adj = neighbour_sets(10, PETERSEN)
    members = sorted(independence_number(adj)[0])
    outsider = next(v for v in range(10) if v not in members)
    for name, code, claimed in (
            ("one short", "CERT_SIZE", members[:-1]), ("repeated member", "CERT_SIZE", members[:-1] + members[:1]),
            ("one too many", "CERT_SIZE", members + [outsider]), ("empty", "CERT_SIZE", []),
            ("vertex out of range", "CERT_RANGE", members[:-1] + [10]),
            ("negative vertex", "CERT_RANGE", members[:-1] + [-1]),
            ("adjacent pair", "CERT_NOT_INDEPENDENT", [0, 1, 7, 8]),
            ("neighbourhood plus centre", "CERT_NOT_INDEPENDENT", [0] + sorted(adj[0]))):
        c.reject("#165", "certificate " + name, code, ("certificate", claimed),
                 lambda claimed=claimed: check_independent_set(adj, claimed, 4))
    c.accept("#165", "certificate", ("certificate", members), lambda: check_independent_set(adj, members, 4))

    entry, raw = sidon_witness(35, [m + 1 for m in GOLOMB[7]])
    damage_text(c, "format", "#155 ruler", entry, raw)
    entry, raw = c4_witness(14, HEAWOOD, 11)
    damage_text(c, "format", "#552 heawood", entry, raw)
    entry, raw = alpha_witness(13, circulant(13, (1, 5)), 4)
    damage_text(c, "format", "#165 cyclic 13", entry, raw)

    manifest_controls(c)
    filesystem_controls(c, scratch)


def real_witness_controls(c, results, scratch):
    """Damage the real, already verified witnesses."""
    contents = {}
    for entry, raw, _ in results:
        label = entry["path"].split("/")[1]
        contents[entry["path"]] = raw
        rows = parse_rows(raw)
        c.accept("real", label, ("real", raw), lambda entry=entry, raw=raw: check_witness(entry, raw))
        if entry["problem"] == "155":
            damage_sidon(c, "real #155", label, entry["n"], rows[1])
        elif entry["problem"] == "552":
            damage_c4(c, "real #552", label, entry["vertices"], [tuple(r) for r in rows[1:]], entry["star_n"])
        else:
            damage_alpha(c, "real #165", label, entry["n"], [tuple(r) for r in rows[1:]], entry["alpha"])

    # One copied tree, one damaged file at a time, against the pinned catalog.
    tree = os.path.join(scratch, "real")
    manifest = os.path.join(tree, "manifest.json")
    write_file(manifest, dump(manifest_doc()))
    for path, raw in contents.items():
        write_file(os.path.join(tree, path), raw)
    c.accept("real", "copied tree", ("real tree",), lambda: verify_tree(manifest, PINNED_CATALOG))
    paths = list(contents)
    for index, path in enumerate(paths):
        raw = contents[path]
        full = os.path.join(tree, path)
        for name, code, data in (
                ("last digit changed", "SHA_MISMATCH", raw[:-2] + bytes([raw[-2] ^ 1]) + raw[-1:]),
                ("replaced by its neighbour", "BYTES_MISMATCH", contents[paths[index - 1]])):
            write_file(full, data)
            c.reject("real tree", path + " " + name, code, ("real tree", path, data),
                     lambda: verify_tree(manifest, PINNED_CATALOG))
        write_file(full, raw)
        moved = full + ".moved"
        os.rename(full, moved)
        os.symlink(os.path.basename(moved), full)
        c.reject("real tree", path + " symlinked", "FS_SYMLINK", ("real tree", path, "symlink"),
                 lambda: verify_tree(manifest, PINNED_CATALOG))
        os.unlink(full)
        os.rename(moved, full)


def exhaustive_alpha(adj, live):
    """Independence number by plain recursion, no bounds: a slow second opinion."""
    if not live:
        return 0
    v = min(live)
    without = live - {v}
    return max(exhaustive_alpha(adj, without), 1 + exhaustive_alpha(adj, without - adj[v]))


def alpha_cross_check():
    """Branch and bound against the exhaustive recursion on pseudo-random graphs.
    Returns the number of graphs compared; raises ValueError on disagreement."""
    state = 1228
    count = 0
    for size in range(1, 15):
        for density in range(1, 8):
            edges = []
            for v in range(size):
                for u in range(v):
                    state = (state * 1103515245 + 12345) % 2147483648
                    if (state >> 16) % 8 < density:
                        edges.append((u, v))
            adj = neighbour_sets(size, edges)
            if len(independence_number(adj)[0]) != exhaustive_alpha(adj, set(range(size))):
                raise ValueError("alpha disagreement on " + str(size) + " vertices: " + str(edges))
            count += 1
    return count


def audit_source():
    """Problems found in this file's own syntax tree."""
    with open(os.path.abspath(__file__), "rb") as handle:
        tree = ast.parse(handle.read())
    asserts = 0
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Div):
            problems.append("true division")
        elif isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            problems.append("non-integer literal")
        elif isinstance(node, ast.ImportFrom):
            problems.append("from-import")
        elif isinstance(node, ast.Import):
            problems += ["import " + a.name for a in node.names if a.name not in ALLOWED_IMPORTS]
    if asserts:
        problems.append(str(asserts) + " assert statements")
    return asserts, problems


def show_groups(title, groups):
    print("  " + title + ": " + ", ".join(k + " " + str(v) for k, v in groups.items()))


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 2
    started = time.perf_counter_ns()
    problems = []

    asserts, found = audit_source()
    problems += ["source audit: " + p for p in found]
    print("[1] source audit: ast.Assert = " + str(asserts) + ", other problems = " + str(len(found)))

    controls = Controls()
    results = []
    with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
        self_contained_controls(controls, scratch)
        own_negative, own_positive = controls.negatives(), controls.positives()
        print("[2] self-contained controls: " + str(own_negative) + " negative rejected, "
              + str(own_positive) + " positive accepted, " + str(len(controls.failures)) + " failures")
        if own_negative < MIN_NEGATIVE_CONTROLS or own_positive < MIN_POSITIVE_CONTROLS:
            problems.append("too few passing controls")
        try:
            print("    branch and bound agrees with exhaustive search on "
                  + str(alpha_cross_check()) + " graphs")
        except (ValueError, Reject) as exc:
            problems.append(str(exc))

        print("[3] witnesses")
        try:
            results = verify_tree(argv[1], PINNED_CATALOG)
        except Reject as exc:
            problems.append("manifest or witness rejected: " + str(exc))
        for entry, _, summary in results:
            print("    PASS #" + entry["problem"] + " " + entry["path"] + ": " + summary)

        if results:
            real_witness_controls(controls, results, scratch)
            print("[4] controls on damaged real witnesses: "
                  + str(controls.negatives() - own_negative) + " negative rejected, "
                  + str(controls.positives() - own_positive) + " positive accepted")
        else:
            print("[4] skipped, no verified witnesses to damage")

    problems += ["control " + f for f in controls.failures]
    silent = sorted(CODES - CODES_WITHOUT_CONTROL - controls.codes)
    if silent:
        problems.append("rejection codes never exercised: " + " ".join(silent))

    print("totals")
    show_groups("negative by group", controls.negative)
    show_groups("positive by group", controls.positive)
    print("  distinct negative controls rejected for the expected reason: " + str(controls.negatives()))
    print("  distinct positive controls accepted: " + str(controls.positives()))
    print("  rejection codes exercised: " + str(len(controls.codes)) + " of " + str(len(CODES))
          + " (no control possible for: " + " ".join(sorted(CODES_WITHOUT_CONTROL)) + ")")
    print("  witnesses verified: " + str(len(results)) + " of " + str(len(PINNED_CATALOG)))
    millis = (time.perf_counter_ns() - started) // 1000000
    print("  runtime: " + str(millis // 1000) + "." + str(millis % 1000).zfill(3) + " s")
    for problem in problems:
        print("PROBLEM " + problem)
    passed = not problems and len(results) == len(PINNED_CATALOG)
    print("RESULT: " + ("PASS" if passed else "FAIL"))
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
