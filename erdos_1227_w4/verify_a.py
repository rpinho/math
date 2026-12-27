#!/usr/bin/env python3
"""verify_a.py - Method A verifier for Open Erdos Problems Wave 4 (erdos_1227_w4).

Usage:  python3 -O verify_a.py [manifest.json]
        (defaults to manifest.json next to this script)

Method A algorithms (integer arithmetic only, standard library only):
  erdos_241  dictionary enumeration of all K(K+1)(K+2)//6 unordered triple sums
  erdos_572  backtracking search for a simple 6-cycle from every start vertex
  erdos_819  hash-set enumeration of all pair sums a[i] + a[j] <= N, i <= j

The 15 witness filenames and their exact parameter tuples are pinned in
EXPECTED_CATALOG and EXPECTED_PARAMS below.

Exit codes: 0 = all checks passed, 1 = a check failed, 2 = usage error.
"""

import copy
import hashlib
import itertools
import json
import math
import os
import re
import sys
import tempfile

WAVE = "erdos_1227_w4"
DATE = "2026-12-27"
PROBLEMS = ("erdos_241", "erdos_572", "erdos_819")
PER_PROBLEM = 5
WITNESS_COUNT = 15
MIN_NEGATIVE = 35
MIN_POSITIVE = 3

# Exactly five manifest "path" strings per problem, e.g. ("dir/a.txt", ...).
EXPECTED_CATALOG = {
    "erdos_241": (
        "witnesses/e241_n500_k10.txt",
        "witnesses/e241_n1000_k12.txt",
        "witnesses/e241_n1500_k13.txt",
        "witnesses/e241_n2500_k15.txt",
        "witnesses/e241_n4000_k17.txt",
    ),
    "erdos_572": (
        "witnesses/e572_n40_e105.txt",
        "witnesses/e572_n45_e122.txt",
        "witnesses/e572_n50_e138.txt",
        "witnesses/e572_n55_e155.txt",
        "witnesses/e572_n60_e171.txt",
    ),
    "erdos_819": (
        "witnesses/e819_n169_s87.txt",
        "witnesses/e819_n196_s101.txt",
        "witnesses/e819_n225_s116.txt",
        "witnesses/e819_n256_s130.txt",
        "witnesses/e819_n400_s202.txt",
    ),
}

EXPECTED_PARAMS = {
    "witnesses/e241_n500_k10.txt": (500, 10),
    "witnesses/e241_n1000_k12.txt": (1000, 12),
    "witnesses/e241_n1500_k13.txt": (1500, 13),
    "witnesses/e241_n2500_k15.txt": (2500, 15),
    "witnesses/e241_n4000_k17.txt": (4000, 17),
    "witnesses/e572_n40_e105.txt": (40, 105),
    "witnesses/e572_n45_e122.txt": (45, 122),
    "witnesses/e572_n50_e138.txt": (50, 138),
    "witnesses/e572_n55_e155.txt": (55, 155),
    "witnesses/e572_n60_e171.txt": (60, 171),
    "witnesses/e819_n169_s87.txt": (169, 13, 87),
    "witnesses/e819_n196_s101.txt": (196, 14, 101),
    "witnesses/e819_n225_s116.txt": (225, 15, 116),
    "witnesses/e819_n256_s130.txt": (256, 16, 130),
    "witnesses/e819_n400_s202.txt": (400, 20, 202),
}

TOP_KEYS = frozenset(("wave", "date", "problems", "witness_count", "witnesses"))
COMMON_KEYS = frozenset(("problem", "path", "bytes", "sha256"))
PARAM_KEYS = {
    "erdos_241": ("N", "K"),
    "erdos_572": ("n", "edges"),
    "erdos_819": ("N", "K", "distinct_sums"),
}

TOKEN_RE = re.compile(r"(?:0|[1-9][0-9]*)\Z")
SHA_RE = re.compile(r"[0-9a-f]{64}\Z")


def fail(code, message):
    raise ValueError("[" + code + "] " + message)


# --------------------------------------------------------------------------
# Strict parsing
# --------------------------------------------------------------------------

def strict_int(value, name, minimum):
    """Accept only true ints (bool is rejected) that are >= minimum."""
    if type(value) is not int:
        fail("TYPE", name + " must be an integer, got " + type(value).__name__)
    if value < minimum:
        fail("PARAM", name + " must be >= " + str(minimum))
    return value


def parse_token(token):
    """Canonical non-negative decimal only: no sign, leading zero or padding."""
    if TOKEN_RE.match(token) is None:
        fail("TOKEN", "not a canonical decimal integer: " + repr(token[:40]))
    return int(token)


def split_lines(raw):
    """Decode ASCII and split on LF, allowing one optional final LF."""
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        fail("ENCODING", "witness file is not pure ASCII")
    if text.endswith("\n"):
        text = text[:-1]
    if text == "":
        fail("EMPTY", "witness file has no content")
    return text.split("\n")


def parse_set(raw, N, K):
    """Parse one line holding K strictly increasing integers in [1, N]."""
    lines = split_lines(raw)
    if len(lines) != 1:
        fail("LINES", "expected a single line, got " + str(len(lines)))
    values = [parse_token(token) for token in lines[0].split(" ")]
    if len(values) != K:
        fail("SIZE", "expected K=" + str(K) + " elements, got " + str(len(values)))
    for value in values:
        if value < 1 or value > N:
            fail("RANGE", str(value) + " is outside [1, " + str(N) + "]")
    for left, right in zip(values, values[1:]):
        if left == right:
            fail("DUPLICATE", "repeated element " + str(left))
        if left > right:
            fail("UNSORTED", str(left) + " appears before " + str(right))
    return values


# --------------------------------------------------------------------------
# erdos_241: all unordered triple sums distinct (B_3 set)
# --------------------------------------------------------------------------

def multiplicity_pattern(i, j, k):
    """Multiplicity pattern of an index triple with i <= j <= k."""
    if i == k:
        return "3"
    if i == j or j == k:
        return "21"
    return "111"


def verify_241(raw, N, K):
    strict_int(N, "N", 1)
    strict_int(K, "K", 1)
    a = parse_set(raw, N, K)
    seen = {}
    for i in range(K):
        for j in range(i, K):
            partial = a[i] + a[j]
            for k in range(j, K):
                total = partial + a[k]
                if total in seen:
                    rest, k0 = divmod(seen[total], K)
                    i0, j0 = divmod(rest, K)
                    kinds = sorted(
                        (multiplicity_pattern(i0, j0, k0),
                         multiplicity_pattern(i, j, k)),
                        key=len,
                    )
                    fail(
                        "B3-COLLISION",
                        "type " + "|".join(kinds) + ": "
                        + str((a[i0], a[j0], a[k0])) + " and "
                        + str((a[i], a[j], a[k])) + " both sum to " + str(total),
                    )
                seen[total] = (i * K + j) * K + k
    expected = K * (K + 1) * (K + 2) // 6
    if len(seen) != expected:
        fail("B3-COUNT", "expected " + str(expected) + " sums, got " + str(len(seen)))


# --------------------------------------------------------------------------
# erdos_572: simple graph with no 6-cycle
# --------------------------------------------------------------------------

def find_c6(n, edge_list):
    """Return a simple 6-cycle (v0..v5), v0 minimal and v1 < v5, or None.

    Once v0 has been searched it is deleted from the graph, so every vertex
    reached from a later start is automatically larger than that start.
    """
    adj = [[] for _ in range(n)]
    for u, v in edge_list:
        adj[u].append(v)
        adj[v].append(u)

    for v0 in range(n):
        first = adj[v0]
        if len(first) >= 2:
            # closers[v4] lists each v5 completing the path v4 - v5 - v0.
            closers = {}
            for v5 in first:
                for v4 in adj[v5]:
                    if v4 != v0:
                        closers.setdefault(v4, []).append(v5)
            for v1 in first:
                for v2 in adj[v1]:
                    if v2 == v0:
                        continue
                    for v3 in adj[v2]:
                        if v3 == v0 or v3 == v1:
                            continue
                        for v4 in adj[v3]:
                            if v4 == v0 or v4 == v1 or v4 == v2:
                                continue
                            for v5 in closers.get(v4, ()):
                                if v5 > v1 and v5 != v2 and v5 != v3:
                                    return (v0, v1, v2, v3, v4, v5)
        for w in first:
            adj[w].remove(v0)
        adj[v0] = []
    return None


def verify_572(raw, n, edges):
    strict_int(n, "n", 1)
    strict_int(edges, "edges", 1)
    lines = split_lines(raw)
    if len(lines) != edges:
        fail("EDGE-COUNT", "expected " + str(edges) + " lines, got " + str(len(lines)))
    edge_list = []
    previous = None
    for number, line in enumerate(lines, 1):
        tokens = line.split(" ")
        where = "line " + str(number)
        if len(tokens) != 2:
            fail("EDGE-LINE", where + " must be exactly 'u v'")
        u = parse_token(tokens[0])
        v = parse_token(tokens[1])
        if u == v:
            fail("SELF-LOOP", where + " is a loop at vertex " + str(u))
        if u > v:
            fail("REVERSED-EDGE", where + " has u > v")
        if v >= n:
            fail("VERTEX-RANGE", where + " uses vertex " + str(v) + " >= n=" + str(n))
        edge = (u, v)
        if previous is not None:
            if edge == previous:
                fail("DUPLICATE-EDGE", where + " repeats " + str(edge))
            if edge < previous:
                fail("UNSORTED-EDGES", where + " breaks lexicographic order")
        previous = edge
        edge_list.append(edge)
    cycle = find_c6(n, edge_list)
    if cycle is not None:
        fail("C6-FOUND", "6-cycle " + str(cycle))


# --------------------------------------------------------------------------
# erdos_819: |A| = isqrt(N) and |(A+A) cap [1, N]| = distinct_sums
# --------------------------------------------------------------------------

def verify_819(raw, N, K, distinct_sums):
    strict_int(N, "N", 1)
    strict_int(K, "K", 1)
    strict_int(distinct_sums, "distinct_sums", 0)
    if K != math.isqrt(N):
        fail("ISQRT", "K=" + str(K) + " but isqrt(N)=" + str(math.isqrt(N)))
    a = parse_set(raw, N, K)
    sums = set()
    for i in range(K):
        for j in range(i, K):
            total = a[i] + a[j]
            if total > N:
                break  # a is increasing, so later j only give larger sums
            sums.add(total)
    if len(sums) != distinct_sums:
        fail("SUM-COUNT", "claimed " + str(distinct_sums) + ", computed " + str(len(sums)))


VERIFIERS = {
    "erdos_241": verify_241,
    "erdos_572": verify_572,
    "erdos_819": verify_819,
}


# --------------------------------------------------------------------------
# Manifest handling
# --------------------------------------------------------------------------

def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            fail("JSON-DUPLICATE-KEY", "repeated key " + repr(key))
        result[key] = value
    return result


def reject_number(text):
    fail("JSON-NON-INTEGER", "non-integer number " + repr(text[:40]))


def read_bytes(path):
    try:
        with open(path, "rb") as handle:
            return handle.read()
    except OSError as exc:
        fail("FILE", "cannot read " + repr(path) + ": " + str(exc.strerror))


def load_manifest(path):
    raw = read_bytes(path)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        fail("JSON", "manifest is not valid UTF-8")
    try:
        return json.loads(
            text,
            object_pairs_hook=reject_duplicate_keys,
            parse_float=reject_number,
            parse_constant=reject_number,
        )
    except json.JSONDecodeError as exc:
        fail("JSON", "manifest is not valid JSON: " + str(exc))


def check_path_string(path):
    if type(path) is not str or path == "":
        fail("PATH", "path must be a non-empty string")
    if not path.isascii() or not path.isprintable() or "\\" in path or ":" in path:
        fail("PATH", "path contains forbidden characters: " + repr(path))
    if any(part in ("", ".", "..") for part in path.split("/")):
        fail("PATH", "path must be a clean relative path: " + repr(path))


def check_structure(manifest):
    """Validate everything that does not require opening a witness file."""
    if type(manifest) is not dict or set(manifest) != TOP_KEYS:
        fail("SCHEMA", "manifest must be an object with keys " + str(sorted(TOP_KEYS)))
    if manifest["wave"] != WAVE:
        fail("SCHEMA", "wave must be " + WAVE)
    if manifest["date"] != DATE:
        fail("SCHEMA", "date must be " + DATE)
    if manifest["problems"] != list(PROBLEMS):
        fail("SCHEMA", "problems must be " + str(list(PROBLEMS)))
    strict_int(manifest["witness_count"], "witness_count", 0)
    witnesses = manifest["witnesses"]
    if type(witnesses) is not list:
        fail("SCHEMA", "witnesses must be a list")
    if manifest["witness_count"] != WITNESS_COUNT or len(witnesses) != WITNESS_COUNT:
        fail(
            "COUNT",
            "need exactly " + str(WITNESS_COUNT) + " witnesses; declared "
            + str(manifest["witness_count"]) + ", listed " + str(len(witnesses)),
        )

    paths = {problem: [] for problem in PROBLEMS}
    seen_paths = set()
    seen_digests = set()
    for entry in witnesses:
        if type(entry) is not dict:
            fail("SCHEMA", "each witness must be an object")
        problem = entry.get("problem")
        if type(problem) is not str or problem not in PARAM_KEYS:
            fail("SCHEMA", "unknown problem " + repr(problem))
        if set(entry) != COMMON_KEYS | set(PARAM_KEYS[problem]):
            fail("SCHEMA", "wrong key set in a " + problem + " entry")
        path = entry["path"]
        check_path_string(path)
        strict_int(entry["bytes"], "bytes", 1)
        for name in PARAM_KEYS[problem]:
            strict_int(entry[name], name, 0)
        digest = entry["sha256"]
        if type(digest) is not str or SHA_RE.match(digest) is None:
            fail("SCHEMA", "sha256 must be 64 lowercase hex digits")
        if path.lower() in seen_paths:
            fail("DUPLICATE-PATH", "path listed twice: " + path)
        if digest in seen_digests:
            fail("DUPLICATE-CONTENT", "digest listed twice: " + digest)
        seen_paths.add(path.lower())
        seen_digests.add(digest)
        paths[problem].append(path)

    for problem in PROBLEMS:
        if len(paths[problem]) != PER_PROBLEM:
            fail(
                "PER-PROBLEM",
                problem + " needs " + str(PER_PROBLEM) + " witnesses, has "
                + str(len(paths[problem])),
            )
    return paths


def check_catalog(paths, catalog):
    for problem in PROBLEMS:
        missing = sorted(set(catalog[problem]) - set(paths[problem]))
        extra = sorted(set(paths[problem]) - set(catalog[problem]))
        if missing or extra:
            fail("CATALOG", problem + " missing " + str(missing) + ", unexpected " + str(extra))


def catalog_is_pinned(catalog):
    """True if fully pinned, False if fully empty; anything else is an error."""
    if set(catalog) != set(PROBLEMS):
        fail("CATALOG-CONFIG", "catalog must cover exactly " + str(list(PROBLEMS)))
    names = [name for problem in PROBLEMS for name in catalog[problem]]
    if not names:
        return False
    if any(len(catalog[problem]) != PER_PROBLEM for problem in PROBLEMS):
        fail("CATALOG-CONFIG", "catalog needs exactly 5 filenames per problem")
    if len(set(names)) != WITNESS_COUNT:
        fail("CATALOG-CONFIG", "catalog contains repeated filenames")
    return True


def read_witness(base, path):
    full = os.path.join(base, *path.split("/"))
    real_base = os.path.realpath(base)
    real_full = os.path.realpath(full)
    if os.path.commonpath((real_base, real_full)) != real_base:
        fail("PATH", "witness resolves outside the manifest directory: " + path)
    if os.path.islink(full) or not os.path.isfile(full):
        fail("FILE", "witness is missing or not a regular file: " + path)
    return read_bytes(full)


def verify_manifest(manifest_path, catalog, expected_params=None):
    """Verify a manifest and its files. catalog=None skips filename pinning."""
    manifest = load_manifest(manifest_path)
    paths = check_structure(manifest)
    if catalog is not None:
        check_catalog(paths, catalog)
    base = os.path.dirname(os.path.abspath(manifest_path))
    verified = 0
    for entry in manifest["witnesses"]:
        problem = entry["problem"]
        path = entry["path"]
        # Read once, so the hashed bytes are exactly the bytes verified.
        raw = read_witness(base, path)
        if len(raw) != entry["bytes"]:
            fail(
                "BYTES",
                path + ": manifest says " + str(entry["bytes"])
                + ", file has " + str(len(raw)),
            )
        if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
            fail("SHA256", path + ": digest mismatch")
        params = tuple(entry[name] for name in PARAM_KEYS[problem])
        if expected_params is not None:
            if path not in expected_params or params != expected_params[path]:
                fail(
                    "CATALOG-PARAM",
                    path + ": expected params " + str(expected_params.get(path))
                    + ", got " + str(params),
                )
        try:
            VERIFIERS[problem](raw, *params)
        except ValueError as exc:
            raise ValueError(path + ": " + str(exc)) from None
        verified += 1
    if verified != WITNESS_COUNT:
        fail("COUNT", "verified only " + str(verified) + " witnesses")
    return verified, paths


# --------------------------------------------------------------------------
# Self-test fixtures
# --------------------------------------------------------------------------

def set_raw(values):
    return (" ".join(str(value) for value in values) + "\n").encode("ascii")


def graph_raw(edge_list):
    """Serialise edges in canonical form: u < v, sorted lexicographically."""
    canonical = sorted((min(edge), max(edge)) for edge in edge_list)
    return "".join(str(u) + " " + str(v) + "\n" for u, v in canonical).encode("ascii")


def cycle_edges(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def complete_edges(vertices):
    return list(itertools.combinations(vertices, 2))


def tutte_coxeter_edges():
    """Duads versus synthemes of a 6-set: 30 vertices, 45 edges, girth 8."""
    duads = list(itertools.combinations(range(6), 2))
    synthemes = [
        triple for triple in itertools.combinations(range(15), 3)
        if len({point for index in triple for point in duads[index]}) == 6
    ]
    return [(d, 15 + s) for s, triple in enumerate(synthemes) for d in triple]


def write_bytes(path, raw):
    with open(path, "wb") as handle:
        handle.write(raw)


def build_fixture(base):
    """Write 15 small valid witnesses under base; return (manifest, catalog)."""
    os.makedirs(os.path.join(base, "w"))
    items = []
    for shift in range(5):
        values = [value + shift for value in (1, 2, 5, 14, 33)]
        items.append(("erdos_241", set_raw(values), {"N": 40, "K": 5}))
    for n in range(6, 11):
        path_graph = [(v, v + 1) for v in range(n - 1)]
        items.append(("erdos_572", graph_raw(path_graph), {"n": n, "edges": n - 1}))
    for values, count in (
        ((1, 2, 4), 6), ((1, 2, 5), 5), ((1, 3, 4), 6), ((1, 2, 3), 5), ((2, 3, 4), 5),
    ):
        items.append(("erdos_819", set_raw(values), {"N": 9, "K": 3, "distinct_sums": count}))

    witnesses = []
    catalog = {problem: [] for problem in PROBLEMS}
    for index, (problem, raw, params) in enumerate(items):
        name = "w/" + problem + "_" + str(index) + ".txt"
        write_bytes(os.path.join(base, *name.split("/")), raw)
        entry = {
            "problem": problem,
            "path": name,
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
        }
        entry.update(params)
        witnesses.append(entry)
        catalog[problem].append(name)
    manifest = {
        "wave": WAVE,
        "date": DATE,
        "problems": list(PROBLEMS),
        "witness_count": WITNESS_COUNT,
        "witnesses": witnesses,
    }
    return manifest, catalog


# --------------------------------------------------------------------------
# Self-test controls
# --------------------------------------------------------------------------

def witness_negative_controls():
    """(name, expected error text, function, arguments) for witness files."""
    c6 = cycle_edges([0, 1, 2, 3, 4, 5])
    k33 = [(u, v) for u in range(3) for v in range(3, 6)]
    controls = []

    def add(name, expected, function, *args):
        controls.append((name, expected, function, args))

    def add_c6(name, n, edge_list):
        add(name, "[C6-FOUND]", verify_572, graph_raw(edge_list), n, len(edge_list))

    # erdos_241: each of the first five sets has exactly one collision.
    add("241 3a=2b+c", "[B3-COLLISION] type 3|21:", verify_241, b"1 3 4\n", 4, 3)
    add("241 3a=b+c+d", "[B3-COLLISION] type 3|111:", verify_241, b"1 12 20 47\n", 47, 4)
    add("241 2a+b=2c+d", "[B3-COLLISION] type 21|21:", verify_241, b"1 6 13 15\n", 15, 4)
    add("241 2a+b=c+d+e", "[B3-COLLISION] type 21|111:", verify_241,
        b"1 11 38 84 101\n", 101, 5)
    add("241 a+b+c=d+e+f", "[B3-COLLISION] type 111|111:", verify_241,
        b"1 2 21 401 8001 8420\n", 8420, 6)
    add("241 arithmetic progression", "[B3-COLLISION]", verify_241, b"1 2 3\n", 3, 3)
    add("241 element above N", "[RANGE]", verify_241, b"1 2 5 14 33\n", 32, 5)
    add("241 zero element", "[RANGE]", verify_241, b"0 1 4\n", 10, 3)
    add("241 duplicate element", "[DUPLICATE]", verify_241, b"1 2 2 5\n", 10, 4)
    add("241 too few elements", "[SIZE]", verify_241, b"1 2 5\n", 10, 4)
    add("241 too many elements", "[SIZE]", verify_241, b"1 2 5 14\n", 20, 3)
    add("241 unsorted", "[UNSORTED]", verify_241, b"1 5 2 14\n", 20, 4)
    add("241 alphabetic token", "[TOKEN]", verify_241, b"1 2 x\n", 10, 3)
    add("241 decimal-point token", "[TOKEN]", verify_241, b"1 2.0 5\n", 10, 3)
    add("241 negative token", "[TOKEN]", verify_241, b"-1 2 5\n", 10, 3)
    add("241 leading zero", "[TOKEN]", verify_241, b"1 02 5\n", 10, 3)
    add("241 double space", "[TOKEN]", verify_241, b"1  2 5\n", 10, 3)
    add("241 CRLF ending", "[TOKEN]", verify_241, b"1 2 5\r\n", 10, 3)
    add("241 non-ASCII digit", "[ENCODING]", verify_241, "\uff11 2 5\n".encode("utf-8"), 10, 3)
    add("241 empty file", "[EMPTY]", verify_241, b"", 10, 3)
    add("241 newline-only file", "[EMPTY]", verify_241, b"\n", 10, 3)
    add("241 two lines", "[LINES]", verify_241, b"1 2\n5\n", 10, 3)
    add("241 boolean K", "[TYPE]", verify_241, b"1\n", 10, True)

    # erdos_572
    add("572 self-loop", "[SELF-LOOP]", verify_572, b"0 1\n1 1\n", 3, 2)
    add("572 reversed edge", "[REVERSED-EDGE]", verify_572, b"1 0\n", 3, 1)
    add("572 duplicate edge", "[DUPLICATE-EDGE]", verify_572, b"0 1\n0 1\n", 3, 2)
    add("572 vertex equal to n", "[VERTEX-RANGE]", verify_572, b"0 3\n", 3, 1)
    add("572 edge count too high", "[EDGE-COUNT]", verify_572, b"0 1\n1 2\n", 3, 3)
    add("572 edge count too low", "[EDGE-COUNT]", verify_572, b"0 1\n1 2\n", 3, 1)
    add("572 unsorted edges", "[UNSORTED-EDGES]", verify_572, b"1 2\n0 1\n", 3, 2)
    add("572 three tokens", "[EDGE-LINE]", verify_572, b"0 1 2\n", 3, 1)
    add("572 blank interior line", "[EDGE-LINE]", verify_572, b"0 1\n\n1 2\n", 3, 3)
    add("572 non-integer vertex", "[TOKEN]", verify_572, b"0 a\n", 3, 1)
    add("572 empty file", "[EMPTY]", verify_572, b"", 3, 1)
    add_c6("572 plain C6", 6, c6)
    add_c6("572 C6 with long chord", 6, c6 + [(0, 3)])
    add_c6("572 C6 with short chords", 6, c6 + [(0, 2), (3, 5)])
    add_c6("572 complete graph K6", 6, complete_edges(range(6)))
    add_c6("572 complete bipartite K33", 6, k33)
    add_c6("572 C6 with scrambled labels", 6, cycle_edges([0, 4, 1, 5, 2, 3]))
    add_c6("572 C6 on highest vertices", 1000, cycle_edges(list(range(994, 1000))))
    add_c6("572 C6 in second component", 11,
           complete_edges(range(5)) + cycle_edges(list(range(5, 11))))

    # erdos_819
    add("819 K differs from isqrt(N)", "[ISQRT]", verify_819, b"1 2\n", 10, 2, 3)
    add("819 inflated distinct_sums", "[SUM-COUNT]", verify_819, b"1 2 4\n", 9, 3, 7)
    add("819 deflated distinct_sums", "[SUM-COUNT]", verify_819, b"1 2 4\n", 9, 3, 5)
    add("819 sums above N counted", "[SUM-COUNT]", verify_819, b"1 2 5 12\n", 16, 4, 10)
    add("819 doubles a+a omitted", "[SUM-COUNT]", verify_819, b"1 2 4\n", 9, 3, 3)
    add("819 element above N", "[RANGE]", verify_819, b"1 2 12\n", 9, 3, 3)
    add("819 duplicate element", "[DUPLICATE]", verify_819, b"1 2 2\n", 9, 3, 3)
    add("819 unsorted", "[UNSORTED]", verify_819, b"1 4 2\n", 9, 3, 6)
    add("819 wrong size", "[SIZE]", verify_819, b"1 2\n", 9, 3, 3)
    add("819 empty file", "[EMPTY]", verify_819, b"", 9, 3, 0)
    return controls


def manifest_negative_controls(root, base, manifest, catalog):
    """Controls that run the complete manifest pipeline on corrupted input."""
    controls = []

    def add_text(name, expected, text):
        path = os.path.join(base, "bad_" + str(len(controls)) + ".json")
        write_bytes(path, text.encode("utf-8"))
        controls.append((name, expected, verify_manifest, (path, catalog)))

    def add(name, expected, mutate):
        changed = copy.deepcopy(manifest)
        mutate(changed)
        add_text(name, expected, json.dumps(changed))

    def set_entry(index, key, value):
        def mutate(m):
            m["witnesses"][index][key] = value
        return mutate

    def drop_entry(m):
        m["witnesses"].pop()

    def drop_entry_and_recount(m):
        m["witnesses"].pop()
        m["witness_count"] = 14

    def add_entry(m):
        extra = dict(m["witnesses"][0], path="w/extra.txt", sha256="1" * 64)
        m["witnesses"].append(extra)
        m["witness_count"] = 16

    def repeat_entry(m):
        m["witnesses"][1] = dict(m["witnesses"][0])

    def repeat_content(m):
        m["witnesses"][1]["sha256"] = m["witnesses"][0]["sha256"]

    def unbalance(m):
        m["witnesses"][0] = dict(m["witnesses"][5], path="w/sixth.txt", sha256="1" * 64)

    def drop_key(m):
        del m["witnesses"][0]["K"]

    def wrong_wave(m):
        m["wave"] = "erdos_1227_w3"

    size = manifest["witnesses"][0]["bytes"]
    add("manifest SHA-256 mismatch", "[SHA256]", set_entry(0, "sha256", "0" * 64))
    add("manifest byte-length mismatch", "[BYTES]", set_entry(0, "bytes", size + 1))
    add("manifest missing entry", "[COUNT]", drop_entry)
    add("manifest missing entry, recounted", "[COUNT]", drop_entry_and_recount)
    add("manifest extra entry", "[COUNT]", add_entry)
    add("manifest duplicate entry", "[DUPLICATE-PATH]", repeat_entry)
    add("manifest duplicate content", "[DUPLICATE-CONTENT]", repeat_content)
    add("manifest six/four split", "[PER-PROBLEM]", unbalance)
    add("manifest unexpected filename", "[CATALOG]", set_entry(0, "path", "w/renamed.txt"))
    add("manifest parent traversal", "[PATH]", set_entry(0, "path", "../secret.txt"))
    add("manifest absolute path", "[PATH]", set_entry(0, "path", "/etc/hosts"))
    add("manifest unknown problem", "[SCHEMA]", set_entry(0, "problem", "erdos_999"))
    add("manifest missing parameter", "[SCHEMA]", drop_key)
    add("manifest wrong wave", "[SCHEMA]", wrong_wave)
    add("manifest string parameter", "[TYPE]", set_entry(0, "N", "40"))
    add("manifest false mathematical claim", "[SUM-COUNT]", set_entry(10, "distinct_sums", 7))

    # Pinned parameter mismatch (valid witness with weakened N)
    fixture_params = {
        e["path"]: tuple(e[k] for k in PARAM_KEYS[e["problem"]])
        for e in manifest["witnesses"]
    }
    weakened = copy.deepcopy(manifest)
    weakened["witnesses"][0]["N"] = weakened["witnesses"][0]["N"] + 100
    weakened_path = os.path.join(base, "manifest_weakened_param.json")
    write_bytes(weakened_path, json.dumps(weakened).encode("utf-8"))
    controls.append((
        "manifest weakened pinned parameter",
        "[CATALOG-PARAM]",
        verify_manifest,
        (weakened_path, catalog, fixture_params),
    ))

    text = json.dumps(manifest)
    add_text("manifest non-integer number", "[JSON-NON-INTEGER]",
             text.replace('"witness_count": 15', '"witness_count": 15.0'))
    add_text("manifest duplicate JSON key", "[JSON-DUPLICATE-KEY]",
             '{"wave": "x", ' + text[1:])
    add_text("manifest malformed JSON", "[JSON]", text[:-1])

    # Corrupt files on disk while leaving their manifest untouched.
    def add_disk(name, expected, corrupt):
        directory = os.path.join(root, "disk_" + str(len(controls)))
        os.makedirs(directory)
        good, good_catalog = build_fixture(directory)
        path = os.path.join(directory, "manifest.json")
        write_bytes(path, json.dumps(good).encode("utf-8"))
        corrupt(os.path.join(directory, *good["witnesses"][0]["path"].split("/")))
        controls.append((name, expected, verify_manifest, (path, good_catalog)))

    add_disk("disk same-length tampering", "[SHA256]",
             lambda path: write_bytes(path, b"1 2 5 14 34\n"))
    add_disk("disk truncated file", "[BYTES]",
             lambda path: write_bytes(path, b"1 2 5 14\n"))
    add_disk("disk missing file", "[FILE]", os.unlink)
    return controls


def witness_positive_controls():
    shared_k5 = complete_edges(range(5)) + complete_edges(range(4, 9))
    k25 = [(u, v) for u in range(2) for v in range(2, 7)]
    bowtie = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    graphs = (
        ("572 two K5 sharing a vertex", 9, shared_k5),
        ("572 K_{2,5}", 7, k25),
        ("572 bowtie (closed 6-walk, no C6)", 5, bowtie),
        ("572 C5", 5, cycle_edges(list(range(5)))),
        ("572 C7", 7, cycle_edges(list(range(7)))),
        ("572 Tutte-Coxeter graph", 30, tutte_coxeter_edges()),
    )
    controls = [
        ("241 B3 set of size 5", verify_241, (b"1 2 5 14 33\n", 33, 5)),
        ("241 no final newline", verify_241, (b"1 2 5 14 33", 33, 5)),
        ("819 all sums within N", verify_819, (b"1 2 4\n", 9, 3, 6)),
        ("819 some sums above N", verify_819, (b"1 2 5 12\n", 16, 4, 8)),
    ]
    for name, n, edge_list in graphs:
        controls.append((name, verify_572, (graph_raw(edge_list), n, len(edge_list))))
    return controls


def run_positive(name, function, args):
    try:
        function(*args)
    except ValueError as exc:
        fail("SELF-TEST", "positive control rejected: " + name + ": " + str(exc))


def run_negative(name, expected, function, args):
    """Require a ValueError that was raised for the intended reason."""
    try:
        function(*args)
    except ValueError as exc:
        if expected not in str(exc):
            fail("SELF-TEST", "control " + repr(name) + " expected " + expected
                 + " but got: " + str(exc))
        return
    fail("SELF-TEST", "negative control was accepted: " + name)


def run_self_tests():
    """Run every control and return (positive count, negative count)."""
    with tempfile.TemporaryDirectory(prefix="verify_a_") as root:
        base = os.path.join(root, "fixture")
        os.makedirs(base)
        manifest, catalog = build_fixture(base)
        good_path = os.path.join(base, "manifest.json")
        write_bytes(good_path, json.dumps(manifest).encode("utf-8"))

        positives = witness_positive_controls()
        positives.append(("full synthetic manifest", verify_manifest, (good_path, catalog)))
        negatives = witness_negative_controls()
        negatives.extend(manifest_negative_controls(root, base, manifest, catalog))

        for controls, minimum, kind in (
            (positives, MIN_POSITIVE, "positive"),
            (negatives, MIN_NEGATIVE, "negative"),
        ):
            names = {control[0] for control in controls}
            if len(names) != len(controls):
                fail("SELF-TEST", kind + " control names are not distinct")
            if len(names) < minimum:
                fail("SELF-TEST", "too few " + kind + " controls: " + str(len(names)))

        for control in positives:
            run_positive(*control)
        for control in negatives:
            run_negative(*control)
        return len(positives), len(negatives)


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------

def print_unpinned_notice(paths):
    print("INCOMPLETE: EXPECTED_CATALOG is empty, so exact filenames were NOT enforced.")
    print("Compare these manifest paths with the intended release list, then pin them:")
    print("EXPECTED_CATALOG = {")
    for problem in PROBLEMS:
        print("    " + json.dumps(problem) + ": (")
        for path in sorted(paths[problem]):
            print("        " + json.dumps(path) + ",")
        print("    ),")
    print("}")


def main(argv):
    if len(argv) > 2:
        print("usage: python3 -O verify_a.py [manifest.json]", file=sys.stderr)
        return 2
    if len(argv) == 2:
        manifest_path = argv[1]
    else:
        here = os.path.dirname(os.path.abspath(__file__))
        manifest_path = os.path.join(here, "manifest.json")

    try:
        positive, negative = run_self_tests()
        pinned = catalog_is_pinned(EXPECTED_CATALOG)
        verified, paths = verify_manifest(
            manifest_path,
            EXPECTED_CATALOG if pinned else None,
            EXPECTED_PARAMS if pinned else None,
        )
    except (ValueError, OSError, RecursionError) as exc:
        print("VERIFICATION FAILED: " + str(exc), file=sys.stderr)
        return 1

    summary = (
        "Method A | " + WAVE
        + " | verified witnesses: " + str(verified) + " of " + str(WITNESS_COUNT)
        + " | positive controls: " + str(positive)
        + " | negative controls: " + str(negative)
    )
    if not pinned:
        print(summary + " | INCOMPLETE")
        print_unpinned_notice(paths)
        return 2
    print(summary + " | ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
