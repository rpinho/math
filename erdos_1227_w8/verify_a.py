#!/usr/bin/env python3
"""verify_a.py -- Method A verifier for Open Erdos Problems Wave 8 (erdos_1227_w8).

Usage: python3 -O verify_a.py manifest.json

Standard library only, integer arithmetic only. Every check raises
VerificationError explicitly, so nothing is stripped under -O.

  714  K_{3,3}-free graph: every vertex triple has at most 2 common neighbours.
  712  K_5^3-free 3-uniform hypergraph: no 5-subset spans all 10 triples.
  159  C_4-free graph with exact independence number alpha, which gives
       R(C_4, K_{alpha+1}) >= n + 1.

Exit status: 0 = PASS, 1 = verification failure, 2 = usage error.
"""

import hashlib
import json
import os
import re
import stat
import sys
import tempfile
from itertools import combinations
from math import comb

MIN_NEGATIVE = 130
MIN_POSITIVE = 35
MAX_MANIFEST_BYTES = 1 << 20
MAX_WITNESS_BYTES = 1 << 20
MAX_N = 200


class VerificationError(Exception):
    """Any failed check. `code` names the check that failed."""

    def __init__(self, code, message):
        super().__init__("[%s] %s" % (code, message))
        self.code = code


def require(condition, code, message):
    if not condition:
        raise VerificationError(code, message)


# --------------------------------------------------------------------------
# Pinned catalog
# --------------------------------------------------------------------------

EXTRA_FIELDS = {
    "714": (),
    "712": ("missing",),
    "159": ("alpha", "ramsey_k", "ramsey_lb"),
}


def make_entry(problem, path, nbytes, sha256, n, m, *extra):
    entry = {"problem": problem, "path": path, "bytes": nbytes,
             "sha256": sha256, "n": n, "m": m}
    entry.update(zip(EXTRA_FIELDS[problem], extra))
    return entry


def make_manifest(wave, entries):
    return {"wave": wave, "problems": ["714", "712", "159"],
            "witness_count": len(entries), "witnesses": entries}


PINNED = make_manifest("erdos_1227_w8", [
    make_entry("714", "witnesses/e714_n22_m105.txt", 537,
               "27d806b07982d566c0996b49c9e11d95af46a2b983e018105d750da2c2d982f5",
               22, 105),
    make_entry("714", "witnesses/e714_n24_m120.txt", 627,
               "1258e1a27b1fbe5c11b8de6ebfa64bfee436b06b544dce848f7e3ccdaa5fbe6a",
               24, 120),
    make_entry("714", "witnesses/e714_n26_m131.txt", 691,
               "6c08b0f4927233712b84187c905f3712d50fb4b3ab3c85fc31206661f2adfea8",
               26, 131),
    make_entry("714", "witnesses/e714_n28_m148.txt", 790,
               "9d14abdf670c67b2d8299573469743671cf72bd91668bb1b95f82cb8baa12436",
               28, 148),
    make_entry("714", "witnesses/e714_n30_m168.txt", 905,
               "f6337141a8b2332f1c8b945dde3af13dd68acf85162c2497d8850b73957a5df7",
               30, 168),
    make_entry("712", "witnesses/e712_n19_m769.txt", 5716,
               "b1d05e1989cd142054af8dd5023a77fc5cf31000f38873a84691cfde28fcd097",
               19, 769, 200),
    make_entry("712", "witnesses/e712_n21_m1048.txt", 7939,
               "edc6e196cfdce3e9dd18c354141e050c573df73dce06a2ac2701bb8a871f9131",
               21, 1048, 282),
    make_entry("712", "witnesses/e712_n23_m1391.txt", 10713,
               "ce02b730c901ccebfa96b92ce4458713f836e45c0adb63d69160a1cdd220936b",
               23, 1391, 380),
    make_entry("712", "witnesses/e712_n25_m1798.txt", 14031,
               "54212c0dcbe87814d82065af82c03ffef03dfc9a7a578b61ad04f1b642c05453",
               25, 1798, 502),
    make_entry("712", "witnesses/e712_n27_m2277.txt", 17972,
               "2f26165ce5371c0d870f2bbd2d162ab78e1cb6beb2b724c7d09d22ebf264efac",
               27, 2277, 648),
    make_entry("159", "witnesses/e159_n37_a10.txt", 625,
               "561b6e56816ff2fac4e1ad7f845d7e079efbe9a398ae19dd55d7687255d8ad9c",
               37, 113, 10, 11, 38),
    make_entry("159", "witnesses/e159_n40_a11.txt", 695,
               "abf271d8880533e81d16b42d6a036389c9705d243e7ead9dbdffdc15b7698375",
               40, 125, 11, 12, 41),
    make_entry("159", "witnesses/e159_n44_a12.txt", 749,
               "b5c0726dcc5663ece8a7795db4d60fa9e9384ddd748de9521f6564a998c1a251",
               44, 133, 12, 13, 45),
    make_entry("159", "witnesses/e159_n47_a13.txt", 850,
               "e3fd0106197d9866a0623df6c01ee64949a06b955896fd1f87aa0cda6e77fba1",
               47, 151, 13, 14, 48),
    make_entry("159", "witnesses/e159_n51_a14.txt", 949,
               "ea74565f77f7bc7d03f9d46e26a29536d88fddf423245b85495c78f1532a6234",
               51, 168, 14, 15, 52),
])


# --------------------------------------------------------------------------
# Manifest validation
# --------------------------------------------------------------------------

def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "json-dup-key", "duplicate JSON key %r" % key)
        result[key] = value
    return result


def _reject_number(token):
    raise VerificationError("json-number", "non-integer JSON number %r" % token)


def parse_json(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object,
                          parse_float=_reject_number, parse_constant=_reject_number)
    except (ValueError, RecursionError) as exc:
        raise VerificationError("json", "manifest is not valid JSON: %s" % exc) from exc


def same(a, b):
    """Equality that also separates bool from int at every level used here."""
    if type(a) is not type(b):
        return False
    if type(a) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


def check_path(path):
    """Validate a manifest-relative POSIX path and return its components."""
    require(type(path) is str and path != "", "path-type", "path must be a non-empty string")
    require("\0" not in path, "path-null", "null byte in path")
    require("\\" not in path, "path-backslash", "backslash in path %r" % path)
    require(not path.startswith("/"), "path-absolute", "absolute path %r" % path)
    parts = path.split("/")
    require(".." not in parts, "path-traversal", "'..' component in path %r" % path)
    for part in parts:
        require(part != "." and re.fullmatch(r"[A-Za-z0-9._-]+", part) is not None,
                "path-component", "illegal component %r in path %r" % (part, path))
    return parts


def validate_manifest(raw, catalog):
    """Check manifest bytes against the catalog; return the catalog's entries."""
    doc = parse_json(raw)
    require(type(doc) is dict, "schema", "top level must be an object")
    require(set(doc) == set(catalog), "schema", "top-level keys differ: %r" % sorted(doc))
    require(same(doc["wave"], catalog["wave"]), "wave", "wrong wave")
    require(same(doc["problems"], catalog["problems"]), "problems", "wrong problems list")
    require(same(doc["witness_count"], catalog["witness_count"]), "count",
            "wrong witness_count")
    entries = doc["witnesses"]
    require(type(entries) is list, "schema", "witnesses must be a list")

    pinned = catalog["witnesses"]
    pinned_paths = [e["path"] for e in pinned]
    seen = set()
    for entry in entries:
        require(type(entry) is dict, "schema", "witness entry must be an object")
        require("path" in entry, "entry-keys", "witness entry has no path")
        path = entry["path"]
        check_path(path)
        require(path not in seen, "entry-duplicate", "duplicate entry %r" % path)
        require(path in pinned_paths, "entry-extra", "unpinned entry %r" % path)
        seen.add(path)
    for path in pinned_paths:
        require(path in seen, "entry-missing", "missing entry %r" % path)
    require([e["path"] for e in entries] == pinned_paths, "entry-order",
            "entries are not in pinned order")
    for entry, want in zip(entries, pinned):
        require(set(entry) == set(want), "entry-keys", "wrong keys for %r" % want["path"])
        for key, value in want.items():
            require(same(entry[key], value), "field-" + key,
                    "%s: field %r is %r, pinned %r" % (want["path"], key, entry[key], value))
    return pinned


# --------------------------------------------------------------------------
# File access
# --------------------------------------------------------------------------

def read_regular(path, limit):
    """Read at most limit+1 bytes of a regular file, never following a final symlink."""
    try:
        before = os.lstat(path)
        require(not stat.S_ISLNK(before.st_mode), "symlink", "%r is a symlink" % path)
        require(stat.S_ISREG(before.st_mode), "not-regular", "%r is not a regular file" % path)
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
        with os.fdopen(os.open(path, flags), "rb") as handle:
            after = os.fstat(handle.fileno())
            require((before.st_dev, before.st_ino) == (after.st_dev, after.st_ino),
                    "race", "%r changed while being opened" % path)
            return handle.read(limit + 1)
    except (OSError, ValueError) as exc:
        raise VerificationError("io", "cannot read %r: %s" % (path, exc)) from exc


def read_witness(base, relpath, nbytes, sha256):
    parts = check_path(relpath)
    current = base
    for part in parts[:-1]:
        current = os.path.join(current, part)
        try:
            mode = os.lstat(current).st_mode
        except OSError as exc:
            raise VerificationError("io", "cannot stat %r: %s" % (current, exc)) from exc
        require(not stat.S_ISLNK(mode), "symlink-dir", "directory %r is a symlink" % current)
        require(stat.S_ISDIR(mode), "not-directory", "%r is not a directory" % current)
    raw = read_regular(os.path.join(current, parts[-1]), MAX_WITNESS_BYTES)
    require(len(raw) == nbytes, "file-bytes",
            "%s: read %d bytes, expected %d" % (relpath, len(raw), nbytes))
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == sha256, "file-sha256", "%s: SHA-256 is %s" % (relpath, digest))
    return raw


# --------------------------------------------------------------------------
# Strict witness parser
# --------------------------------------------------------------------------

def parse_ints(line, count, lineno):
    require(line != "", "blank-line", "line %d is blank" % lineno)
    require(line == line.strip(), "whitespace",
            "line %d has leading or trailing whitespace" % lineno)
    tokens = line.split(" ")
    require(len(tokens) == count, "fields",
            "line %d has %d fields, expected %d" % (lineno, len(tokens), count))
    for token in tokens:
        require(re.fullmatch(r"0|[1-9][0-9]{0,8}", token) is not None, "integer",
                "line %d: non-canonical integer %r" % (lineno, token))
    return tuple(int(token) for token in tokens)


def parse_witness(raw, header, arity):
    """Parse `header` line plus m strictly sorted rows of `arity` increasing vertices."""
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as exc:
        raise VerificationError("encoding", "witness is not ASCII") from exc
    require("\r" not in text, "encoding", "carriage return in witness")
    require(text.endswith("\n"), "newline", "witness must end with a newline")
    lines = text[:-1].split("\n")
    got = parse_ints(lines[0], len(header), 1)
    require(got == tuple(header), "header", "header %r, expected %r" % (got, tuple(header)))
    n, m = got[0], got[1]
    require(1 <= n <= MAX_N, "size", "n = %d is outside 1..%d" % (n, MAX_N))
    rows = [parse_ints(line, arity, i) for i, line in enumerate(lines[1:], 2)]
    require(len(rows) == m, "line-count", "%d rows, header says %d" % (len(rows), m))
    seen = set()
    previous = None
    for lineno, row in enumerate(rows, 2):
        require(all(0 <= v < n for v in row), "range",
                "line %d: vertex out of range in %r" % (lineno, row))
        require(len(set(row)) == arity, "loop", "line %d: repeated vertex in %r" % (lineno, row))
        require(all(a < b for a, b in zip(row, row[1:])), "orientation",
                "line %d: %r is not increasing" % (lineno, row))
        require(row not in seen, "duplicate", "line %d: duplicate row %r" % (lineno, row))
        require(previous is None or previous < row, "order",
                "line %d: %r is out of order" % (lineno, row))
        seen.add(row)
        previous = row
    return rows


# --------------------------------------------------------------------------
# Method A mathematics
# --------------------------------------------------------------------------

def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def check_k33_free(n, edges):
    adj = adjacency(n, edges)
    for u, v, w in combinations(range(n), 3):
        common = adj[u] & adj[v] & adj[w]
        require(len(common) <= 2, "K33",
                "K_{3,3}: %r all adjacent to %r" % ((u, v, w), sorted(common)[:3]))


def check_k53_free(n, triples):
    edges = set(triples)
    for five in combinations(range(n), 5):
        if all(t in edges for t in combinations(five, 3)):
            raise VerificationError("K53", "K_5^3 on vertices %r" % (five,))


def check_c4_free(n, edges):
    adj = adjacency(n, edges)
    for u, v in combinations(range(n), 2):
        common = adj[u] & adj[v]
        require(len(common) <= 1, "C4",
                "C_4: %d and %d share neighbours %r" % (u, v, sorted(common)[:2]))


def max_independent_set(n, edges):
    """Exact maximum independent set, as a maximum clique of the complement.

    Tomita-style branch and bound: a greedy colouring of the candidate set
    bounds the clique size, and vertices are branched on in decreasing colour.
    Candidate sets are integer bitmasks.
    """
    adj = adjacency(n, edges)
    # Label vertices by decreasing complement degree (increasing degree in G).
    label = sorted(range(n), key=lambda v: (len(adj[v]), v))
    comp = []
    for v in label:
        mask = 0
        for j, w in enumerate(label):
            if w != v and w not in adj[v]:
                mask |= 1 << j
        comp.append(mask)

    best = []
    clique = []

    def colour(candidates):
        order = []
        k = 0
        while candidates:
            k += 1
            available = candidates
            while available:
                low = available & -available
                v = low.bit_length() - 1
                candidates ^= low
                available &= ~(low | comp[v])
                order.append((v, k))
        return order

    def expand(candidates):
        nonlocal best
        if len(clique) > len(best):
            best = clique[:]
        for v, k in reversed(colour(candidates)):
            if len(clique) + k <= len(best):
                return
            clique.append(v)
            expand(candidates & comp[v])
            clique.pop()
            candidates &= ~(1 << v)

    expand((1 << n) - 1)
    return sorted(label[i] for i in best)


def check_independent(n, edges, vertices, size):
    """Check directly against the edge list that `vertices` is independent."""
    chosen = set(vertices)
    require(len(vertices) == size and len(chosen) == size, "iset-size",
            "independent set does not have %d distinct vertices" % size)
    require(all(0 <= v < n for v in chosen), "iset-range", "vertex out of range")
    for u, v in edges:
        require(not (u in chosen and v in chosen), "iset-edge",
                "edge (%d, %d) lies inside the claimed independent set" % (u, v))


def verify_714(raw, n, m):
    check_k33_free(n, parse_witness(raw, (n, m), 2))
    return "K_{3,3}-free"


def verify_712(raw, n, m, missing):
    triples = parse_witness(raw, (n, m), 3)
    require(comb(n, 3) - len(triples) == missing, "missing",
            "C(%d,3) - %d = %d, claimed missing = %d"
            % (n, len(triples), comb(n, 3) - len(triples), missing))
    check_k53_free(n, triples)
    return "K_5^3-free, missing=%d" % missing


def verify_159(raw, n, m, alpha, ramsey_k, ramsey_lb):
    require(ramsey_k == alpha + 1, "ramsey-k", "ramsey_k must equal alpha + 1")
    require(ramsey_lb == n + 1, "ramsey-lb", "ramsey_lb must equal n + 1")
    edges = parse_witness(raw, (n, m, alpha), 2)
    check_c4_free(n, edges)
    iset = max_independent_set(n, edges)
    check_independent(n, edges, iset, len(iset))
    require(len(iset) == alpha, "alpha",
            "exact independence number is %d, claimed %d" % (len(iset), alpha))
    return "C_4-free, alpha=%d attained by %s, R(C_4,K_%d) >= %d" % (
        alpha, iset, ramsey_k, ramsey_lb)


VERIFIERS = {"714": verify_714, "712": verify_712, "159": verify_159}


def verify_entry(entry, raw):
    extra = [entry[key] for key in EXTRA_FIELDS[entry["problem"]]]
    return VERIFIERS[entry["problem"]](raw, entry["n"], entry["m"], *extra)


def verify_bundle(manifest_path, catalog):
    """Verify a manifest and every witness; return [(entry, raw, summary)]."""
    raw_manifest = read_regular(manifest_path, MAX_MANIFEST_BYTES)
    require(len(raw_manifest) <= MAX_MANIFEST_BYTES, "manifest-size", "manifest too large")
    base = os.path.dirname(os.path.abspath(manifest_path))
    results = []
    for entry in validate_manifest(raw_manifest, catalog):
        raw = read_witness(base, entry["path"], entry["bytes"], entry["sha256"])
        try:
            summary = verify_entry(entry, raw)
        except VerificationError as exc:
            raise VerificationError(exc.code, "%s: %s" % (entry["path"], exc)) from exc
        results.append((entry, raw, summary))
    return results


# --------------------------------------------------------------------------
# Self-test building blocks
# --------------------------------------------------------------------------

def render(header, rows):
    return "".join(" ".join(map(str, r)) + "\n" for r in [header, *rows]).encode("ascii")


def canon(rows):
    return sorted({tuple(sorted(r)) for r in rows})


def run_714(n, rows):
    rows = canon(rows)
    return verify_714(render((n, len(rows)), rows), n, len(rows))


def run_712(n, rows, missing=None):
    rows = canon(rows)
    if missing is None:
        missing = comb(n, 3) - len(rows)
    return verify_712(render((n, len(rows)), rows), n, len(rows), missing)


def run_159(n, rows, alpha, dk=1, dlb=1):
    rows = canon(rows)
    return verify_159(render((n, len(rows), alpha), rows), n, len(rows),
                      alpha, alpha + dk, n + dlb)


def biclique(left, right):
    return [(u, v) for u in left for v in right]


def complete(vertices, k=2):
    return list(combinations(vertices, k))


def cycle(vertices):
    vertices = list(vertices)
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def path_graph(n):
    return [(i, i + 1) for i in range(n - 1)]


def friendship(k):
    return [e for i in range(k) for e in complete((0, 2 * i + 1, 2 * i + 2))]


def two_part_hypergraph(n):
    """All triples meeting both halves: five vertices put three in one half."""
    half = n // 2
    return [t for t in complete(range(n), 3) if t[0] < half <= t[2]]


def polarity_graph(q):
    """Erdos-Renyi orthogonal polarity graph over F_q (q prime): C_4-free."""
    points = ([(1, a, b) for a in range(q) for b in range(q)]
              + [(0, 1, a) for a in range(q)] + [(0, 0, 1)])
    edges = [(i, j) for i, j in combinations(range(len(points)), 2)
             if sum(x * y for x, y in zip(points[i], points[j])) % q == 0]
    return len(points), edges


def pseudo_random_graph(n, percent, seed):
    edges = []
    state = seed
    for pair in combinations(range(n), 2):
        state = (state * 1103515245 + 12345) % (1 << 31)
        if (state >> 16) % 100 < percent:
            edges.append(pair)
    return edges


def brute_force_alpha(n, edges):
    masks = [(1 << u) | (1 << v) for u, v in edges]
    return max(bin(s).count("1") for s in range(1 << n)
               if all(s & e != e for e in masks))


PETERSEN = (cycle(range(5)) + [(i, i + 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
FANO = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
HEAWOOD = [(p, 7 + i) for i, line in enumerate(FANO) for p in line]
K33 = biclique((0, 1, 2), (3, 4, 5))
K53 = complete(range(5), 3)


def toy_bundle(replace=None):
    """A three-witness catalog; returns (catalog, {path: bytes})."""
    k23 = canon(biclique((0, 1), (2, 3, 4)))
    c5 = canon(cycle(range(5)))
    specs = [
        ["714", "witnesses/t714.txt", render((5, 6), k23), 5, 6],
        ["712", "witnesses/t712.txt", render((5, 9), K53[1:]), 5, 9, 1],
        ["159", "witnesses/deep/t159.txt", render((5, 5, 2), c5), 5, 5, 2, 3, 6],
    ]
    if replace is not None:
        specs[replace[0]][2:] = replace[1:]
    entries = [make_entry(p, path, len(raw), hashlib.sha256(raw).hexdigest(), *params)
               for p, path, raw, *params in specs]
    return make_manifest("toy", entries), {s[1]: s[2] for s in specs}


def run_toy(tamper=None, replace=None):
    """Write the toy bundle to a temporary directory, tamper with it, verify it."""
    catalog, files = toy_bundle(replace)
    with tempfile.TemporaryDirectory() as root:
        base = os.path.join(root, "bundle")
        os.makedirs(os.path.join(base, "witnesses", "deep"))
        for rel, raw in files.items():
            write_file(os.path.join(base, rel), raw)
        manifest = os.path.join(base, "manifest.json")
        write_file(manifest, json.dumps(catalog).encode("utf-8"))
        if tamper is not None:
            tamper(base)
        return verify_bundle(manifest, catalog)


def write_file(path, raw):
    with open(path, "wb") as handle:
        handle.write(raw)


# --------------------------------------------------------------------------
# Negative controls: (name, expected code, thunk)
# --------------------------------------------------------------------------

def manifest_controls():
    out = []

    def edit(name, code, change):
        def thunk():
            doc = json.loads(json.dumps(PINNED))
            change(doc)
            validate_manifest(json.dumps(doc).encode("utf-8"), PINNED)
        out.append(("manifest: " + name, code, thunk))

    def raw(name, code, data):
        out.append(("manifest: " + name, code, lambda: validate_manifest(data, PINNED)))

    def field(name, code, index, key, value):
        edit(name, code, lambda d: d["witnesses"][index].__setitem__(key, value))

    extra = make_entry("714", "witnesses/e714_n99_m1.txt", 9, "0" * 64, 99, 1)

    def drop_and_recount(d):
        d["witnesses"].pop()
        d["witness_count"] = 14

    def add_and_recount(d):
        d["witnesses"].append(extra)
        d["witness_count"] = 16

    for index in (0, 7, 14):
        edit("entry %d missing" % index, "entry-missing",
             lambda d, i=index: d["witnesses"].pop(i))
    edit("no entries", "entry-missing", lambda d: d["witnesses"].clear())
    edit("entry missing, count adjusted", "count", drop_and_recount)
    edit("extra entry", "entry-extra", lambda d: d["witnesses"].append(extra))
    edit("extra entry, count adjusted", "count", add_and_recount)
    edit("duplicate entry appended", "entry-duplicate",
         lambda d: d["witnesses"].append(d["witnesses"][0]))
    edit("duplicate entry replaces another", "entry-duplicate",
         lambda d: d["witnesses"].__setitem__(1, d["witnesses"][0]))
    edit("entries reordered", "entry-order", lambda d: d["witnesses"].reverse())

    good = PINNED["witnesses"][0]["sha256"]
    field("hash of another witness", "field-sha256", 0, "sha256",
          PINNED["witnesses"][1]["sha256"])
    field("hash upper-cased", "field-sha256", 0, "sha256", good.upper())
    field("hash truncated", "field-sha256", 0, "sha256", good[:-1])
    field("hash null", "field-sha256", 0, "sha256", None)
    field("bytes + 1", "field-bytes", 0, "bytes", 538)
    field("bytes - 1", "field-bytes", 0, "bytes", 536)
    field("bytes as string", "field-bytes", 0, "bytes", "537")
    field("bytes as boolean", "field-bytes", 0, "bytes", True)
    field("714 n altered", "field-n", 2, "n", 25)
    field("714 m altered", "field-m", 2, "m", 132)
    field("712 n altered", "field-n", 5, "n", 20)
    field("712 missing altered", "field-missing", 5, "missing", 199)
    field("159 alpha altered", "field-alpha", 10, "alpha", 9)
    field("159 ramsey_k altered", "field-ramsey_k", 10, "ramsey_k", 10)
    field("159 ramsey_lb altered", "field-ramsey_lb", 10, "ramsey_lb", 39)
    field("problem altered", "field-problem", 0, "problem", "159")
    field("problem as integer", "field-problem", 0, "problem", 714)
    field("unknown entry key", "entry-keys", 0, "note", "x")
    edit("entry key removed", "entry-keys", lambda d: d["witnesses"][5].pop("missing"))
    edit("entry path removed", "entry-keys", lambda d: d["witnesses"][5].pop("path"))
    edit("entry is a string", "schema", lambda d: d["witnesses"].__setitem__(0, "x"))

    name = "e714_n22_m105.txt"
    field("path renamed", "entry-extra", 0, "path", "witnesses/renamed.txt")
    field("path case changed", "entry-extra", 0, "path", "witnesses/E714_n22_m105.txt")
    field("path '..' prefix", "path-traversal", 0, "path", "../witnesses/" + name)
    field("path '..' inside", "path-traversal", 0, "path", "witnesses/../witnesses/" + name)
    field("path absolute", "path-absolute", 0, "path", "/witnesses/" + name)
    field("path backslash", "path-backslash", 0, "path", "witnesses\\" + name)
    field("path null byte", "path-null", 0, "path", "witnesses/" + name + "\0")
    field("path './' prefix", "path-component", 0, "path", "./witnesses/" + name)
    field("path double slash", "path-component", 0, "path", "witnesses//" + name)
    field("path trailing slash", "path-component", 0, "path", "witnesses/" + name + "/")
    field("path drive letter", "path-component", 0, "path", "C:/witnesses/" + name)
    field("path trailing newline", "path-component", 0, "path", "witnesses/" + name + "\n")
    field("path empty", "path-type", 0, "path", "")
    field("path not a string", "path-type", 0, "path", 7)

    edit("wave altered", "wave", lambda d: d.update(wave="erdos_1227_w7"))
    edit("problems reordered", "problems", lambda d: d["problems"].reverse())
    edit("problems shortened", "problems", lambda d: d["problems"].pop())
    edit("witness_count wrong", "count", lambda d: d.update(witness_count=14))
    edit("witness_count as string", "count", lambda d: d.update(witness_count="15"))
    edit("extra top-level key", "schema", lambda d: d.update(note="x"))
    edit("missing top-level key", "schema", lambda d: d.pop("wave"))
    edit("witnesses is an object", "schema", lambda d: d.update(witnesses={}))

    text = json.dumps(PINNED).encode("utf-8")
    raw("top level is a list", "schema", b"[" + text + b"]")
    raw("duplicate top-level JSON key", "json-dup-key",
        text.replace(b'{"wave"', b'{"wave": "x", "wave"', 1))
    raw("duplicate entry JSON key", "json-dup-key",
        text.replace(b'"n": 22', b'"n": 23, "n": 22', 1))
    raw("bytes as float", "json-number", text.replace(b'"bytes": 537', b'"bytes": 537.0', 1))
    raw("NaN value", "json-number", text.replace(b'"n": 22', b'"n": NaN', 1))
    raw("empty file", "json", b"")
    raw("truncated JSON", "json", text[:-1])
    raw("trailing garbage", "json", text + b"x")
    raw("leading-zero integer", "json", text.replace(b'"n": 22', b'"n": 022', 1))
    raw("invalid UTF-8", "json", text.replace(b"erdos", b"erd\xff", 1))
    raw("byte-order mark", "json", b"\xef\xbb\xbf" + text)
    return out


def filesystem_controls():
    out = []

    def add(name, code, tamper=None, replace=None):
        out.append(("files: " + name, code, lambda: run_toy(tamper, replace)))

    def at(base, *parts):
        return os.path.join(base, "witnesses", *parts)

    def rewrite(change):
        def tamper(base):
            path = at(base, "t714.txt")
            with open(path, "rb") as handle:
                data = handle.read()
            write_file(path, change(data))
        return tamper

    def move_and_link(*parts):
        """Move a file or directory out of the bundle and symlink it back."""
        def tamper(base):
            source = os.path.join(base, *parts)
            target = os.path.join(os.path.dirname(base), "moved")
            os.rename(source, target)
            os.symlink(target, source)
        return tamper

    def link_sibling(base):
        os.rename(at(base, "t714.txt"), at(base, "real.txt"))
        os.symlink("real.txt", at(base, "t714.txt"))

    def dangling(base):
        os.remove(at(base, "t714.txt"))
        os.symlink("nowhere", at(base, "t714.txt"))

    def file_to_dir(base):
        os.remove(at(base, "t714.txt"))
        os.mkdir(at(base, "t714.txt"))

    def dir_to_file(base):
        os.rename(at(base, "deep"), at(base, "elsewhere"))
        write_file(at(base, "deep"), b"x")

    def manifest_to_dir(base):
        os.remove(os.path.join(base, "manifest.json"))
        os.mkdir(os.path.join(base, "manifest.json"))

    def pad_manifest(base):
        with open(os.path.join(base, "manifest.json"), "ab") as handle:
            handle.write(b" " * MAX_MANIFEST_BYTES)

    add("byte appended", "file-bytes", rewrite(lambda d: d + b"\n"))
    add("last byte removed", "file-bytes", rewrite(lambda d: d[:-1]))
    add("emptied", "file-bytes", rewrite(lambda d: b""))
    add("same length, one digit changed", "file-sha256",
        rewrite(lambda d: d.replace(b"0 2", b"0 1", 1)))
    add("same length, bytes reversed", "file-sha256", rewrite(lambda d: d[::-1]))
    add("witness deleted", "io", lambda b: os.remove(at(b, "t714.txt")))
    add("witness is a symlink out of the bundle", "symlink",
        move_and_link("witnesses", "t714.txt"))
    add("witness is a symlink to a sibling", "symlink", link_sibling)
    add("witness is a dangling symlink", "symlink", dangling)
    add("witness is a directory", "not-regular", file_to_dir)
    add("witness directory is a symlink", "symlink-dir", move_and_link("witnesses"))
    add("nested directory is a symlink", "symlink-dir", move_and_link("witnesses", "deep"))
    add("nested directory is a file", "not-directory", dir_to_file)
    add("nested directory missing", "io",
        lambda b: os.rename(at(b, "deep"), at(b, "elsewhere")))
    add("manifest is a symlink", "symlink", move_and_link("manifest.json"))
    add("manifest is a directory", "not-regular", manifest_to_dir)
    add("manifest missing", "io", lambda b: os.remove(os.path.join(b, "manifest.json")))
    add("manifest too large", "manifest-size", pad_manifest)
    add("correctly hashed K_{3,3}", "K33", None,
        (0, render((6, 9), K33), 6, 9))
    add("correctly hashed K_5^3", "K53", None,
        (1, render((5, 10), K53), 5, 10, 0))
    add("correctly hashed C_4", "C4", None,
        (2, render((4, 4, 2), canon(cycle(range(4)))), 4, 4, 2, 3, 5))

    def direct(name, code, path):
        def thunk():
            with tempfile.TemporaryDirectory() as root:
                write_file(os.path.join(root, "w.txt"), b"x")
                os.mkdir(os.path.join(root, "sub"))
                target = path.replace("ROOT", root)
                read_witness(os.path.join(root, "sub"), target, 1,
                             hashlib.sha256(b"x").hexdigest())
        out.append(("files: reader refuses " + name, code, thunk))

    direct("'..' to an existing file", "path-traversal", "../w.txt")
    direct("absolute path to an existing file", "path-absolute", "ROOT/w.txt")
    direct("backslash traversal", "path-backslash", "..\\w.txt")
    direct("null byte", "path-null", "w.txt\0")
    return out


def parser_controls():
    out = []

    def add(name, code, problem, data, *params):
        out.append(("parser %s: %s" % (problem, name), code,
                    lambda: VERIFIERS[problem](data, *params)))

    # Each base witness is valid; it is also run as a positive control.
    for problem, params, rows in PARSER_BASES:
        width = 3 if problem == "159" else 2
        header = " ".join(map(str, params[:width]))
        body = [" ".join(map(str, r)) for r in rows]
        first, last = body[0], body[-1]
        n = params[0]

        def text(head=header, lines=None):
            return "".join(x + "\n" for x in [head, *(body if lines is None else lines)]
                           ).encode("ascii")

        def case(name, code, data):
            add(name, code, problem, data, *params)

        def first_as(line):
            return text(lines=[line] + body[1:])

        tail = first.split(" ", 1)[1]
        loop = " ".join(["0", "0"] + first.split(" ")[2:])
        case("empty file", "newline", b"")
        case("no final newline", "newline", text()[:-1])
        case("extra blank line at end", "blank-line", text() + b"\n")
        case("blank line inside", "blank-line", text(lines=[first, ""] + body[1:]))
        case("CRLF line endings", "encoding", text().replace(b"\n", b"\r\n"))
        case("non-ASCII digit", "encoding", text() + "\u0661\n".encode("utf-8"))
        case("header n mismatch", "header",
             text(head=" ".join([str(n + 1)] + header.split(" ")[1:])))
        case("header m mismatch", "header",
             text(head=" ".join([str(n), str(params[1] + 1)] + header.split(" ")[2:])))
        case("header field missing", "fields", text(head=header.rsplit(" ", 1)[0]))
        case("header field added", "fields", text(head=header + " 0"))
        case("header leading zero", "integer", text(head="0" + header))
        case("header not numeric", "integer", text(head="x" + header[1:]))
        case("row leading zero", "integer", first_as("0" + first))
        case("row minus sign", "integer", first_as("-1 " + tail))
        case("row plus sign", "integer", first_as("+" + first))
        case("row trailing space", "whitespace", first_as(first + " "))
        case("row leading space", "whitespace", first_as(" " + first))
        case("row double space", "fields", first_as(first.replace(" ", "  ", 1)))
        case("row tab separator", "fields", first_as(first.replace(" ", "\t", 1)))
        case("row field added", "fields", first_as(first + " 3"))
        case("row missing", "line-count", text(lines=body[:-1]))
        case("row duplicated", "duplicate", text(lines=[first, first] + body[2:]))
        case("row out of order", "order", text(lines=[body[1], first] + body[2:]))
        case("row reversed", "orientation",
             first_as(" ".join(reversed(first.split(" ")))))
        case("row self-loop", "loop", first_as(loop))
        case("row vertex equal to n", "range",
             text(lines=body[:-1] + [last.rsplit(" ", 1)[0] + " " + str(n)]))
    add("n = 0", "size", "714", b"0 0\n", 0, 0)
    return out


PARSER_BASES = [
    ("714", (5, 4), [(0, 1), (0, 2), (1, 3), (2, 4)]),
    ("712", (5, 4, 6), [(0, 1, 2), (0, 1, 3), (1, 2, 4), (2, 3, 4)]),
    ("159", (5, 5, 2, 3, 6), [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]),
]


def math_controls(results):
    out = []

    def add(name, code, func, *args):
        out.append(("math " + name, code, lambda: func(*args)))

    for n in range(6, 13):
        add("714: K_{3,3} on the last 6 of %d vertices" % n, "K33", run_714, n,
            biclique(range(n - 6, n - 3), range(n - 3, n)))
    add("714: K_6", "K33", run_714, 6, complete(range(6)))
    add("714: K_{3,4}", "K33", run_714, 7, biclique(range(3), range(3, 7)))
    add("714: K_{4,4}", "K33", run_714, 8, biclique(range(4), range(4, 8)))
    add("714: K_{3,3} with interleaved sides", "K33", run_714, 6,
        biclique((0, 2, 4), (1, 3, 5)))
    add("714: K_{3,3} injected into Petersen", "K33", run_714, 10,
        PETERSEN + biclique((0, 4, 8), (2, 5, 9)))
    add("714: K_{3,3} injected into Heawood", "K33", run_714, 14,
        HEAWOOD + biclique((0, 1, 2), (3, 4, 5)))

    for n in range(5, 9):
        add("712: K_5^3 on the last 5 of %d vertices" % n, "K53", run_712, n,
            complete(range(n - 5, n), 3))
    add("712: complete K_6^3", "K53", run_712, 6, complete(range(6), 3))
    for n in (6, 8, 9):
        add("712: K_5^3 injected into two-part hypergraph, n=%d" % n, "K53", run_712, n,
            two_part_hypergraph(n) + complete((0, 1, 2, n - 2, n - 1), 3))
    add("712: K_5^3 injected into Fano plane", "K53", run_712, 7,
        FANO + complete((0, 2, 3, 5, 6), 3))
    add("712: missing too small", "missing", run_712, 5, K53[1:], 0)
    add("712: missing too large", "missing", run_712, 5, K53[1:], 2)
    add("712: missing wrong on empty hypergraph", "missing", run_712, 6, [], 19)

    add("159: C_4 itself", "C4", run_159, 4, cycle(range(4)), 2)
    add("159: K_4", "C4", run_159, 4, complete(range(4)), 1)
    add("159: K_4 minus an edge", "C4", run_159, 4, complete(range(4))[1:], 2)
    add("159: K_{2,3}", "C4", run_159, 5, biclique((0, 1), (2, 3, 4)), 3)
    add("159: chord makes a C_4 in C_6", "C4", run_159, 6, cycle(range(6)) + [(0, 3)], 3)
    add("159: C_4 injected into Petersen", "C4", run_159, 10,
        PETERSEN + cycle((0, 2, 5, 9)), 4)
    add("159: C_4 injected into Heawood", "C4", run_159, 14,
        HEAWOOD + cycle((0, 1, 2, 3)), 7)
    for name, n, edges, alpha in (
            ("C_5", 5, cycle(range(5)), 2),
            ("C_7", 7, cycle(range(7)), 3),
            ("Petersen", 10, PETERSEN, 4),
            ("Heawood", 14, HEAWOOD, 7),
            ("empty graph", 5, [], 5),
            ("triangle", 3, complete(range(3)), 1),
            ("friendship graph F_4", 9, friendship(4), 4)):
        add("159: %s, alpha too low" % name, "alpha", run_159, n, edges, alpha - 1)
        add("159: %s, alpha too high" % name, "alpha", run_159, n, edges, alpha + 1)
    add("159: ramsey_k = alpha", "ramsey-k", run_159, 5, cycle(range(5)), 2, 0, 1)
    add("159: ramsey_k = alpha + 2", "ramsey-k", run_159, 5, cycle(range(5)), 2, 2, 1)
    add("159: ramsey_lb = n", "ramsey-lb", run_159, 5, cycle(range(5)), 2, 1, 0)
    add("159: ramsey_lb = n + 2", "ramsey-lb", run_159, 5, cycle(range(5)), 2, 1, 2)

    add("159: attaining set contains an edge", "iset-edge", check_independent,
        5, cycle(range(5)), [0, 1], 2)
    add("159: attaining set too small", "iset-size", check_independent,
        5, cycle(range(5)), [0], 2)
    add("159: attaining set repeats a vertex", "iset-size", check_independent,
        5, cycle(range(5)), [0, 0], 2)
    add("159: attaining set out of range", "iset-range", check_independent,
        5, cycle(range(5)), [0, 5], 2)

    # Corrupt the real witnesses that have just been verified.
    for entry, raw, _ in results:
        n, name = entry["n"], os.path.basename(entry["path"])
        rows = [tuple(map(int, line.split())) for line in raw.decode("ascii").splitlines()[1:]]
        if entry["problem"] == "714":
            add("714: K_{3,3} injected into " + name, "K33", run_714, n, rows + K33)
        elif entry["problem"] == "712":
            add("712: K_5^3 injected into " + name, "K53", run_712, n, rows + K53)
        else:
            alpha = entry["alpha"]
            add("159: C_4 injected into " + name, "C4", run_159, n,
                rows + cycle(range(4)), alpha)
            add("159: alpha too low for " + name, "alpha", run_159, n, rows, alpha - 1)
            add("159: alpha too high for " + name, "alpha", run_159, n, rows, alpha + 1)
    return out


# --------------------------------------------------------------------------
# Positive controls: (name, thunk)
# --------------------------------------------------------------------------

def positive_controls():
    out = []

    def add(name, func, *args):
        out.append((name, lambda: func(*args)))

    add("pinned catalog validates against itself", validate_manifest,
        json.dumps(PINNED).encode("utf-8"), PINNED)
    add("untampered toy bundle on disk", run_toy)
    for problem, params, rows in PARSER_BASES:
        width = 3 if problem == "159" else 2
        add("parser base witness for " + problem, VERIFIERS[problem],
            render(params[:width], rows), *params)

    for name, n, edges in (
            ("single vertex", 1, []),
            ("empty graph on 8", 8, []),
            ("K_{2,3}", 5, biclique((0, 1), (2, 3, 4))),
            ("K_{2,7}", 9, biclique((0, 1), range(2, 9))),
            ("K_{3,3} minus an edge", 6, K33[1:]),
            ("K_{3,3} minus another edge", 6, K33[:-1]),
            ("K_5", 5, complete(range(5))),
            ("octahedron", 6, [e for e in complete(range(6)) if e[0] + e[1] != 5]),
            ("Petersen", 10, PETERSEN),
            ("Heawood", 14, HEAWOOD),
            ("two disjoint K_5", 10, complete(range(5)) + complete(range(5, 10)))):
        add("714: " + name, run_714, n, edges)

    for name, n, triples in (
            ("empty hypergraph on 5", 5, []),
            ("fewer than 5 vertices, K_4^3", 4, complete(range(4), 3)),
            ("K_5^3 minus first triple", 5, K53[1:]),
            ("K_5^3 minus last triple", 5, K53[:-1]),
            ("Fano plane", 7, FANO),
            ("two-part hypergraph on 6", 6, two_part_hypergraph(6)),
            ("two-part hypergraph on 7", 7, two_part_hypergraph(7)),
            ("two-part hypergraph on 9", 9, two_part_hypergraph(9))):
        add("712: " + name, run_712, n, triples)

    for name, n, edges, alpha in (
            ("single vertex", 1, [], 1),
            ("empty graph on 6", 6, [], 6),
            ("K_2", 2, [(0, 1)], 1),
            ("triangle", 3, complete(range(3)), 1),
            ("path on 4", 4, path_graph(4), 2),
            ("path on 7", 7, path_graph(7), 4),
            ("C_5", 5, cycle(range(5)), 2),
            ("C_6", 6, cycle(range(6)), 3),
            ("C_7", 7, cycle(range(7)), 3),
            ("star K_{1,5}", 6, biclique((0,), range(1, 6)), 5),
            ("friendship graph F_3", 7, friendship(3), 3),
            ("two disjoint triangles", 6, complete((0, 1, 2)) + complete((3, 4, 5)), 2),
            ("Petersen", 10, PETERSEN, 4),
            ("Heawood", 14, HEAWOOD, 7)):
        add("159: %s, alpha=%d" % (name, alpha), run_159, n, edges, alpha)

    def against_brute_force(n, edges):
        iset = max_independent_set(n, edges)
        check_independent(n, edges, iset, brute_force_alpha(n, edges))

    n, edges = polarity_graph(3)
    add("159: polarity graph over F_3 is C_4-free", check_c4_free, n, edges)
    add("159: polarity graph over F_3, solver = brute force", against_brute_force, n, edges)
    for n, percent in ((8, 30), (9, 50), (10, 20), (10, 70), (11, 40), (12, 25), (12, 60)):
        add("159: solver = brute force, n=%d, density %d%%" % (n, percent),
            against_brute_force, n, pseudo_random_graph(n, percent, 1000 * n + percent))
    return out


# --------------------------------------------------------------------------
# Self-test runner and command line
# --------------------------------------------------------------------------

def run_self_tests(results):
    """Run all controls; a negative control must fail with its expected code."""
    negative = (manifest_controls() + filesystem_controls()
                + parser_controls() + math_controls(results))
    positive = positive_controls()
    names = [c[0] for c in negative] + ["positive " + c[0] for c in positive]
    require(len(set(names)) == len(names), "self-test", "control names are not distinct")
    require(len(negative) >= MIN_NEGATIVE, "self-test",
            "only %d negative controls" % len(negative))
    require(len(positive) >= MIN_POSITIVE, "self-test",
            "only %d positive controls" % len(positive))

    for name, code, thunk in negative:
        try:
            thunk()
        except VerificationError as exc:
            require(exc.code == code, "self-test",
                    "negative control %r: expected [%s], got %s" % (name, code, exc))
        except Exception as exc:
            raise VerificationError("self-test", "negative control %r raised %r"
                                    % (name, exc)) from exc
        else:
            raise VerificationError("self-test", "negative control %r was accepted" % name)

    for name, thunk in positive:
        try:
            thunk()
        except Exception as exc:
            raise VerificationError("self-test", "positive control %r failed: %r"
                                    % (name, exc)) from exc
    return len(negative), len(positive)


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 2
    try:
        results = verify_bundle(argv[1], PINNED)
        negatives, positives = run_self_tests(results)
    except VerificationError as exc:
        print("FAIL: %s" % exc, file=sys.stderr)
        return 1
    except Exception as exc:
        print("FAIL: unexpected %r" % exc, file=sys.stderr)
        return 1

    print("verify_a.py (Method A) -- %s" % PINNED["wave"])
    for entry, _, summary in results:
        print("  OK  #%s n=%d m=%d  %s  [%s]" % (
            entry["problem"], entry["n"], entry["m"], summary, entry["path"]))
    print("Witnesses verified:       %d/%d" % (len(results), PINNED["witness_count"]))
    print("Negative controls passed: %d/%d" % (negatives, negatives))
    print("Positive controls passed: %d/%d" % (positives, positives))
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
