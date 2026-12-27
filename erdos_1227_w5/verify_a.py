#!/usr/bin/env python3
"""verify_a.py - Method A verifier for the erdos_1227_w5 packet (15 witnesses).

Usage:  python3 [-O] verify_a.py manifest.json

Exit status: 0 iff all witnesses, negative controls and positive controls pass;
1 on any failure; 2 on bad command-line usage.

Mathematical claims checked (integer arithmetic only)
  #576   graph on n vertices with m edges has no Q_3 (3-cube) subgraph.
  #813   graph on n vertices with m edges has clique number <= k, and every
         7-vertex subset contains a triangle.
  #1206  A is a K-element subset of {1..N} and all sums a^3 + b^3 (a <= b,
         both in A) are distinct.

NOTE ON FILE FORMAT: the witness files were not available when this script was
written. The grammar below was inferred from the manifest's byte counts, and the
script had not been run against the real packet at the time of writing.
  #576   "n m" line, then m lines "u v".
  #813   "n m" or "n m k" line, then m lines "u v".
  #1206  "N K" line, then K integers, each separated by exactly one space or
         one newline.
A single final newline is optional. Everything else (blank lines, CR, tabs,
double spaces, signs, leading zeros, comments, extra data) is rejected. These
layout choices cannot weaken the result: length and SHA-256 are pinned below.
"""

import hashlib
import json
import os
import re
import stat
import sys
import tempfile

WAVE = "erdos_1227_w5"
PROBLEMS = (576, 813, 1206)
MIN_NEGATIVE = 65
MIN_POSITIVE = 12

# (problem, file, bytes, sha256, params)
CATALOG = (
    (576, "witnesses/e576_n20_e83.txt", 419,
     "210c44ffd1a3898fd0eeb60d641f1f328529f162682f5c9c4bd18f910c7de551",
     {"n": 20, "m": 83}),
    (576, "witnesses/e576_n24_e109.txt", 571,
     "365178e4d7ecb253f0df33868a5f937dcf714677222a756111c7263750950cff",
     {"n": 24, "m": 109}),
    (576, "witnesses/e576_n28_e138.txt", 737,
     "189ae36d7fbdf6104350e1f97123e98aecd2b81e62610ec4a6e61a32a3780614",
     {"n": 28, "m": 138}),
    (576, "witnesses/e576_n32_e168.txt", 913,
     "f41b71b0c8d11fee83ca500933cf3f1c09176783250a9a7a817e84cb00f921d9",
     {"n": 32, "m": 168}),
    (576, "witnesses/e576_n36_e196.txt", 1075,
     "453c468a10ff992c233228ab29e646a027cf6af75747d9717f51af73e399a9c7",
     {"n": 36, "m": 196}),
    (813, "witnesses/e813_n28_k6.txt", 1343,
     "5bd0e1793569c272e4a6191982b74d2da4c9fca30b90dfbe91b738ebd31a2be7",
     {"n": 28, "m": 252, "k": 6}),
    (813, "witnesses/e813_n35_k7.txt", 2170,
     "f80fa2c5f415de49669af95489568d18508f2c7e245287fb61293a648906a765",
     {"n": 35, "m": 398, "k": 7}),
    (813, "witnesses/e813_n39_k8.txt", 2909,
     "de04bddc0d318bf12c4de04b4c626e90ef7636253f25eb3c08c2dc1707f023b2",
     {"n": 39, "m": 528, "k": 8}),
    (813, "witnesses/e813_n46_k9.txt", 4103,
     "28267260741ec6e08cf8be7b7514919f1acea55bc2804a238e811556356e75f9",
     {"n": 46, "m": 736, "k": 9}),
    (813, "witnesses/e813_n51_k10.txt", 5348,
     "ae11e0075313e3e1865a62bbd5f33471a6d1248fe603e20bdf45ce78df12678a",
     {"n": 51, "m": 951, "k": 10}),
    (1206, "witnesses/e1206_n400_k323.txt", 1222,
     "c0cde0f9dc13bbe268b27d37732ebe4d56c4fafbaa994aee253124906827af8a",
     {"N": 400, "K": 323}),
    (1206, "witnesses/e1206_n500_k395.txt", 1517,
     "b3bcd261382f0dec3e098feff0e13df88d46381146224c1930d9d6b10d019fb6",
     {"N": 500, "K": 395}),
    (1206, "witnesses/e1206_n750_k580.txt", 2252,
     "d49713a6f99c378973e8833b5583c1e51c5acf9243682a850c95ce6fa6cff256",
     {"N": 750, "K": 580}),
    (1206, "witnesses/e1206_n1000_k759.txt", 2977,
     "f800dc63c80ccfa2bf360f9be6d01a82fbebb56d3bef185f26d0a7825ebd2fb2",
     {"N": 1000, "K": 759}),
    (1206, "witnesses/e1206_n1500_k1119.txt", 4841,
     "6481c31f8a2bfb6208613e679774fd034b6933e56e13c13633e2144b1b0b850b",
     {"N": 1500, "K": 1119}),
)


class VerifyError(Exception):
    """A rejection, carrying a stable machine-readable reason code."""

    def __init__(self, code, message):
        super().__init__(f"[{code}] {message}")
        self.code = code


def reject(code, message):
    raise VerifyError(code, message)


# ---------------------------------------------------------------------------
# Manifest handling
# ---------------------------------------------------------------------------

TOP_KEYS = {"wave", "problems", "witness_count", "witnesses"}
ENTRY_KEYS = {"problem", "file", "bytes", "sha256", "params"}
SHA_RE = re.compile(r"[0-9a-f]{64}")


def _no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            reject("manifest-duplicate-key", f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def _no_constants(name):
    reject("manifest-json", f"non-finite JSON constant {name}")


def parse_manifest(raw):
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_no_duplicate_keys,
            parse_constant=_no_constants,
        )
    except (ValueError, RecursionError) as exc:
        reject("manifest-json", f"invalid manifest JSON: {exc}")


def require_int(value, what):
    # type() rather than isinstance(): bool and float must not pass as int.
    if type(value) is not int:
        reject("manifest-type", f"{what} must be an integer, got {value!r}")


def check_relative_path(rel):
    if type(rel) is not str or not rel:
        reject("path-unsafe", f"path must be a non-empty string, got {rel!r}")
    if rel.startswith("/") or any(ch in rel for ch in ("\\", "\x00", ":")):
        reject("path-unsafe", f"absolute or non-portable path {rel!r}")
    parts = rel.split("/")
    if any(part in ("", ".", "..") for part in parts):
        reject("path-unsafe", f"path traversal or empty component in {rel!r}")
    return parts


def validate_manifest(manifest, catalog):
    """Require the manifest to equal the pinned catalog, entry by entry."""
    if type(manifest) is not dict:
        reject("manifest-type", "top level must be an object")
    if set(manifest) != TOP_KEYS:
        reject("manifest-keys", f"top-level keys are {sorted(manifest)}")
    if type(manifest["wave"]) is not str or manifest["wave"] != WAVE:
        reject("manifest-wave", f"wave is {manifest['wave']!r}")

    problems = manifest["problems"]
    if (type(problems) is not list
            or any(type(p) is not int for p in problems)
            or tuple(problems) != PROBLEMS):
        reject("manifest-problems", f"problems is {problems!r}")

    require_int(manifest["witness_count"], "witness_count")
    if manifest["witness_count"] != len(catalog):
        reject("manifest-count", f"witness_count is {manifest['witness_count']}")

    witnesses = manifest["witnesses"]
    if type(witnesses) is not list:
        reject("manifest-type", "witnesses must be an array")
    if len(witnesses) != len(catalog):
        reject("witness-list-length",
               f"{len(witnesses)} witnesses listed, expected {len(catalog)}")

    seen = set()
    for index, (entry, pinned) in enumerate(zip(witnesses, catalog)):
        problem, rel, nbytes, digest, params = pinned
        where = f"witness #{index}"
        if type(entry) is not dict:
            reject("manifest-type", f"{where} must be an object")
        if set(entry) != ENTRY_KEYS:
            reject("manifest-keys", f"{where} keys are {sorted(entry)}")

        check_relative_path(entry["file"])
        if entry["file"] in seen:
            reject("witness-duplicate", f"{where} repeats {entry['file']!r}")
        seen.add(entry["file"])
        if entry["file"] != rel:
            reject("catalog-file", f"{where} is {entry['file']!r}, expected {rel!r}")

        require_int(entry["problem"], f"{where} problem")
        if entry["problem"] != problem:
            reject("catalog-problem", f"{where} problem is {entry['problem']}")

        if type(entry["params"]) is not dict:
            reject("manifest-type", f"{where} params must be an object")
        if set(entry["params"]) != set(params):
            reject("catalog-params", f"{where} params are {entry['params']!r}")
        for key, expected in params.items():
            require_int(entry["params"][key], f"{where} param {key}")
            if entry["params"][key] != expected:
                reject("catalog-params",
                       f"{where} {key}={entry['params'][key]}, expected {expected}")

        require_int(entry["bytes"], f"{where} bytes")
        if entry["bytes"] != nbytes:
            reject("catalog-bytes", f"{where} bytes is {entry['bytes']}")
        if type(entry["sha256"]) is not str or not SHA_RE.fullmatch(entry["sha256"]):
            reject("manifest-sha-format", f"{where} sha256 is malformed")
        if entry["sha256"] != digest:
            reject("catalog-sha256", f"{where} sha256 differs from the pinned digest")


def load_manifest(path, catalog):
    """Validate the manifest; return (base directory, witness entries)."""
    try:
        mode = os.lstat(path).st_mode
    except OSError as exc:
        reject("manifest-read", f"cannot stat manifest: {exc}")
    if stat.S_ISLNK(mode):
        reject("path-symlink", f"manifest path {path!r} is a symlink")
    if not stat.S_ISREG(mode):
        reject("manifest-read", f"manifest path {path!r} is not a regular file")
    try:
        with open(path, "rb") as handle:
            raw = handle.read()
    except OSError as exc:
        reject("manifest-read", f"cannot read manifest: {exc}")
    manifest = parse_manifest(raw)
    validate_manifest(manifest, catalog)
    base = os.path.realpath(os.path.dirname(os.path.abspath(path)))
    return base, manifest["witnesses"]


# ---------------------------------------------------------------------------
# Witness file access
# ---------------------------------------------------------------------------

def read_witness_bytes(base, rel, nbytes, digest):
    parts = check_relative_path(rel)
    root = os.path.realpath(base)
    current = root
    for index, part in enumerate(parts):
        current = os.path.join(current, part)
        try:
            mode = os.lstat(current).st_mode
        except OSError as exc:
            reject("file-missing", f"cannot stat {rel!r}: {exc}")
        if stat.S_ISLNK(mode):
            reject("path-symlink", f"symlink in path {rel!r}")
        is_last = index == len(parts) - 1
        if is_last and not stat.S_ISREG(mode):
            reject("file-type", f"{rel!r} is not a regular file")
        if not is_last and not stat.S_ISDIR(mode):
            reject("file-type", f"parent of {rel!r} is not a directory")

    if os.path.commonpath([root, os.path.realpath(current)]) != root:
        reject("path-escape", f"{rel!r} resolves outside the manifest directory")

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
    try:
        with os.fdopen(os.open(current, flags), "rb") as handle:
            raw = handle.read()
    except OSError as exc:
        reject("file-missing", f"cannot read {rel!r}: {exc}")

    if len(raw) != nbytes:
        reject("file-size", f"{rel!r} has {len(raw)} bytes, expected {nbytes}")
    actual = hashlib.sha256(raw).hexdigest()
    if actual != digest:
        reject("file-sha256", f"{rel!r} has sha256 {actual}")
    return raw


# ---------------------------------------------------------------------------
# Strict parsing
# ---------------------------------------------------------------------------

INT_RE = re.compile(r"0|[1-9][0-9]{0,8}")


def decode_ascii(raw):
    try:
        return raw.decode("ascii")
    except UnicodeDecodeError:
        reject("parse-encoding", "witness is not pure ASCII")


def parse_ints(tokens, allowed_counts, code, what):
    if allowed_counts is not None and len(tokens) not in allowed_counts:
        reject(code, f"{what}: {len(tokens)} fields")
    for token in tokens:
        if not INT_RE.fullmatch(token):
            reject(code, f"{what}: bad integer token {token!r}")
    return [int(token) for token in tokens]


def parse_graph(raw, n, m, k=None):
    """Parse an edge list; return strictly increasing edges 0 <= u < v < n."""
    text = decode_ascii(raw)
    if text.endswith("\n"):
        text = text[:-1]
    lines = text.split("\n")
    if any(line == "" for line in lines):
        reject("parse-format", "empty file or blank line")

    allowed = (2,) if k is None else (2, 3)
    header = parse_ints(lines[0].split(" "), allowed, "parse-header", "header")
    if header != [n, m, k][:len(header)]:
        reject("header-mismatch", f"header {header} does not match the parameters")

    edges = []
    seen = set()
    for number, line in enumerate(lines[1:], start=2):
        u, v = parse_ints(line.split(" "), (2,), "parse-edge-line", f"line {number}")
        if u == v:
            reject("edge-self-loop", f"line {number}: self-loop at {u}")
        if u > v:
            reject("edge-orientation", f"line {number}: {u} > {v}")
        if v >= n:
            reject("edge-range", f"line {number}: vertex {v} >= n={n}")
        if (u, v) in seen:
            reject("edge-duplicate", f"line {number}: repeated edge {u} {v}")
        if edges and (u, v) < edges[-1]:
            reject("edge-order", f"line {number}: edges are not sorted")
        seen.add((u, v))
        edges.append((u, v))
    if len(edges) != m:
        reject("edge-count", f"{len(edges)} edges, expected {m}")
    return edges


def parse_integer_set(raw, big_n, size):
    """Parse a strictly increasing list of `size` integers in 1..big_n."""
    header_line, _, body = decode_ascii(raw).partition("\n")
    header = parse_ints(header_line.split(" "), (2,), "parse-header", "header")
    if header != [big_n, size]:
        reject("header-mismatch", f"header {header} does not match the parameters")

    if body.endswith("\n"):
        body = body[:-1]
    values = parse_ints(re.split(r"[ \n]", body), None, "parse-element", "elements")

    seen = set()
    previous = 0
    for value in values:
        if not 1 <= value <= big_n:
            reject("element-range", f"element {value} outside 1..{big_n}")
        if value in seen:
            reject("element-duplicate", f"element {value} repeated")
        if value < previous:
            reject("element-order", f"element {value} after {previous}")
        seen.add(value)
        previous = value
    if len(values) != size:
        reject("element-count", f"{len(values)} elements, expected {size}")
    return values


def build_adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


# ---------------------------------------------------------------------------
# Problem 576: Q_3-freeness through pairs of disjoint 4-cycles
# ---------------------------------------------------------------------------

# The four rotations and four reflections of a 4-cycle's vertex positions.
DIHEDRAL = tuple(
    tuple((start + step * i) % 4 for i in range(4))
    for step in (1, -1)
    for start in range(4)
)


def enumerate_c4(n, adj):
    """Each 4-cycle once, as (a0,a1,a2,a3) with a0 minimal and a1 < a3."""
    cycles = []
    for a0 in range(n):
        higher = sorted(v for v in adj[a0] if v > a0)
        for i, a1 in enumerate(higher):
            for a3 in higher[i + 1:]:
                for a2 in sorted(adj[a1] & adj[a3]):
                    if a2 > a0:
                        cycles.append((a0, a1, a2, a3))
    return cycles


def find_q3(n, adj):
    """Return opposite faces (A, B) of some Q_3 subgraph, or None.

    Opposite faces of a cube are vertex-disjoint 4-cycles joined by a matching
    that respects cyclic order, so testing every disjoint pair of 4-cycles under
    all 8 dihedral alignments is exhaustive.
    """
    neighbours = [sum(1 << w for w in adj[v]) for v in range(n)]
    cycles = enumerate_c4(n, adj)
    masks = [sum(1 << v for v in cycle) for cycle in cycles]
    aligned = [
        tuple(tuple(1 << cycle[i] for i in perm) for perm in DIHEDRAL)
        for cycle in cycles
    ]
    total = len(cycles)
    for i, cycle in enumerate(cycles):
        mask_a = masks[i]
        n0, n1, n2, n3 = (neighbours[v] for v in cycle)
        for j in range(i + 1, total):
            mask_b = masks[j]
            if mask_a & mask_b:
                continue
            # Necessary condition: every a_i has some neighbour in B.
            if not (n0 & mask_b and n1 & mask_b and n2 & mask_b and n3 & mask_b):
                continue
            for index, (p0, p1, p2, p3) in enumerate(aligned[j]):
                if n0 & p0 and n1 & p1 and n2 & p2 and n3 & p3:
                    return cycle, tuple(cycles[j][t] for t in DIHEDRAL[index])
    return None


def verify_576(params, raw):
    n, m = params["n"], params["m"]
    adj = build_adjacency(n, parse_graph(raw, n, m))
    cube = find_q3(n, adj)
    if cube is not None:
        reject("q3-found", f"Q_3 subgraph with opposite faces {cube[0]} and {cube[1]}")


# ---------------------------------------------------------------------------
# Problem 813: bounded clique number, and a triangle in every 7-set
# ---------------------------------------------------------------------------

def find_clique(n, adj, size):
    """Return a clique with `size` vertices, or None."""

    def extend(clique, candidates):
        if len(clique) == size:
            return tuple(clique)
        for v in sorted(candidates):
            narrowed = {w for w in candidates if w > v and w in adj[v]}
            if len(clique) + 1 + len(narrowed) < size:
                continue
            found = extend(clique + [v], narrowed)
            if found is not None:
                return found
        return None

    return extend([], set(range(n)))


def find_triangle_free_set(n, adj, size):
    """Return `size` vertices inducing a triangle-free subgraph, or None."""

    def closes_triangle(v, picked):
        near = adj[v]
        for i, x in enumerate(picked):
            if x in near:
                for y in picked[i + 1:]:
                    if y in near and y in adj[x]:
                        return True
        return False

    def extend(picked, candidates):
        if len(picked) == size:
            return tuple(picked)
        # A triangle with picked vertices persists, so dropping v is permanent.
        viable = [v for v in candidates if not closes_triangle(v, picked)]
        for i, v in enumerate(viable):
            if len(picked) + len(viable) - i < size:
                break
            found = extend(picked + [v], viable[i + 1:])
            if found is not None:
                return found
        return None

    return extend([], list(range(n)))


def verify_813(params, raw):
    n, m, k = params["n"], params["m"], params["k"]
    adj = build_adjacency(n, parse_graph(raw, n, m, k))
    clique = find_clique(n, adj, k + 1)
    if clique is not None:
        reject("clique-found", f"clique of size {k + 1}: {clique}")
    bad = find_triangle_free_set(n, adj, 7)
    if bad is not None:
        reject("triangle-free-7set", f"7-set without a triangle: {bad}")


# ---------------------------------------------------------------------------
# Problem 1206: distinct pairwise sums of cubes
# ---------------------------------------------------------------------------

def find_cube_collision(values):
    """Return (sum, pair, other pair) for a repeated sum, or None."""
    cubes = [a * a * a for a in values]
    sums = {}
    for i, a in enumerate(values):
        for j in range(i, len(values)):
            total = cubes[i] + cubes[j]
            if total in sums:
                return total, sums[total], (a, values[j])
            sums[total] = (a, values[j])
    return None


def verify_1206(params, raw):
    values = parse_integer_set(raw, params["N"], params["K"])
    hit = find_cube_collision(values)
    if hit is not None:
        reject("cube-sum-collision", f"{hit[0]} arises from {hit[1]} and {hit[2]}")


VERIFIERS = {576: verify_576, 813: verify_813, 1206: verify_1206}


def verify_entry(base, entry):
    raw = read_witness_bytes(base, entry["file"], entry["bytes"], entry["sha256"])
    VERIFIERS[entry["problem"]](entry["params"], raw)


def verify_packet(manifest_path, catalog):
    """Verify a whole packet, raising on the first failure."""
    base, entries = load_manifest(manifest_path, catalog)
    for entry in entries:
        verify_entry(base, entry)
    return len(entries)


# ---------------------------------------------------------------------------
# Self-test helpers
# ---------------------------------------------------------------------------

def normalise(edges):
    return sorted({(min(u, v), max(u, v)) for u, v in edges})


def complete(n, offset=0):
    return [(offset + u, offset + v) for u in range(n) for v in range(u + 1, n)]


def bipartite(a, b):
    return [(u, a + v) for u in range(a) for v in range(b)]


def cycle_graph(n):
    return normalise((i, (i + 1) % n) for i in range(n))


def hypercube(dim):
    return normalise((u, u ^ (1 << bit)) for u in range(1 << dim) for bit in range(dim))


def relabel(edges, labels):
    return normalise((labels[u], labels[v]) for u, v in edges)


def petersen():
    return normalise(
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )


def joined_squares(matching):
    """Squares 0-1-2-3 and 4-5-6-7 plus the edges i -- 4 + matching[i]."""
    return normalise(
        [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)]
        + [(i, 4 + matching[i]) for i in range(4)]
    )


def graph_bytes(n, edges, k=None):
    header = f"{n} {len(edges)}" if k is None else f"{n} {len(edges)} {k}"
    return "\n".join([header] + [f"{u} {v}" for u, v in edges]).encode() + b"\n"


def set_bytes(big_n, values, separator="\n"):
    body = separator.join(str(v) for v in values)
    return f"{big_n} {len(values)}\n{body}\n".encode()


def raw_case(problem, params, raw):
    return lambda: VERIFIERS[problem](params, raw)


def cube_case(n, edges):
    edges = normalise(edges)
    return raw_case(576, {"n": n, "m": len(edges)}, graph_bytes(n, edges))


def ramsey_case(n, edges, k, header_k=False):
    edges = normalise(edges)
    raw = graph_bytes(n, edges, k if header_k else None)
    return raw_case(813, {"n": n, "m": len(edges), "k": k}, raw)


def sidon_case(big_n, values, separator="\n"):
    values = list(values)
    return raw_case(1206, {"N": big_n, "K": len(values)},
                    set_bytes(big_n, values, separator))


def manifest_from_catalog(catalog):
    return {
        "wave": WAVE,
        "problems": list(PROBLEMS),
        "witness_count": len(catalog),
        "witnesses": [
            {"problem": problem, "file": rel, "bytes": nbytes,
             "sha256": digest, "params": dict(params)}
            for problem, rel, nbytes, digest, params in catalog
        ],
    }


def manifest_case(*edits):
    """Apply edits to a pristine manifest, then validate it."""
    def run():
        manifest = manifest_from_catalog(CATALOG)
        for edit in edits:
            edit(manifest)
        validate_manifest(parse_manifest(json.dumps(manifest).encode()), CATALOG)
    return run


def put(value, *keys):
    def edit(node):
        for key in keys[:-1]:
            node = node[key]
        node[keys[-1]] = value
    return edit


def drop(*keys):
    def edit(node):
        for key in keys[:-1]:
            node = node[key]
        del node[keys[-1]]
    return edit


def append_extra(manifest):
    extra = dict(manifest["witnesses"][0])
    extra["file"] = "witnesses/extra.txt"
    manifest["witnesses"].append(extra)


def repeat_first(manifest):
    manifest["witnesses"][1] = dict(manifest["witnesses"][0])


def swap_first_two(manifest):
    listed = manifest["witnesses"]
    listed[0], listed[1] = listed[1], listed[0]


def write_bytes(path, raw):
    with open(path, "wb") as handle:
        handle.write(raw)


CUBE_MINUS_EDGE = [edge for edge in hypercube(3) if edge != (0, 1)]
SANDBOX_TARGET = "witnesses/a576.txt"
SANDBOX = (
    (576, SANDBOX_TARGET, {"n": 8, "m": 11}, graph_bytes(8, CUBE_MINUS_EDGE)),
    (813, "witnesses/b813.txt", {"n": 6, "m": 15, "k": 6}, graph_bytes(6, complete(6))),
    (1206, "witnesses/c1206.txt", {"N": 11, "K": 11}, set_bytes(11, range(1, 12))),
)


def sandbox_case(mutate=None, packet=SANDBOX):
    """Build a miniature on-disk packet, optionally tamper, verify end to end."""
    def run():
        with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
            root = os.path.join(scratch, "packet")
            os.makedirs(os.path.join(root, "witnesses"))
            catalog = []
            for problem, rel, params, raw in packet:
                write_bytes(os.path.join(root, *rel.split("/")), raw)
                digest = hashlib.sha256(raw).hexdigest()
                catalog.append((problem, rel, len(raw), digest, params))
            manifest = manifest_from_catalog(catalog)
            if mutate is not None:
                mutate(root, manifest)
            path = os.path.join(root, "manifest.json")
            write_bytes(path, json.dumps(manifest).encode())
            count = verify_packet(path, catalog)
            if count != len(packet):
                reject("sandbox-count", f"verified {count} of {len(packet)}")
    return run


def target_path(root):
    return os.path.join(root, *SANDBOX_TARGET.split("/"))


def altered_same_length():
    raw = SANDBOX[0][3]
    return raw[:-2] + (b"6" if raw[-2:-1] != b"6" else b"5") + b"\n"


def fs_append(root, manifest):
    write_bytes(target_path(root), SANDBOX[0][3] + b"\n")


def fs_truncate(root, manifest):
    write_bytes(target_path(root), SANDBOX[0][3][:-1])


def fs_alter(root, manifest):
    write_bytes(target_path(root), altered_same_length())


def fs_forge(root, manifest):
    raw = altered_same_length()
    write_bytes(target_path(root), raw)
    manifest["witnesses"][0]["sha256"] = hashlib.sha256(raw).hexdigest()


def fs_remove(root, manifest):
    os.remove(target_path(root))


def fs_directory(root, manifest):
    os.remove(target_path(root))
    os.mkdir(target_path(root))


def fs_link_outside(root, manifest):
    outside = os.path.join(os.path.dirname(root), "outside.txt")
    os.rename(target_path(root), outside)
    os.symlink(outside, target_path(root))


def fs_link_inside(root, manifest):
    os.rename(target_path(root), os.path.join(root, "witnesses", "real.txt"))
    os.symlink("real.txt", target_path(root))


def fs_link_directory(root, manifest):
    os.rename(os.path.join(root, "witnesses"), os.path.join(root, "real"))
    os.symlink("real", os.path.join(root, "witnesses"))


def read_escape():
    """Call the file reader directly with a traversal path to a real file."""
    with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
        root = os.path.join(scratch, "packet")
        os.mkdir(root)
        raw = b"outside\n"
        write_bytes(os.path.join(scratch, "outside.txt"), raw)
        read_witness_bytes(root, "../outside.txt", len(raw),
                           hashlib.sha256(raw).hexdigest())


def missing_manifest():
    with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
        load_manifest(os.path.join(scratch, "absent.json"), CATALOG)


# ---------------------------------------------------------------------------
# Negative controls: (name, required reason code, callable)
# ---------------------------------------------------------------------------

def manifest_negatives():
    first = ("witnesses", 0)
    return [
        ("manifest: invalid JSON", "manifest-json",
         lambda: parse_manifest(b'{"wave": ')),
        ("manifest: invalid UTF-8", "manifest-json",
         lambda: parse_manifest(b'{"wave": "\xff"}')),
        ("manifest: duplicate key", "manifest-duplicate-key",
         lambda: parse_manifest(b'{"wave": "a", "wave": "b"}')),
        ("manifest: NaN constant", "manifest-json",
         manifest_case(put(float("nan"), "witness_count"))),
        ("manifest: file absent", "manifest-read", missing_manifest),
        ("manifest: top level is an array", "manifest-type",
         lambda: validate_manifest([], CATALOG)),
        ("manifest: missing top-level key", "manifest-keys",
         manifest_case(drop("wave"))),
        ("manifest: extra top-level key", "manifest-keys",
         manifest_case(put(1, "note"))),
        ("manifest: wrong wave", "manifest-wave",
         manifest_case(put("erdos_1227_w4", "wave"))),
        ("manifest: problem list altered", "manifest-problems",
         manifest_case(put([576, 813, 1207], "problems"))),
        ("manifest: problem list reordered", "manifest-problems",
         manifest_case(put([813, 576, 1206], "problems"))),
        ("manifest: wrong witness_count", "manifest-count",
         manifest_case(put(14, "witness_count"))),
        ("manifest: float witness_count", "manifest-type",
         manifest_case(put(15.0, "witness_count"))),
        ("manifest: boolean witness_count", "manifest-type",
         manifest_case(put(True, "witness_count"))),
        ("manifest: witnesses not an array", "manifest-type",
         manifest_case(put({}, "witnesses"))),
        ("manifest: missing witness", "witness-list-length",
         manifest_case(drop("witnesses", 14))),
        ("manifest: missing witness with adjusted count", "manifest-count",
         manifest_case(drop("witnesses", 14), put(14, "witness_count"))),
        ("manifest: extra witness", "witness-list-length",
         manifest_case(append_extra)),
        ("manifest: extra witness with adjusted count", "manifest-count",
         manifest_case(append_extra, put(16, "witness_count"))),
        ("manifest: duplicated witness", "witness-duplicate",
         manifest_case(repeat_first)),
        ("manifest: witnesses swapped", "catalog-file",
         manifest_case(swap_first_two)),
        ("manifest: witness not an object", "manifest-type",
         manifest_case(put("x", *first))),
        ("manifest: witness missing sha256", "manifest-keys",
         manifest_case(drop(*first, "sha256"))),
        ("manifest: witness has extra key", "manifest-keys",
         manifest_case(put(1, *first, "comment"))),
        ("manifest: wrong filename", "catalog-file",
         manifest_case(put("witnesses/e576_n20_e84.txt", *first, "file"))),
        ("manifest: wrong problem ID", "catalog-problem",
         manifest_case(put(813, *first, "problem"))),
        ("manifest: string problem ID", "manifest-type",
         manifest_case(put("576", *first, "problem"))),
        ("manifest: #576 n altered", "catalog-params",
         manifest_case(put(21, *first, "params", "n"))),
        ("manifest: #576 m altered", "catalog-params",
         manifest_case(put(84, *first, "params", "m"))),
        ("manifest: #813 k altered", "catalog-params",
         manifest_case(put(5, "witnesses", 5, "params", "k"))),
        ("manifest: #1206 K altered", "catalog-params",
         manifest_case(put(324, "witnesses", 10, "params", "K"))),
        ("manifest: missing param", "catalog-params",
         manifest_case(drop(*first, "params", "m"))),
        ("manifest: extra param", "catalog-params",
         manifest_case(put(3, *first, "params", "k"))),
        ("manifest: string param", "manifest-type",
         manifest_case(put("20", *first, "params", "n"))),
        ("manifest: float param", "manifest-type",
         manifest_case(put(20.0, *first, "params", "n"))),
        ("manifest: bad byte size", "catalog-bytes",
         manifest_case(put(420, *first, "bytes"))),
        ("manifest: bad sha256", "catalog-sha256",
         manifest_case(put("0" * 64, *first, "sha256"))),
        ("manifest: truncated sha256", "manifest-sha-format",
         manifest_case(put(CATALOG[0][3][:-1], *first, "sha256"))),
        ("manifest: uppercase sha256", "manifest-sha-format",
         manifest_case(put(CATALOG[0][3].upper(), *first, "sha256"))),
        ("path: parent traversal", "path-unsafe",
         manifest_case(put("../e576_n20_e83.txt", *first, "file"))),
        ("path: embedded traversal", "path-unsafe",
         manifest_case(put("witnesses/../../x.txt", *first, "file"))),
        ("path: absolute", "path-unsafe",
         manifest_case(put("/etc/hosts", *first, "file"))),
        ("path: dot component", "path-unsafe",
         manifest_case(put("./witnesses/e576_n20_e83.txt", *first, "file"))),
        ("path: empty component", "path-unsafe",
         manifest_case(put("witnesses//e576_n20_e83.txt", *first, "file"))),
        ("path: backslash", "path-unsafe",
         manifest_case(put("witnesses\\e576_n20_e83.txt", *first, "file"))),
        ("path: NUL byte", "path-unsafe",
         manifest_case(put("witnesses/a\x00b", *first, "file"))),
        ("path: empty string", "path-unsafe",
         manifest_case(put("", *first, "file"))),
        ("path: reader refuses traversal to an existing file", "path-unsafe",
         read_escape),
    ]


def filesystem_negatives():
    cube_packet = (
        (576, SANDBOX_TARGET, {"n": 8, "m": 12}, graph_bytes(8, hypercube(3))),
    ) + SANDBOX[1:]
    controls = [
        ("file: byte appended", "file-size", sandbox_case(fs_append)),
        ("file: byte removed", "file-size", sandbox_case(fs_truncate)),
        ("file: same-length alteration", "file-sha256", sandbox_case(fs_alter)),
        ("file: altered with forged manifest digest", "catalog-sha256",
         sandbox_case(fs_forge)),
        ("file: missing", "file-missing", sandbox_case(fs_remove)),
        ("file: directory in place of file", "file-type", sandbox_case(fs_directory)),
        ("packet: well-hashed witness containing Q_3", "q3-found",
         sandbox_case(packet=cube_packet)),
    ]
    if os.name == "posix":
        controls += [
            ("symlink: witness points outside packet", "path-symlink",
             sandbox_case(fs_link_outside)),
            ("symlink: witness points inside packet", "path-symlink",
             sandbox_case(fs_link_inside)),
            ("symlink: witness directory", "path-symlink",
             sandbox_case(fs_link_directory)),
        ]
    return controls


def graph_syntax_negatives():
    path = {"n": 4, "m": 3}
    cases = [
        ("empty file", "parse-format", b""),
        ("non-numeric header", "parse-header", b"n m\n0 1\n1 2\n2 3\n"),
        ("one-field header", "parse-header", b"4\n0 1\n1 2\n2 3\n"),
        ("three-field header", "parse-header", b"4 3 6\n0 1\n1 2\n2 3\n"),
        ("leading zero in header", "parse-header", b"04 3\n0 1\n1 2\n2 3\n"),
        ("plus sign in header", "parse-header", b"+4 3\n0 1\n1 2\n2 3\n"),
        ("comment before header", "parse-header", b"# g\n4 3\n0 1\n1 2\n2 3\n"),
        ("CRLF line endings", "parse-header", b"4 3\r\n0 1\r\n1 2\r\n2 3\r\n"),
        ("header n mismatch", "header-mismatch", b"5 3\n0 1\n1 2\n2 3\n"),
        ("header m mismatch", "header-mismatch", b"4 4\n0 1\n1 2\n2 3\n"),
        ("self-loop", "edge-self-loop", b"4 3\n0 1\n1 1\n2 3\n"),
        ("adjacent duplicate edge", "edge-duplicate", b"4 3\n0 1\n0 1\n2 3\n"),
        ("separated duplicate edge", "edge-duplicate", b"4 3\n0 1\n1 2\n0 1\n"),
        ("reversed edge", "edge-orientation", b"4 3\n1 0\n1 2\n2 3\n"),
        ("unsorted edges", "edge-order", b"4 3\n1 2\n0 1\n2 3\n"),
        ("vertex equal to n", "edge-range", b"4 3\n0 1\n1 2\n2 4\n"),
        ("vertex far out of range", "edge-range", b"4 3\n0 1\n1 2\n2 99\n"),
        ("negative vertex", "parse-edge-line", b"4 3\n-1 2\n1 2\n2 3\n"),
        ("too few edges", "edge-count", b"4 3\n0 1\n1 2\n"),
        ("too many edges", "edge-count", b"4 3\n0 1\n0 2\n1 2\n2 3\n"),
        ("trailing garbage text", "parse-edge-line", b"4 3\n0 1\n1 2\n2 3\nEOF\n"),
        ("trailing blank line", "parse-format", b"4 3\n0 1\n1 2\n2 3\n\n"),
        ("trailing space", "parse-edge-line", b"4 3\n0 1\n1 2\n2 3 \n"),
        ("tab separator", "parse-edge-line", b"4 3\n0\t1\n1 2\n2 3\n"),
        ("double space", "parse-edge-line", b"4 3\n0  1\n1 2\n2 3\n"),
        ("three-field edge", "parse-edge-line", b"4 3\n0 1 2\n1 2\n2 3\n"),
        ("decimal vertex", "parse-edge-line", b"4 3\n0 1.0\n1 2\n2 3\n"),
        ("non-ASCII byte", "parse-encoding", b"4 3\n0 1\n1 2\n2 3\xa0\n"),
    ]
    controls = [(f"#576 syntax: {name}", code, raw_case(576, path, raw))
                for name, code, raw in cases]

    triangle = {"n": 3, "m": 3, "k": 3}
    cases = [
        ("header k mismatch", "header-mismatch", b"3 3 4\n0 1\n0 2\n1 2\n"),
        ("four-field header", "parse-header", b"3 3 3 3\n0 1\n0 2\n1 2\n"),
        ("self-loop", "edge-self-loop", b"3 3\n0 0\n0 2\n1 2\n"),
        ("duplicate edge", "edge-duplicate", b"3 3\n0 1\n0 1\n1 2\n"),
        ("unsorted edges", "edge-order", b"3 3\n0 2\n0 1\n1 2\n"),
        ("out-of-range vertex", "edge-range", b"3 3\n0 1\n0 2\n1 3\n"),
        ("missing edge", "edge-count", b"3 3\n0 1\n0 2\n"),
    ]
    controls += [(f"#813 syntax: {name}", code, raw_case(813, triangle, raw))
                 for name, code, raw in cases]
    return controls


def cube_negatives():
    cube = hypercube(3)
    cocktail = [e for e in complete(8) if e[1] != e[0] + 4]
    k44 = bipartite(4, 4)
    graphs = [
        ("standard labelling", 8, cube),
        ("scrambled labelling 1", 8, relabel(cube, [3, 0, 6, 1, 7, 4, 2, 5])),
        ("scrambled labelling 2", 8, relabel(cube, [5, 2, 0, 7, 1, 6, 3, 4])),
        ("spread over 16 vertices", 16, relabel(cube, [1, 3, 5, 7, 9, 11, 13, 15])),
        ("with a face diagonal", 8, cube + [(0, 3)]),
        ("with a pendant path", 10, cube + [(7, 8), (8, 9)]),
        ("K_8", 8, complete(8)),
        ("K_{4,4}", 8, k44),
        ("K_{4,4} minus one edge", 8, [e for e in k44 if e != (0, 4)]),
        ("K_{4,4} minus a perfect matching", 8, [e for e in k44 if e[1] != e[0] + 4]),
        ("K_{2,2,2,2}", 8, cocktail),
        ("4-dimensional hypercube", 16, hypercube(4)),
        ("disjoint from a K_7", 15, complete(7) + relabel(cube, list(range(7, 15)))),
    ]
    controls = [(f"#576 Q_3: {name}", "q3-found", cube_case(n, edges))
                for name, n, edges in graphs]
    # Written out literally so these controls do not depend on DIHEDRAL.
    alignments = [
        (0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2),
        (0, 3, 2, 1), (3, 2, 1, 0), (2, 1, 0, 3), (1, 0, 3, 2),
    ]
    controls += [(f"#576 Q_3: joined squares, alignment {alignment}", "q3-found",
                  cube_case(8, joined_squares(alignment)))
                 for alignment in alignments]
    return controls


def ramsey_negatives():
    three_k6 = complete(6) + complete(6, 6) + complete(6, 12)
    four_k4 = complete(4) + complete(4, 4) + complete(4, 8) + complete(4, 12)
    k7_minus = [e for e in complete(7) if e != (0, 1)]
    clique = "clique-found"
    sparse = "triangle-free-7set"
    return [
        ("#813 clique: K_7 with k=6", clique, ramsey_case(7, complete(7), 6)),
        ("#813 clique: K_8 with k=7", clique, ramsey_case(8, complete(8), 7)),
        ("#813 clique: K_11 with k=10", clique, ramsey_case(11, complete(11), 10)),
        ("#813 clique: K_7 on scattered labels", clique,
         ramsey_case(13, relabel(complete(7), [0, 2, 4, 6, 8, 10, 12]), 6)),
        ("#813 clique: K_7 minus an edge with k=5", clique,
         ramsey_case(7, k7_minus, 5)),
        ("#813 clique: three disjoint K_6 with k=5", clique,
         ramsey_case(18, three_k6, 5)),
        ("#813 7-set: edgeless graph", sparse, ramsey_case(7, [], 6)),
        ("#813 7-set: C_7", sparse, ramsey_case(7, cycle_graph(7), 6)),
        ("#813 7-set: K_{3,4}", sparse, ramsey_case(7, bipartite(3, 4), 6)),
        ("#813 7-set: star K_{1,6}", sparse, ramsey_case(7, bipartite(1, 6), 6)),
        ("#813 7-set: Petersen graph", sparse, ramsey_case(10, petersen(), 6)),
        ("#813 7-set: K_6 plus seven isolated vertices", sparse,
         ramsey_case(13, complete(6), 6)),
        ("#813 7-set: four disjoint K_4", sparse, ramsey_case(16, four_k4, 6)),
    ]


def sidon_negatives():
    small = {"N": 9, "K": 3}
    cases = [
        ("empty file", "parse-header", b""),
        ("non-numeric header", "parse-header", b"N K\n1\n2\n3\n"),
        ("one-field header", "parse-header", b"9\n1\n2\n3\n"),
        ("header N mismatch", "header-mismatch", b"10 3\n1\n2\n3\n"),
        ("header K mismatch", "header-mismatch", b"9 4\n1\n2\n3\n"),
        ("header only", "parse-element", b"9 3\n"),
        ("zero element", "element-range", b"9 3\n0\n1\n2\n"),
        ("element above N", "element-range", b"9 3\n1\n2\n10\n"),
        ("negative element", "parse-element", b"9 3\n-1\n2\n3\n"),
        ("leading zero", "parse-element", b"9 3\n1\n02\n3\n"),
        ("adjacent duplicate", "element-duplicate", b"9 3\n1\n2\n2\n"),
        ("separated duplicate", "element-duplicate", b"9 3\n1\n2\n1\n"),
        ("unsorted elements", "element-order", b"9 3\n1\n3\n2\n"),
        ("too few elements", "element-count", b"9 3\n1\n2\n"),
        ("too many elements", "element-count", b"9 3\n1\n2\n3\n4\n"),
        ("trailing garbage", "parse-element", b"9 3\n1\n2\n3\nend\n"),
        ("trailing blank line", "parse-element", b"9 3\n1\n2\n3\n\n"),
        ("double space", "parse-element", b"9 3\n1  2 3\n"),
        ("non-ASCII byte", "parse-encoding", b"9 3\n1\n2\n3\xff\n"),
    ]
    controls = [(f"#1206 syntax: {name}", code, raw_case(1206, small, raw))
                for name, code, raw in cases]
    collisions = [
        ("1^3+12^3 = 9^3+10^3", 12, [1, 9, 10, 12]),
        ("2^3+16^3 = 9^3+15^3", 16, [2, 9, 15, 16]),
        ("2^3+24^3 = 18^3+20^3", 24, [2, 18, 20, 24]),
        ("10^3+27^3 = 19^3+24^3", 27, [10, 19, 24, 27]),
        ("4^3+32^3 = 18^3+30^3", 32, [4, 18, 30, 32]),
        ("2^3+34^3 = 15^3+33^3", 34, [2, 15, 33, 34]),
        ("9^3+34^3 = 16^3+33^3", 34, [9, 16, 33, 34]),
        ("full interval 1..12", 12, range(1, 13)),
    ]
    controls += [(f"#1206 collision: {name}", "cube-sum-collision",
                  sidon_case(big_n, values))
                 for name, big_n, values in collisions]
    return controls


# ---------------------------------------------------------------------------
# Positive controls: (name, callable)
# ---------------------------------------------------------------------------

def positive_controls():
    k7_minus = [e for e in complete(7) if e != (0, 1)]
    three_k3 = complete(3) + complete(3, 3) + complete(3, 6)
    three_k6 = complete(6) + complete(6, 6) + complete(6, 12)
    return [
        ("manifest: pristine pinned catalog", manifest_case()),
        ("packet: miniature packet end to end", sandbox_case()),
        ("#576: Q_3 minus one edge", cube_case(8, CUBE_MINUS_EDGE)),
        ("#576: K_7", cube_case(7, complete(7))),
        ("#576: K_{3,3}", cube_case(6, bipartite(3, 3))),
        ("#576: K_{3,10}", cube_case(13, bipartite(3, 10))),
        ("#576: C_6", cube_case(6, cycle_graph(6))),
        ("#576: Petersen graph", cube_case(10, petersen())),
        ("#576: two disjoint K_7", cube_case(14, complete(7) + complete(7, 7))),
        ("#576: K_7 plus a pendant vertex", cube_case(8, complete(7) + [(6, 7)])),
        ("#576: squares joined by a non-dihedral matching",
         cube_case(8, joined_squares((0, 1, 3, 2)))),
        ("#813: K_6 with k=6", ramsey_case(6, complete(6), 6)),
        ("#813: K_6 with k in the header", ramsey_case(6, complete(6), 6, True)),
        ("#813: K_7 minus an edge with k=6", ramsey_case(7, k7_minus, 6)),
        ("#813: one triangle on 7 vertices", ramsey_case(7, complete(3), 3)),
        ("#813: three disjoint K_3 with k=3", ramsey_case(9, three_k3, 3)),
        ("#813: three disjoint K_6 with k=6", ramsey_case(18, three_k6, 6)),
        ("#1206: {1..11}", sidon_case(11, range(1, 12))),
        ("#1206: {1..11} on one line", sidon_case(11, range(1, 12), " ")),
        ("#1206: singleton {1}", sidon_case(1, [1])),
        ("#1206: {1,9,12}", sidon_case(12, [1, 9, 12])),
        ("#1206: {2..12}", sidon_case(12, range(2, 13))),
        ("#1206: {1..15} without 12",
         sidon_case(15, [a for a in range(1, 16) if a != 12])),
    ]


def run_self_tests():
    """Return (ok, negatives passed, negatives, positives passed, positives)."""
    negatives = (manifest_negatives() + filesystem_negatives()
                 + graph_syntax_negatives() + cube_negatives()
                 + ramsey_negatives() + sidon_negatives())
    positives = positive_controls()

    negative_passed = 0
    for name, expected, run in negatives:
        try:
            run()
            problem = "was accepted"
        except VerifyError as exc:
            # Rejection for the wrong reason does not count as a pass.
            problem = None if exc.code == expected else f"wrong reason: {exc}"
        except Exception as exc:
            problem = f"unexpected {type(exc).__name__}: {exc}"
        if problem is None:
            negative_passed += 1
        else:
            print(f"FAIL negative control {name!r} (expected {expected}): {problem}")

    positive_passed = 0
    for name, run in positives:
        try:
            run()
            positive_passed += 1
        except Exception as exc:
            print(f"FAIL positive control {name!r}: {type(exc).__name__}: {exc}")

    names = [control[0] for control in negatives] + [control[0] for control in positives]
    distinct = len(names) == len(set(names))
    if not distinct:
        print("FAIL self-test: control names are not distinct")
    enough = len(negatives) >= MIN_NEGATIVE and len(positives) >= MIN_POSITIVE
    if not enough:
        print("FAIL self-test: too few controls")

    ok = (distinct and enough
          and negative_passed == len(negatives)
          and positive_passed == len(positives))
    return ok, negative_passed, len(negatives), positive_passed, len(positives)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def verify_and_report(manifest_path):
    """Check every witness, printing one line each; return how many passed."""
    try:
        base, entries = load_manifest(manifest_path, CATALOG)
    except VerifyError as exc:
        print(f"FAIL manifest: {exc}")
        return 0
    verified = 0
    for entry in entries:
        try:
            verify_entry(base, entry)
        except Exception as exc:
            print(f"FAIL #{entry['problem']} {entry['file']}: "
                  f"{type(exc).__name__}: {exc}", flush=True)
        else:
            verified += 1
            print(f"PASS #{entry['problem']} {entry['file']} {entry['params']}",
                  flush=True)
    return verified


def main(argv):
    if len(argv) != 2:
        print("usage: python3 verify_a.py manifest.json", file=sys.stderr)
        return 2
    tests_ok, neg_passed, neg_total, pos_passed, pos_total = run_self_tests()
    verified = verify_and_report(argv[1])
    ok = tests_ok and verified == len(CATALOG)
    print(f"{'PASS' if ok else 'FAIL'} {WAVE} Method A: "
          f"witnesses verified {verified}/{len(CATALOG)}; "
          f"negative controls passed {neg_passed}/{neg_total}; "
          f"positive controls passed {pos_passed}/{pos_total}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
