#!/usr/bin/env python3
"""verify_a.py -- Method A verifier for Open Erdos Problems Wave 6 (erdos_1227_w6).

Usage:  python3 -O verify_a.py manifest.json

What a PASS establishes, per witness:
  #536 (OEIS A401118)  an explicit A in {1..N}, |A| = K, with no 3 distinct elements having
                       all pairwise lcms equal, hence a(N) >= K.
  #600 (OEIS A400028)  an explicit graph on n vertices with 3T edges, each edge in exactly one
                       triangle, hence a(n) >= T and e(n, 2) >= 3T + 1.
  #788 (OEIS A401830)  an explicit B in [2n+1, 4n-1] whose sum graph G_B on {n+1..2n-1} has exact
                       independence number alpha, hence f(n) <= |B| + alpha.
These are one-sided bounds; the verifier makes no claim that any of them is optimal.

Standard library only, integer arithmetic only, and no statement that "python3 -O" strips.
Exit status: 0 iff every witness and every control passes, 1 on any failure, 2 on bad usage.
"""

import copy
import hashlib
import itertools
import json
import math
import os
import re
import stat
import sys
import tempfile
import time

WAVE = "erdos_1227_w6"
PROBLEMS = ("536", "600", "788")
MAX_MANIFEST_BYTES = 1 << 20
MAX_WITNESS_BYTES = 1 << 20
MIN_NEGATIVE = 75
MIN_POSITIVE = 20

PARAM_KEYS = {
    "536": ("N", "K"),
    "600": ("n", "triangles", "edges", "e_lb"),
    "788": ("n", "B_size", "alpha", "f_ub"),
}


def _entry(name, size, digest, problem, *params):
    entry = {"file": "witnesses/" + name, "bytes": size, "sha256": digest, "problem": problem}
    entry.update(zip(PARAM_KEYS[problem], params))
    return entry


PINNED_CATALOG = (
    _entry("e536_n800_k564.txt", 2236,
           "aa32fef81837bc935a19507bfe0da1787de875e7d4c6f63424cdc860c7ff9463", "536", 800, 564),
    _entry("e536_n1000_k702.txt", 2791,
           "1e20cb15c48da19fb509ea0285419e165a00c3a772823c1e6efda9b544ad5f48", "536", 1000, 702),
    _entry("e536_n1200_k834.txt", 3472,
           "cfcbb7606f77a929e3ff718db06dff2253e9cbcb466ca761fb3796ff12548c02", "536", 1200, 834),
    _entry("e536_n1500_k1039.txt", 4524,
           "1a5e95a65b071f024c91b2e9496636680e056317a14681e657f8739022bbee59", "536", 1500, 1039),
    _entry("e536_n2000_k1381.txt", 6342,
           "208cc9f34340a6bf41683431aab555e94c25d9f240aa61c5f296bbdf8e0e4307", "536", 2000, 1381),
    _entry("e600_n27_t45.txt", 717,
           "28be63433ad2a576d03a5fa18ca0e130c08634e2ecdf65a2725723e53813e61a", "600", 27, 45, 135, 136),
    _entry("e600_n30_t48.txt", 773,
           "bcafd4c6772305f533187ecccc27672e2b3dd642521670c1474421a7602ad16c", "600", 30, 48, 144, 145),
    _entry("e600_n36_t69.txt", 1137,
           "5c9ba42dbd9650aa66539605404e99a78fd58ebb922b4aed8ecb215d602def03", "600", 36, 69, 207, 208),
    _entry("e600_n45_t100.txt", 1675,
           "591aa3351442952bd7f0916fe38ddbeb119ee010e2983020e95080d51965bec3", "600", 45, 100, 300, 301),
    _entry("e600_n54_t132.txt", 2235,
           "cc5c4e5055e934bb083e477cdb90d36f162f5c1f512c4ac1ee628b01a2d1ba0a", "600", 54, 132, 396, 397),
    _entry("e788_n44_b7_c13_f20.txt", 33,
           "473bfaa8a5439c634c4dd6fc15034c4377690c0b2f11f94d253623b0f6f4b792", "788", 44, 7, 13, 20),
    _entry("e788_n48_b7_c14_f21.txt", 33,
           "178512ef1fa693b77c625fa2ef718f2888599007ccfc6876876cca516ed7698a", "788", 48, 7, 14, 21),
    _entry("e788_n52_b8_c15_f23.txt", 37,
           "0bb9520f9cf7fac5e6cba1d0a7230dd6d1ceb29c4702fa9f2d8be2ec1af22a11", "788", 52, 8, 15, 23),
    _entry("e788_n56_b8_c16_f24.txt", 37,
           "a75660a8fca459d50a6fd4edb1d77a6b9e285f3664435563900a34d189b412d1", "788", 56, 8, 16, 24),
    _entry("e788_n60_b9_c16_f25.txt", 41,
           "e2e0c447e49864ee23036e34928e88c14914998d812d136c8307265e694ca687", "788", 60, 9, 16, 25),
)


class Reject(ValueError):
    """Verification failure. The code lets controls confirm the reason, not just the refusal."""

    def __init__(self, code, detail):
        super().__init__(code + ": " + detail)
        self.code = code


# ---------------------------------------------------------------------------
# Strict witness parsing
# ---------------------------------------------------------------------------

TOKEN_RE = re.compile(rb"(?:0|[1-9][0-9]{0,8})")


def parse_rows(data):
    """Canonical decimal rows: single-space separated, LF terminated, nothing else."""
    if type(data) is not bytes:
        raise Reject("TYPE", "witness must be raw bytes")
    if not data:
        raise Reject("EMPTY", "empty witness")
    if any(byte > 127 for byte in data):
        raise Reject("ASCII", "non-ASCII byte")
    if data[-1:] != b"\n":
        raise Reject("NEWLINE", "missing final newline")
    rows = []
    for number, line in enumerate(data[:-1].split(b"\n"), 1):
        if not line:
            raise Reject("EMPTY", "line %d is empty" % number)
        row = []
        for token in line.split(b" "):
            if TOKEN_RE.fullmatch(token) is None:
                raise Reject("TOKEN", "line %d: malformed token %r" % (number, token[:20]))
            row.append(int(token))
        rows.append(row)
    return rows


def parse_header(rows):
    if len(rows[0]) != 2:
        raise Reject("HEADER", "header must have exactly 2 integers")
    return rows[0][0], rows[0][1]


def parse_set(data, bounds):
    """'<n> <K>' then one row of K strictly increasing integers in bounds(n)."""
    rows = parse_rows(data)
    n, count = parse_header(rows)
    if n < 1:
        raise Reject("RANGE", "n must be positive")
    if len(rows) != 2:
        raise Reject("LINES", "expected exactly 2 lines, got %d" % len(rows))
    values = rows[1]
    if len(values) != count:
        raise Reject("COUNT", "header says %d values, found %d" % (count, len(values)))
    low, high = bounds(n)
    for value in values:
        if not low <= value <= high:
            raise Reject("RANGE", "%d is outside [%d, %d]" % (value, low, high))
    if len(set(values)) != len(values):
        raise Reject("DUPLICATE", "repeated value")
    for left, right in zip(values, values[1:]):
        if left >= right:
            raise Reject("ORDER", "%d is not below %d" % (left, right))
    return n, values


def parse_graph(data):
    """'<n> <E>' then E rows 'u v', 0 <= u < v < n, strictly lexicographic."""
    rows = parse_rows(data)
    n, count = parse_header(rows)
    if n < 1:
        raise Reject("RANGE", "n must be positive")
    if len(rows) - 1 != count:
        raise Reject("COUNT", "header says %d edges, found %d" % (count, len(rows) - 1))
    if count % 3:
        raise Reject("DIV3", "edge count %d is not a multiple of 3" % count)
    edges = []
    for row in rows[1:]:
        if len(row) != 2:
            raise Reject("EDGE", "edge row must have exactly 2 integers")
        u, v = row
        if u >= n or v >= n:
            raise Reject("RANGE", "edge (%d, %d) leaves [0, %d)" % (u, v, n))
        if u == v:
            raise Reject("LOOP", "self-loop at %d" % u)
        if u > v:
            raise Reject("ORIENT", "edge (%d, %d) is not written u < v" % (u, v))
        edges.append((u, v))
    if len(set(edges)) != len(edges):
        raise Reject("DUPLICATE", "repeated edge")
    for left, right in zip(edges, edges[1:]):
        if left >= right:
            raise Reject("ORDER", "edge %r is not before %r" % (left, right))
    return n, edges


def expect(name, actual, claimed):
    if type(claimed) is not int or actual != claimed:
        raise Reject("PARAM", "%s is %r, claimed %r" % (name, actual, claimed))


# ---------------------------------------------------------------------------
# Problem 536: every graph G_L (edges {a, b} with lcm(a, b) = L) is triangle-free
# ---------------------------------------------------------------------------

def find_lcm_triangle(values):
    """Return (a, b, c, L), or None if no 3 distinct values have equal pairwise lcms."""
    groups = {}
    gcd = math.gcd
    for index, a in enumerate(values):
        for b in values[index + 1:]:
            lcm = (a // gcd(a, b)) * b
            if lcm in groups:
                groups[lcm].append((a, b))
            else:
                groups[lcm] = [(a, b)]
    for lcm, edges in groups.items():
        if len(edges) < 3:
            continue
        adj = {}
        for a, b in edges:
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
        for a, b in edges:
            common = adj[a] & adj[b]
            if common:
                return tuple(sorted((a, b, min(common)))) + (lcm,)
    return None


def verify_536(data, N, K):
    n, values = parse_set(data, lambda top: (1, top))
    expect("N", n, N)
    expect("K", len(values), K)
    bad = find_lcm_triangle(values)
    if bad is not None:
        raise Reject("LCM", "{%d, %d, %d} has all pairwise lcms equal to %d" % bad)
    return "a(%d) >= %d" % (n, len(values))


# ---------------------------------------------------------------------------
# Problem 600: every edge lies in exactly one triangle
# ---------------------------------------------------------------------------

def verify_600(data, n, triangles, edges, e_lb):
    order, edge_list = parse_graph(data)
    expect("n", order, n)
    expect("edges", len(edge_list), edges)
    expect("3 * triangles", len(edge_list), 3 * triangles)
    expect("e_lb", len(edge_list) + 1, e_lb)
    adj = [set() for _ in range(order)]
    for u, v in edge_list:
        adj[u].add(v)
        adj[v].add(u)
    if sum(len(neighbours) for neighbours in adj) != 2 * len(edge_list):
        raise Reject("DEGREE", "degree sum differs from 2E")
    for u, v in edge_list:
        common = len(adj[u] & adj[v])
        if common == 0:
            raise Reject("TRI0", "edge (%d, %d) is in no triangle" % (u, v))
        if common != 1:
            raise Reject("TRI2", "edge (%d, %d) is in %d triangles" % (u, v, common))
    found = 0
    for u in range(order):
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        found += 1
    if found != triangles:
        raise Reject("TRICOUNT", "enumerated %d triangles, claimed %d" % (found, triangles))
    return "a(%d) >= %d, e(%d,2) >= %d" % (order, found, order, 3 * found + 1)


# ---------------------------------------------------------------------------
# Problem 788: exact alpha(G_B) as a maximum clique of the complement graph
# ---------------------------------------------------------------------------

def complement_adjacency(n, sums):
    """x ~ y in the complement of G_B iff x != y and x + y is not in B."""
    blocked = set(sums)
    vertices = range(n + 1, 2 * n)
    return {x: {y for y in vertices if y != x and x + y not in blocked} for x in vertices}


def colour_overflow(order, adj, limit):
    """Greedily colour vertices with at most limit colours; return those that do not fit.

    A colour class holds pairwise non-adjacent vertices, so a clique takes at most one vertex
    from each class. Hence every clique with more than limit vertices uses an overflow vertex.
    """
    classes = []
    overflow = []
    for vertex in order:
        for members in classes:
            if members.isdisjoint(adj[vertex]):
                members.add(vertex)
                break
        else:
            if len(classes) < limit:
                classes.append({vertex})
            else:
                overflow.append(vertex)
    return overflow


def maximum_clique(adj):
    """Exact maximum clique by branch and bound, with candidates P and current clique R.

    * Degree/pivot rule: let u in P have the most neighbours in P. If u has at most one
      non-neighbour w in P, some maximum clique of P contains u (exchange w for u): take u.
    * Colouring bound: a clique that beats the best so far needs more than |best| - |R|
      vertices of P, so it uses an overflow vertex. No overflow means the branch is finished.
    * Branching: with 1 or 2 overflow vertices, try each in turn. Otherwise split on the
      vertex with the fewest neighbours in P: cliques with it, then cliques without it.
    Every step keeps at least one clique larger than the best so far, if one exists.
    """
    best = []

    def expand(chosen, candidates):
        nonlocal best
        chosen = list(chosen)
        candidates = set(candidates)
        while candidates:
            degree = {v: len(candidates & adj[v]) for v in candidates}
            pivot = max(sorted(degree), key=degree.get)
            if degree[pivot] < len(candidates) - 2:
                break
            chosen.append(pivot)
            candidates &= adj[pivot]
        if not candidates:
            if len(chosen) > len(best):
                best = chosen
            return
        order = sorted(candidates, key=lambda v: (-degree[v], v))
        overflow = colour_overflow(order, adj, len(best) - len(chosen))
        if len(overflow) > 2:
            vertex = order[-1]
            expand(chosen + [vertex], candidates & adj[vertex])
            expand(chosen, candidates - {vertex})
            return
        for vertex in overflow:
            expand(chosen + [vertex], candidates & adj[vertex])
            candidates.remove(vertex)

    expand([], set(adj))
    return best


def verify_788(data, n, B_size, alpha, f_ub):
    order, sums = parse_set(data, lambda top: (2 * top + 1, 4 * top - 1))
    expect("n", order, n)
    expect("B_size", len(sums), B_size)
    clique = maximum_clique(complement_adjacency(order, sums))
    blocked = set(sums)
    if len(set(clique)) != len(clique) or any(not order < x < 2 * order for x in clique):
        raise Reject("INTERNAL", "clique is not a set of vertices")
    if any(x + y in blocked for x, y in itertools.combinations(clique, 2)):
        raise Reject("INTERNAL", "clique is not independent in G_B")
    if type(alpha) is not int or len(clique) != alpha:
        raise Reject("ALPHA", "alpha(G_B) is %d, claimed %r" % (len(clique), alpha))
    if type(f_ub) is not int or len(sums) + len(clique) != f_ub:
        raise Reject("FUB", "|B| + alpha is %d, claimed %r" % (len(sums) + len(clique), f_ub))
    return "f(%d) <= %d + %d = %d" % (order, len(sums), len(clique), f_ub)


VERIFIERS = {"536": verify_536, "600": verify_600, "788": verify_788}


def verify_witness(entry, data):
    problem = entry["problem"]
    return VERIFIERS[problem](data, **{key: entry[key] for key in PARAM_KEYS[problem]})


# ---------------------------------------------------------------------------
# Manifest and filesystem
# ---------------------------------------------------------------------------

def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise Reject("JSONDUP", "duplicate key %r" % key)
        result[key] = value
    return result


def _no_float(text):
    raise Reject("JSONNUM", "non-integer number %r" % text[:20])


def parse_manifest(data):
    if any(byte > 127 for byte in data):
        raise Reject("ASCII", "non-ASCII byte in manifest")
    try:
        return json.loads(data.decode("ascii"), object_pairs_hook=_unique_object,
                          parse_float=_no_float, parse_constant=_no_float)
    except Reject:
        raise
    except (ValueError, RecursionError) as error:
        raise Reject("JSON", "invalid JSON (%s)" % type(error).__name__) from None


def check_path(path):
    if type(path) is not str or not path:
        raise Reject("PATH", "path must be a nonempty string")
    if path.startswith("/") or "\\" in path or ":" in path or "\0" in path:
        raise Reject("PATH", "absolute or non-portable path %r" % path)
    if any(part in ("", ".", "..") for part in path.split("/")):
        raise Reject("PATH", "path traversal or empty component in %r" % path)
    if re.fullmatch(r"witnesses/[a-z0-9_]+\.txt", path) is None:
        raise Reject("PATH", "path %r is not witnesses/<name>.txt" % path)


def check_manifest(manifest, catalog):
    """Require the manifest to equal the pinned catalog, including order and value types."""
    if type(manifest) is not dict:
        raise Reject("SCHEMA", "manifest must be an object")
    if set(manifest) != {"wave", "problems", "witness_count", "witnesses"}:
        raise Reject("SCHEMA", "unexpected or missing top-level keys")
    if manifest["wave"] != WAVE:
        raise Reject("WAVE", "wrong wave")
    if manifest["problems"] != list(PROBLEMS):
        raise Reject("PROBLEMS", "wrong problem list")
    witnesses = manifest["witnesses"]
    if type(witnesses) is not list:
        raise Reject("SCHEMA", "witnesses must be a list")
    count = manifest["witness_count"]
    if type(count) is not int or count != len(catalog) or len(witnesses) != len(catalog):
        raise Reject("WCOUNT", "expected exactly %d witnesses" % len(catalog))
    seen = set()
    for entry in witnesses:
        if type(entry) is not dict or "file" not in entry:
            raise Reject("SCHEMA", "witness entry must be an object with a file")
        check_path(entry["file"])
        if entry["file"] in seen:
            raise Reject("DUPFILE", "file %r listed twice" % entry["file"])
        seen.add(entry["file"])
    for entry, pinned in zip(witnesses, catalog):
        if set(entry) != set(pinned):
            raise Reject("SCHEMA", "wrong keys for %r" % entry["file"])
        for key, value in pinned.items():
            if type(entry[key]) is not type(value) or entry[key] != value:
                raise Reject("CATALOG", "%s: %s is %r, pinned %r"
                             % (pinned["file"], key, entry[key], value))


def read_regular(path, limit):
    """Read a regular file without following a symlink in the last component."""
    try:
        mode = os.lstat(path).st_mode
        if stat.S_ISLNK(mode):
            raise Reject("SYMLINK", "%s is a symlink" % path)
        if not stat.S_ISREG(mode):
            raise Reject("NOTFILE", "%s is not a regular file" % path)
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
        with os.fdopen(os.open(path, flags), "rb") as handle:
            if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
                raise Reject("NOTFILE", "%s is not a regular file" % path)
            data = handle.read(limit + 1)
    except OSError as error:
        raise Reject("IO", "cannot read %s (%s)" % (path, type(error).__name__)) from None
    if len(data) > limit:
        raise Reject("BYTES", "%s is larger than %d bytes" % (path, limit))
    return data


def read_witness(root, entry):
    """Read one witness; the bytes returned are exactly the bytes that were hashed."""
    check_path(entry["file"])
    parts = entry["file"].split("/")
    current = root
    for part in parts[:-1]:
        current = os.path.join(current, part)
        try:
            mode = os.lstat(current).st_mode
        except OSError as error:
            raise Reject("IO", "cannot stat %s (%s)" % (current, type(error).__name__)) from None
        if stat.S_ISLNK(mode):
            raise Reject("SYMLINK", "%s is a symlink" % current)
        if not stat.S_ISDIR(mode):
            raise Reject("NOTDIR", "%s is not a directory" % current)
    data = read_regular(os.path.join(current, parts[-1]), MAX_WITNESS_BYTES)
    if len(data) != entry["bytes"]:
        raise Reject("BYTES", "%s has %d bytes, expected %d"
                     % (entry["file"], len(data), entry["bytes"]))
    if hashlib.sha256(data).hexdigest() != entry["sha256"]:
        raise Reject("SHA256", "%s digest mismatch" % entry["file"])
    return data


def load_manifest(path, catalog):
    manifest = parse_manifest(read_regular(path, MAX_MANIFEST_BYTES))
    check_manifest(manifest, catalog)
    return os.path.dirname(os.path.abspath(path)), manifest["witnesses"]


# ---------------------------------------------------------------------------
# Control helpers
# ---------------------------------------------------------------------------

def set_bytes(n, values):
    return ("%d %d\n%s\n" % (n, len(values), " ".join(map(str, values)))).encode("ascii")


def graph_bytes(n, edges):
    rows = ["%d %d" % (n, len(edges))] + ["%d %d" % edge for edge in edges]
    return ("\n".join(rows) + "\n").encode("ascii")


def triples_to_edges(triples):
    return sorted({pair for triple in triples for pair in itertools.combinations(sorted(triple), 2)})


def run_536(n, values):
    return verify_536(set_bytes(n, values), n, len(values))


def run_600(n, edges, triangles=None):
    count = len(edges) // 3 if triangles is None else triangles
    return verify_600(graph_bytes(n, edges), n, count, 3 * count, 3 * count + 1)


def run_triples(n, triples):
    edges = triples_to_edges(triples)
    require(len(edges) == 3 * len(triples), "control triples share an edge")
    return run_600(n, edges, len(triples))


def run_788(n, sums, alpha):
    return verify_788(set_bytes(n, sums), n, len(sums), alpha, len(sums) + alpha)


def require(condition, message):
    if not condition:
        raise Reject("CONTROL", message)


def brute_alpha(n, sums):
    """Independent oracle: subset DP over all vertex subsets of G_B (small n only)."""
    size = n - 1
    blocked = set(sums)
    conflicts = [sum(1 << j for j in range(size) if j != i and 2 * n + 2 + i + j in blocked)
                 for i in range(size)]
    alpha_of = [0] * (1 << size)
    for mask in range(1, 1 << size):
        low = (mask & -mask).bit_length() - 1
        rest = mask & (mask - 1)
        alpha_of[mask] = max(alpha_of[rest], 1 + alpha_of[rest & ~conflicts[low]])
    return alpha_of[-1]


def exact_536(n, expected):
    """Exhaustive optimum over all subsets of {1..n}, tested on triples straight from the definition."""
    def lcm(a, b):
        return a * b // math.gcd(a, b)

    bad = [1 << a | 1 << b | 1 << c for a, b, c in itertools.combinations(range(1, n + 1), 3)
           if lcm(a, b) == lcm(b, c) == lcm(a, c)]
    best = 0
    for mask in range(0, 1 << (n + 1), 2):
        if bin(mask).count("1") > bin(best).count("1") and all(mask & t != t for t in bad):
            best = mask
    values = [x for x in range(1, n + 1) if best >> x & 1]
    require(len(values) == expected, "a(%d) computed as %d" % (n, len(values)))
    run_536(n, values)


def exact_600(n, expected):
    """Exhaustive optimum over linear triple systems whose only triangles are the triples."""
    triples = list(itertools.combinations(range(n), 3))
    best = []

    def is_clean(chosen):
        edges = set(triples_to_edges(chosen))
        return sum(1 for t in triples
                   if all(p in edges for p in itertools.combinations(t, 2))) == len(chosen)

    def search(start, chosen, used):
        nonlocal best
        if len(chosen) > len(best) and is_clean(chosen):
            best = list(chosen)
        for index in range(start, len(triples)):
            pairs = set(itertools.combinations(triples[index], 2))
            if not pairs & used:
                search(index + 1, chosen + [triples[index]], used | pairs)

    search(0, [], set())
    require(len(best) == expected, "a(%d) computed as %d" % (n, len(best)))
    run_triples(n, best)


def exact_788(n, expected):
    """Exhaustive minimum of |B| + alpha(G_B); values that are no vertex sum only add to |B|."""
    useful = range(2 * n + 3, 4 * n - 2)
    best = None
    for size in range(1, len(useful) + 1):
        for sums in itertools.combinations(useful, size):
            alpha = brute_alpha(n, sums)
            if best is None or size + alpha < best[0]:
                best = (size + alpha, sums, alpha)
    # The file format cannot express B = {}, whose value is n - 1, so compare it separately.
    require(min(best[0], n - 1) == expected, "f(%d) computed as %d" % (n, best[0]))
    require(best[0] == expected, "no nonempty optimal B for n = %d" % n)
    run_788(n, best[1], best[2])


def oracle_788(n, sums):
    run_788(n, sums, brute_alpha(n, sums))


ROOK9 = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8)]


def rook27():
    lines = []
    for a, b in itertools.product(range(3), repeat=2):
        lines.append(tuple(9 * a + 3 * b + c for c in range(3)))
        lines.append(tuple(9 * a + 3 * c + b for c in range(3)))
        lines.append(tuple(9 * c + 3 * a + b for c in range(3)))
    return lines


def quadrangle15():
    """GQ(2,2): points are the pairs from a 6-set, lines are its 15 perfect matchings."""
    points = [frozenset(pair) for pair in itertools.combinations(range(6), 2)]
    return [triple for triple in itertools.combinations(range(15), 3)
            if len(points[triple[0]] | points[triple[1]] | points[triple[2]]) == 6]


# Miniature tree used to exercise the real manifest and filesystem code paths.
MINI_FILES = {
    "witnesses/m536.txt": set_bytes(6, [1, 3, 4, 5, 6]),
    "witnesses/m600.txt": graph_bytes(9, triples_to_edges(ROOK9)),
    "witnesses/m788.txt": set_bytes(4, [12]),
}


def mini_catalog():
    params = (("m536.txt", "536", 6, 5), ("m600.txt", "600", 9, 6, 18, 19),
              ("m788.txt", "788", 4, 1, 2, 3))
    entries = []
    for name, problem, *values in params:
        data = MINI_FILES["witnesses/" + name]
        entries.append(_entry(name, len(data), hashlib.sha256(data).hexdigest(), problem, *values))
    return tuple(entries)


def manifest_for(catalog):
    return {"wave": WAVE, "problems": list(PROBLEMS), "witness_count": len(catalog),
            "witnesses": [dict(entry) for entry in catalog]}


def run_tree(mutate=None):
    """Build the miniature tree in a temporary directory, mutate it, verify it end to end."""
    with tempfile.TemporaryDirectory(prefix="verify_a_") as base:
        root = os.path.join(base, "tree")
        os.makedirs(os.path.join(root, "witnesses"))
        for name, data in MINI_FILES.items():
            write_bytes(os.path.join(root, name), data)
        path = os.path.join(root, "manifest.json")
        catalog = mini_catalog()
        write_bytes(path, json.dumps(manifest_for(catalog)).encode("ascii"))
        if mutate is not None:
            mutate(root)
        found_root, entries = load_manifest(path, catalog)
        for entry in entries:
            verify_witness(entry, read_witness(found_root, entry))


def write_bytes(path, data):
    with open(path, "wb") as handle:
        handle.write(data)


# ---------------------------------------------------------------------------
# Negative controls: (name, expected reject code, callable)
# ---------------------------------------------------------------------------

def negative_controls():
    controls = []

    def add(name, code, function, *args):
        controls.append((name, code, lambda: function(*args)))

    # Manifest object, checked against the real pinned catalog.
    def altered(change):
        manifest = copy.deepcopy(manifest_for(PINNED_CATALOG))
        replacement = change(manifest)
        check_manifest(manifest if replacement is None else replacement, PINNED_CATALOG)

    def put(key, value):
        return lambda m: m.__setitem__(key, value)

    def put_entry(index, key, value):
        return lambda m: m["witnesses"][index].__setitem__(key, value)

    def swap(m):
        m["witnesses"][0], m["witnesses"][1] = m["witnesses"][1], m["witnesses"][0]

    def drop_last(m):
        m["witnesses"].pop()

    def drop_last_and_recount(m):
        m["witnesses"].pop()
        m["witness_count"] = 14

    def append_extra(m):
        m["witnesses"].append(dict(m["witnesses"][0], file="witnesses/extra.txt"))
        m["witness_count"] = 16

    def duplicate_entry(m):
        m["witnesses"][1] = dict(m["witnesses"][0])

    def remove_key(m):
        del m["witnesses"][0]["sha256"]

    def remove_top(m):
        del m["wave"]

    add("manifest: top level is a list", "SCHEMA", altered, lambda m: [m])
    add("manifest: extra top-level key", "SCHEMA", altered, put("note", "x"))
    add("manifest: missing wave key", "SCHEMA", altered, remove_top)
    add("manifest: wrong wave", "WAVE", altered, put("wave", "erdos_1227_w5"))
    add("manifest: problem removed", "PROBLEMS", altered, put("problems", ["536", "600"]))
    add("manifest: problems reordered", "PROBLEMS", altered, put("problems", ["600", "536", "788"]))
    add("manifest: witness_count 14", "WCOUNT", altered, put("witness_count", 14))
    add("manifest: witness_count is a string", "WCOUNT", altered, put("witness_count", "15"))
    add("manifest: witnesses is an object", "SCHEMA", altered, put("witnesses", {}))
    add("manifest: entry is not an object", "SCHEMA", altered,
        lambda m: m["witnesses"].__setitem__(0, "e536"))
    add("manifest: entry dropped", "WCOUNT", altered, drop_last)
    add("manifest: entry dropped and recounted", "WCOUNT", altered, drop_last_and_recount)
    add("manifest: extra entry", "WCOUNT", altered, append_extra)
    add("manifest: duplicate file", "DUPFILE", altered, duplicate_entry)
    add("manifest: entries swapped", "CATALOG", altered, swap)
    add("manifest: entry missing sha256", "SCHEMA", altered, remove_key)
    add("manifest: entry has extra key", "SCHEMA", altered, put_entry(0, "alpha", 1))
    add("catalog: #536 K inflated", "CATALOG", altered, put_entry(0, "K", 565))
    add("catalog: #536 N altered", "CATALOG", altered, put_entry(4, "N", 1999))
    add("catalog: #600 triangles inflated", "CATALOG", altered, put_entry(5, "triangles", 46))
    add("catalog: #600 e_lb inflated", "CATALOG", altered, put_entry(9, "e_lb", 398))
    add("catalog: #788 alpha lowered", "CATALOG", altered, put_entry(14, "alpha", 15))
    add("catalog: #788 f_ub lowered", "CATALOG", altered, put_entry(10, "f_ub", 19))
    add("catalog: problem relabelled", "CATALOG", altered, put_entry(0, "problem", "600"))
    add("catalog: problem as integer", "CATALOG", altered, put_entry(0, "problem", 536))
    add("catalog: byte count altered", "CATALOG", altered, put_entry(0, "bytes", 2237))
    add("catalog: byte count as string", "CATALOG", altered, put_entry(0, "bytes", "2236"))
    add("catalog: digest altered", "CATALOG", altered, put_entry(0, "sha256", "0" * 64))
    add("catalog: digest upper-cased", "CATALOG", altered,
        put_entry(0, "sha256", PINNED_CATALOG[0]["sha256"].upper()))
    add("catalog: unknown file name", "CATALOG", altered, put_entry(0, "file", "witnesses/other.txt"))
    for label, path in (
            ("absolute", "/etc/passwd"),
            ("parent traversal", "../e536_n800_k564.txt"),
            ("inner traversal", "witnesses/../witnesses/e536_n800_k564.txt"),
            ("dot component", "./witnesses/e536_n800_k564.txt"),
            ("double slash", "witnesses//e536_n800_k564.txt"),
            ("backslash", "witnesses\\e536_n800_k564.txt"),
            ("drive letter", "C:/e536_n800_k564.txt"),
            ("NUL byte", "witnesses/e536_n800_k564.txt\0"),
            ("outside witnesses/", "other/e536_n800_k564.txt"),
            ("trailing newline", "witnesses/e536_n800_k564.txt\n"),
            ("empty", ""),
            ("non-string", 7)):
        add("path: " + label, "PATH", altered, put_entry(0, "file", path))

    # Manifest bytes.
    add("json: truncated", "JSON", parse_manifest, b'{"wave": ')
    add("json: trailing garbage", "JSON", parse_manifest, b"{} x")
    add("json: duplicate key", "JSONDUP", parse_manifest, b'{"wave": 1, "wave": 1}')
    add("json: float", "JSONNUM", parse_manifest, b'{"witness_count": 15.0}')
    add("json: NaN", "JSONNUM", parse_manifest, b'{"witness_count": NaN}')
    add("json: non-ASCII", "ASCII", parse_manifest, b'{"wave": "\xc3\xa9"}')

    # Filesystem, end to end on the miniature tree.
    def on_file(action):
        return lambda root: action(os.path.join(root, "witnesses", "m536.txt"))

    def flip_byte(path):
        write_bytes(path, MINI_FILES["witnesses/m536.txt"].replace(b"3", b"2"))

    def grow(path):
        write_bytes(path, MINI_FILES["witnesses/m536.txt"] + b"\n")

    def shrink(path):
        write_bytes(path, MINI_FILES["witnesses/m536.txt"][:-1])

    def link_file(path):
        os.rename(path, path + ".real")
        os.symlink(path + ".real", path)

    def make_directory(path):
        os.remove(path)
        os.mkdir(path)

    def link_directory(root):
        os.rename(os.path.join(root, "witnesses"), os.path.join(root, "real"))
        os.symlink("real", os.path.join(root, "witnesses"))

    def directory_is_file(root):
        os.rename(os.path.join(root, "witnesses"), os.path.join(root, "real"))
        write_bytes(os.path.join(root, "witnesses"), b"x")

    def link_manifest(root):
        path = os.path.join(root, "manifest.json")
        os.rename(path, path + ".real")
        os.symlink(path + ".real", path)

    add("file: same-length content change", "SHA256", run_tree, on_file(flip_byte))
    add("file: byte appended", "BYTES", run_tree, on_file(grow))
    add("file: byte removed", "BYTES", run_tree, on_file(shrink))
    add("file: missing", "IO", run_tree, on_file(os.remove))
    add("file: witness is a symlink", "SYMLINK", run_tree, on_file(link_file))
    add("file: witness is a directory", "NOTFILE", run_tree, on_file(make_directory))
    add("file: witnesses/ is a symlink", "SYMLINK", run_tree, link_directory)
    add("file: witnesses/ is a file", "NOTDIR", run_tree, directory_is_file)
    add("file: manifest is a symlink", "SYMLINK", run_tree, link_manifest)
    add("file: manifest missing", "IO", run_tree,
        lambda root: os.remove(os.path.join(root, "manifest.json")))

    # Parser fuzzing: #536.
    for label, code, data in (
            ("empty file", "EMPTY", b""),
            ("non-ASCII digit", "ASCII", b"6 2\n1 \xd9\xa3\n"),
            ("UTF-8 BOM", "ASCII", b"\xef\xbb\xbf6 2\n1 3\n"),
            ("no final newline", "NEWLINE", b"6 2\n1 3"),
            ("extra blank line at end", "EMPTY", b"6 2\n1 3\n\n"),
            ("blank line in the middle", "EMPTY", b"6 2\n\n1 3\n"),
            ("CRLF", "TOKEN", b"6 2\r\n1 3\r\n"),
            ("tab separator", "TOKEN", b"6 2\n1\t3\n"),
            ("leading space", "TOKEN", b"6 2\n 1 3\n"),
            ("trailing space", "TOKEN", b"6 2\n1 3 \n"),
            ("double space", "TOKEN", b"6 2\n1  3\n"),
            ("leading zero", "TOKEN", b"6 2\n1 05\n"),
            ("plus sign", "TOKEN", b"6 2\n1 +5\n"),
            ("minus sign", "TOKEN", b"6 2\n-1 5\n"),
            ("underscore", "TOKEN", b"20 2\n1 1_0\n"),
            ("decimal point", "TOKEN", b"6 2\n1 3.0\n"),
            ("hexadecimal", "TOKEN", b"6 2\n1 0x3\n"),
            ("oversized integer", "TOKEN", b"6 2\n1 " + b"9" * 5000 + b"\n"),
            ("one-token header", "HEADER", b"6\n1 3\n"),
            ("three-token header", "HEADER", b"6 2 0\n1 3\n"),
            ("missing value line", "LINES", b"6 2\n"),
            ("extra value line", "LINES", b"6 2\n1 3\n5\n"),
            ("too few values", "COUNT", b"6 2\n1\n"),
            ("too many values", "COUNT", b"6 2\n1 3 5\n"),
            ("duplicate value", "DUPLICATE", b"6 2\n3 3\n"),
            ("descending values", "ORDER", b"6 2\n3 1\n"),
            ("value 0", "RANGE", b"6 2\n0 3\n"),
            ("value N + 1", "RANGE", b"6 2\n1 7\n"),
            ("N = 0", "RANGE", b"0 2\n1 3\n")):
        add("parse536: " + label, code, verify_536, data, 6, 2)

    # Parser fuzzing: #600.
    for label, code, data in (
            ("self-loop", "LOOP", b"3 3\n0 0\n0 2\n1 2\n"),
            ("reversed edge", "ORIENT", b"3 3\n0 1\n0 2\n2 1\n"),
            ("duplicate edge", "DUPLICATE", b"3 3\n0 1\n0 1\n1 2\n"),
            ("edges out of order", "ORDER", b"3 3\n0 2\n0 1\n1 2\n"),
            ("vertex n", "RANGE", b"3 3\n0 1\n0 3\n1 3\n"),
            ("negative vertex", "TOKEN", b"3 3\n-1 1\n0 2\n1 2\n"),
            ("leading zero", "TOKEN", b"3 3\n0 01\n0 2\n1 2\n"),
            ("one-token edge", "EDGE", b"3 3\n0 1\n0\n1 2\n"),
            ("three-token edge", "EDGE", b"3 3\n0 1 2\n0 2\n1 2\n"),
            ("missing edge line", "COUNT", b"3 3\n0 1\n0 2\n"),
            ("extra edge line", "COUNT", b"4 3\n0 1\n0 2\n1 2\n2 3\n"),
            ("E not divisible by 3", "DIV3", b"3 2\n0 1\n0 2\n"),
            ("blank line", "EMPTY", b"3 3\n0 1\n\n0 2\n1 2\n")):
        add("parse600: " + label, code, verify_600, data, 3, 1, 3, 4)

    # Parser fuzzing: #788 with n = 4, so the range is [9, 15].
    for label, code, data in (
            ("value 2n", "RANGE", b"4 1\n8\n"),
            ("value 4n", "RANGE", b"4 1\n16\n"),
            ("duplicate value", "DUPLICATE", b"4 2\n12 12\n"),
            ("descending values", "ORDER", b"4 2\n12 11\n"),
            ("wrong count", "COUNT", b"4 2\n12\n"),
            ("leading zero", "TOKEN", b"4 1\n012\n"),
            ("plus sign", "TOKEN", b"4 1\n+12\n"),
            ("empty B line", "EMPTY", b"4 0\n\n"),
            ("missing newline", "NEWLINE", b"4 1\n12")):
        add("parse788: " + label, code, verify_788, data, 4, 1, 2, 3)

    # Mathematics: #536.
    for n, values in ((6, [2, 3, 6]), (12, [4, 6, 12]), (15, [6, 10, 15]), (20, [12, 15, 20]),
                      (10, [2, 5, 10]), (12, [1, 3, 4, 5, 7, 11, 12]), (6, [1, 2, 3, 4, 5, 6]),
                      (105, [30, 42, 70, 105])):
        add("math536: %r" % (values,), "LCM", run_536, n, values)
    add("claim536: K off by one", "PARAM", verify_536, set_bytes(6, [1, 3, 4, 5, 6]), 6, 6)
    add("claim536: N mismatch", "PARAM", verify_536, set_bytes(6, [1, 3, 4, 5, 6]), 7, 5)

    # Mathematics: #600.
    rook = triples_to_edges(ROOK9)
    k4 = list(itertools.combinations(range(4), 2))
    hexagon = [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]
    spurious = [(0, 1, 3), (1, 2, 4), (0, 2, 5)]
    fano = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    moved = sorted(set(rook) - {(0, 1)} | {(0, 4)})
    add("math600: K4, every edge in 2 triangles", "TRI2", run_600, 4, k4)
    add("math600: hexagon, edges in 0 triangles", "TRI0", run_600, 6, hexagon)
    add("math600: triangle plus 3 pendant edges", "TRI0", run_600, 6,
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)])
    add("math600: spurious triangle from 3 triples", "TRI2", run_triples, 6, spurious)
    add("math600: Fano plane (union is K7)", "TRI2", run_triples, 7, fano)
    add("math600: rook graph with one edge moved", "TRI0", run_600, 9, moved)
    add("math600: K5 minus an edge", "TRI2", run_600, 5,
        [e for e in itertools.combinations(range(5), 2) if e != (3, 4)])
    add("claim600: T off by one", "PARAM", verify_600, graph_bytes(9, rook), 9, 7, 18, 19)
    add("claim600: edges off by one", "PARAM", verify_600, graph_bytes(9, rook), 9, 6, 19, 19)
    add("claim600: e_lb off by one", "PARAM", verify_600, graph_bytes(9, rook), 9, 6, 18, 20)
    add("claim600: n mismatch", "PARAM", verify_600, graph_bytes(9, rook), 8, 6, 18, 19)

    # Mathematics: #788. The n = 4, B = {12} graph is one edge plus a vertex: alpha = 2.
    small = set_bytes(4, [12])
    add("math788: alpha one too small", "ALPHA", verify_788, small, 4, 1, 1, 2)
    add("math788: alpha one too large", "ALPHA", verify_788, small, 4, 1, 3, 4)
    add("math788: f_ub one too small", "FUB", verify_788, small, 4, 1, 2, 2)
    add("math788: f_ub one too large", "FUB", verify_788, small, 4, 1, 2, 4)
    add("claim788: B_size off by one", "PARAM", verify_788, small, 4, 2, 2, 4)
    add("claim788: n mismatch", "PARAM", verify_788, small, 5, 1, 2, 3)
    medium = [102, 126, 130, 132, 134, 142, 166]
    add("math788: n=44 witness, alpha 12", "ALPHA", run_788, 44, medium, 12)
    add("math788: n=44 witness, alpha 14", "ALPHA", run_788, 44, medium, 14)
    add("math788: n=44 witness with an element dropped", "ALPHA", run_788, 44, medium[:-1], 13)
    add("math788: 2x in B is not a self-conflict", "ALPHA", run_788, 3, [10], 1)
    return controls


# ---------------------------------------------------------------------------
# Positive controls: (name, callable). Small values are recomputed exhaustively here.
# ---------------------------------------------------------------------------

def positive_controls():
    controls = []

    def add(name, function, *args):
        controls.append((name, lambda: function(*args)))

    for n, value in ((1, 1), (2, 2), (5, 5), (6, 5), (7, 6), (10, 9), (11, 10), (12, 10)):
        add("A401118(%d) = %d, exhaustive" % (n, value), exact_536, n, value)
    add("#536 primes below 100", run_536, 100,
        [p for p in range(2, 101) if all(p % q for q in range(2, p))])
    add("#536 powers of 2", run_536, 512, [1 << k for k in range(10)])
    add("#536 pairwise lcms 15, 30, 10 differ", run_536, 10, [3, 5, 10])

    for n, value in ((3, 1), (4, 1), (5, 2), (6, 2), (7, 3)):
        add("A400028(%d) = %d, exhaustive" % (n, value), exact_600, n, value)
    add("A400028(8) >= 4, rook graph minus a vertex", run_triples, 8,
        [t for t in ROOK9 if 8 not in t])
    add("A400028(9) >= 6, 3x3 rook graph", run_triples, 9, ROOK9)
    add("A400028(15) >= 15, quadrangle GQ(2,2)", run_triples, 15, quadrangle15())
    add("#600 3x3x3 rook graph, 27 triangles", run_triples, 27, rook27())
    add("#600 edgeless graph", run_600, 2, [])

    for n, value in ((3, 2), (4, 3), (5, 3), (6, 4), (7, 4), (8, 5)):
        add("A401830(%d) = %d, exhaustive" % (n, value), exact_788, n, value)
    add("#788 alpha against subset DP, n=12", oracle_788, 12, [29, 33, 36, 41])
    add("#788 alpha against subset DP, n=14", oracle_788, 14, [35, 38, 42, 43, 47])
    add("#788 alpha against subset DP, n=15", oracle_788, 15, [31, 40, 44, 45, 46, 52, 59])
    add("#788 full B gives a complete graph", run_788, 20, list(range(41, 80)), 1)
    add("#788 no vertex sum in B, n=60", run_788, 60, [121], 59)
    add("#788 2x in B leaves alpha at n - 1", run_788, 3, [10], 2)

    add("miniature tree, end to end", run_tree)
    add("pinned manifest accepted", lambda: check_manifest(
        parse_manifest(json.dumps(manifest_for(PINNED_CATALOG)).encode("ascii")), PINNED_CATALOG))
    return controls


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------

def run_controls():
    """Return ((negative passed, total), (positive passed, total)), printing any failure."""
    negative = negative_controls()
    negative_ok = 0
    for name, code, function in negative:
        try:
            function()
            outcome = "accepted"
        except Reject as error:
            outcome = error.code
        except Exception as error:  # a crash is not a clean rejection
            outcome = "crash " + type(error).__name__
        if outcome == code:
            negative_ok += 1
        else:
            print("  FAIL negative [%s]: expected %s, got %s" % (name, code, outcome))
    positive = positive_controls()
    positive_ok = 0
    for name, function in positive:
        try:
            function()
            positive_ok += 1
        except Exception as error:
            print("  FAIL positive [%s]: %s: %s" % (name, type(error).__name__, error))
    names = [control[0] for control in negative] + [control[0] for control in positive]
    if len(set(names)) != len(names):
        print("  FAIL controls: duplicate control names")
        return (0, len(negative)), (0, len(positive))
    return (negative_ok, len(negative)), (positive_ok, len(positive))


def verify_all(path):
    try:
        root, entries = load_manifest(path, PINNED_CATALOG)
    except Reject as error:
        print("  FAIL manifest: %s" % error)
        return 0
    passed = 0
    for entry in entries:
        started = time.perf_counter_ns()
        try:
            claim = verify_witness(entry, read_witness(root, entry))
        except Exception as error:
            print("  FAIL %s: %s: %s" % (entry["file"], type(error).__name__, error))
            continue
        passed += 1
        elapsed = (time.perf_counter_ns() - started) // 1000000
        print("  PASS #%s %-37s %-30s %5d ms" % (entry["problem"], entry["file"], claim, elapsed))
    return passed


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 2
    print("verify_a.py (Method A) -- %s" % WAVE)
    passed = verify_all(argv[1])
    (neg_ok, neg_total), (pos_ok, pos_total) = run_controls()
    total = len(PINNED_CATALOG)
    success = (passed == total == 15
               and neg_ok == neg_total >= MIN_NEGATIVE
               and pos_ok == pos_total >= MIN_POSITIVE)
    print("%d/%d witnesses %s" % (passed, total, "PASS" if passed == total == 15 else "FAIL"))
    print("%d/%d negative controls %s" % (neg_ok, neg_total, "PASS" if neg_ok == neg_total >= MIN_NEGATIVE else "FAIL"))
    print("%d/%d positive controls %s" % (pos_ok, pos_total, "PASS" if pos_ok == pos_total >= MIN_POSITIVE else "FAIL"))
    print("RESULT: %s" % ("PASS" if success else "FAIL"))
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
