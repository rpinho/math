#!/usr/bin/env python3
"""verify_b.py -- Method B verifier for the erdos_1227_w6 packet (15 witnesses).

Usage:  python3 -O verify_b.py manifest.json

Claims checked, in pure integer arithmetic, standard library only:
  #536  A in [1, N], |A| = K, no distinct a, b, c in A with
        lcm(a,b) == lcm(b,c) == lcm(a,c)
        Method B: sorted flat list of (lcm, a, b), then a bitmask triangle
        test inside each contiguous run of equal lcm.
  #600  graph on n vertices with E = 3*T edges, every edge in exactly one
        triangle.
        Method B: integer bitmask rows, popcount of row intersections, and a
        check that the triangles' sides are exactly the edge list.
  #788  V = {n+1..2n-1}, x ~ y iff x != y and x + y in B; exact independence
        number alpha, and |B| + alpha == f_ub.
        Method B: bitmask branch and bound with a greedy clique-partition
        upper bound; the optimal set found is re-checked from the definition.

Witness layout is strict: ASCII, canonical decimals, single spaces, and one
newline at the end of every line including the last.
"""

import hashlib
import json
import os
import re
import stat
import sys
import tempfile
from bisect import bisect_left
from itertools import combinations
from math import gcd

WAVE = "erdos_1227_w6"
PROBLEMS = ("536", "600", "788")
MIN_NEGATIVE = 75
MIN_POSITIVE = 20
MAX_MANIFEST_BYTES = 65536
MAX_ORDER = 100000

PARAM_KEYS = {
    "536": ("N", "K"),
    "600": ("n", "triangles", "edges", "e_lb"),
    "788": ("n", "B_size", "alpha", "f_ub"),
}


def _entry(problem, file, size, sha256, *params):
    entry = {"file": file, "bytes": size, "sha256": sha256, "problem": problem}
    entry.update(zip(PARAM_KEYS[problem], params))
    return entry


PINNED_CATALOG = (
    _entry("536", "witnesses/e536_n800_k564.txt", 2236,
           "aa32fef81837bc935a19507bfe0da1787de875e7d4c6f63424cdc860c7ff9463",
           800, 564),
    _entry("536", "witnesses/e536_n1000_k702.txt", 2791,
           "1e20cb15c48da19fb509ea0285419e165a00c3a772823c1e6efda9b544ad5f48",
           1000, 702),
    _entry("536", "witnesses/e536_n1200_k834.txt", 3472,
           "cfcbb7606f77a929e3ff718db06dff2253e9cbcb466ca761fb3796ff12548c02",
           1200, 834),
    _entry("536", "witnesses/e536_n1500_k1039.txt", 4524,
           "1a5e95a65b071f024c91b2e9496636680e056317a14681e657f8739022bbee59",
           1500, 1039),
    _entry("536", "witnesses/e536_n2000_k1381.txt", 6342,
           "208cc9f34340a6bf41683431aab555e94c25d9f240aa61c5f296bbdf8e0e4307",
           2000, 1381),
    _entry("600", "witnesses/e600_n27_t45.txt", 717,
           "28be63433ad2a576d03a5fa18ca0e130c08634e2ecdf65a2725723e53813e61a",
           27, 45, 135, 136),
    _entry("600", "witnesses/e600_n30_t48.txt", 773,
           "bcafd4c6772305f533187ecccc27672e2b3dd642521670c1474421a7602ad16c",
           30, 48, 144, 145),
    _entry("600", "witnesses/e600_n36_t69.txt", 1137,
           "5c9ba42dbd9650aa66539605404e99a78fd58ebb922b4aed8ecb215d602def03",
           36, 69, 207, 208),
    _entry("600", "witnesses/e600_n45_t100.txt", 1675,
           "591aa3351442952bd7f0916fe38ddbeb119ee010e2983020e95080d51965bec3",
           45, 100, 300, 301),
    _entry("600", "witnesses/e600_n54_t132.txt", 2235,
           "cc5c4e5055e934bb083e477cdb90d36f162f5c1f512c4ac1ee628b01a2d1ba0a",
           54, 132, 396, 397),
    _entry("788", "witnesses/e788_n44_b7_c13_f20.txt", 33,
           "473bfaa8a5439c634c4dd6fc15034c4377690c0b2f11f94d253623b0f6f4b792",
           44, 7, 13, 20),
    _entry("788", "witnesses/e788_n48_b7_c14_f21.txt", 33,
           "178512ef1fa693b77c625fa2ef718f2888599007ccfc6876876cca516ed7698a",
           48, 7, 14, 21),
    _entry("788", "witnesses/e788_n52_b8_c15_f23.txt", 37,
           "0bb9520f9cf7fac5e6cba1d0a7230dd6d1ceb29c4702fa9f2d8be2ec1af22a11",
           52, 8, 15, 23),
    _entry("788", "witnesses/e788_n56_b8_c16_f24.txt", 37,
           "a75660a8fca459d50a6fd4edb1d77a6b9e285f3664435563900a34d189b412d1",
           56, 8, 16, 24),
    _entry("788", "witnesses/e788_n60_b9_c16_f25.txt", 41,
           "e2e0c447e49864ee23036e34928e88c14914998d812d136c8307265e694ca687",
           60, 9, 16, 25),
)


class VerifyError(ValueError):
    """A rejection. `code` names the rule that was broken."""

    def __init__(self, code, message):
        super().__init__("[%s] %s" % (code, message))
        self.code = code


def require(condition, code, message):
    if not condition:
        raise VerifyError(code, message)


# ---------------------------------------------------------------------------
# Files and manifest
# ---------------------------------------------------------------------------

def read_regular(path, limit):
    """Read a regular, non-symlink file of at most `limit` bytes."""
    try:
        info = os.lstat(path)
        require(not stat.S_ISLNK(info.st_mode), "symlink", "symlink: " + path)
        require(stat.S_ISREG(info.st_mode), "not-regular",
                "not a regular file: " + path)
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
                     | getattr(os, "O_BINARY", 0))
        with os.fdopen(fd, "rb") as handle:
            opened = os.fstat(handle.fileno())
            require(stat.S_ISREG(opened.st_mode)
                    and (opened.st_dev, opened.st_ino)
                    == (info.st_dev, info.st_ino),
                    "not-regular", "file changed while opening: " + path)
            raw = handle.read(limit + 1)
    except OSError as exc:
        raise VerifyError("io", "cannot read %s: %s" % (path, exc.strerror))
    require(len(raw) <= limit, "size", "more than %d bytes: %s" % (limit, path))
    return raw


SAFE_PATH = re.compile(r"witnesses/[A-Za-z0-9_]+\.txt")
HEX_DIGEST = re.compile(r"[0-9a-f]{64}")


def check_path(name):
    require(type(name) is str, "path", "file is not a string")
    require(SAFE_PATH.fullmatch(name) is not None, "path",
            "unsafe or malformed path %r" % name)


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "dup-key", "duplicate JSON key %r" % key)
        result[key] = value
    return result


def _no_float(text):
    raise VerifyError("json-number", "non-integer JSON number %s" % text[:40])


def validate_manifest(raw, catalog, wave):
    """Check manifest bytes against the pinned catalog, field by field."""
    try:
        data = json.loads(raw.decode("ascii"), object_pairs_hook=_unique_object,
                          parse_float=_no_float, parse_constant=_no_float)
    except VerifyError:
        raise
    except (ValueError, RecursionError) as exc:
        raise VerifyError("json", "manifest does not parse: %s"
                          % type(exc).__name__)
    require(type(data) is dict, "schema", "top level is not an object")
    require(set(data) == {"wave", "problems", "witness_count", "witnesses"},
            "schema", "wrong top-level keys")
    require(type(data["wave"]) is str and data["wave"] == wave,
            "wave", "wrong wave")
    require(type(data["problems"]) is list
            and all(type(p) is str for p in data["problems"])
            and tuple(data["problems"]) == PROBLEMS,
            "problems", "wrong problem list")
    require(type(data["witness_count"]) is int
            and data["witness_count"] == len(catalog),
            "witness-count", "witness_count differs from the catalog")
    entries = data["witnesses"]
    require(type(entries) is list, "schema", "witnesses is not a list")
    for entry in entries:
        require(type(entry) is dict, "schema", "witness entry is not an object")
        require("file" in entry, "schema", "witness entry has no file")
        check_path(entry["file"])
    require(len(entries) == len(catalog), "witness-count",
            "%d entries, expected %d" % (len(entries), len(catalog)))
    for entry, pinned in zip(entries, catalog):
        name = pinned["file"]
        require(entry["file"] == name, "catalog",
                "found %s where %s is pinned" % (entry["file"], name))
        require(set(entry) == set(pinned), "schema", "wrong keys for " + name)
        for key, expected in pinned.items():
            require(type(entry[key]) is type(expected), "type",
                    "%s of %s has the wrong type" % (key, name))
        require(HEX_DIGEST.fullmatch(entry["sha256"]) is not None,
                "digest-syntax", "sha256 of %s is not 64 lowercase hex" % name)
        for key, expected in pinned.items():
            code = {"bytes": "pin-bytes", "sha256": "pin-sha256"}.get(
                key, "catalog")
            require(entry[key] == expected, code,
                    "%s of %s differs from the catalog" % (key, name))
    return entries


def load_witness(base, entry):
    """Return the witness bytes after path, size and digest checks."""
    name = entry["file"]
    check_path(name)
    folder, leaf = name.split("/")
    folder_path = os.path.join(base, folder)
    try:
        mode = os.lstat(folder_path).st_mode
    except OSError as exc:
        raise VerifyError("io", "cannot stat %s: %s" % (folder, exc.strerror))
    require(not stat.S_ISLNK(mode), "symlink", "symlinked directory: " + folder)
    require(stat.S_ISDIR(mode), "not-regular", "not a directory: " + folder)
    raw = read_regular(os.path.join(folder_path, leaf), entry["bytes"])
    require(len(raw) == entry["bytes"], "size",
            "%d bytes, expected %d" % (len(raw), entry["bytes"]))
    require(hashlib.sha256(raw).hexdigest() == entry["sha256"],
            "hash", "SHA-256 mismatch")
    return raw


# ---------------------------------------------------------------------------
# Strict parsers
# ---------------------------------------------------------------------------

DECIMAL = re.compile(rb"0|[1-9][0-9]{0,8}")


def parse_rows(raw):
    """Split raw bytes into rows of canonical non-negative integers."""
    require(len(raw) > 0, "empty", "empty file")
    require(max(raw) < 128, "ascii", "non-ASCII byte")
    require(raw.endswith(b"\n"), "final-newline", "missing final newline")
    rows = []
    for number, line in enumerate(raw[:-1].split(b"\n"), 1):
        require(line != b"", "empty-line", "line %d is empty" % number)
        row = []
        for token in line.split(b" "):
            require(DECIMAL.fullmatch(token) is not None, "token",
                    "line %d has bad token %r" % (number, token[:20]))
            row.append(int(token))
        rows.append(row)
    require(len(rows[0]) == 2, "header", "header must hold two integers")
    return rows


def check_increasing(items):
    for left, right in zip(items, items[1:]):
        require(left != right, "duplicate", "repeated item %s" % (right,))
        require(left < right, "order", "%s comes after %s" % (right, left))


def parse_set(raw, minimum, bounds):
    """Parse '<n> <K>' plus one line of K increasing integers in bounds(n)."""
    rows = parse_rows(raw)
    n, count = rows[0]
    require(minimum <= n <= MAX_ORDER and count >= 1, "header",
            "header out of range")
    require(len(rows) == 2, "line-count", "%d lines, expected 2" % len(rows))
    items = rows[1]
    require(len(items) == count, "count",
            "%d elements, header says %d" % (len(items), count))
    low, high = bounds(n)
    for item in items:
        require(low <= item <= high, "range",
                "%d outside [%d, %d]" % (item, low, high))
    check_increasing(items)
    return n, items


def parse_536(raw):
    return parse_set(raw, 1, lambda n: (1, n))


def parse_788(raw):
    return parse_set(raw, 2, lambda n: (2 * n + 1, 4 * n - 1))


def parse_600(raw):
    rows = parse_rows(raw)
    n, count = rows[0]
    require(3 <= n <= MAX_ORDER and count >= 3, "header", "header out of range")
    require(count % 3 == 0, "header", "E = %d is not a multiple of 3" % count)
    require(len(rows) == count + 1, "line-count",
            "%d edge lines, header says %d" % (len(rows) - 1, count))
    edges = []
    for row in rows[1:]:
        require(len(row) == 2, "edge", "edge line must hold two integers")
        u, v = row
        require(u != v, "loop", "loop at %d" % u)
        require(u < v, "orientation", "edge %d %d is not u < v" % (u, v))
        require(v < n, "range", "vertex %d is not below %d" % (v, n))
        edges.append((u, v))
    check_increasing(edges)
    return n, edges


# ---------------------------------------------------------------------------
# #536: sorted flat pair list, runs of equal lcm, local bitmasks
# ---------------------------------------------------------------------------

def find_lcm_triple(elements):
    """Return distinct a < b < c with equal pairwise lcms, or None."""
    pairs = []
    for index, a in enumerate(elements):
        for b in elements[index + 1:]:
            pairs.append((a // gcd(a, b) * b, a, b))
    pairs.sort()
    total = len(pairs)
    start = 0
    while start < total:
        value = pairs[start][0]
        stop = start + 1
        while stop < total and pairs[stop][0] == value:
            stop += 1
        if stop - start >= 3:
            ends = []
            for _, a, b in pairs[start:stop]:
                ends.append(a)
                ends.append(b)
            ends.sort()
            local = [x for i, x in enumerate(ends) if i == 0 or ends[i - 1] != x]
            masks = [0] * len(local)
            links = []
            for _, a, b in pairs[start:stop]:
                i = bisect_left(local, a)
                j = bisect_left(local, b)
                masks[i] |= 1 << j
                masks[j] |= 1 << i
                links.append((i, j))
            for i, j in links:
                common = masks[i] & masks[j]
                if common:
                    k = common.bit_length() - 1
                    return tuple(sorted((local[i], local[j], local[k])))
        start = stop
    return None


def check_536(raw, params):
    n, elements = parse_536(raw)
    require(n == params["N"], "param", "N differs from the manifest")
    require(len(elements) == params["K"], "param", "K differs from the manifest")
    triple = find_lcm_triple(elements)
    require(triple is None, "lcm-triple", "equal pairwise lcms: %s" % (triple,))
    return "N=%d K=%d, no equal-lcm triple" % (n, len(elements))


# ---------------------------------------------------------------------------
# #600: bitmask rows, every edge in exactly one triangle
# ---------------------------------------------------------------------------

def edge_triangles(n, edges):
    """Return the sorted triangles if every edge lies in exactly one."""
    adj_mask = [0] * n
    for u, v in edges:
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u
    require(sum(mask.bit_count() for mask in adj_mask) == 2 * len(edges),
            "degree-sum", "edge list is not simple")
    found = []
    for u, v in edges:
        common = adj_mask[u] & adj_mask[v]
        require(common.bit_count() == 1, "edge-triangles",
                "edge %d %d lies in %d triangles" % (u, v, common.bit_count()))
        found.append(tuple(sorted((u, v, common.bit_length() - 1))))
    triangles = sorted(set(found))
    require(3 * len(triangles) == len(edges), "triangle-count",
            "%d triangles for %d edges" % (len(triangles), len(edges)))
    sides = []
    for a, b, c in triangles:
        require(adj_mask[a] >> b & 1 and adj_mask[a] >> c & 1
                and adj_mask[b] >> c & 1, "triangle-sides",
                "triangle %d %d %d is missing a side" % (a, b, c))
        sides.extend(((a, b), (a, c), (b, c)))
    sides.sort()
    require(sides == edges, "triangle-sides",
            "triangle sides do not partition the edge list")
    return triangles


def check_600(raw, params):
    n, edges = parse_600(raw)
    require(n == params["n"], "param", "n differs from the manifest")
    require(len(edges) == params["edges"], "param",
            "edge count differs from the manifest")
    require(params["edges"] == 3 * params["triangles"], "param",
            "manifest edges != 3 * triangles")
    require(params["e_lb"] == params["edges"] + 1, "param",
            "manifest e_lb != edges + 1")
    triangles = edge_triangles(n, edges)
    require(len(triangles) == params["triangles"], "triangle-count",
            "triangle count differs from the manifest")
    return "n=%d T=%d E=%d, every edge in exactly one triangle" % (
        n, len(triangles), len(edges))


# ---------------------------------------------------------------------------
# #788: exact independence number by bitmask branch and bound
# ---------------------------------------------------------------------------

def sum_graph(n, sums):
    """Bitmask rows of G_B; bit i stands for the vertex n + 1 + i."""
    m = n - 1
    adj_mask = [0] * m
    for total in sums:
        for i in range(m):
            j = total - 2 * (n + 1) - i
            if 0 <= j < m and j != i:
                adj_mask[i] |= 1 << j
    return adj_mask


def max_independent_mask(adj_mask):
    """Return the bitmask of a maximum independent set.

    The candidates are split greedily into cliques of the graph. An
    independent set meets each clique at most once, so the number of cliques
    covering a prefix of the order bounds what that prefix can add.
    """
    best_size = 0
    best_mask = 0

    def expand(candidates, size, chosen):
        nonlocal best_size, best_mask
        if size > best_size:
            best_size = size
            best_mask = chosen
        order = []
        rest = candidates
        cliques = 0
        while rest:
            cliques += 1
            extend = rest
            while extend:
                low = extend & -extend
                v = low.bit_length() - 1
                rest ^= low
                extend &= adj_mask[v]
                order.append((v, cliques))
        while order:
            v, bound = order.pop()
            if size + bound <= best_size:
                return
            candidates ^= 1 << v
            expand(candidates & ~adj_mask[v], size + 1, chosen | 1 << v)

    expand((1 << len(adj_mask)) - 1, 0, 0)
    return best_mask


def check_independent(n, sums, members):
    """Check from the definition that no two distinct members sum into B."""
    forbidden = 0
    for total in sums:
        forbidden |= 1 << total
    for x in members:
        require(n + 1 <= x <= 2 * n - 1, "independent-range",
                "%d is not in V" % x)
    for x, y in combinations(members, 2):
        require(x != y, "independent-repeat", "%d is repeated" % x)
        require(not forbidden >> (x + y) & 1, "independent",
                "%d + %d = %d is in B" % (x, y, x + y))
    return True


def solve_788(n, sums):
    """Return a verified maximum independent set of G_B as a list."""
    mask = max_independent_mask(sum_graph(n, sums))
    members = [n + 1 + i for i in range(n - 1) if mask >> i & 1]
    check_independent(n, sums, members)
    return members


def check_788(raw, params):
    n, sums = parse_788(raw)
    require(n == params["n"], "param", "n differs from the manifest")
    require(len(sums) == params["B_size"], "param",
            "|B| differs from the manifest")
    members = solve_788(n, sums)
    alpha = len(members)
    require(alpha == params["alpha"], "alpha",
            "alpha is %d, manifest says %d" % (alpha, params["alpha"]))
    require(len(sums) + alpha == params["f_ub"], "f-ub",
            "|B| + alpha is %d, manifest says %d"
            % (len(sums) + alpha, params["f_ub"]))
    return "n=%d |B|=%d alpha=%d f_ub=%d, C*=%s" % (
        n, len(sums), alpha, len(sums) + alpha,
        "{" + ",".join(map(str, members)) + "}")


CHECKERS = {"536": check_536, "600": check_600, "788": check_788}


def verify_packet(manifest_path, catalog, wave):
    """Yield (file, error or None, detail) for every pinned witness."""
    raw = read_regular(manifest_path, MAX_MANIFEST_BYTES)
    entries = validate_manifest(raw, catalog, wave)
    base = os.path.dirname(os.path.abspath(manifest_path))
    for entry in entries:
        try:
            detail = CHECKERS[entry["problem"]](load_witness(base, entry), entry)
            yield entry["file"], None, detail
        except VerifyError as exc:
            yield entry["file"], exc, ""


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------

class Suite:
    """Runs controls. A negative passes only on the expected error code."""

    def __init__(self):
        self.labels = set()
        self.failures = []
        self.run = {"negative": 0, "positive": 0}
        self.passed = {"negative": 0, "positive": 0}

    def _record(self, kind, label, problem):
        self.run[kind] += 1
        if label in self.labels:
            problem = "label used twice"
        self.labels.add(label)
        if problem is None:
            self.passed[kind] += 1
        else:
            self.failures.append("%s: %s: %s" % (kind, label, problem))

    def reject(self, label, code, function, *args):
        try:
            function(*args)
            problem = "accepted, expected [%s]" % code
        except VerifyError as exc:
            problem = None if exc.code == code else "expected [%s], got %s" % (
                code, exc)
        except Exception as exc:
            problem = "crashed with %r" % exc
        self._record("negative", label, problem)

    def accept(self, label, function, *args):
        try:
            problem = None if function(*args) else "returned a false value"
        except Exception as exc:
            problem = "raised %r" % exc
        self._record("positive", label, problem)

    def ok(self):
        return (not self.failures
                and self.passed["negative"] >= MIN_NEGATIVE
                and self.passed["positive"] >= MIN_POSITIVE)


def set_text(n, items):
    return ("%d %d\n%s\n" % (n, len(items), " ".join(map(str, items)))).encode()


def graph_text(n, edges):
    lines = ["%d %d" % (n, len(edges))] + ["%d %d" % e for e in edges]
    return ("\n".join(lines) + "\n").encode()


def case_536(n, items):
    return check_536(set_text(n, items), {"N": n, "K": len(items)})


def case_600(n, edges):
    edges = sorted(edges)
    count = len(edges)
    return check_600(graph_text(n, edges), {
        "n": n, "triangles": count // 3, "edges": count, "e_lb": count + 1})


def case_788(n, sums, alpha, f_ub):
    return check_788(set_text(n, sums), {
        "n": n, "B_size": len(sums), "alpha": alpha, "f_ub": f_ub})


def sides_of(triangles):
    return sorted({pair for t in triangles for pair in combinations(sorted(t), 2)})


def rook_edges():
    """3x3 rook's graph: 9 vertices, 18 edges, 6 triangles."""
    return sides_of([(3 * i, 3 * i + 1, 3 * i + 2) for i in range(3)]
                    + [(i, i + 3, i + 6) for i in range(3)])


def shift_edges(q, shifts):
    """Tripartite graph with triangles x, x+a, x+2a (mod q), a in shifts."""
    return sides_of([(x, q + (x + a) % q, 2 * q + (x + 2 * a) % q)
                     for x in range(q) for a in shifts])


def duad_edges():
    """Pairs from six points, adjacent when disjoint: 15 vertices, 45 edges."""
    duads = list(combinations(range(6), 2))
    return [(i, j) for i, j in combinations(range(15), 2)
            if not set(duads[i]) & set(duads[j])]


MINI = (
    ("536", "witnesses/t536.txt", set_text(12, [2, 3, 5, 7, 11]), (12, 5)),
    ("600", "witnesses/t600.txt", graph_text(9, rook_edges()), (9, 6, 18, 19)),
    ("788", "witnesses/t788.txt", set_text(5, [13, 15]), (5, 2, 2, 4)),
)


def mini_catalog(specs=MINI):
    return tuple(_entry(problem, name, len(raw),
                        hashlib.sha256(raw).hexdigest(), *params)
                 for problem, name, raw, params in specs)


def manifest_dict(catalog):
    return {"wave": WAVE, "problems": list(PROBLEMS),
            "witness_count": len(catalog),
            "witnesses": [dict(entry) for entry in catalog]}


def run_mini(mutate=None, specs=MINI, manifest_name="manifest.json"):
    """Build a small packet on disk, tamper with it, and verify it."""
    with tempfile.TemporaryDirectory() as root:
        os.mkdir(os.path.join(root, "witnesses"))
        for _, name, raw, _ in specs:
            with open(os.path.join(root, name), "wb") as handle:
                handle.write(raw)
        catalog = mini_catalog(specs)
        with open(os.path.join(root, "manifest.json"), "w") as handle:
            json.dump(manifest_dict(catalog), handle)
        if mutate is not None:
            mutate(root)
        count = 0
        for _, error, _ in verify_packet(os.path.join(root, manifest_name),
                                         catalog, WAVE):
            if error is not None:
                raise error
            count += 1
        return count == len(specs)


def manifest_controls(s):
    def judge(raw):
        return validate_manifest(raw, PINNED_CATALOG, WAVE)

    def tampered(change):
        data = manifest_dict(PINNED_CATALOG)
        change(data)
        return json.dumps(data).encode()

    def top(key, value):
        return lambda d: d.__setitem__(key, value)

    def field(index, key, value):
        return lambda d: d["witnesses"][index].__setitem__(key, value)

    def swap(d):
        w = d["witnesses"]
        w[0], w[1] = w[1], w[0]

    good = tampered(lambda d: None)
    s.accept("manifest: pinned catalog round trip", judge, good)
    s.accept("manifest: whitespace and key order are free", judge,
             json.dumps(manifest_dict(PINNED_CATALOG), indent=3,
                        sort_keys=True).encode())

    digest = PINNED_CATALOG[0]["sha256"]
    flipped = ("0" if digest[0] != "0" else "1") + digest[1:]
    for label, code, change in (
            ("wrong wave", "wave", top("wave", "erdos_1227_w5")),
            ("wave is null", "wave", top("wave", None)),
            ("problem dropped", "problems", top("problems", ["536", "600"])),
            ("problems reordered", "problems",
             top("problems", ["600", "536", "788"])),
            ("problems as integers", "problems",
             top("problems", [536, 600, 788])),
            ("witness_count 14", "witness-count", top("witness_count", 14)),
            ("witness_count true", "witness-count", top("witness_count", True)),
            ("witness_count string", "witness-count",
             top("witness_count", "15")),
            ("extra top-level key", "schema", top("note", "x")),
            ("missing wave", "schema", lambda d: d.pop("wave")),
            ("witnesses is an object", "schema", top("witnesses", {})),
            ("entry is a list", "schema",
             lambda d: d["witnesses"].__setitem__(0, [])),
            ("entry without file", "schema",
             lambda d: d["witnesses"][0].pop("file")),
            ("entry without sha256", "schema",
             lambda d: d["witnesses"][0].pop("sha256")),
            ("entry with extra key", "schema", field(0, "status", "ok")),
            ("entry removed", "witness-count", lambda d: d["witnesses"].pop()),
            ("entry appended", "witness-count",
             lambda d: d["witnesses"].append(dict(d["witnesses"][0]))),
            ("entry replaced by a duplicate", "catalog",
             lambda d: d["witnesses"].__setitem__(1, dict(d["witnesses"][0]))),
            ("entries swapped", "catalog", swap),
            ("unknown safe filename", "catalog",
             field(0, "file", "witnesses/other.txt")),
            ("absolute path", "path", field(0, "file", "/etc/passwd")),
            ("parent traversal", "path", field(0, "file", "../manifest.json")),
            ("inner traversal", "path",
             field(0, "file", "witnesses/../witnesses/e536_n800_k564.txt")),
            ("dot segment", "path",
             field(0, "file", "./witnesses/e536_n800_k564.txt")),
            ("double slash", "path",
             field(0, "file", "witnesses//e536_n800_k564.txt")),
            ("backslash path", "path",
             field(0, "file", "witnesses\\e536_n800_k564.txt")),
            ("NUL in path", "path",
             field(0, "file", "witnesses/e536_n800_k564.txt\x00")),
            ("newline after path", "path",
             field(0, "file", "witnesses/e536_n800_k564.txt\n")),
            ("path is a number", "path", field(0, "file", 7)),
            ("bytes off by one", "pin-bytes", field(0, "bytes", 2237)),
            ("bytes negative", "pin-bytes", field(0, "bytes", -1)),
            ("bytes string", "type", field(0, "bytes", "2236")),
            ("sha256 one digit changed", "pin-sha256",
             field(0, "sha256", flipped)),
            ("sha256 of another witness", "pin-sha256",
             field(0, "sha256", PINNED_CATALOG[1]["sha256"])),
            ("sha256 uppercase", "digest-syntax",
             field(0, "sha256", digest.upper())),
            ("sha256 truncated", "digest-syntax",
             field(0, "sha256", digest[:-1])),
            ("problem relabelled", "catalog", field(0, "problem", "600")),
            ("problem as integer", "type", field(0, "problem", 536)),
            ("#536 K inflated", "catalog", field(0, "K", 565)),
            ("#536 N lowered", "catalog", field(0, "N", 799)),
            ("#600 triangles inflated", "catalog", field(5, "triangles", 46)),
            ("#600 e_lb inflated", "catalog", field(5, "e_lb", 137)),
            ("#788 alpha lowered", "catalog", field(10, "alpha", 12)),
            ("#788 f_ub lowered", "catalog", field(14, "f_ub", 24)),
            ("#788 alpha is true", "type", field(10, "alpha", True))):
        s.reject("manifest: " + label, code, judge, tampered(change))

    for label, code, raw in (
            ("empty", "json", b""),
            ("truncated", "json", good[:-1]),
            ("trailing data", "json", good + b"{}"),
            ("non-ASCII byte", "json", good.replace(b"erdos", b"erd\xc3\xb6s", 1)),
            ("deep nesting", "json", b"[" * 60000),
            ("top level is a list", "schema", b"[]"),
            ("duplicate key", "dup-key",
             good.replace(b'"wave"', b'"wave": "x", "wave"', 1)),
            ("float byte count", "json-number",
             good.replace(b'"bytes": 2236', b'"bytes": 2236.0', 1)),
            ("NaN count", "json-number",
             good.replace(b'"witness_count": 15', b'"witness_count": NaN', 1))):
        s.reject("manifest: " + label, code, judge, raw)


def disk_controls(s):
    target = MINI[0][1]

    def write(root, name, raw):
        with open(os.path.join(root, name), "wb") as handle:
            handle.write(raw)

    def link_file(root):
        path = os.path.join(root, target)
        os.rename(path, os.path.join(root, "real.txt"))
        os.symlink(os.path.join(root, "real.txt"), path)

    def link_folder(root):
        path = os.path.join(root, "witnesses")
        os.rename(path, os.path.join(root, "real"))
        os.symlink(os.path.join(root, "real"), path)

    def link_manifest(root):
        os.symlink(os.path.join(root, "manifest.json"),
                   os.path.join(root, "link.json"))

    def folder_for_file(root):
        os.remove(os.path.join(root, target))
        os.mkdir(os.path.join(root, target))

    s.accept("disk: untouched small packet", run_mini)
    for label, code, change in (
            ("witness is a symlink", "symlink", link_file),
            ("witness folder is a symlink", "symlink", link_folder),
            ("witness is a directory", "not-regular", folder_for_file),
            ("witness missing", "io",
             lambda r: os.remove(os.path.join(r, target))),
            ("witness truncated", "size",
             lambda r: write(r, target, MINI[0][2][:-1])),
            ("witness with a byte appended", "size",
             lambda r: write(r, target, MINI[0][2] + b"\n")),
            ("witness emptied", "size", lambda r: write(r, target, b"")),
            ("same-size edit", "hash",
             lambda r: write(r, target, set_text(12, [1, 3, 5, 7, 11]))),
            ("manifest oversized", "size",
             lambda r: write(r, "manifest.json",
                             b" " * (MAX_MANIFEST_BYTES + 1)))):
        s.reject("disk: " + label, code, run_mini, change)
    s.reject("disk: manifest is a symlink", "symlink", run_mini,
             link_manifest, MINI, "link.json")
    s.reject("disk: manifest missing", "io", run_mini, None, MINI, "none.json")
    s.reject("disk: correct hash, false #536 claim", "lcm-triple", run_mini,
             None, (("536", target, set_text(12, [2, 3, 6]), (12, 3)),)
             + MINI[1:])
    s.reject("disk: correct hash, false #788 claim", "alpha", run_mini,
             None, MINI[:2] + (MINI[2][:3] + ((5, 2, 1, 3),),))


def parser_controls(s):
    s.accept("parse #536: range endpoints", parse_536, b"9 2\n1 9\n")
    s.accept("parse #600: single triangle", parse_600, b"3 3\n0 1\n0 2\n1 2\n")
    s.accept("parse #788: range endpoints", parse_788, b"5 2\n11 19\n")

    for name, parse, header, body in (
            ("#536", parse_536, b"20 3\n", b"5 7 11\n"),
            ("#788", parse_788, b"20 3\n", b"45 57 71\n")):
        first, second, third = body.split()
        for label, code, raw in (
                ("empty file", "empty", b""),
                ("non-ASCII digit", "ascii",
                 header + body.replace(first, b"\xd9\xa5", 1)),
                ("no final newline", "final-newline", header + body[:-1]),
                ("blank last line", "empty-line", header + body + b"\n"),
                ("blank middle line", "empty-line", header + b"\n" + body),
                ("leading zero", "token", header + b"0" + body),
                ("plus sign", "token", header + b"+" + body),
                ("minus sign", "token", header + b"-" + body),
                ("double space", "token", header + body.replace(b" ", b"  ", 1)),
                ("trailing space", "token", header + body[:-1] + b" \n"),
                ("tab separator", "token", header + body.replace(b" ", b"\t", 1)),
                ("CRLF", "token", (header + body).replace(b"\n", b"\r\n")),
                ("underscore digits", "token", header + b"1_0 " + body),
                ("decimal point", "token", header + body[:-1] + b".0\n"),
                ("huge integer", "token", header + b"9" * 5000 + b"\n"),
                ("header with three fields", "header", b"20 3 1\n" + body),
                ("zero count", "header", b"20 0\n" + body),
                ("set split over two lines", "line-count",
                 header + body.replace(b" ", b"\n", 1)),
                ("body missing", "line-count", header),
                ("count too large", "count", b"20 4\n" + body),
                ("count too small", "count", b"20 2\n" + body),
                ("duplicate element", "duplicate",
                 header + b" ".join((first, first, third)) + b"\n"),
                ("out of order", "order",
                 header + b" ".join((second, first, third)) + b"\n")):
            s.reject("parse %s: %s" % (name, label), code, parse, raw)
    s.reject("parse #536: element 0", "range", parse_536, b"20 2\n0 5\n")
    s.reject("parse #536: element N+1", "range", parse_536, b"20 2\n5 21\n")
    s.reject("parse #788: element 2n", "range", parse_788, b"20 2\n40 57\n")
    s.reject("parse #788: element 4n", "range", parse_788, b"20 2\n57 80\n")

    for label, code, raw in (
            ("empty file", "empty", b""),
            ("non-ASCII byte", "ascii", b"3 3\n0 1\n0 2\n1 \xb2\n"),
            ("no final newline", "final-newline", b"3 3\n0 1\n0 2\n1 2"),
            ("blank line", "empty-line", b"3 3\n0 1\n\n0 2\n1 2\n"),
            ("leading zero", "token", b"3 3\n0 01\n0 2\n1 2\n"),
            ("double zero", "token", b"3 3\n00 1\n0 2\n1 2\n"),
            ("plus sign", "token", b"3 3\n0 +1\n0 2\n1 2\n"),
            ("negative vertex", "token", b"3 3\n-1 1\n0 2\n1 2\n"),
            ("comma separator", "token", b"3 3\n0,1\n0 2\n1 2\n"),
            ("one-field header", "header", b"3\n0 1\n0 2\n1 2\n"),
            ("E not a multiple of 3", "header", b"4 4\n0 1\n0 2\n1 2\n1 3\n"),
            ("zero edges", "header", b"3 0\n"),
            ("edge line missing", "line-count", b"3 3\n0 1\n0 2\n"),
            ("edge line extra", "line-count", b"4 3\n0 1\n0 2\n1 2\n1 3\n"),
            ("three-field edge", "edge", b"3 3\n0 1 2\n0 2\n1 2\n"),
            ("loop", "loop", b"3 3\n0 1\n1 1\n1 2\n"),
            ("reversed edge", "orientation", b"3 3\n0 1\n2 0\n1 2\n"),
            ("vertex equal to n", "range", b"3 3\n0 1\n0 3\n1 2\n"),
            ("duplicate edge", "duplicate", b"3 3\n0 1\n0 1\n1 2\n"),
            ("unsorted edges", "order", b"3 3\n0 2\n0 1\n1 2\n")):
        s.reject("parse #600: " + label, code, parse_600, raw)


def lcm_controls(s):
    def agrees_with_brute_force():
        ground = [2, 3, 4, 6, 9, 10, 12, 15, 18, 30]
        seen = [0, 0]
        for mask in range(1 << len(ground)):
            items = [x for i, x in enumerate(ground) if mask >> i & 1]
            bad = False
            for a, b, c in combinations(items, 3):
                ab = a * b // gcd(a, b)
                if ab == b * c // gcd(b, c) and ab == a * c // gcd(a, c):
                    bad = True
                    break
            if bad != (find_lcm_triple(items) is not None):
                return False
            seen[bad] += 1
        return min(seen) > 0

    for label, n, items in (
            ("single element", 1, [1]),
            ("primes", 30, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
            ("powers of two (star runs)", 64, [1, 2, 4, 8, 16, 32, 64]),
            ("two pairs share an lcm", 6, [3, 4, 6]),
            ("4-cycle run at lcm 36", 18, [4, 9, 12, 18])):
        s.accept("#536: " + label, case_536, n, items)
    s.accept("#536: agrees with brute force on 1024 sets",
             agrees_with_brute_force)

    for label, n, items in (
            ("{2,3,6}", 6, [2, 3, 6]),
            ("{6,10,15}, no element is the lcm", 15, [6, 10, 15]),
            ("{4,6,12}", 12, [4, 6, 12]),
            ("{12,15,20}", 20, [12, 15, 20]),
            ("4-cycle run closed by 36", 36, [4, 9, 12, 18, 36]),
            ("triple among primes", 30, [5, 7, 11, 13, 14, 17, 21, 29, 6]),
            ("interval 1..12", 12, list(range(1, 13))),
            ("{6,10,15} scaled by 6661", 99915, [39966, 66610, 99915])):
        s.reject("#536: " + label, "lcm-triple", case_536, n, sorted(items))
    s.reject("#536: K differs from manifest", "param", check_536,
             set_text(9, [2, 3]), {"N": 9, "K": 3})
    s.reject("#536: N differs from manifest", "param", check_536,
             set_text(9, [2, 3]), {"N": 10, "K": 2})


def triangle_controls(s):
    for label, n, edges in (
            ("one triangle", 3, sides_of([(0, 1, 2)])),
            ("two triangles sharing a vertex", 5,
             sides_of([(0, 1, 2), (0, 3, 4)])),
            ("disjoint triangles and an isolated vertex", 7,
             sides_of([(0, 1, 2), (3, 4, 5)])),
            ("3x3 rook's graph", 9, rook_edges()),
            ("shift graph q=7, {0,1,3}", 21, shift_edges(7, (0, 1, 3))),
            ("shift graph q=13, {0,1,3,9}", 39, shift_edges(13, (0, 1, 3, 9))),
            ("disjoint pairs of six points", 15, duad_edges())):
        s.accept("#600: " + label, case_600, n, edges)

    rook = rook_edges()
    moved = [e for e in rook if e != (0, 1)] + [(0, 4)]
    for label, n, edges in (
            ("K4", 4, list(combinations(range(4), 2))),
            ("K6", 6, list(combinations(range(6), 2))),
            ("6-cycle", 6, [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]),
            ("K_{3,3}", 6, [(i, j) for i in range(3) for j in range(3, 6)]),
            ("octahedron", 6, [e for e in combinations(range(6), 2)
                               if e[0] + e[1] != 5]),
            ("triangle plus a 3-edge path", 6,
             sides_of([(0, 1, 2)]) + [(2, 3), (3, 4), (4, 5)]),
            ("three triangles around a hidden fourth", 6,
             sides_of([(0, 1, 3), (1, 2, 4), (0, 2, 5)])),
            ("shift graph with a progression, q=7, {0,1,2}", 21,
             shift_edges(7, (0, 1, 2))),
            ("rook's graph with one edge moved", 9, moved)):
        s.reject("#600: " + label, "edge-triangles", case_600, n, edges)

    raw = graph_text(9, rook)
    good = {"n": 9, "triangles": 6, "edges": 18, "e_lb": 19}
    for key, value in (("n", 10), ("triangles", 7), ("edges", 21), ("e_lb", 20)):
        s.reject("#600: manifest %s wrong" % key, "param", check_600, raw,
                 dict(good, **{key: value}))
    s.reject("#600: repeated edge reaches the graph check", "degree-sum",
             edge_triangles, 3, [(0, 1), (0, 1), (1, 2)])


def brute_alpha(n, sums):
    """Independence number by listing every subset of V."""
    vertices = range(n + 1, 2 * n)
    for size in range(n - 1, 0, -1):
        for subset in combinations(vertices, size):
            if all(x + y not in sums for x, y in combinations(subset, 2)):
                return size
    return 0


def sum_controls(s):
    def agrees_with_brute_force(n):
        state = 1227 + n
        values = range(2 * n + 1, 4 * n)
        for _ in range(12):
            state = (state * 1103515245 + 12345) % (1 << 31)
            sums = [v for i, v in enumerate(values)
                    if (state >> 8) >> (i % 20) & 1]
            if len(solve_788(n, sums)) != brute_alpha(n, sums):
                return False
        return True

    for n in range(3, 11):
        s.accept("#788: agrees with brute force, n=%d" % n,
                 agrees_with_brute_force, n)
    b44 = [102, 126, 130, 132, 134, 142, 166]
    s.accept("#788: path on four vertices", case_788, 5, [13, 15], 2, 4)
    s.accept("#788: B misses every sum, no edges", case_788, 6, [13, 23], 5, 7)
    s.accept("#788: all sums, complete graph", case_788, 6,
             list(range(13, 24)), 1, 12)
    s.accept("#788: n=44 instance", case_788, 44, b44, 13, 20)
    s.accept("#788: explicit independent set", check_independent, 5, [13, 15],
             [8, 9])

    for label, code, args in (
            ("path, alpha too low", "alpha", (5, [13, 15], 1, 3)),
            ("path, alpha too high", "alpha", (5, [13, 15], 3, 5)),
            ("x + x is not an edge", "alpha", (5, [12, 14, 16, 18], 1, 5)),
            ("empty graph, alpha too low", "alpha", (6, [13, 23], 4, 6)),
            ("complete graph, alpha too high", "alpha",
             (6, list(range(13, 24)), 2, 13)),
            ("n=44, alpha too low", "alpha", (44, b44, 12, 19)),
            ("n=44, alpha too high", "alpha", (44, b44, 14, 21)),
            ("n=44, one sum dropped", "alpha", (44, b44[1:], 13, 19)),
            ("f_ub too low", "f-ub", (5, [13, 15], 2, 3)),
            ("f_ub too high", "f-ub", (5, [13, 15], 2, 5))):
        s.reject("#788: " + label, code, case_788, *args)
    s.reject("#788: |B| differs from manifest", "param", check_788,
             set_text(5, [13, 15]), {"n": 5, "B_size": 3, "alpha": 2, "f_ub": 5})
    s.reject("#788: n differs from manifest", "param", check_788,
             set_text(5, [13, 15]), {"n": 6, "B_size": 2, "alpha": 2, "f_ub": 4})
    for label, code, members in (
            ("set with a forbidden sum", "independent", [6, 7]),
            ("forbidden sum in the last pair", "independent", [8, 9, 6]),
            ("set with a repeated member", "independent-repeat", [8, 8]),
            ("member below V", "independent-range", [5, 8]),
            ("member above V", "independent-range", [8, 10])):
        s.reject("#788: " + label, code, check_independent, 5, [13, 15], members)


def run_controls():
    suite = Suite()
    for group in (manifest_controls, disk_controls, parser_controls,
                  lcm_controls, triangle_controls, sum_controls):
        group(suite)
    return suite


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2

    suite = run_controls()
    for failure in suite.failures:
        print("CONTROL FAIL  " + failure)

    verified = 0
    try:
        for name, error, detail in verify_packet(argv[1], PINNED_CATALOG, WAVE):
            if error is None:
                verified += 1
                print("PASS  %s  %s" % (name, detail))
            else:
                print("FAIL  %s  %s" % (name, error))
    except VerifyError as exc:
        print("FAIL  manifest  %s" % exc)

    total = len(PINNED_CATALOG)
    passed = suite.ok() and verified == total
    print("%d/%d witnesses %s" % (verified, total,
                                  "PASS" if verified == total else "FAIL"))
    for kind, minimum in (("negative", MIN_NEGATIVE), ("positive", MIN_POSITIVE)):
        print("%s controls passed: %d/%d (minimum %d)"
              % (kind, suite.passed[kind], suite.run[kind], minimum))
    print("RESULT: " + ("PASS" if passed else "FAIL"))
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
