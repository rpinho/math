#!/usr/bin/env python3
"""verify_b.py -- independent Method B verifier for the erdos_1229_w12 bundle.

Usage:  python3 -O verify_b.py manifest.json

Standard library only, integer arithmetic only, no assert statements (so the
-O flag removes nothing).  Every run executes the adversarial self-tests first
and then checks the manifest and all 16 pinned witnesses.

What is verified, per witness:
  #585  the graph has no two edge-disjoint cycles on the same vertex set
  #642  every cycle has strictly more vertices than chords
  #201  the subset of {1..N} has no 4-term arithmetic progression
together with the vertex/edge/element counts.  That establishes the stated
LOWER BOUNDS.  The manifest's "exact_proved" flags assert matching upper
bounds; this program does not check them and says so in its output.

Exit status: 0 all checks passed, 1 a check failed, 2 usage error.
"""

import ast
import hashlib
import json
import os
import re
import stat
import sys
import tempfile
import time

WAVE = "erdos_1229_w12"
PROBLEMS = ("585", "642", "201")
MAX_MANIFEST_BYTES = 1 << 20

# #585 vertex sets up to this size always go to the DFS, bound or no bound.
DFS_ALWAYS = 10

# Pinned catalog: (problem, path, n, size, bytes, sha256); size is m or k.
CATALOG = (
    ("585", "witnesses/e585_n15_m48.txt", 15, 48, 226,
     "b5b94913ad1f9a0d9f8b19ea0b3e7301364b34b30b0dc709f11a64c9f29139b5"),
    ("585", "witnesses/e585_n16_m53.txt", 16, 53, 251,
     "f00522b9c405fc54c9b53284fac6a83cd4f1c890adba89d0c2e1d852f569cef0"),
    ("585", "witnesses/e585_n17_m58.txt", 17, 58, 288,
     "9937196d4d2f4f62815566b94df498b528815bf878a92b99a9d0e7281de928c7"),
    ("585", "witnesses/e585_n18_m62.txt", 18, 62, 323,
     "4fd4e056923ad13bd93624bd8225a2425295af065adb96cf52ed7e19e2dab78e"),
    ("585", "witnesses/e585_n19_m66.txt", 19, 66, 350,
     "93e3f697ddd0721e433b256fae01a4228b7ffc1bfcf24cc3b4beebf4103ec535"),
    ("585", "witnesses/e585_n20_m71.txt", 20, 71, 372,
     "796d124053e10e179eae12f99063abbde9f8a67c1e9a24f5ef15f6a4a97c84ab"),
    ("642", "witnesses/e642_n19_m50.txt", 19, 50, 233,
     "77cf27ab6dec987e4974e37bbc32d616b9f62b2968a59c063c36fa68f92a27d9"),
    ("642", "witnesses/e642_n20_m53.txt", 20, 53, 248,
     "b79f1684230d1344f6f990b64b4a374952f1763a763b0d258c0e29a911220586"),
    ("642", "witnesses/e642_n21_m56.txt", 21, 56, 263,
     "bba03734a7037d359f461935b84ceb0b552d7e78637a7fc2d65e14bacf0c36fb"),
    ("642", "witnesses/e642_n22_m59.txt", 22, 59, 278,
     "7eac741eadf39c1a648262b4c5c449b732dcce4549949b036a21b224ca4f4881"),
    ("642", "witnesses/e642_n23_m62.txt", 23, 62, 293,
     "c5986762e2e90543d7e0d4680fb8f7b40626b30930b7069ec91d8c08476b57e0"),
    ("201", "witnesses/e201_n160_k64.txt", 160, 64, 218,
     "34cf0e65d3749e368c6fc8c0f9002083253885d4c6e6e24a13334781a5711a3c"),
    ("201", "witnesses/e201_n180_k69.txt", 180, 69, 237,
     "6e639424d50491a8f2ef736250a6eba8db6febd90735979eb1f007dd987b146f"),
    ("201", "witnesses/e201_n200_k75.txt", 200, 75, 264,
     "c5b79771a17d13e5d9afc148a7483d04dedb2b5d95d3f3200b5454ebd987bc4e"),
    ("201", "witnesses/e201_n220_k80.txt", 220, 80, 285,
     "a7c00710331200a5aff3160076e3ae9e3e45d2f7524706d5cf0b1d4def1c4339"),
    ("201", "witnesses/e201_n250_k91.txt", 250, 91, 333,
     "c31f20bf0a1f6e265f0486b10d30d95c845ab5e62f977f286d642d4b8526ddad"),
)


class VerifyError(Exception):
    """A failed check.  `code` lets self-tests confirm the reason."""

    def __init__(self, code, message, certificate=None):
        super().__init__("[%s] %s" % (code, message))
        self.code = code
        self.certificate = certificate


def require(condition, code, message):
    if not condition:
        raise VerifyError(code, message)


def bits(mask):
    """Yield the set bit positions of mask in increasing order."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


# ---------------------------------------------------------------------------
# File and manifest integrity
# ---------------------------------------------------------------------------

PATH_RE = re.compile(r"witnesses/[a-z0-9_]+\.txt", re.ASCII)
SHA_RE = re.compile(r"[0-9a-f]{64}", re.ASCII)
FILE_FLAGS = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
DIR_FLAGS = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY | os.O_CLOEXEC


def open_nofollow(name, flags, dir_fd, label):
    try:
        return os.open(name, flags, dir_fd=dir_fd)
    except OSError as exc:
        try:
            is_link = stat.S_ISLNK(os.lstat(name, dir_fd=dir_fd).st_mode)
        except OSError:
            is_link = False
        if is_link:
            raise VerifyError("symlink", "%s is a symlink" % label) from exc
        raise VerifyError("open", "cannot open %s: %s" % (label, exc)) from exc


def read_file(root_fd, relpath, limit):
    """Read a regular file below root_fd, following no symlink at any level.

    Returns at most limit + 1 bytes, so an oversized file is detectable.
    """
    parts = relpath.split("/")
    require(all(p not in ("", ".", "..") for p in parts), "path",
            "unsafe path %r" % relpath)
    opened = []
    try:
        current = root_fd
        for part in parts[:-1]:
            current = open_nofollow(part, DIR_FLAGS, current, relpath)
            opened.append(current)
        fd = open_nofollow(parts[-1], FILE_FLAGS, current, relpath)
        opened.append(fd)
        require(stat.S_ISREG(os.fstat(fd).st_mode), "open",
                "%s is not a regular file" % relpath)
        data = bytearray()
        while len(data) <= limit:
            chunk = os.read(fd, limit + 1 - len(data))
            if not chunk:
                break
            data += chunk
        return bytes(data)
    finally:
        for fd in reversed(opened):
            os.close(fd)


def parse_manifest(raw):
    def unique_object(pairs):
        obj = {}
        for key, value in pairs:
            require(key not in obj, "json-dup", "duplicate JSON key %r" % key)
            obj[key] = value
        return obj

    def reject_number(text):
        raise VerifyError("json", "non-integer number %s" % text)

    require(len(raw) <= MAX_MANIFEST_BYTES, "size", "manifest is too large")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_float=reject_number,
                          parse_constant=reject_number)
    except (ValueError, RecursionError) as exc:
        raise VerifyError("json", "malformed manifest: %s" % exc) from exc


def check_manifest(doc, catalog):
    """Check the schema and require exactly the pinned catalog, in order."""
    require(type(doc) is dict and set(doc) ==
            {"wave", "problems", "witness_count", "witnesses"},
            "schema", "unexpected top-level manifest keys")
    require(doc["wave"] == WAVE, "schema", "wrong wave name")
    require(doc["problems"] == list(PROBLEMS), "schema", "wrong problem list")
    entries = doc["witnesses"]
    require(type(entries) is list, "schema", "witnesses is not a list")
    require(type(doc["witness_count"]) is int
            and doc["witness_count"] == len(entries) == len(catalog),
            "catalog", "expected exactly %d witnesses" % len(catalog))
    for entry, pinned in zip(entries, catalog):
        require(type(entry) is dict, "schema", "witness entry is not an object")
        problem = entry.get("problem")
        require(type(problem) is str and problem in PROBLEMS, "schema",
                "unknown problem %r" % (problem,))
        size_key = "k" if problem == "201" else "m"
        keys = {"problem", "path", "bytes", "sha256", "n", size_key,
                "lower_bound"}
        if problem != "201":
            keys.add("exact_proved")
        require(set(entry) == keys, "schema", "unexpected witness entry keys")
        path = entry["path"]
        require(type(path) is str and PATH_RE.fullmatch(path) is not None,
                "path", "unsafe or malformed path %r" % (path,))
        for key in ("bytes", "n", size_key, "lower_bound"):
            require(type(entry[key]) is int and entry[key] > 0, "schema",
                    "%s: %s is not a positive integer" % (path, key))
        require(type(entry["sha256"]) is str
                and SHA_RE.fullmatch(entry["sha256"]) is not None,
                "schema", "%s: malformed sha256" % path)
        if problem != "201":
            require(type(entry["exact_proved"]) is bool, "schema",
                    "%s: exact_proved is not a boolean" % path)
        require(entry["lower_bound"] == entry[size_key], "schema",
                "%s: lower_bound differs from %s" % (path, size_key))
        actual = (problem, path, entry["n"], entry[size_key], entry["bytes"],
                  entry["sha256"])
        require(actual == pinned, "catalog",
                "%s does not match the pinned catalog" % path)
    return entries


def load_bundle(manifest_path, catalog):
    """Return [(entry, bytes)]; the bytes hashed are the bytes later parsed."""
    folder, name = os.path.split(manifest_path)
    try:
        root_fd = os.open(folder or ".",
                          os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    except OSError as exc:
        raise VerifyError("open", "cannot open %r: %s" % (folder, exc)) from exc
    try:
        raw = read_file(root_fd, name, MAX_MANIFEST_BYTES)
        entries = check_manifest(parse_manifest(raw), catalog)
        loaded = []
        for entry in entries:
            path = entry["path"]
            data = read_file(root_fd, path, entry["bytes"])
            require(len(data) == entry["bytes"], "size",
                    "%s: byte count differs from manifest" % path)
            require(hashlib.sha256(data).hexdigest() == entry["sha256"],
                    "sha256", "%s: SHA-256 differs from manifest" % path)
            loaded.append((entry, data))
        return loaded
    finally:
        os.close(root_fd)


# ---------------------------------------------------------------------------
# Witness parsing (canonical decimal, single spaces, LF line endings)
# ---------------------------------------------------------------------------

NUM = rb"(?:0|[1-9][0-9]{0,5})"
PAIR_LINES_RE = re.compile(rb"(?:" + NUM + rb" " + NUM + rb"\n)+")
SET_FILE_RE = re.compile(NUM + rb" " + NUM + rb"\n(?:" + NUM + rb"\n)*")


def parse_graph(data, n, m):
    """Return adjacency bitmask rows of a simple graph on 0..n-1."""
    require(PAIR_LINES_RE.fullmatch(data) is not None, "format",
            "malformed graph file")
    rows = [tuple(int(t) for t in line.split(b" "))
            for line in data[:-1].split(b"\n")]
    require(rows[0] == (n, m), "header", "header differs from manifest")
    adj = [0] * n
    for u, v in rows[1:]:
        require(u < n and v < n, "range", "vertex out of range: %d %d" % (u, v))
        require(u != v, "loop", "self-loop at %d" % u)
        require(u < v, "format", "edge not written as u < v: %d %d" % (u, v))
        require(not adj[u] >> v & 1, "dup-edge", "duplicate edge %d %d" % (u, v))
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    require(len(rows) - 1 == m
            and sum(row.bit_count() for row in adj) == 2 * m,
            "count", "edge count differs from header")
    return adj


def parse_set(data, n, k):
    """Return a strictly increasing list of k integers in 1..n."""
    require(SET_FILE_RE.fullmatch(data) is not None, "format",
            "malformed set file")
    lines = data[:-1].split(b"\n")
    require(tuple(int(t) for t in lines[0].split(b" ")) == (n, k), "header",
            "header differs from manifest")
    values = [int(line) for line in lines[1:]]
    for x in values:
        require(1 <= x <= n, "range", "element %d is outside 1..%d" % (x, n))
    for a, b in zip(values, values[1:]):
        require(a < b, "order", "elements not strictly increasing at %d" % b)
    require(len(values) == k, "count", "element count differs from header")
    return values


# ---------------------------------------------------------------------------
# Problem 585: no two edge-disjoint cycles on the same vertex set
#
# If C1, C2 are such cycles on U, every vertex of U has degree >= 4 in G[U],
# and |U| >= 5.  So it suffices to enumerate those U and settle each G[U]:
# first by a counting bound (hub_bound), otherwise by exhaustive bitmask DFS.
# ---------------------------------------------------------------------------

def four_core(adj, mask):
    """Largest subset of mask inducing minimum degree >= 4 (possibly empty)."""
    changed = True
    while changed:
        changed = False
        for v in bits(mask):
            if (adj[v] & mask).bit_count() < 4:
                mask ^= 1 << v
                changed = True
    return mask


def dense_subsets(adj, chosen, allowed):
    """Yield each U with chosen <= U <= allowed and min degree >= 4 once.

    `allowed` is always its own 4-core, so every search node has a solution.
    """
    free = allowed & ~chosen
    if not free:
        if allowed:
            yield allowed
        return
    bit = free & -free
    smaller = four_core(adj, allowed ^ bit)
    if chosen & ~smaller == 0:
        yield from dense_subsets(adj, chosen, smaller)
    yield from dense_subsets(adj, chosen | bit, allowed)


def hub_bound(adj, subset):
    """Return a hub set D proving G[U] has no suitable pair, or 0.

    Each vertex of U needs 4 edges of C1 + C2.  A vertex v outside D has
    deg_{U-D}(v) neighbours outside D, so it takes at least 4 - deg_{U-D}(v)
    of its edges from D.  D supplies at most 4|D| edge ends, so a larger total
    need is a contradiction.  Any D is sound: try highest-degree prefixes,
    then improve the best one by adding or removing single vertices.
    """
    def excess(hubs):
        rest = subset & ~hubs
        need = sum(max(0, 4 - (adj[w] & rest).bit_count()) for w in bits(rest))
        return need - 4 * hubs.bit_count()

    order = sorted(bits(subset), key=lambda v: -(adj[v] & subset).bit_count())
    hubs = best = 0
    best_excess = excess(0)
    for v in order[:len(order) // 2]:       # need is at most 4|U - D|
        hubs |= 1 << v
        value = excess(hubs)
        if value > 0:
            return hubs
        if value > best_excess:
            best_excess, best = value, hubs
    while True:
        value, hubs = max((excess(best ^ 1 << v), best ^ 1 << v)
                          for v in order)
        if value > 0:
            return hubs
        if value <= best_excess:
            return 0
        best_excess, best = value, hubs


def usable_edges(adj, subset):
    """Drop edges of G[U] that cannot lie in C1 or C2; None if none can exist.

    C1 + C2 is a spanning 4-regular subgraph of G[U].  A vertex with exactly
    4 usable edges therefore uses them all, and a vertex with 4 forced edges
    can use no others.  Iterate to a fixed point.
    """
    rows = {v: adj[v] & subset for v in bits(subset)}
    while True:
        tight = 0
        for v, row in rows.items():
            degree = row.bit_count()
            if degree < 4:
                return None
            if degree == 4:
                tight |= 1 << v
        changed = False
        for v in rows:
            if tight >> v & 1:
                continue
            forced = rows[v] & tight
            count = forced.bit_count()
            if count > 4:
                return None
            if count == 4:
                for w in bits(rows[v] ^ forced):
                    rows[w] ^= 1 << v
                rows[v] = forced
                changed = True
                break
        if not changed:
            return rows


def hamiltonian_cycles(rows, subset, start):
    """Yield every Hamiltonian cycle of rows on subset once, as a list.

    Depth-first path extension from start.  Orientation is fixed by requiring
    second vertex < last vertex.  Every unvisited vertex must keep >= 2
    neighbours among the unvisited vertices, the path end and start.
    """
    start_bit = 1 << start
    path = [start]

    def extend(end, unvisited):
        if not unvisited:
            if rows[end] & start_bit and path[1] < end:
                yield list(path)
            return
        options = rows[end] & unvisited
        if end != start:
            if not rows[start] & unvisited & (-1 << (path[1] + 1)):
                return                      # no way left to close canonically
            # Moving on removes `end` as a neighbour.  A vertex that would
            # drop below 2 has to be visited right now.
            available = unvisited | start_bit | 1 << end
            urgent = 0
            for w in bits(options):
                if (rows[w] & available).bit_count() <= 2:
                    urgent |= 1 << w
            if urgent:
                if urgent & (urgent - 1):
                    return
                options = urgent
        for w in bits(options):
            path.append(w)
            yield from extend(w, unvisited ^ (1 << w))
            path.pop()

    for v in bits(subset):
        if rows[v].bit_count() < 2:
            return
    yield from extend(start, subset ^ start_bit)


def disjoint_pair(adj, subset):
    """Return two edge-disjoint Hamiltonian cycles of G[subset], or None."""
    rows = usable_edges(adj, subset)
    if rows is None:
        return None
    start = min(rows, key=lambda v: (rows[v].bit_count(), v))
    for first in hamiltonian_cycles(rows, subset, start):
        # Of the pair, let `first` own the smallest edge used at start.  The
        # partner then has both of its start edges above first[1].
        higher = rows[start] & (-1 << (first[1] + 1))
        if higher.bit_count() < 3:
            return None                     # first[1] only grows from here
        cycle_edges = dict.fromkeys(rows, 0)
        for a, b in zip(first, first[1:] + first[:1]):
            cycle_edges[a] |= 1 << b
            cycle_edges[b] |= 1 << a
        remaining = {v: rows[v] ^ cycle_edges[v] for v in rows}
        for w in bits(remaining[start] & ~higher):
            remaining[w] ^= 1 << start
        remaining[start] &= higher
        for second in hamiltonian_cycles(remaining, subset, start):
            return first, second
    return None


def verify_585(adj, use_bound=True):
    """Return (vertex sets checked, sets left to DFS); raise on a violation."""
    checked = searched = 0
    core = four_core(adj, (1 << len(adj)) - 1)
    for subset in dense_subsets(adj, 0, core):
        checked += 1
        if (use_bound and subset.bit_count() > DFS_ALWAYS
                and hub_bound(adj, subset)):
            continue
        searched += 1
        pair = disjoint_pair(adj, subset)
        if pair is not None:
            raise VerifyError("585", "edge-disjoint cycles on one vertex set: "
                              "%s and %s" % pair, pair)
    return checked, searched


# ---------------------------------------------------------------------------
# Problem 642: every cycle has strictly more vertices than chords
# ---------------------------------------------------------------------------

def simple_cycles(adj):
    """Yield (cycle, mask) for each simple cycle once.

    Canonical form: the first vertex is the minimum, and second < last.
    """
    path = []

    def extend(end, visited, above):
        for w in bits(adj[end] & above & ~visited):
            path.append(w)
            mask = visited | 1 << w
            if len(path) >= 3 and path[1] < w and adj[w] >> path[0] & 1:
                yield path, mask
            yield from extend(w, mask, above)
            path.pop()

    for start in range(len(adj)):
        path.append(start)
        yield from extend(start, 1 << start, -1 << (start + 1))
        path.pop()


def verify_642(adj):
    """Return the number of cycles checked; raise on a violation."""
    checked = 0
    for cycle, mask in simple_cycles(adj):
        checked += 1
        induced = sum((adj[v] & mask).bit_count() for v in cycle) // 2
        if not induced < 2 * len(cycle):
            raise VerifyError("642", "cycle %s has %d vertices and %d chords"
                              % (cycle, len(cycle), induced - len(cycle)),
                              list(cycle))
    return checked


# ---------------------------------------------------------------------------
# Problem 201: no 4-term arithmetic progression
# ---------------------------------------------------------------------------

def verify_201(values, n):
    """Return the number of differences checked; raise on a violation."""
    m = sum(1 << x for x in values)
    last = (n - 1) // 3
    for d in range(1, last + 1):
        hits = m & (m >> d) & (m >> (2 * d)) & (m >> (3 * d))
        if hits != 0:
            a = (hits & -hits).bit_length() - 1
            ap = [a, a + d, a + 2 * d, a + 3 * d]
            raise VerifyError("201", "4-term progression %s" % ap, ap)
    return last


def verify_witness(problem, data, n, size):
    """Parse and check one witness; return a summary of the work done."""
    if problem == "201":
        return "%d differences" % verify_201(parse_set(data, n, size), n)
    adj = parse_graph(data, n, size)
    if problem == "585":
        return "%d vertex sets, %d of them by DFS" % verify_585(adj)
    require(problem == "642", "schema", "unknown problem %r" % problem)
    return "%d cycles" % verify_642(adj)


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

def complete(n):
    return [(u, v) for v in range(n) for u in range(v)]


def multipartite(*sizes):
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    return [(u, v) for u, v in complete(len(part)) if part[u] != part[v]]


def ring(k):
    return [(i, i + 1) for i in range(k - 1)] + [(0, k - 1)]


def join(n1, edges1, n2, edges2):
    return (edges1 + [(u + n1, v + n1) for u, v in edges2]
            + [(u, v + n1) for u in range(n1) for v in range(n2)])


PETERSEN = (ring(5) + [(i, i + 5) for i in range(5)]
            + [(5, 7), (7, 9), (6, 9), (6, 8), (5, 8)])


def graph_bytes(n, edges):
    return b"%d %d\n" % (n, len(edges)) + b"".join(
        b"%d %d\n" % edge for edge in edges)


def set_bytes(n, values):
    return b"%d %d\n" % (n, len(values)) + b"".join(
        b"%d\n" % x for x in values)


def is_cycle(adj, cycle):
    return (len(cycle) >= 3 and len(set(cycle)) == len(cycle)
            and all(adj[a] >> b & 1
                    for a, b in zip(cycle, cycle[1:] + cycle[:1])))


def certificate_holds(problem, data, n, size, cert):
    """Recheck a reported violation straight from the definition."""
    if problem == "201":
        values = set(parse_set(data, n, size))
        step = cert[1] - cert[0]
        return (len(cert) == 4 and step > 0 and values.issuperset(cert)
                and all(b - a == step for a, b in zip(cert, cert[1:])))
    adj = parse_graph(data, n, size)
    if problem == "585":
        sides = [{frozenset(e) for e in zip(c, c[1:] + c[:1])} for c in cert]
        return (all(is_cycle(adj, c) for c in cert)
                and set(cert[0]) == set(cert[1]) and not sides[0] & sides[1])
    inside = sum(1 for i, u in enumerate(cert) for v in cert[:i]
                 if adj[u] >> v & 1)
    return is_cycle(adj, cert) and inside - len(cert) >= len(cert)


def expect(code, name, action):
    """Require that action raises VerifyError with exactly this code."""
    try:
        action()
    except VerifyError as exc:
        require(exc.code == code, "selftest", "control %r rejected for the "
                "wrong reason: wanted %s, got %s" % (name, code, exc))
        return exc
    raise VerifyError("selftest", "control %r was accepted" % name)


def content_controls():
    """Return (positives, negatives) run on in-memory witness files."""
    def graph(problem, n, edges):
        return problem, graph_bytes(n, edges), n, len(edges)

    def integers(n, values):
        return "201", set_bytes(n, values), n, len(values)

    octahedron = multipartite(2, 2, 2)
    path4 = [(0, 1), (1, 2), (2, 3)]
    clean = [1, 2, 3, 5, 6, 8, 9, 10]
    positives = [
        ("585 K_4", graph("585", 4, complete(4))),
        ("585 Petersen joined to K_2",
         graph("585", 12, join(10, PETERSEN, 2, [(0, 1)]))),
        ("585 disjoint Petersen and K_2",
         graph("585", 12, PETERSEN + [(10, 11)])),
        ("585 K_5 minus an edge", graph("585", 5, complete(5)[1:])),
        ("642 K_{3,3}", graph("642", 6, multipartite(3, 3))),
        ("642 K_{1,2,4}", graph("642", 7, multipartite(1, 2, 4))),
        ("642 wheel on 7 vertices",
         graph("642", 7, join(1, [], 6, ring(6)))),
        ("201 4-AP-free set", integers(10, clean)),
    ]
    violations = [
        ("585 K_5", graph("585", 5, complete(5))),
        ("585 octahedron", graph("585", 6, octahedron)),
        ("585 K_{4,4}", graph("585", 8, multipartite(4, 4))),
        ("642 K_5", graph("642", 5, complete(5))),
        ("642 K_{4,4}", graph("642", 8, multipartite(4, 4))),
        ("642 double wheel", graph("642", 6, octahedron)),
        ("642 chordal K_2 + P_4",
         graph("642", 6, join(2, [(0, 1)], 4, path4))),
        ("642 K_{1,2,16} plus an edge",
         graph("642", 19, multipartite(1, 2, 16) + [(1, 2)])),
        ("201 injected 4-AP", integers(10, sorted(clean + [4]))),
        ("201 widest 4-AP", integers(10, [1, 4, 7, 10])),
    ]
    malformed = [
        ("dup-edge", "duplicate edge",
         graph("585", 4, [(0, 1), (1, 2), (0, 1)])),
        ("loop", "self-loop", graph("642", 4, [(0, 1), (2, 2)])),
        ("range", "vertex out of range", graph("585", 4, [(0, 1), (1, 4)])),
        ("count", "edge count", ("585", b"4 3\n0 1\n1 2\n", 4, 3)),
        ("header", "header mismatch", ("642", b"5 1\n0 1\n", 4, 1)),
        ("format", "non-canonical integer", ("642", b"4 1\n0 01\n", 4, 1)),
        ("order", "unsorted set", integers(10, [1, 3, 2])),
        ("order", "repeated element", integers(10, [1, 2, 2])),
        ("range", "element above N", integers(10, [1, 2, 11])),
        ("range", "element zero", integers(10, [0, 1, 2])),
    ]
    for name, case in positives:
        try:
            verify_witness(*case)
        except VerifyError as exc:
            raise VerifyError("selftest", "positive control %r rejected: %s"
                              % (name, exc)) from exc
    for name, case in violations:
        exc = expect(case[0], name, lambda: verify_witness(*case))
        require(certificate_holds(*case, exc.certificate), "selftest",
                "control %r produced a bad certificate" % name)
    for code, name, case in malformed:
        expect(code, name, lambda: verify_witness(*case))
    # The DFS alone, with the bound off, must also accept Petersen + K_2.
    adj = parse_graph(*positives[1][1][1:])
    checked, searched = verify_585(adj, use_bound=False)
    require(searched == checked > 0, "selftest",
            "DFS-only cross-check did not exercise the DFS")
    return len(positives) + 1, len(violations) + len(malformed)


def bundle_controls():
    """Return (positives, negatives) run on small bundles in a temp folder."""
    files = (
        ("585", "witnesses/a.txt", 4, 6, graph_bytes(4, complete(4))),
        ("642", "witnesses/b.txt", 6, 9, graph_bytes(6, multipartite(3, 3))),
        ("201", "witnesses/c.txt", 5, 4, set_bytes(5, [1, 2, 3, 5])),
    )
    catalog = tuple((p, path, n, size, len(data),
                     hashlib.sha256(data).hexdigest())
                    for p, path, n, size, data in files)

    def manifest_doc():
        entries = []
        for p, path, n, size, nbytes, digest in catalog:
            entry = {"problem": p, "path": path, "bytes": nbytes,
                     "sha256": digest, "n": n, "lower_bound": size}
            if p == "201":
                entry["k"] = size
            else:
                entry.update(m=size, exact_proved=False)
            entries.append(entry)
        return {"wave": WAVE, "problems": list(PROBLEMS),
                "witness_count": len(entries), "witnesses": entries}

    def write(path, data):
        with open(path, "wb") as handle:
            handle.write(data)

    def edit_entry(**changes):
        def mutate(root):
            doc = manifest_doc()
            doc["witnesses"][0].update(changes)
            write(root + "/manifest.json", json.dumps(doc).encode())
        return mutate

    def drop_entry(root):
        doc = manifest_doc()
        doc["witnesses"].pop()
        doc["witness_count"] -= 1
        write(root + "/manifest.json", json.dumps(doc).encode())

    def duplicate_key(root):
        text = json.dumps(manifest_doc())
        write(root + "/manifest.json",
              text.replace("{", '{"wave": "other", ', 1).encode())

    def flip_byte(root):
        write(root + "/witnesses/a.txt",
              files[0][4].replace(b"2 3\n", b"1 3\n"))

    def grow_file(root):
        write(root + "/witnesses/a.txt", files[0][4] + b"\n")

    def link(name):
        def mutate(root):
            os.rename(root + "/" + name, root + "/moved")
            os.symlink(root + "/moved", root + "/" + name)
        return mutate

    negatives = (
        ("sha256", "tampered witness, same length", flip_byte),
        ("size", "tampered witness, extra byte", grow_file),
        ("catalog", "tampered manifest SHA-256", edit_entry(sha256="0" * 64)),
        ("catalog", "tampered manifest byte count", edit_entry(bytes=1)),
        ("catalog", "missing witness entry", drop_entry),
        ("json-dup", "duplicate JSON key", duplicate_key),
        ("path", "path traversal", edit_entry(path="witnesses/../a.txt")),
        ("path", "absolute path", edit_entry(path="/etc/hosts")),
        ("symlink", "symlinked witness", link("witnesses/a.txt")),
        ("symlink", "symlinked witness folder", link("witnesses")),
        ("symlink", "symlinked manifest", link("manifest.json")),
        ("schema", "boolean posing as integer", edit_entry(n=True)),
    )
    with tempfile.TemporaryDirectory(prefix="verify_b_") as top:
        def build(label):
            root = "%s/%s" % (top, label)
            os.makedirs(root + "/witnesses")
            for _, path, _, _, data in files:
                write(root + "/" + path, data)
            write(root + "/manifest.json", json.dumps(manifest_doc()).encode())
            return root + "/manifest.json"

        for entry, data in load_bundle(build("ok"), catalog):
            size = entry["k" if entry["problem"] == "201" else "m"]
            verify_witness(entry["problem"], data, entry["n"], size)
        for index, (code, name, mutate) in enumerate(negatives):
            target = build("bad%d" % index)
            mutate(os.path.dirname(target))
            expect(code, name, lambda: load_bundle(target, catalog))
    return 1, len(negatives)


def source_check():
    """Confirm this file has no assert, float literal or true division."""
    with open(os.path.abspath(__file__), "rb") as handle:
        tree = ast.parse(handle.read())
    nodes = list(ast.walk(tree))
    count = sum(isinstance(node, ast.Assert) for node in nodes)
    require(count == 0, "selftest", "source contains assert statements")
    require(not any(isinstance(node, ast.Div) or
                    (isinstance(node, ast.Constant)
                     and isinstance(node.value, (float, complex)))
                    for node in nodes),
            "selftest", "source contains non-integer arithmetic")
    return count


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2
    began = time.perf_counter_ns()
    try:
        print("source: ast.Assert == %d, integer arithmetic only"
              % source_check())
        pos1, neg1 = content_controls()
        pos2, neg2 = bundle_controls()
        print("self-test: %d positive and %d negative controls passed"
              % (pos1 + pos2, neg1 + neg2))
        loaded = load_bundle(argv[1], CATALOG)
        print("integrity: manifest and %d pinned witnesses match" % len(loaded))
        claims = 0
        for entry, data in loaded:
            size_key = "k" if entry["problem"] == "201" else "m"
            t0 = time.perf_counter_ns()
            try:
                work = verify_witness(entry["problem"], data, entry["n"],
                                      entry[size_key])
            except VerifyError as exc:
                raise VerifyError(exc.code, "%s: %s" % (entry["path"], exc),
                                  exc.certificate) from exc
            claims += entry.get("exact_proved", False)
            print("PASS #%s n=%d %s=%d  (%s, %d ms)"
                  % (entry["problem"], entry["n"], size_key, entry[size_key],
                     work, (time.perf_counter_ns() - t0) // 10**6))
    except VerifyError as exc:
        print("FAIL %s" % exc)
        return 1
    print("note: %d exact_proved flags (upper bounds) are manifest claims, "
          "not checked here" % claims)
    print("ALL PASS: %d lower-bound witnesses verified in %d ms"
          % (len(loaded), (time.perf_counter_ns() - began) // 10**6))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
