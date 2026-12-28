#!/usr/bin/env python3
"""verify_a.py -- Method A verifier for Open Erdos Problems Wave 7 (erdos_1227_w7).

Usage:  python3 -O verify_a.py manifest.json

What a PASS establishes, per witness:
  #614   an explicit n-vertex graph H with m edges and no K_{2,3}, butterfly or C_5 subgraph.
         Its complement has f_ub = n(n-1)/2 - m edges, and every 5 of its vertices induce a
         subgraph of maximum degree >= 3, so f(n, 3) <= f_ub.
  #787   an explicit n-element integer set A in which the largest B with x + y not in A for all
         distinct x, y in B has size exactly alpha, so g(n) <= g_ub = alpha.
  #1109  an explicit A in {1..N} with |A| = K and every a + b (a = b included) squarefree.
These are one-sided bounds; nothing here claims that any of them is optimal.

Method A: adjacency sets, exact branch and bound with a greedy colouring bound, trial division.
Standard library only, integer arithmetic only, and no statement that "python3 -O" strips.
Exit status: 0 iff every witness and every control passes, 1 on any failure, 2 on bad usage.
"""

import copy
import hashlib
import itertools
import json
import os
import posixpath
import re
import stat
import sys
import tempfile
import time

WAVE = "erdos_1227_w7"
PROBLEMS = ["614", "787", "1109"]
MIN_NEGATIVE = 95
MIN_POSITIVE = 25
MAX_FILE_BYTES = 1 << 20
MAX_TOKEN_CHARS = 64

PARAM_KEYS = {
    "614": ("n", "edges", "f_ub"),
    "787": ("n", "alpha", "g_ub"),
    "1109": ("N", "K"),
}
TOP_KEYS = {"wave", "problems", "witness_count", "witnesses"}
COMMON_KEYS = {"file", "bytes", "sha256", "problem"}

CATALOG = (
    ("witnesses/e614_n38_m118.txt", "614", 38, 118, 585),
    ("witnesses/e614_n40_m127.txt", "614", 40, 127, 653),
    ("witnesses/e614_n42_m136.txt", "614", 42, 136, 725),
    ("witnesses/e614_n52_m190.txt", "614", 52, 190, 1136),
    ("witnesses/e614_n54_m198.txt", "614", 54, 198, 1233),
    ("witnesses/e787_n64_a8.txt", "787", 64, 8, 8),
    ("witnesses/e787_n75_a8.txt", "787", 75, 8, 8),
    ("witnesses/e787_n82_a9.txt", "787", 82, 9, 9),
    ("witnesses/e787_n100_a10.txt", "787", 100, 10, 10),
    ("witnesses/e787_n112_a11.txt", "787", 112, 11, 11),
    ("witnesses/e1109_n5000_k83.txt", "1109", 5000, 83),
    ("witnesses/e1109_n10000_k117.txt", "1109", 10000, 117),
    ("witnesses/e1109_n20000_k159.txt", "1109", 20000, 159),
    ("witnesses/e1109_n40000_k222.txt", "1109", 40000, 222),
    ("witnesses/e1109_n60000_k258.txt", "1109", 60000, 258),
)
WITNESS_COUNT = 15

EDGE_RE = re.compile(r"(0|[1-9][0-9]*) (0|[1-9][0-9]*)")
SIGNED_RE = re.compile(r"0|-?[1-9][0-9]*")
UNSIGNED_RE = re.compile(r"0|[1-9][0-9]*")
SHA256_RE = re.compile(r"[0-9a-f]{64}")


class VerificationError(Exception):
    """A rejected input. `code` names the rule that was broken, so controls can check the reason."""

    def __init__(self, code, detail):
        super().__init__("[" + code + "] " + detail)
        self.code = code


# --------------------------------------------------------------------------- witness text


def split_lines(raw):
    """Strict line splitter: UTF-8, one final newline, no blank lines, no edge whitespace."""
    if not raw:
        raise VerificationError("empty", "witness file is empty")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise VerificationError("utf8", "invalid UTF-8 at byte %d" % exc.start) from None
    if not text.endswith("\n"):
        raise VerificationError("newline", "missing trailing newline")
    lines = text[:-1].split("\n")
    for number, line in enumerate(lines, 1):
        if line == "":
            raise VerificationError("blank-line", "line %d is blank" % number)
        if line != line.strip():
            raise VerificationError("whitespace", "line %d has edge whitespace" % number)
    return lines


def parse_tokens(pattern, line, number):
    if len(line) > 2 * MAX_TOKEN_CHARS or pattern.fullmatch(line) is None:
        raise VerificationError("token", "line %d is not canonical: %a" % (number, line[:80]))
    return [int(token) for token in line.split(" ")]


def parse_graph(raw, n, m):
    lines = split_lines(raw)
    head_n, head_m = parse_tokens(EDGE_RE, lines[0], 1)
    if head_n != n:
        raise VerificationError("header-n", "header n = %d, expected %d" % (head_n, n))
    if head_m != m:
        raise VerificationError("header-m", "header m = %d, expected %d" % (head_m, m))
    if len(lines) - 1 != m:
        raise VerificationError("line-count", "%d edge lines, expected %d" % (len(lines) - 1, m))
    edges = []
    for number, line in enumerate(lines[1:], 2):
        u, v = parse_tokens(EDGE_RE, line, number)
        if u >= n or v >= n:
            raise VerificationError("vertex-range", "line %d: vertex not below %d" % (number, n))
        if u == v:
            raise VerificationError("self-loop", "line %d: loop at %d" % (number, u))
        if u > v:
            raise VerificationError("reversed-edge", "line %d: %d > %d" % (number, u, v))
        if edges and (u, v) == edges[-1]:
            raise VerificationError("duplicate", "line %d repeats edge (%d, %d)" % (number, u, v))
        if edges and (u, v) < edges[-1]:
            raise VerificationError("unsorted", "line %d is out of order" % number)
        edges.append((u, v))
    return edges


def parse_integers(raw, pattern, count):
    lines = split_lines(raw)
    values = []
    for number, line in enumerate(lines, 1):
        value = parse_tokens(pattern, line, number)[0]
        if values and value == values[-1]:
            raise VerificationError("duplicate", "line %d repeats %d" % (number, value))
        if values and value < values[-1]:
            raise VerificationError("unsorted", "line %d is out of order" % number)
        values.append(value)
    if len(values) != count:
        raise VerificationError("line-count", "%d values, expected %d" % (len(values), count))
    return values


# --------------------------------------------------------------------------- #614


def check_k23_free(adj):
    for u, v in itertools.combinations(range(len(adj)), 2):
        common = adj[u] & adj[v]
        if len(common) > 2:
            raise VerificationError(
                "k23", "K_{2,3}: %d and %d share %s" % (u, v, sorted(common)[:3]))


def check_butterfly_free(adj):
    """No two triangles meet in exactly one vertex. Returns the number of triangles."""
    incident = [[] for _ in adj]
    triangles = 0
    for a in range(len(adj)):
        for b in sorted(adj[a]):
            if b < a:
                continue
            for c in sorted(adj[a] & adj[b]):
                if c < b:
                    continue
                triangles += 1
                triangle = frozenset((a, b, c))
                for vertex in triangle:
                    incident[vertex].append(triangle)
    for vertex, group in enumerate(incident):
        for first, second in itertools.combinations(group, 2):
            if len(first & second) == 1:
                raise VerificationError("butterfly", "triangles %s and %s share only %d" % (
                    sorted(first), sorted(second), vertex))
    return triangles


def check_c5_free(adj):
    """No edge (u, v) is closed into a 5-cycle by a simple path u - a - b - c - v."""
    for u in range(len(adj)):
        for v in sorted(adj[u]):
            if v < u:
                continue
            for a in adj[u] - {v}:
                for c in adj[v] - {u, a}:
                    middle = (adj[a] & adj[c]) - {u, v, a, c}
                    if middle:
                        raise VerificationError(
                            "c5", "C_5 on %d, %d, %d, %d, %d" % (u, a, min(middle), c, v))


def check_614(raw, n, m, f_ub):
    edges = parse_graph(raw, n, m)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    if sum(len(neighbours) for neighbours in adj) != 2 * m:
        raise VerificationError("degree-sum", "degree sum differs from 2m")
    check_k23_free(adj)
    triangles = check_butterfly_free(adj)
    check_c5_free(adj)
    if f_ub != n * (n - 1) // 2 - m:
        raise VerificationError(
            "f_ub", "f_ub = %d, but n(n-1)/2 - m = %d" % (f_ub, n * (n - 1) // 2 - m))
    return "K_{2,3}-, butterfly- and C_5-free, %d triangles, f_ub = %d" % (triangles, f_ub)


# --------------------------------------------------------------------------- #787


def colour_order(candidates, cadj):
    """Greedy colouring of the induced subgraph.

    Returns vertices grouped by colour and, beside each, its colour number c. The vertices up to
    and including that position use c colours, so no clique among them has more than c members.
    """
    classes = []
    for v in candidates:
        neighbours = cadj[v]
        for members in classes:
            if neighbours.isdisjoint(members):
                members.append(v)
                break
        else:
            classes.append([v])
    order, bounds = [], []
    for colour, members in enumerate(classes, 1):
        order.extend(members)
        bounds.extend([colour] * len(members))
    return order, bounds


def maximum_clique(cadj):
    """Exact maximum clique by branch and bound; returns the vertices of one that is attained."""
    best = []
    clique = []

    def expand(candidates):
        nonlocal best
        if len(clique) > len(best):
            best = list(clique)
        order, bounds = colour_order(candidates, cadj)
        alive = set(candidates)
        for index in range(len(order) - 1, -1, -1):
            if len(clique) + bounds[index] <= len(best):
                return
            v = order[index]
            clique.append(v)
            reachable = alive & cadj[v]
            expand([w for w in candidates if w in reachable])
            clique.pop()
            alive.remove(v)

    expand(sorted(range(len(cadj)), key=lambda v: (-len(cadj[v]), v)))
    return sorted(best)


def exact_alpha(values):
    """alpha(G_A) as the clique number of the complement graph, with an attaining set B_star."""
    members = set(values)
    size = len(values)
    cadj = [
        {j for j in range(size) if j != i and values[i] + values[j] not in members}
        for i in range(size)
    ]
    b_star = [values[i] for i in maximum_clique(cadj)]
    return len(b_star), b_star


def check_787(raw, n, alpha, g_ub):
    values = parse_integers(raw, SIGNED_RE, n)
    if alpha != g_ub:
        raise VerificationError("g_ub", "alpha = %d but g_ub = %d" % (alpha, g_ub))
    found, b_star = exact_alpha(values)
    members = set(values)
    if len(set(b_star)) != found or not members.issuperset(b_star):
        raise VerificationError("b-star", "B_star is not a %d-element subset of A" % found)
    for x, y in itertools.combinations(b_star, 2):
        if x + y in members:
            raise VerificationError("b-star", "%d + %d lies in A" % (x, y))
    if found != alpha:
        raise VerificationError("alpha", "exact alpha = %d, claimed %d" % (found, alpha))
    return "exact alpha = %d = g_ub, attained by %s" % (found, b_star)


# --------------------------------------------------------------------------- #1109


def square_divisor(s):
    """Smallest d >= 2 with d*d dividing s, or 0 if s >= 1 is squarefree. Trial division only."""
    if s % 4 == 0:
        return 2
    if s % 2 == 0:
        s //= 2
    d = 3
    while d * d <= s:
        if s % d == 0:
            if s % (d * d) == 0:
                return d
            s //= d
        d += 2
    return 0


def check_1109(raw, limit, count):
    values = parse_integers(raw, UNSIGNED_RE, count)
    if not values or values[0] < 1 or values[-1] > limit:
        raise VerificationError("range", "elements must lie in [1, %d]" % limit)
    sums = 0
    for i, a in enumerate(values):
        for b in values[i:]:
            sums += 1
            d = square_divisor(a + b)
            if d:
                raise VerificationError(
                    "square-%d" % d, "%d + %d = %d is divisible by %d^2" % (a, b, a + b, d))
    if sums != count * (count + 1) // 2:
        raise VerificationError("sum-count", "checked %d sums" % sums)
    return "all %d sums squarefree" % sums


CHECKERS = {"614": check_614, "787": check_787, "1109": check_1109}


# --------------------------------------------------------------------------- manifest and files


def read_regular_file(path, label):
    """Read a regular file without following a symlink at its last component."""
    try:
        info = os.lstat(path)
        if stat.S_ISLNK(info.st_mode):
            raise VerificationError("symlink", "%s is a symlink" % label)
        if not stat.S_ISREG(info.st_mode):
            raise VerificationError("not-regular", "%s is not a regular file" % label)
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
        with os.fdopen(os.open(path, flags), "rb") as handle:
            opened = os.fstat(handle.fileno())
            if (opened.st_dev, opened.st_ino) != (info.st_dev, info.st_ino):
                raise VerificationError("symlink", "%s changed while being opened" % label)
            raw = handle.read(MAX_FILE_BYTES + 1)
    except FileNotFoundError:
        raise VerificationError("missing-file", "%s does not exist" % label) from None
    except OSError as exc:
        raise VerificationError("io", "%s: %s" % (label, exc.strerror)) from None
    if len(raw) > MAX_FILE_BYTES:
        raise VerificationError("oversize", "%s exceeds %d bytes" % (label, MAX_FILE_BYTES))
    return raw


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError("json-duplicate-key", "duplicate JSON key %a" % key)
        result[key] = value
    return result


def reject_number(token):
    raise VerificationError("json-number", "non-integer JSON number %a" % token[:40])


def parse_manifest(raw):
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise VerificationError("utf8", "manifest: bad UTF-8 at byte %d" % exc.start) from None
    try:
        return json.loads(text, object_pairs_hook=unique_object, parse_float=reject_number,
                          parse_constant=reject_number)
    except (ValueError, RecursionError) as exc:
        raise VerificationError("json", "manifest is not valid JSON: %a" % str(exc)[:120]) from None


def require_keys(obj, expected, label):
    if not isinstance(obj, dict):
        raise VerificationError("type", "%s is not a JSON object" % label)
    missing, extra = sorted(expected - obj.keys()), sorted(obj.keys() - expected)
    if missing:
        raise VerificationError("missing-key", "%s lacks %a" % (label, missing))
    if extra:
        raise VerificationError("extra-key", "%s has unknown %a" % (label, extra))


def require_int(value, label):
    if isinstance(value, bool) or not isinstance(value, int):
        raise VerificationError("type", "%s is not an integer" % label)
    if value < 0:
        raise VerificationError("negative", "%s is negative" % label)
    return value


def require_str(value, label):
    if not isinstance(value, str):
        raise VerificationError("type", "%s is not a string" % label)
    return value


def require_safe_path(path):
    if "\\" in path:
        raise VerificationError("path-backslash", "backslash in %a" % path)
    if path.startswith("/") or re.match(r"[A-Za-z]:", path):
        raise VerificationError("path-absolute", "absolute path %a" % path)
    if ".." in path.split("/"):
        raise VerificationError("path-traversal", "parent reference in %a" % path)
    if path != posixpath.normpath(path) or not path.isprintable():
        raise VerificationError("path-normal", "path is not normalized: %a" % path)


def validate_manifest(doc):
    """Check the manifest against the schema and pinned catalog; return entries in catalog order."""
    require_keys(doc, TOP_KEYS, "manifest")
    if require_str(doc["wave"], "wave") != WAVE:
        raise VerificationError("wave", "wave is %a" % doc["wave"][:40])
    if not isinstance(doc["problems"], list) or doc["problems"] != PROBLEMS:
        raise VerificationError("problems", "problems must be exactly %s" % PROBLEMS)
    if require_int(doc["witness_count"], "witness_count") != WITNESS_COUNT:
        raise VerificationError("count", "witness_count must be %d" % WITNESS_COUNT)
    if not isinstance(doc["witnesses"], list):
        raise VerificationError("type", "witnesses is not a list")

    pinned = {row[0]: row for row in CATALOG}
    entries = {}
    for index, entry in enumerate(doc["witnesses"]):
        label = "witnesses[%d]" % index
        if not isinstance(entry, dict):
            raise VerificationError("type", "%s is not a JSON object" % label)
        if "problem" not in entry:
            raise VerificationError("missing-key", "%s lacks 'problem'" % label)
        problem = require_str(entry["problem"], label + ".problem")
        if problem not in PARAM_KEYS:
            raise VerificationError("catalog", "%s: unknown problem %a" % (label, problem[:40]))
        require_keys(entry, COMMON_KEYS | set(PARAM_KEYS[problem]), label)
        path = require_str(entry["file"], label + ".file")
        require_safe_path(path)
        if path in entries:
            raise VerificationError("duplicate-file", "%a is listed twice" % path)
        for key in ("bytes",) + PARAM_KEYS[problem]:
            require_int(entry[key], label + "." + key)
        if SHA256_RE.fullmatch(require_str(entry["sha256"], label + ".sha256")) is None:
            raise VerificationError("sha256-format", "%s.sha256 is not lowercase hex" % label)
        row = (path, problem) + tuple(entry[key] for key in PARAM_KEYS[problem])
        if pinned.get(path) != row:
            raise VerificationError("catalog", "%a is not a pinned catalog row" % (row,))
        entries[path] = entry
    if len(entries) != WITNESS_COUNT or entries.keys() != pinned.keys():
        raise VerificationError(
            "count", "%d witnesses listed, expected %d" % (len(entries), WITNESS_COUNT))
    return [entries[row[0]] for row in CATALOG]


def load_bundle(manifest_path):
    """Validate the manifest and every file's size and digest; return [(catalog row, raw bytes)]."""
    entries = validate_manifest(parse_manifest(read_regular_file(manifest_path, "manifest")))
    root = os.path.dirname(os.path.abspath(manifest_path))
    folder = os.path.join(root, "witnesses")
    try:
        mode = os.lstat(folder).st_mode
    except OSError:
        raise VerificationError("missing-file", "witnesses directory does not exist") from None
    if stat.S_ISLNK(mode):
        raise VerificationError("symlink", "witnesses directory is a symlink")
    if not stat.S_ISDIR(mode):
        raise VerificationError("not-directory", "witnesses is not a directory")
    bundle = []
    for row, entry in zip(CATALOG, entries):
        raw = read_regular_file(os.path.join(root, *row[0].split("/")), row[0])
        if len(raw) != entry["bytes"]:
            raise VerificationError(
                "bytes", "%s has %d bytes, manifest says %d" % (row[0], len(raw), entry["bytes"]))
        if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
            raise VerificationError("sha256", "%s does not match its digest" % row[0])
        bundle.append((row, raw))
    return bundle


def check_witness(row, raw):
    return CHECKERS[row[1]](raw, *row[2:])


# --------------------------------------------------------------------------- controls


class Controls:
    """Runs controls. A negative control passes only if it is rejected for the expected reason."""

    def __init__(self):
        self.names = set()
        self.passed = {"negative": 0, "positive": 0}
        self.failures = []

    def _record(self, kind, name, problem):
        if name in self.names:
            problem = "control name is not unique"
        self.names.add(name)
        if problem:
            self.failures.append("%s control %r: %s" % (kind, name, problem))
        else:
            self.passed[kind] += 1

    def negative(self, name, code, func, *args):
        problem = "accepted, expected [%s]" % code
        try:
            func(*args)
        except VerificationError as exc:
            problem = "" if exc.code == code else "expected [%s], got %s" % (code, exc)
        except Exception as exc:
            problem = "crashed with %r" % exc
        self._record("negative", name, problem)

    def positive(self, name, func, *args):
        problem = ""
        try:
            func(*args)
        except Exception as exc:
            problem = "rejected: %s" % exc
        self._record("positive", name, problem)


def graph_case(n, edges):
    """Encode a graph with every parameter correct."""
    edges = sorted(tuple(sorted(edge)) for edge in edges)
    text = "".join("%d %d\n" % edge for edge in [(n, len(edges))] + edges)
    return text.encode(), n, len(edges), n * (n - 1) // 2 - len(edges)


def lines_of(values):
    return "".join("%d\n" % value for value in values).encode()


def cycle(*vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def complete(*vertices):
    return list(itertools.combinations(vertices, 2))


def biplane_edges():
    """Incidence graph of the 2-(7,4,2) design (complements of Fano lines), 28 edges."""
    return [((x + shift) % 7, 7 + shift) for shift in range(7) for x in (2, 4, 5, 6)]


def controls_614(run):
    k23 = [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    butterfly = complete(0, 1, 2) + [(0, 3), (0, 4), (3, 4)]
    petersen = (cycle(0, 1, 2, 3, 4) + cycle(5, 7, 9, 6, 8) + [(i, i + 5) for i in range(5)])
    planted = (
        ("K_{2,3}", "k23", 5, k23),
        ("K_{2,3} on the last vertices", "k23", 12, [(u + 7, v + 7) for u, v in k23]),
        ("K_{3,3}", "k23", 6, [(u, v) for u in range(3) for v in range(3, 6)]),
        ("K_5", "k23", 5, complete(*range(5))),
        ("K_5 minus an edge", "k23", 5, complete(*range(5))[1:]),
        ("wheel over C_4", "k23", 5, cycle(0, 1, 2, 3) + [(i, 4) for i in range(4)]),
        ("biplane plus one edge", "k23", 14, biplane_edges() + [(0, 7)]),
        ("butterfly", "butterfly", 5, butterfly),
        ("butterfly centred on the last vertex", "butterfly", 9,
         complete(4, 5, 8) + complete(6, 7, 8)),
        ("two K_4 sharing a vertex", "butterfly", 7, complete(0, 1, 2, 3) + complete(3, 4, 5, 6)),
        ("three triangles at one vertex", "butterfly", 7,
         complete(0, 1, 2) + complete(0, 3, 4) + complete(0, 5, 6)),
        ("wheel over C_5", "butterfly", 6, cycle(0, 1, 2, 3, 4) + [(i, 5) for i in range(5)]),
        ("C_5", "c5", 5, cycle(0, 1, 2, 3, 4)),
        ("C_5 with scrambled labels", "c5", 11, cycle(10, 2, 7, 1, 5)),
        ("C_5 with a chord", "c5", 5, cycle(0, 1, 2, 3, 4) + [(0, 2)]),
        ("Petersen graph", "c5", 10, petersen),
        ("C_5 beside a biplane", "c5", 19, biplane_edges() + cycle(14, 15, 16, 17, 18)),
    )
    for name, code, n, edges in planted:
        run.negative("614 planted " + name, code, check_614, *graph_case(n, edges))

    malformed = (
        ("self-loop", "self-loop", b"4 2\n0 1\n2 2\n"),
        ("reversed edge", "reversed-edge", b"4 2\n0 1\n3 2\n"),
        ("duplicate edge", "duplicate", b"4 2\n0 1\n0 1\n"),
        ("unsorted first endpoint", "unsorted", b"4 2\n1 2\n0 1\n"),
        ("unsorted second endpoint", "unsorted", b"4 2\n0 2\n0 1\n"),
        ("vertex equal to n", "vertex-range", b"4 2\n0 1\n2 4\n"),
        ("vertex far above n", "vertex-range", b"4 2\n0 1\n2 999\n"),
        ("negative vertex", "token", b"4 2\n-1 1\n2 3\n"),
        ("header m too small", "header-m", b"4 1\n0 1\n2 3\n"),
        ("header m too large", "header-m", b"4 3\n0 1\n2 3\n"),
        ("header n wrong", "header-n", b"5 2\n0 1\n2 3\n"),
        ("header with one field", "token", b"4\n0 1\n2 3\n"),
        ("extra edge line", "line-count", b"4 2\n0 1\n1 2\n2 3\n"),
        ("missing edge line", "line-count", b"4 2\n0 1\n"),
        ("blank line in the middle", "blank-line", b"4 2\n0 1\n\n2 3\n"),
        ("blank line at the end", "blank-line", b"4 2\n0 1\n2 3\n\n"),
        ("leading space", "whitespace", b"4 2\n 0 1\n2 3\n"),
        ("trailing space", "whitespace", b"4 2\n0 1 \n2 3\n"),
        ("CRLF line ending", "whitespace", b"4 2\r\n0 1\r\n2 3\r\n"),
        ("double space", "token", b"4 2\n0  1\n2 3\n"),
        ("tab separator", "token", b"4 2\n0\t1\n2 3\n"),
        ("leading zero", "token", b"4 2\n0 01\n2 3\n"),
        ("plus sign", "token", b"4 2\n+0 1\n2 3\n"),
        ("three fields", "token", b"4 2\n0 1 1\n2 3\n"),
        ("comment line", "token", b"4 2\n# x\n2 3\n"),
        ("non-ASCII digit", "token", "4 2\n0 \u0661\n2 3\n".encode()),
        ("non-UTF-8 byte", "utf8", b"4 2\n0 1\n2 3\xff\n"),
        ("no trailing newline", "newline", b"4 2\n0 1\n2 3"),
        ("empty file", "empty", b""),
    )
    for name, code, raw in malformed:
        run.negative("614 " + name, code, check_614, raw, 4, 2, 4)
    run.negative("614 f_ub one too small", "f_ub", check_614, b"4 2\n0 1\n2 3\n", 4, 2, 3)
    run.negative("614 f_ub one too large", "f_ub", check_614, b"4 2\n0 1\n2 3\n", 4, 2, 5)

    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < u ^ bit]
    valid = (
        ("single vertex", 1, []),
        ("empty graph on 6 vertices", 6, []),
        ("single edge", 2, [(0, 1)]),
        ("two disjoint edges", 4, [(0, 1), (2, 3)]),
        ("path on 6 vertices", 6, [(i, i + 1) for i in range(5)]),
        ("star on 9 vertices", 9, [(0, i) for i in range(1, 9)]),
        ("binary tree on 15 vertices", 15, [((i - 1) // 2, i) for i in range(1, 15)]),
        ("K_3", 3, complete(0, 1, 2)),
        ("C_4", 4, cycle(0, 1, 2, 3)),
        ("K_4 minus an edge", 4, complete(0, 1, 2, 3)[1:]),
        ("K_4", 4, complete(0, 1, 2, 3)),
        ("two disjoint K_4", 8, complete(0, 1, 2, 3) + complete(4, 5, 6, 7)),
        ("two triangles joined by an edge", 6, complete(0, 1, 2) + complete(3, 4, 5) + [(2, 3)]),
        ("C_6", 6, cycle(0, 1, 2, 3, 4, 5)),
        ("C_7", 7, cycle(0, 1, 2, 3, 4, 5, 6)),
        ("3-cube", 8, cube),
        ("biplane in K_{7,7} with 28 edges", 14, biplane_edges()),
    )
    for name, n, edges in valid:
        run.positive("614 " + name, check_614, *graph_case(n, edges))


def controls_787(run):
    base = b"-1\n2\n3\n5\n"  # -1+3 = 2 and 2+3 = 5 lie in A, so alpha = 3 via {-1, 2, 5}
    malformed = (
        ("duplicate element", "duplicate", b"-1\n2\n2\n5\n"),
        ("unsorted elements", "unsorted", b"-1\n3\n2\n5\n"),
        ("negatives sorted by magnitude", "unsorted", b"-1\n-2\n3\n5\n"),
        ("one element missing", "line-count", b"-1\n2\n3\n"),
        ("one extra element", "line-count", b"-1\n2\n3\n5\n9\n"),
        ("minus zero", "token", b"-0\n2\n3\n5\n"),
        ("plus sign", "token", b"-1\n2\n+3\n5\n"),
        ("leading zero", "token", b"-1\n2\n3\n05\n"),
        ("negative with leading zero", "token", b"-01\n2\n3\n5\n"),
        ("float token", "token", b"-1\n1.0\n3\n5\n"),
        ("exponent token", "token", b"-1\n2\n3\n1e3\n"),
        ("hexadecimal token", "token", b"-1\n2\n3\n0x5\n"),
        ("underscore token", "token", b"-1\n2\n3\n1_0\n"),
        ("two values on a line", "token", b"-1\n2 3\n5\n9\n"),
        ("bare minus", "token", b"-\n2\n3\n5\n"),
        ("oversized token", "token", b"-1\n2\n3\n" + b"9" * 5000 + b"\n"),
        ("empty file", "empty", b""),
        ("blank line in the middle", "blank-line", b"-1\n2\n\n3\n5\n"),
        ("blank line at the start", "blank-line", b"\n-1\n2\n3\n5\n"),
        ("leading space", "whitespace", b" -1\n2\n3\n5\n"),
        ("trailing space", "whitespace", b"-1\n2\n3 \n5\n"),
        ("non-UTF-8 byte", "utf8", b"-1\n2\n3\n\xfe5\n"),
        ("no trailing newline", "newline", b"-1\n2\n3\n5"),
    )
    for name, code, raw in malformed:
        run.negative("787 " + name, code, check_787, raw, 4, 3, 3)
    run.negative("787 wrong n", "line-count", check_787, base, 5, 3, 3)
    run.negative("787 alpha one too small", "alpha", check_787, base, 4, 2, 2)
    run.negative("787 alpha one too large", "alpha", check_787, base, 4, 4, 4)
    run.negative("787 g_ub below alpha", "g_ub", check_787, base, 4, 3, 2)
    run.negative("787 g_ub above alpha", "g_ub", check_787, base, 4, 3, 4)
    run.negative("787 zero wrongly treated as free", "alpha", check_787, b"0\n7\n", 2, 2, 2)
    run.negative("787 x + x wrongly treated as a conflict", "alpha", check_787, b"1\n2\n", 2, 1, 1)

    valid = (
        ("singleton", [5], 1),
        ("singleton zero", [0], 1),
        ("singleton negative", [-7], 1),
        ("free pair", [1, 2], 2),
        ("pair with zero", [0, 1], 1),
        ("opposite pair without zero", [-(10 ** 12), 10 ** 12], 2),
        ("opposite pair with zero", [-5, 0, 5], 1),
        ("1..3", [1, 2, 3], 2),
        ("mixed signs", [-1, 2, 3, 5], 3),
        ("-3..3", list(range(-3, 4)), 2),
        ("1..8", list(range(1, 9)), 5),
        ("1..9", list(range(1, 10)), 5),
        ("Fibonacci numbers", [1, 2, 3, 5, 8, 13], 4),
        ("powers of two", [1 << i for i in range(10)], 10),
        ("odd numbers", list(range(1, 40, 2)), 20),
    )
    for name, values, alpha in valid:
        run.positive("787 " + name, check_787, lines_of(values), len(values), alpha, alpha)


def controls_1109(run):
    squares = (
        ("even element, 2a divisible by 4", 2, 50, [1, 2]),
        ("mixed residues mod 4", 2, 50, [1, 3]),
        ("a + b divisible by 4 further along", 2, 50, [1, 5, 15]),
        ("a + b divisible by 9", 3, 50, [7, 11]),
        ("2a divisible by 9", 3, 50, [9]),
        ("a + b divisible by 25", 5, 50, [13, 37]),
        ("2a divisible by 25", 5, 50, [25]),
        ("a + b divisible by 49", 7, 100, [11, 87]),
        ("2a divisible by 49", 7, 100, [49]),
        ("a + b divisible by 121", 11, 300, [5, 237]),
        ("a + b divisible by 169", 13, 400, [1, 337]),
        ("a + b divisible by 289", 17, 600, [1, 577]),
        ("2a equal to 2 * 173^2", 173, 60000, [173 ** 2]),
        ("square hidden behind a small prime", 13, 1000, [3 * 13 ** 2]),
        ("conflict only in the last pair", 3, 50, [3, 7, 11]),
    )
    for name, d, limit, values in squares:
        run.negative("1109 " + name, "square-%d" % d, check_1109,
                     lines_of(values), limit, len(values))

    malformed = (
        ("zero element", "range", b"0\n3\n11\n"),
        ("element above N", "range", b"3\n11\n21\n"),
        ("negative element", "token", b"-3\n11\n19\n"),
        ("duplicate element", "duplicate", b"3\n11\n11\n"),
        ("unsorted elements", "unsorted", b"3\n19\n11\n"),
        ("one element missing", "line-count", b"3\n11\n"),
        ("one extra element", "line-count", b"3\n7\n11\n19\n"),
        ("leading zero", "token", b"03\n11\n19\n"),
        ("plus sign", "token", b"3\n+11\n19\n"),
        ("float token", "token", b"3\n11.0\n19\n"),
        ("blank line", "blank-line", b"3\n\n11\n19\n"),
        ("trailing space", "whitespace", b"3\n11 \n19\n"),
        ("carriage return", "whitespace", b"3\r\n11\r\n19\r\n"),
        ("non-UTF-8 byte", "utf8", b"3\n11\n19\x80\n"),
        ("no trailing newline", "newline", b"3\n11\n19"),
        ("empty file", "empty", b""),
    )
    for name, code, raw in malformed:
        run.negative("1109 " + name, code, check_1109, raw, 20, 3)
    run.negative("1109 K one too large", "line-count", check_1109, b"3\n11\n19\n", 20, 4)
    run.negative("1109 N one too small", "range", check_1109, b"3\n11\n19\n", 18, 3)

    valid = (
        ("minimal set, r = 1", 1, [1]),
        ("maximum equal to N, r = 1", 5, [1, 5]),
        ("three elements, r = 1", 40, [1, 5, 29]),
        ("another triple, r = 1", 40, [1, 13, 33]),
        ("triple without 1, r = 1", 40, [5, 29, 37]),
        ("singleton, r = 3", 3, [3]),
        ("pair, r = 3", 10, [3, 7]),
        ("three elements, r = 3", 20, [3, 11, 19]),
    )
    for name, limit, values in valid:
        run.positive("1109 " + name, check_1109, lines_of(values), limit, len(values))


def seal(doc, index, raw):
    """Make an entry's size and digest agree with `raw`."""
    doc["witnesses"][index]["bytes"] = len(raw)
    doc["witnesses"][index]["sha256"] = hashlib.sha256(raw).hexdigest()


def controls_bundle(run, scratch):
    """Manifest and filesystem controls on throwaway bundles that use the real pinned catalog.

    Contents are placeholders: load_bundle() reads sizes and digests, not the mathematics.
    """
    blobs = {row[0]: ("placeholder for %s\n" % row[0]).encode() for row in CATALOG}
    template = {"wave": WAVE, "problems": list(PROBLEMS), "witness_count": WITNESS_COUNT,
                "witnesses": []}
    for index, row in enumerate(CATALOG):
        entry = {"file": row[0], "problem": row[1]}
        entry.update(zip(PARAM_KEYS[row[1]], row[2:]))
        template["witnesses"].append(entry)
        seal(template, index, blobs[row[0]])
    serial = itertools.count()

    def build(edit_doc=None, edit_files=None, manifest_bytes=None):
        root = os.path.join(scratch, "bundle%d" % next(serial))
        os.makedirs(os.path.join(root, "witnesses"))
        for name, raw in blobs.items():
            write_file(os.path.join(root, name), raw)
        doc = copy.deepcopy(template)
        if edit_doc:
            edit_doc(doc)
        raw = json.dumps(doc).encode() if manifest_bytes is None else manifest_bytes
        write_file(os.path.join(root, "manifest.json"), raw)
        if edit_files:
            edit_files(root)
        return os.path.join(root, "manifest.json")

    def write_file(path, raw):
        with open(path, "wb") as handle:
            handle.write(raw)

    def top(key, value):
        return lambda doc: doc.update({key: value})

    def field(index, key, value):
        return lambda doc: doc["witnesses"][index].update({key: value})

    g, s, q = 0, 5, 10  # first #614, #787 and #1109 entries
    first = CATALOG[g][0]
    base_name = posixpath.basename(first)
    good_json = json.dumps(template).encode()

    documents = (
        ("wrong sha256", "sha256", field(g, "sha256", "0" * 64)),
        ("sha256 of another witness", "sha256",
         field(g, "sha256", template["witnesses"][1]["sha256"])),
        ("uppercase sha256", "sha256-format", field(g, "sha256", "A" * 64)),
        ("truncated sha256", "sha256-format", field(g, "sha256", "0" * 63)),
        ("sha256 not a string", "type", field(g, "sha256", 0)),
        ("bytes one too large", "bytes", field(g, "bytes", len(blobs[first]) + 1)),
        ("bytes one too small", "bytes", field(q, "bytes", len(blobs[CATALOG[q][0]]) - 1)),
        ("negative bytes", "negative", field(g, "bytes", -1)),
        ("boolean bytes", "type", field(g, "bytes", True)),
        ("string bytes", "type", field(g, "bytes", str(len(blobs[first])))),
        ("null bytes", "type", field(g, "bytes", None)),
        ("witness dropped", "count", lambda doc: doc["witnesses"].pop()),
        ("witness dropped and count lowered", "count",
         lambda doc: (doc["witnesses"].pop(), doc.update(witness_count=14))),
        ("extra uncatalogued witness", "catalog", lambda doc: doc["witnesses"].append(
            dict(doc["witnesses"][g], file="witnesses/e614_n99_m1.txt"))),
        ("witness listed twice", "duplicate-file",
         lambda doc: doc["witnesses"].append(dict(doc["witnesses"][g]))),
        ("witness replaced by a duplicate", "duplicate-file",
         lambda doc: doc["witnesses"].__setitem__(1, dict(doc["witnesses"][g]))),
        ("parent traversal", "path-traversal", field(g, "file", "witnesses/../" + first)),
        ("escape from the bundle", "path-traversal", field(g, "file", "../" + base_name)),
        ("absolute path", "path-absolute", field(g, "file", "/tmp/" + base_name)),
        ("drive-letter path", "path-absolute", field(g, "file", "C:/" + base_name)),
        ("backslash path", "path-backslash", field(g, "file", "witnesses\\" + base_name)),
        ("dot segment", "path-normal", field(g, "file", "./" + first)),
        ("double slash", "path-normal", field(g, "file", "witnesses//" + base_name)),
        ("NUL in path", "path-normal", field(g, "file", first + "\0")),
        ("empty path", "path-normal", field(g, "file", "")),
        ("path not a string", "type", field(g, "file", 7)),
        ("wrong wave", "wave", top("wave", "erdos_1227_w6")),
        ("wave not a string", "type", top("wave", 7)),
        ("problems reordered", "problems", top("problems", ["787", "614", "1109"])),
        ("problem missing from the list", "problems", top("problems", ["614", "787"])),
        ("problems as integers", "problems", top("problems", [614, 787, 1109])),
        ("witness_count 14", "count", top("witness_count", 14)),
        ("witness_count 16", "count", top("witness_count", 16)),
        ("boolean witness_count", "type", top("witness_count", True)),
        ("witnesses not a list", "type", top("witnesses", {})),
        ("entry not an object", "type", lambda doc: doc["witnesses"].__setitem__(0, "x")),
        ("unknown top-level key", "extra-key", top("note", "x")),
        ("missing top-level key", "missing-key", lambda doc: doc.pop("wave")),
        ("unknown entry key", "extra-key", field(g, "note", "x")),
        ("missing entry key", "missing-key", lambda doc: doc["witnesses"][g].pop("f_ub")),
        ("missing problem key", "missing-key", lambda doc: doc["witnesses"][g].pop("problem")),
        ("unknown problem", "catalog", field(g, "problem", "615")),
        ("614 n changed", "catalog", field(g, "n", 39)),
        ("614 edges changed", "catalog", field(g, "edges", 119)),
        ("614 f_ub changed", "catalog", field(g, "f_ub", 584)),
        ("787 n changed", "catalog", field(s, "n", 65)),
        ("787 alpha changed", "catalog", field(s, "alpha", 7)),
        ("787 g_ub changed", "catalog", field(s, "g_ub", 7)),
        ("787 boolean alpha", "type", field(s, "alpha", True)),
        ("1109 N changed", "catalog", field(q, "N", 4999)),
        ("1109 K changed", "catalog", field(q, "K", 84)),
    )
    for name, code, edit in documents:
        run.negative("manifest " + name, code, lambda e=edit: load_bundle(build(edit_doc=e)))

    count_field = b'"witness_count": 15'
    raw_manifests = (
        ("float witness_count", "json-number",
         good_json.replace(count_field, b'"witness_count": 15.0')),
        ("NaN witness_count", "json-number",
         good_json.replace(count_field, b'"witness_count": NaN')),
        ("duplicate JSON key", "json-duplicate-key",
         good_json.replace(count_field, count_field + b", " + count_field)),
        ("not JSON", "json", b"wave: erdos_1227_w7\n"),
        ("truncated JSON", "json", good_json[:-1]),
        ("trailing data after JSON", "json", good_json + b"{}"),
        ("empty manifest", "json", b""),
        ("top level is a list", "type", b"[" + good_json + b"]"),
        ("non-UTF-8 manifest", "utf8", good_json + b"\xff"),
        ("oversized manifest", "oversize", good_json + b" " * MAX_FILE_BYTES),
    )
    for name, code, raw in raw_manifests:
        run.negative("manifest " + name, code,
                     lambda r=raw: load_bundle(build(manifest_bytes=r)))

    def relink(relative):
        """Move a path aside and leave a symlink to it, so only the link itself is wrong."""
        def edit(root):
            path = os.path.join(root, relative)
            os.rename(path, path + ".real")
            os.symlink(path + ".real", path)
        return edit

    def overwrite(raw):
        return lambda root: write_file(os.path.join(root, first), raw)

    def file_to_directory(root):
        os.unlink(os.path.join(root, first))
        os.mkdir(os.path.join(root, first))

    def folder_to_file(root):
        os.rename(os.path.join(root, "witnesses"), os.path.join(root, "moved"))
        write_file(os.path.join(root, "witnesses"), b"")

    placeholder = blobs[first]
    file_edits = (
        ("symlinked manifest", "symlink", relink("manifest.json")),
        ("symlinked witnesses directory", "symlink", relink("witnesses")),
        ("symlinked witness file", "symlink", relink(first)),
        ("deleted manifest", "missing-file",
         lambda root: os.unlink(os.path.join(root, "manifest.json"))),
        ("deleted witness file", "missing-file",
         lambda root: os.unlink(os.path.join(root, first))),
        ("renamed witnesses directory", "missing-file", lambda root: os.rename(
            os.path.join(root, "witnesses"), os.path.join(root, "moved"))),
        ("witness file is a directory", "not-regular", file_to_directory),
        ("witnesses is a regular file", "not-directory", folder_to_file),
        ("one byte flipped", "sha256", overwrite(b"P" + placeholder[1:])),
        ("one byte appended", "bytes", overwrite(placeholder + b"\n")),
        ("file truncated", "bytes", overwrite(placeholder[:-1])),
    )
    for name, code, edit in file_edits:
        run.negative("filesystem " + name, code, lambda e=edit: load_bundle(build(edit_files=e)))

    def check_resealed(index, raw):
        """Replace one witness, fix its size and digest, leave only the mathematics wrong."""
        path = build(edit_doc=lambda doc: seal(doc, index, raw),
                     edit_files=lambda root: write_file(
                         os.path.join(root, CATALOG[index][0]), raw))
        check_witness(*load_bundle(path)[index])

    dense = b"38 118\n" + b"".join(b"%d %d\n" % e for e in complete(*range(38))[:118])
    run.negative("resealed 614 witness", "k23", check_resealed, g, dense)
    run.negative("resealed 787 witness", "alpha", check_resealed, s, lines_of(range(1, 129, 2)))
    run.negative("resealed 1109 witness", "square-2", check_resealed, q, lines_of(range(1, 84)))

    run.positive("bundle with matching sizes and digests", lambda: load_bundle(build()))
    run.positive("bundle with entries listed in another order", lambda: load_bundle(
        build(edit_doc=lambda doc: doc["witnesses"].reverse())))


def run_controls():
    run = Controls()
    controls_614(run)
    controls_787(run)
    controls_1109(run)
    with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
        controls_bundle(run, scratch)
    return run


# --------------------------------------------------------------------------- entry point


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_a.py manifest.json", file=sys.stderr)
        return 2
    start = time.perf_counter_ns()
    print("verify_a.py (Method A) -- %s" % WAVE)

    run = run_controls()
    for failure in run.failures:
        print("  FAIL %s" % failure)

    verified = 0
    bundle = []
    try:
        bundle = load_bundle(argv[1])
        print("manifest, catalog, byte sizes and SHA-256 digests PASS")
    except VerificationError as exc:
        print("  FAIL manifest: %s" % exc)
    for row, raw in bundle:
        began = time.perf_counter_ns()
        try:
            detail = check_witness(row, raw)
        except VerificationError as exc:
            print("  FAIL #%s %s: %s" % (row[1], row[0], exc))
            continue
        verified += 1
        elapsed = (time.perf_counter_ns() - began) // 1000000
        print("  PASS #%-4s %-33s %5d ms  %s" % (row[1], row[0], elapsed, detail))

    negative, positive = run.passed["negative"], run.passed["positive"]
    failed = len(run.failures)
    print("%d/%d witnesses PASS" % (verified, WITNESS_COUNT))
    print("%d negative controls PASS (at least %d required)" % (negative, MIN_NEGATIVE))
    print("%d positive controls PASS (at least %d required)" % (positive, MIN_POSITIVE))
    print("%d controls FAIL" % failed)
    print("elapsed: %d ms" % ((time.perf_counter_ns() - start) // 1000000))
    accepted = (verified == WITNESS_COUNT and not failed
                and negative >= MIN_NEGATIVE and positive >= MIN_POSITIVE)
    print("RESULT: %s" % ("PASS" if accepted else "FAIL"))
    return 0 if accepted else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
