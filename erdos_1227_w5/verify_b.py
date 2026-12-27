#!/usr/bin/env python3
"""verify_b.py -- Method B verifier for the erdos_1227_w5 packet (15 witnesses).

Usage:  python3 -O verify_b.py manifest.json

Claims checked, in pure integer arithmetic:
  #576   graph on n vertices with m edges and no Q_3 subgraph
         (layered bitmask search: u -> {v1,v2,v3} -> {w12,w13,w23} -> x)
  #813   graph on n vertices with m edges, clique number <= k, and a triangle
         in every 7-vertex subset (bitmask clique recursion with popcount
         pruning, plus forbidden-vertex propagation for triangle-free 7-sets)
  #1206  K-element subset of {1..N} whose cubes form a Sidon set
         (flat list of all pair sums, sorted, consecutive strict comparison)

FORMAT NOTE: this script was written without access to the witness files. The
layouts below were inferred from the manifest's byte counts, not confirmed:
  #576   first line "n m", then one "u v" line per edge
  #813   first line "n m k" or "n m", then one "u v" line per edge
  #1206  first line "N K", then K integers, each pair separated by exactly one
         space or one newline
A single final newline is optional. Anything else is rejected. If a genuine
file fails with code [header] or [syntax], check this assumption first.
"""

import hashlib
import json
import os
import re
import stat
import sys
import tempfile

WAVE = "erdos_1227_w5"
MIN_NEGATIVE = 70
MIN_POSITIVE = 12

# (problem, file, bytes, sha256, params)
CATALOG = (
    (576, "witnesses/e576_n20_e83.txt", 419,
     "210c44ffd1a3898fd0eeb60d641f1f328529f162682f5c9c4bd18f910c7de551",
     (("n", 20), ("m", 83))),
    (576, "witnesses/e576_n24_e109.txt", 571,
     "365178e4d7ecb253f0df33868a5f937dcf714677222a756111c7263750950cff",
     (("n", 24), ("m", 109))),
    (576, "witnesses/e576_n28_e138.txt", 737,
     "189ae36d7fbdf6104350e1f97123e98aecd2b81e62610ec4a6e61a32a3780614",
     (("n", 28), ("m", 138))),
    (576, "witnesses/e576_n32_e168.txt", 913,
     "f41b71b0c8d11fee83ca500933cf3f1c09176783250a9a7a817e84cb00f921d9",
     (("n", 32), ("m", 168))),
    (576, "witnesses/e576_n36_e196.txt", 1075,
     "453c468a10ff992c233228ab29e646a027cf6af75747d9717f51af73e399a9c7",
     (("n", 36), ("m", 196))),
    (813, "witnesses/e813_n28_k6.txt", 1343,
     "5bd0e1793569c272e4a6191982b74d2da4c9fca30b90dfbe91b738ebd31a2be7",
     (("n", 28), ("m", 252), ("k", 6))),
    (813, "witnesses/e813_n35_k7.txt", 2170,
     "f80fa2c5f415de49669af95489568d18508f2c7e245287fb61293a648906a765",
     (("n", 35), ("m", 398), ("k", 7))),
    (813, "witnesses/e813_n39_k8.txt", 2909,
     "de04bddc0d318bf12c4de04b4c626e90ef7636253f25eb3c08c2dc1707f023b2",
     (("n", 39), ("m", 528), ("k", 8))),
    (813, "witnesses/e813_n46_k9.txt", 4103,
     "28267260741ec6e08cf8be7b7514919f1acea55bc2804a238e811556356e75f9",
     (("n", 46), ("m", 736), ("k", 9))),
    (813, "witnesses/e813_n51_k10.txt", 5348,
     "ae11e0075313e3e1865a62bbd5f33471a6d1248fe603e20bdf45ce78df12678a",
     (("n", 51), ("m", 951), ("k", 10))),
    (1206, "witnesses/e1206_n400_k323.txt", 1222,
     "c0cde0f9dc13bbe268b27d37732ebe4d56c4fafbaa994aee253124906827af8a",
     (("N", 400), ("K", 323))),
    (1206, "witnesses/e1206_n500_k395.txt", 1517,
     "b3bcd261382f0dec3e098feff0e13df88d46381146224c1930d9d6b10d019fb6",
     (("N", 500), ("K", 395))),
    (1206, "witnesses/e1206_n750_k580.txt", 2252,
     "d49713a6f99c378973e8833b5583c1e51c5acf9243682a850c95ce6fa6cff256",
     (("N", 750), ("K", 580))),
    (1206, "witnesses/e1206_n1000_k759.txt", 2977,
     "f800dc63c80ccfa2bf360f9be6d01a82fbebb56d3bef185f26d0a7825ebd2fb2",
     (("N", 1000), ("K", 759))),
    (1206, "witnesses/e1206_n1500_k1119.txt", 4841,
     "6481c31f8a2bfb6208613e679774fd034b6933e56e13c13633e2144b1b0b850b",
     (("N", 1500), ("K", 1119))),
)


class VerifyError(Exception):
    """A rejection, tagged with a machine-checkable reason code."""

    def __init__(self, code, message):
        super().__init__("[%s] %s" % (code, message))
        self.code = code


# ---------------------------------------------------------------------------
# Manifest validation
# ---------------------------------------------------------------------------

def is_int(value):
    return type(value) is int  # excludes bool


def _unique_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise VerifyError("json", "duplicate JSON key %r" % key)
        out[key] = value
    return out


def _reject_number(token):
    raise VerifyError("json", "non-integer number %r in manifest" % token)


def check_relpath(rel):
    if type(rel) is not str or not rel:
        raise VerifyError("path", "file must be a non-empty string")
    if "\\" in rel or "\0" in rel or ":" in rel or rel.startswith("/"):
        raise VerifyError("path", "illegal path %r" % rel)
    parts = rel.split("/")
    for part in parts:
        if part in ("", ".", ".."):
            raise VerifyError("path", "illegal path component in %r" % rel)
    return parts


def validate_manifest(raw, wave, catalog):
    """Require raw to be a manifest that matches the pinned catalog exactly."""
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_unique_object,
            parse_float=_reject_number,
            parse_constant=_reject_number,
        )
    except (ValueError, RecursionError) as exc:
        raise VerifyError("json", "unparseable manifest: %s" % exc) from None

    if type(obj) is not dict or set(obj) != {
            "wave", "problems", "witness_count", "witnesses"}:
        raise VerifyError("keys", "wrong top-level manifest structure")
    if type(obj["wave"]) is not str or obj["wave"] != wave:
        raise VerifyError("wave", "wave is not %r" % wave)

    expected_problems = []
    for entry in catalog:
        if entry[0] not in expected_problems:
            expected_problems.append(entry[0])
    problems = obj["problems"]
    if (type(problems) is not list
            or not all(is_int(p) for p in problems)
            or problems != expected_problems):
        raise VerifyError("problems", "problem list differs from catalog")

    count = obj["witness_count"]
    if not is_int(count) or count != len(catalog):
        raise VerifyError("count", "witness_count is not %d" % len(catalog))
    witnesses = obj["witnesses"]
    if type(witnesses) is not list or len(witnesses) != len(catalog):
        raise VerifyError("count", "need exactly %d witnesses" % len(catalog))

    for got, (problem, name, nbytes, sha, params) in zip(witnesses, catalog):
        if type(got) is not dict or set(got) != {
                "problem", "file", "bytes", "sha256", "params"}:
            raise VerifyError("keys", "wrong witness entry structure")
        check_relpath(got["file"])
        if got["file"] != name:
            raise VerifyError("catalog", "expected file %r, got %r"
                              % (name, got["file"]))
        if not is_int(got["problem"]) or got["problem"] != problem:
            raise VerifyError("catalog", "%s: wrong problem id" % name)
        want = dict(params)
        have = got["params"]
        if type(have) is not dict or set(have) != set(want):
            raise VerifyError("params", "%s: wrong parameter names" % name)
        for key in want:
            if not is_int(have[key]) or have[key] != want[key]:
                raise VerifyError("params", "%s: wrong parameter %s"
                                  % (name, key))
        if not is_int(got["bytes"]) or got["bytes"] != nbytes:
            raise VerifyError("bytes-pin", "%s: wrong pinned size" % name)
        if type(got["sha256"]) is not str or got["sha256"] != sha:
            raise VerifyError("sha-pin", "%s: wrong pinned digest" % name)


# ---------------------------------------------------------------------------
# File access
# ---------------------------------------------------------------------------

def read_witness(root, rel, nbytes, sha):
    """Read root/rel, refusing symlinks, escapes, and size/digest mismatch."""
    parts = check_relpath(rel)
    current = root
    for index, part in enumerate(parts):
        current = os.path.join(current, part)
        try:
            info = os.lstat(current)
        except OSError as exc:
            raise VerifyError("missing", "%s: %s" % (rel, exc)) from None
        if stat.S_ISLNK(info.st_mode):
            raise VerifyError("symlink", "%s: symlink in path" % rel)
        if index + 1 < len(parts):
            if not stat.S_ISDIR(info.st_mode):
                raise VerifyError("filetype", "%s: not a directory" % part)
        elif not stat.S_ISREG(info.st_mode):
            raise VerifyError("filetype", "%s: not a regular file" % rel)

    real_root = os.path.realpath(root)
    real_file = os.path.realpath(current)
    try:
        inside = os.path.commonpath([real_root, real_file]) == real_root
    except ValueError:
        inside = False
    if not inside:
        raise VerifyError("path", "%s: outside manifest directory" % rel)

    flags = (os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
             | getattr(os, "O_BINARY", 0))
    try:
        with os.fdopen(os.open(current, flags), "rb") as handle:
            data = handle.read(nbytes + 1)
    except OSError as exc:
        raise VerifyError("missing", "%s: %s" % (rel, exc)) from None
    if len(data) != nbytes:
        raise VerifyError("bytes", "%s: size is not %d" % (rel, nbytes))
    if hashlib.sha256(data).hexdigest() != sha:
        raise VerifyError("sha256", "%s: digest mismatch" % rel)
    return data


# ---------------------------------------------------------------------------
# Strict parsers
# ---------------------------------------------------------------------------

_NUM = r"(?:0|[1-9][0-9]{0,8})"
_EDGE_RE = re.compile("(" + _NUM + ") (" + _NUM + ")")
_SET_RE = re.compile("(?:" + _NUM + "[ \n])*" + _NUM + "\n?")


def _ascii(data):
    try:
        return data.decode("ascii")
    except UnicodeDecodeError:
        raise VerifyError("encoding", "witness is not pure ASCII") from None


def parse_graph(data, headers, n, m):
    lines = _ascii(data).split("\n")
    if len(lines) > 1 and lines[-1] == "":
        lines.pop()
    if lines[0] not in headers:
        raise VerifyError("header", "bad header %r" % lines[0][:80])
    edges = []
    previous = None
    for line in lines[1:]:
        match = _EDGE_RE.fullmatch(line)
        if match is None:
            raise VerifyError("syntax", "bad edge line %r" % line[:80])
        u, v = int(match.group(1)), int(match.group(2))
        if u >= n or v >= n:
            raise VerifyError("range", "edge %d %d outside 0..%d"
                              % (u, v, n - 1))
        if u == v:
            raise VerifyError("loop", "self-loop at %d" % u)
        if u > v:
            raise VerifyError("orient", "edge %d %d is not u < v" % (u, v))
        edge = (u, v)
        if previous is not None:
            if edge == previous:
                raise VerifyError("duplicate", "repeated edge %d %d" % edge)
            if edge < previous:
                raise VerifyError("order", "edge %d %d out of order" % edge)
        edges.append(edge)
        previous = edge
    if len(edges) != m:
        raise VerifyError("count", "found %d edges, need %d"
                          % (len(edges), m))
    return edges


def parse_set(data, limit, size):
    header, _, body = _ascii(data).partition("\n")
    if header != "%d %d" % (limit, size):
        raise VerifyError("header", "bad header %r" % header[:80])
    if _SET_RE.fullmatch(body) is None:
        raise VerifyError("syntax", "malformed element list")
    elements = [int(token) for token in body.split()]
    previous = None
    for a in elements:
        if a < 1 or a > limit:
            raise VerifyError("range", "element %d outside 1..%d"
                              % (a, limit))
        if previous is not None:
            if a == previous:
                raise VerifyError("duplicate", "repeated element %d" % a)
            if a < previous:
                raise VerifyError("order", "element %d out of order" % a)
        previous = a
    if len(elements) != size:
        raise VerifyError("count", "found %d elements, need %d"
                          % (len(elements), size))
    return elements


# ---------------------------------------------------------------------------
# Core algorithms (Method B)
# ---------------------------------------------------------------------------

def adjacency(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def find_q3(n, adj):
    """Return (u, v1, v2, v3, w12, w13, w23, x) spanning a Q_3, or None."""
    for u in range(n):
        nbrs = list(bits(adj[u]))
        d = len(nbrs)
        for i in range(d - 2):
            v1 = nbrs[i]
            for j in range(i + 1, d - 1):
                v2 = nbrs[j]
                common12 = adj[v1] & adj[v2]
                for l in range(j + 1, d):
                    v3 = nbrs[l]
                    used4 = (1 << u) | (1 << v1) | (1 << v2) | (1 << v3)
                    c12 = common12 & ~used4
                    c13 = (adj[v1] & adj[v3]) & ~used4
                    c23 = (adj[v2] & adj[v3]) & ~used4
                    if not (c12 and c13 and c23):
                        continue
                    for w12 in bits(c12):
                        used5 = used4 | (1 << w12)
                        for w13 in bits(c13 & ~used5):
                            used6 = used5 | (1 << w13)
                            top = adj[w12] & adj[w13] & ~used6
                            if not top:
                                continue
                            for w23 in bits(c23 & ~used6):
                                used7 = used6 | (1 << w23)
                                last = top & adj[w23] & ~used7
                                if last:
                                    x = (last & -last).bit_length() - 1
                                    return (u, v1, v2, v3,
                                            w12, w13, w23, x)
    return None


def find_clique(n, adj, size):
    """Return the vertex mask of a clique of the given size, or 0."""

    def extend(picked, cand, need):
        if need == 0:
            return picked
        while cand.bit_count() >= need:
            low = cand & -cand
            cand ^= low
            v = low.bit_length() - 1
            found = extend(picked | low, cand & adj[v], need - 1)
            if found:
                return found
        return 0

    return extend(0, (1 << n) - 1, size)


def find_triangle_free(n, adj, size):
    """Return the mask of a triangle-free vertex set of that size, or 0.

    forb holds every vertex adjacent to both ends of some edge in picked.
    """

    def extend(picked, count, cand, forb):
        if count == size:
            return picked
        while count + cand.bit_count() >= size:
            low = cand & -cand
            cand ^= low
            nv = adj[low.bit_length() - 1]
            new_forb = forb
            for p in bits(nv & picked):
                new_forb |= nv & adj[p]
            found = extend(picked | low, count + 1,
                           cand & ~new_forb, new_forb)
            if found:
                return found
        return 0

    return extend(0, 0, (1 << n) - 1, 0)


def check_576(n, edges):
    adj = adjacency(n, edges)
    cube = find_q3(n, adj)
    if cube is None:
        return
    u, v1, v2, v3, w12, w13, w23, x = cube
    needed = ((u, v1), (u, v2), (u, v3), (v1, w12), (v2, w12), (v1, w13),
              (v3, w13), (v2, w23), (v3, w23), (w12, x), (w13, x), (w23, x))
    if len(set(cube)) != 8 or not all((adj[a] >> b) & 1 for a, b in needed):
        raise VerifyError("internal", "invalid Q_3 certificate %r" % (cube,))
    raise VerifyError("q3", "Q_3 subgraph on vertices %r" % (cube,))


def check_813(n, k, edges):
    adj = adjacency(n, edges)
    clique = find_clique(n, adj, k + 1)
    if clique:
        members = list(bits(clique))
        if len(members) != k + 1 or not all(
                clique & ~adj[v] == 1 << v for v in members):
            raise VerifyError("internal", "invalid clique certificate")
        raise VerifyError("clique", "clique of size %d: %r"
                          % (k + 1, members))
    sparse = find_triangle_free(n, adj, 7)
    if sparse:
        members = list(bits(sparse))
        if len(members) != 7 or any(
                adj[a] & adj[b] & sparse
                for a in members for b in bits(adj[a] & sparse)):
            raise VerifyError("internal", "invalid 7-set certificate")
        raise VerifyError("trianglefree7", "triangle-free 7-set %r" % members)


def check_1206(elements):
    cubes = [a * a * a for a in elements]
    size = len(cubes)
    sums = []
    for i in range(size):
        ci = cubes[i]
        for j in range(i, size):
            sums.append(ci + cubes[j])
    if len(sums) != size * (size + 1) // 2:
        raise VerifyError("internal", "wrong number of pair sums")
    sums.sort()
    for i in range(len(sums) - 1):
        if not sums[i] < sums[i + 1]:
            raise VerifyError("sidon", "repeated cube pair sum %d" % sums[i])


def verify_bytes(problem, params, data):
    if problem == 576:
        n, m = params["n"], params["m"]
        check_576(n, parse_graph(data, ("%d %d" % (n, m),), n, m))
    elif problem == 813:
        n, m, k = params["n"], params["m"], params["k"]
        headers = ("%d %d %d" % (n, m, k), "%d %d" % (n, m))
        check_813(n, k, parse_graph(data, headers, n, m))
    elif problem == 1206:
        check_1206(parse_set(data, params["N"], params["K"]))
    else:
        raise VerifyError("catalog", "unknown problem %r" % (problem,))


def verify_packet(manifest_path, wave, catalog):
    """Return [(file, VerifyError or None)]; raise if the manifest is bad."""
    path = os.path.abspath(manifest_path)
    if os.path.islink(path):
        raise VerifyError("symlink", "manifest is a symlink")
    root = os.path.realpath(os.path.dirname(path))
    try:
        with open(path, "rb") as handle:
            raw = handle.read()
    except OSError as exc:
        raise VerifyError("missing", "cannot read manifest: %s" % exc) from None
    validate_manifest(raw, wave, catalog)
    results = []
    for problem, name, nbytes, sha, params in catalog:
        try:
            data = read_witness(root, name, nbytes, sha)
            verify_bytes(problem, dict(params), data)
            results.append((name, None))
        except VerifyError as exc:
            results.append((name, exc))
    return results


# ---------------------------------------------------------------------------
# Self-test helpers
# ---------------------------------------------------------------------------

class Suite:
    def __init__(self):
        self.names = []
        self.failures = []
        self.negative_run = self.negative_ok = 0
        self.positive_run = self.positive_ok = 0

    def _register(self, name):
        if name in self.names:
            self.failures.append("duplicate control name: " + name)
        self.names.append(name)

    def reject(self, name, code, action):
        """Pass only if action is rejected for the expected reason."""
        self._register(name)
        self.negative_run += 1
        try:
            action()
        except VerifyError as exc:
            if exc.code == code:
                self.negative_ok += 1
            else:
                self.failures.append("%s: expected [%s], got %s"
                                     % (name, code, exc))
        except Exception as exc:
            self.failures.append("%s: unexpected %r" % (name, exc))
        else:
            self.failures.append("%s: wrongly accepted" % name)

    def accept(self, name, action):
        self._register(name)
        self.positive_run += 1
        try:
            action()
        except Exception as exc:
            self.failures.append("%s: wrongly rejected: %r" % (name, exc))
        else:
            self.positive_ok += 1

    def ok(self):
        return (not self.failures
                and self.negative_ok == self.negative_run >= MIN_NEGATIVE
                and self.positive_ok == self.positive_run >= MIN_POSITIVE)


def norm(edges):
    return sorted({(min(u, v), max(u, v)) for u, v in edges})


def relabel(edges, perm):
    return norm((perm[u], perm[v]) for u, v in edges)


def complete(n):
    return [(u, v) for u in range(n) for v in range(u + 1, n)]


def cycle(n):
    return norm((i, (i + 1) % n) for i in range(n))


def hypercube(d):
    return norm((a, a ^ (1 << b)) for a in range(1 << d) for b in range(d))


def multipartite(*sizes):
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    return [(u, v) for u, v in complete(len(part)) if part[u] != part[v]]


def disjoint(*graphs):
    """Edges of the disjoint union of (n, edges) graphs."""
    out, base = [], 0
    for n, edges in graphs:
        out.extend((u + base, v + base) for u, v in edges)
        base += n
    return norm(out)


def petersen():
    out = []
    for i in range(5):
        out += [(i, (i + 1) % 5), (i, i + 5), (5 + i, 5 + (i + 2) % 5)]
    return norm(out)


def render_graph(params, edges):
    lines = [" ".join(str(v) for v in params.values())]
    lines += ["%d %d" % edge for edge in edges]
    return ("\n".join(lines) + "\n").encode("ascii")


def render_set(limit, elements, sep="\n"):
    return ("%d %d\n%s\n" % (limit, len(elements),
                             sep.join(map(str, elements)))).encode("ascii")


def raw_case(problem, params, data):
    return lambda: verify_bytes(problem, params, data)


def q3_case(n, edges):
    params = {"n": n, "m": len(edges)}
    return raw_case(576, params, render_graph(params, edges))


def k3_case(n, k, edges):
    params = {"n": n, "m": len(edges), "k": k}
    return raw_case(813, params, render_graph(params, edges))


def cube_case(limit, elements, sep="\n"):
    return raw_case(1206, {"N": limit, "K": len(elements)},
                    render_set(limit, elements, sep))


def manifest_object(wave, catalog):
    problems = []
    for entry in catalog:
        if entry[0] not in problems:
            problems.append(entry[0])
    return {
        "wave": wave,
        "problems": problems,
        "witness_count": len(catalog),
        "witnesses": [
            {"problem": p, "file": f, "bytes": b, "sha256": s,
             "params": dict(q)}
            for p, f, b, s, q in catalog
        ],
    }


def manifest_bytes(wave, catalog):
    return json.dumps(manifest_object(wave, catalog)).encode("utf-8")


def put(value, *path):
    def mutate(obj):
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = value
    return mutate


def drop(*path):
    def mutate(obj):
        for key in path[:-1]:
            obj = obj[key]
        del obj[path[-1]]
    return mutate


def manifest_case(*mutations):
    def run():
        obj = manifest_object(WAVE, CATALOG)
        for mutate in mutations:
            mutate(obj)
        validate_manifest(json.dumps(obj).encode("utf-8"), WAVE, CATALOG)
    return run


def raw_manifest_case(raw):
    return lambda: validate_manifest(raw, WAVE, CATALOG)


def mini_packet(cube_elements):
    """A small three-witness packet: (catalog, {file: data})."""
    k7 = complete(7)
    p576 = {"n": 7, "m": 21}
    p813 = {"n": 7, "m": 21, "k": 7}
    limit = max(cube_elements)
    p1206 = {"N": limit, "K": len(cube_elements)}
    items = (
        (576, "witnesses/a.txt", p576, render_graph(p576, k7)),
        (813, "witnesses/b.txt", p813, render_graph(p813, k7)),
        (1206, "witnesses/c.txt", p1206, render_set(limit, cube_elements)),
    )
    catalog = tuple(
        (problem, name, len(data), hashlib.sha256(data).hexdigest(),
         tuple(params.items()))
        for problem, name, params, data in items)
    return catalog, {name: data for _, name, _, data in items}


def packet_case(mutate=None, cube_elements=tuple(range(1, 12))):
    """Write a mini packet to a temp dir, mutate it, verify it end to end."""
    def run():
        catalog, files = mini_packet(cube_elements)
        with tempfile.TemporaryDirectory() as base:
            root = os.path.join(base, "packet")
            os.makedirs(os.path.join(root, "witnesses"))
            for name, data in files.items():
                with open(os.path.join(root, *name.split("/")), "wb") as out:
                    out.write(data)
            manifest = os.path.join(root, "manifest.json")
            with open(manifest, "wb") as out:
                out.write(manifest_bytes("mini", catalog))
            if mutate is not None:
                mutate(base, root)
            for _, error in verify_packet(manifest, "mini", catalog):
                if error is not None:
                    raise error
    return run


def edit_file(change):
    def mutate(base, root):
        path = os.path.join(root, "witnesses", "a.txt")
        with open(path, "rb") as handle:
            data = handle.read()
        with open(path, "wb") as handle:
            handle.write(change(data))
    return mutate


def move_away(base, root):
    os.rename(os.path.join(root, "witnesses", "a.txt"),
              os.path.join(base, "moved.txt"))


def replace_with_directory(base, root):
    move_away(base, root)
    os.mkdir(os.path.join(root, "witnesses", "a.txt"))


def replace_dir_with_file(base, root):
    os.rename(os.path.join(root, "witnesses"), os.path.join(base, "moved"))
    with open(os.path.join(root, "witnesses"), "wb") as handle:
        handle.write(b"not a directory\n")


def remove_manifest(base, root):
    os.rename(os.path.join(root, "manifest.json"),
              os.path.join(base, "moved.json"))


def link_in_place(relative, target_outside):
    """Move root/relative elsewhere and leave a symlink to it."""
    def mutate(base, root):
        source = os.path.join(root, *relative.split("/"))
        target = os.path.join(base if target_outside else root, "real_target")
        os.rename(source, target)
        os.symlink(target, source)
    return mutate


# ---------------------------------------------------------------------------
# Self-test controls
# ---------------------------------------------------------------------------

def manifest_controls(s):
    canon = manifest_bytes(WAVE, CATALOG)
    w = "witnesses"

    s.accept("manifest: canonical catalog", raw_manifest_case(canon))

    s.reject("manifest: wrong wave", "wave",
             manifest_case(put("erdos_1227_w4", "wave")))
    s.reject("manifest: problems reordered", "problems",
             manifest_case(put([813, 576, 1206], "problems")))
    s.reject("manifest: problem dropped from list", "problems",
             manifest_case(put([576, 813], "problems")))
    s.reject("manifest: problem id as string in list", "problems",
             manifest_case(put(["576", 813, 1206], "problems")))
    s.reject("manifest: witness_count 14", "count",
             manifest_case(put(14, "witness_count")))
    s.reject("manifest: witness_count string", "count",
             manifest_case(put("15", "witness_count")))
    s.reject("manifest: witness_count boolean", "count",
             manifest_case(put(True, "witness_count")))
    s.reject("manifest: missing witness, count kept", "count",
             manifest_case(drop(w, 14)))
    s.reject("manifest: missing witness, count adjusted", "count",
             manifest_case(drop(w, 14), put(14, "witness_count")))
    s.reject("manifest: extra witness, count kept", "count",
             manifest_case(lambda o: o[w].append(dict(o[w][0]))))
    s.reject("manifest: extra witness, count adjusted", "count",
             manifest_case(lambda o: o[w].append(dict(o[w][0])),
                           put(16, "witness_count")))
    s.reject("manifest: witness duplicated over another", "catalog",
             manifest_case(lambda o: put(dict(o[w][0]), w, 1)(o)))
    s.reject("manifest: witnesses reordered", "catalog",
             manifest_case(lambda o: o[w].reverse()))
    s.reject("manifest: wrong problem id", "catalog",
             manifest_case(put(813, w, 0, "problem")))
    s.reject("manifest: renamed file", "catalog",
             manifest_case(put("witnesses/e576_n20_e84.txt", w, 0, "file")))
    s.reject("manifest: #576 wrong n", "params",
             manifest_case(put(21, w, 0, "params", "n")))
    s.reject("manifest: #576 wrong m", "params",
             manifest_case(put(84, w, 0, "params", "m")))
    s.reject("manifest: #813 wrong k", "params",
             manifest_case(put(7, w, 5, "params", "k")))
    s.reject("manifest: #1206 wrong N", "params",
             manifest_case(put(401, w, 10, "params", "N")))
    s.reject("manifest: #1206 wrong K", "params",
             manifest_case(put(324, w, 10, "params", "K")))
    s.reject("manifest: extra parameter", "params",
             manifest_case(put(1, w, 0, "params", "extra")))
    s.reject("manifest: missing parameter", "params",
             manifest_case(drop(w, 5, "params", "k")))
    s.reject("manifest: parameter as string", "params",
             manifest_case(put("20", w, 0, "params", "n")))
    s.reject("manifest: byte size off by one", "bytes-pin",
             manifest_case(put(420, w, 0, "bytes")))
    s.reject("manifest: byte size as string", "bytes-pin",
             manifest_case(put("419", w, 0, "bytes")))
    sha = CATALOG[0][3]
    s.reject("manifest: sha256 digit changed", "sha-pin",
             manifest_case(put("3" + sha[1:], w, 0, "sha256")))
    s.reject("manifest: sha256 uppercase", "sha-pin",
             manifest_case(put(sha.upper(), w, 0, "sha256")))
    s.reject("manifest: sha256 truncated", "sha-pin",
             manifest_case(put(sha[:-1], w, 0, "sha256")))
    s.reject("manifest: unknown top-level key", "keys",
             manifest_case(put(1, "note")))
    s.reject("manifest: missing top-level key", "keys",
             manifest_case(drop("wave")))
    s.reject("manifest: unknown witness key", "keys",
             manifest_case(put(1, w, 3, "note")))
    s.reject("manifest: missing sha256 key", "keys",
             manifest_case(drop(w, 3, "sha256")))
    s.reject("manifest: witness entry not an object", "keys",
             manifest_case(put([], w, 3)))
    s.reject("manifest: top level is a list", "keys",
             raw_manifest_case(b"[]"))
    s.reject("manifest: truncated JSON", "json",
             raw_manifest_case(canon[:-1]))
    s.reject("manifest: trailing garbage", "json",
             raw_manifest_case(canon + b" x"))
    s.reject("manifest: invalid UTF-8", "json",
             raw_manifest_case(b"\xff" + canon))
    s.reject("manifest: duplicate JSON key", "json", raw_manifest_case(
        canon.replace(b'{"wave"', b'{"wave": "x", "wave"', 1)))
    s.reject("manifest: NaN constant", "json", raw_manifest_case(
        canon.replace(b'"witness_count": 15', b'"witness_count": NaN')))
    s.reject("manifest: float count", "json", raw_manifest_case(
        canon.replace(b'"witness_count": 15', b'"witness_count": 15.0')))

    for label, bad in (
            ("parent traversal", "../e576_n20_e83.txt"),
            ("embedded traversal", "witnesses/../witnesses/e576_n20_e83.txt"),
            ("absolute path", "/etc/hosts"),
            ("backslash traversal", "..\\e576_n20_e83.txt"),
            ("dot component", "./witnesses/e576_n20_e83.txt"),
            ("empty component", "witnesses//e576_n20_e83.txt"),
            ("empty path", "")):
        s.reject("manifest: " + label, "path",
                 manifest_case(put(bad, w, 0, "file")))


def file_controls(s):
    s.accept("packet: intact mini packet end to end", packet_case())

    s.reject("packet: content changed, same length", "sha256",
             packet_case(edit_file(lambda d: b"8" + d[1:])))
    s.reject("packet: byte appended", "bytes",
             packet_case(edit_file(lambda d: d + b"\n")))
    s.reject("packet: byte removed", "bytes",
             packet_case(edit_file(lambda d: d[:-1])))
    s.reject("packet: witness emptied", "bytes",
             packet_case(edit_file(lambda d: b"")))
    s.reject("packet: witness file missing", "missing",
             packet_case(move_away))
    s.reject("packet: directory instead of file", "filetype",
             packet_case(replace_with_directory))
    s.reject("packet: file instead of directory", "filetype",
             packet_case(replace_dir_with_file))
    s.reject("packet: manifest missing", "missing",
             packet_case(remove_manifest))
    s.reject("packet: correct hashes, false cube claim", "sidon",
             packet_case(cube_elements=(1, 9, 10, 12)))
    s.reject("reader: traversal refused directly", "path",
             lambda: read_witness(os.getcwd(), "../x", 0, ""))

    if os.name == "posix":
        s.reject("packet: symlink to file inside root", "symlink",
                 packet_case(link_in_place("witnesses/a.txt", False)))
        s.reject("packet: symlink to file outside root", "symlink",
                 packet_case(link_in_place("witnesses/a.txt", True)))
        s.reject("packet: symlinked witness directory", "symlink",
                 packet_case(link_in_place("witnesses", True)))
        s.reject("packet: symlinked manifest", "symlink",
                 packet_case(link_in_place("manifest.json", False)))


def parser_controls(s):
    g = {"n": 5, "m": 3}
    s.accept("parse #576: small graph",
             raw_case(576, g, b"5 3\n0 1\n0 2\n3 4\n"))
    s.accept("parse #576: no final newline",
             raw_case(576, g, b"5 3\n0 1\n0 2\n3 4"))
    for label, code, data in (
            ("empty file", "header", b""),
            ("wrong n in header", "header", b"6 3\n0 1\n0 2\n3 4\n"),
            ("wrong m in header", "header", b"5 4\n0 1\n0 2\n3 4\n"),
            ("extra header token", "header", b"5 3 1\n0 1\n0 2\n3 4\n"),
            ("leading zero in header", "header", b"05 3\n0 1\n0 2\n3 4\n"),
            ("double space in header", "header", b"5  3\n0 1\n0 2\n3 4\n"),
            ("missing header", "header", b"0 1\n0 2\n3 4\n"),
            ("CRLF line endings", "header", b"5 3\r\n0 1\r\n0 2\r\n3 4\r\n"),
            ("self-loop", "loop", b"5 3\n0 1\n2 2\n3 4\n"),
            ("duplicate edge", "duplicate", b"5 3\n0 1\n0 1\n3 4\n"),
            ("unsorted edges", "order", b"5 3\n0 2\n0 1\n3 4\n"),
            ("reversed endpoints", "orient", b"5 3\n0 1\n2 0\n3 4\n"),
            ("vertex equal to n", "range", b"5 3\n0 1\n0 2\n3 5\n"),
            ("negative vertex", "syntax", b"5 3\n-1 1\n0 2\n3 4\n"),
            ("too few edges", "count", b"5 3\n0 1\n0 2\n"),
            ("too many edges", "count", b"5 3\n0 1\n0 2\n0 3\n3 4\n"),
            ("trailing blank line", "syntax", b"5 3\n0 1\n0 2\n3 4\n\n"),
            ("trailing text", "syntax", b"5 3\n0 1\n0 2\n3 4\nend\n"),
            ("leading zero vertex", "syntax", b"5 3\n0 01\n0 2\n3 4\n"),
            ("tab separator", "syntax", b"5 3\n0\t1\n0 2\n3 4\n"),
            ("three columns", "syntax", b"5 3\n0 1 2\n0 2\n3 4\n"),
            ("trailing space", "syntax", b"5 3\n0 1 \n0 2\n3 4\n"),
            ("trailing NUL", "syntax", b"5 3\n0 1\n0 2\n3 4\n\0"),
            ("non-ASCII digit", "encoding",
             "5 3\n0 1\n0 2\n3 \u0664\n".encode("utf-8"))):
        s.reject("parse #576: " + label, code, raw_case(576, g, data))

    h = {"n": 5, "m": 3, "k": 2}
    s.accept("parse #813: header n m k",
             raw_case(813, h, b"5 3 2\n0 1\n0 2\n3 4\n"))
    s.accept("parse #813: header n m",
             raw_case(813, h, b"5 3\n0 1\n0 2\n3 4\n"))
    for label, code, data in (
            ("wrong k in header", "header", b"5 3 3\n0 1\n0 2\n3 4\n"),
            ("self-loop", "loop", b"5 3 2\n0 0\n0 2\n3 4\n"),
            ("duplicate edge", "duplicate", b"5 3 2\n0 1\n3 4\n3 4\n"),
            ("unsorted edges", "order", b"5 3 2\n0 1\n3 4\n0 2\n"),
            ("out-of-range vertex", "range", b"5 3 2\n0 1\n0 2\n3 9\n"),
            ("too few edges", "count", b"5 3 2\n0 1\n")):
        s.reject("parse #813: " + label, code, raw_case(813, h, data))

    c = {"N": 9, "K": 4}
    for label, code, data in (
            ("wrong N in header", "header", b"8 4\n1\n2\n5\n7\n"),
            ("wrong K in header", "header", b"9 5\n1\n2\n5\n7\n"),
            ("missing header", "header", b"1\n2\n5\n7\n"),
            ("duplicate element", "duplicate", b"9 4\n1\n2\n2\n7\n"),
            ("unsorted elements", "order", b"9 4\n1\n5\n2\n7\n"),
            ("element above N", "range", b"9 4\n1\n2\n5\n10\n"),
            ("element zero", "range", b"9 4\n0\n2\n5\n7\n"),
            ("negative element", "syntax", b"9 4\n-1\n2\n5\n7\n"),
            ("leading zero", "syntax", b"9 4\n1\n02\n5\n7\n"),
            ("plus sign", "syntax", b"9 4\n1\n+2\n5\n7\n"),
            ("too few elements", "count", b"9 4\n1\n2\n5\n"),
            ("too many elements", "count", b"9 4\n1\n2\n5\n7\n8\n"),
            ("double separator", "syntax", b"9 4\n1\n\n2\n5\n7\n"),
            ("trailing text", "syntax", b"9 4\n1\n2\n5\n7\nx"),
            ("empty body", "syntax", b"9 4\n")):
        s.reject("parse #1206: " + label, code, raw_case(1206, c, data))


def q3_controls(s):
    q3 = hypercube(3)
    k44 = multipartite(4, 4)
    matching4 = [(i, i + 4) for i in range(4)]
    matching5 = [(i, i + 5) for i in range(5)]

    def all_deletions():
        for gone in q3:
            q3_case(8, [e for e in q3 if e != gone])()

    s.accept("#576: Q_3 minus any one edge (all 12)", all_deletions)
    s.accept("#576: K_7", q3_case(7, complete(7)))
    s.accept("#576: K_{3,5}", q3_case(8, multipartite(3, 5)))
    s.accept("#576: K_{3,10}", q3_case(13, multipartite(3, 10)))
    s.accept("#576: Petersen graph", q3_case(10, petersen()))
    s.accept("#576: two disjoint K_7",
             q3_case(14, disjoint((7, complete(7)), (7, complete(7)))))
    s.accept("#576: K_{4,4} with one vertex of degree 2",
             q3_case(8, [e for e in k44 if e not in ((0, 4), (0, 5))]))
    s.accept("#576: Wagner graph",
             q3_case(8, norm(cycle(8) + matching4)))

    for label, n, edges in (
            ("Q_3, standard labels", 8, q3),
            ("Q_3, reversed labels", 8, relabel(q3, [6, 7, 4, 5, 3, 1, 2, 0])),
            ("Q_3, shuffled labels", 8, relabel(q3, [3, 6, 0, 5, 7, 2, 4, 1])),
            ("Q_3 scattered in 20 vertices", 20,
             relabel(q3, [19, 2, 17, 4, 11, 6, 13, 8])),
            ("Q_3 with a pendant edge", 9, norm(q3 + [(7, 8)])),
            ("Q_3 beside K_7", 15, disjoint((7, complete(7)), (8, q3))),
            ("K_8", 8, complete(8)),
            ("K_{4,4}", 8, k44),
            ("K_{4,4} minus a perfect matching", 8,
             [e for e in k44 if e not in matching4]),
            ("K_{5,5} minus a perfect matching", 10,
             [e for e in multipartite(5, 5) if e not in matching5]),
            ("K_{2,2,2,2}", 8, multipartite(2, 2, 2, 2)),
            ("Q_4", 16, hypercube(4))):
        s.reject("#576: " + label, "q3", q3_case(n, edges))


def clique_controls(s):
    k3, k4, k5 = (3, complete(3)), (4, complete(4)), (5, complete(5))
    dot = (1, [])

    s.accept("#813: K_7, k=7", k3_case(7, 7, complete(7)))
    s.accept("#813: K_7 minus an edge, k=6",
             k3_case(7, 6, complete(7)[1:]))
    s.accept("#813: C_6, no 7-subsets", k3_case(6, 2, cycle(6)))
    s.accept("#813: triangle plus 4 isolated vertices",
             k3_case(7, 3, complete(3)))
    s.accept("#813: three disjoint triangles",
             k3_case(9, 3, disjoint(k3, k3, k3)))
    s.accept("#813: K_{3,3,3}, k=3", k3_case(9, 3, multipartite(3, 3, 3)))
    s.accept("#813: three disjoint K_5",
             k3_case(15, 5, disjoint(k5, k5, k5)))

    scatter = [11, 0, 7, 3, 9, 2, 5, 10, 1, 8, 4, 6]
    for label, n, k, edges in (
            ("K_7 with k=6", 7, 6, complete(7)),
            ("K_8 with k=7", 8, 7, complete(8)),
            ("K_11 with k=10", 11, 10, complete(11)),
            ("two K_5 with k=4", 10, 4, disjoint(k5, k5)),
            ("K_{3,3,3} with k=2", 9, 2, multipartite(3, 3, 3)),
            ("scattered K_4s with k=3", 12, 3,
             relabel(disjoint(k4, k4, k4), scatter))):
        s.reject("#813 clique: " + label, "clique", k3_case(n, k, edges))

    for label, n, k, edges in (
            ("empty graph on 7 vertices", 7, 2, []),
            ("C_7", 7, 2, cycle(7)),
            ("K_{3,4}", 7, 2, multipartite(3, 4)),
            ("Petersen graph", 10, 2, petersen()),
            ("four disjoint triangles", 12, 3, disjoint(k3, k3, k3, k3)),
            ("K_{4,4,4}", 12, 3, multipartite(4, 4, 4)),
            ("two K_5 plus 3 isolated vertices", 13, 5,
             disjoint(k5, k5, dot, dot, dot)),
            ("K_6 plus 5 isolated vertices", 11, 6, complete(6))):
        s.reject("#813 7-set: " + label, "trianglefree7",
                 k3_case(n, k, edges))


def cube_controls(s):
    s.accept("#1206: {1..11}", cube_case(11, list(range(1, 12))))
    s.accept("#1206: {2..15}", cube_case(15, list(range(2, 16))))
    s.accept("#1206: {1..12} without 9",
             cube_case(12, [a for a in range(1, 13) if a != 9]))
    s.accept("#1206: singleton", cube_case(7, [7]))
    s.accept("#1206: powers of two",
             cube_case(512, [1 << i for i in range(10)]))
    s.accept("#1206: space-separated layout",
             cube_case(11, list(range(1, 12)), " "))

    for label, elements in (
            ("1^3+12^3 = 9^3+10^3", [1, 9, 10, 12]),
            ("2^3+16^3 = 9^3+15^3", [2, 9, 15, 16]),
            ("10^3+27^3 = 19^3+24^3", [10, 19, 24, 27]),
            ("2^3+24^3 = 18^3+20^3", [2, 18, 20, 24]),
            ("2^3+34^3 = 15^3+33^3", [2, 15, 33, 34]),
            ("9^3+34^3 = 16^3+33^3", [9, 16, 33, 34]),
            ("3^3+36^3 = 27^3+30^3", [3, 27, 30, 36]),
            ("17^3+39^3 = 26^3+36^3", [17, 26, 36, 39]),
            ("full interval {1..12}", list(range(1, 13))),
            ("interval {2..20}", list(range(2, 21)))):
        s.reject("#1206: " + label, "sidon",
                 cube_case(max(elements), elements))


def run_self_tests():
    suite = Suite()
    manifest_controls(suite)
    file_controls(suite)
    parser_controls(suite)
    q3_controls(suite)
    clique_controls(suite)
    cube_controls(suite)
    return suite


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def main(argv):
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2

    suite = run_self_tests()
    for failure in suite.failures:
        print("SELF-TEST FAIL  " + failure)

    verified = 0
    try:
        for name, error in verify_packet(argv[1], WAVE, CATALOG):
            if error is None:
                verified += 1
                print("OK    " + name)
            else:
                print("FAIL  %s  %s" % (name, error))
    except VerifyError as exc:
        print("FAIL  manifest  %s" % exc)

    passed = suite.ok() and verified == len(CATALOG)
    print("SUMMARY verify_b: witnesses verified %d/%d | "
          "negative controls passed %d/%d (min %d) | "
          "positive controls passed %d/%d (min %d) | RESULT: %s"
          % (verified, len(CATALOG),
             suite.negative_ok, suite.negative_run, MIN_NEGATIVE,
             suite.positive_ok, suite.positive_run, MIN_POSITIVE,
             "PASS" if passed else "FAIL"))
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
