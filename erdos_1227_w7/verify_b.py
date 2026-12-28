#!/usr/bin/env python3
"""Method B verifier for Open Erdos Problems, Wave 7 (erdos_1227_w7).

Usage: python3 -O verify_b.py manifest.json

  #614   edge lists of graphs with no K_{2,3}, butterfly or C_5 (as subgraphs),
         checked on integer bitmask adjacency rows.
  #787   integer sets A with alpha(G_A) = alpha, where i ~ j iff A[i] + A[j]
         is in A.  Memoized exact inclusion/exclusion branching on bitmasks
         with degree-0/degree-1 reductions directly on G_A.
  #1109  sets A in [1, N] with every a + b (a = b included) squarefree,
         checked by factoring through a smallest-prime-factor sieve.

Standard library only, integer arithmetic only.  Every check raises
VerificationError explicitly, so running under -O changes nothing.  The exit
status is 0 iff all witnesses and all built-in controls pass.
"""

import bisect
import hashlib
import itertools
import json
import math
import os
import re
import stat
import sys
import tempfile
from typing import Any, Callable, Iterator, NamedTuple, Optional

MIN_NEGATIVE = 95
MIN_POSITIVE = 25
MAX_MANIFEST_BYTES = 1 << 20


class VerificationError(Exception):
    """A failed check.  `code` is a stable label that the controls match on."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__("[%s] %s" % (code, message))
        self.code = code


# --------------------------------------------------------------------------
# Pinned catalog
# --------------------------------------------------------------------------

PARAM_KEYS = {
    "614": ("n", "edges", "f_ub"),
    "787": ("n", "alpha", "g_ub"),
    "1109": ("N", "K"),
}
TOP_KEYS = frozenset(("wave", "problems", "witness_count", "witnesses"))
COMMON_KEYS = ("file", "bytes", "sha256", "problem")


class Catalog(NamedTuple):
    wave: str
    problems: tuple
    entries: tuple  # (file, problem, *parameters in PARAM_KEYS order)


PINNED = Catalog(
    wave="erdos_1227_w7",
    problems=("614", "787", "1109"),
    entries=(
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
    ),
)
PINNED_COUNT = 15


# --------------------------------------------------------------------------
# Strict parsing
# --------------------------------------------------------------------------

# Digits are capped so that no token can trigger huge-integer conversion.
NONNEG_RE = re.compile(r"(?:0|[1-9][0-9]{0,17})")
SIGNED_RE = re.compile(r"(?:0|-?[1-9][0-9]{0,17})")
SHA256_RE = re.compile(r"[0-9a-f]{64}")


def split_lines(raw: bytes) -> list:
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("utf8", "witness is not valid UTF-8") from exc
    if not text:
        raise VerificationError("empty", "witness is empty")
    if not text.endswith("\n"):
        raise VerificationError("newline", "missing trailing newline")
    lines = text[:-1].split("\n")
    for number, line in enumerate(lines, 1):
        if not line:
            raise VerificationError("blank", "blank line %d" % number)
    return lines


def parse_int(token: str, pattern: "re.Pattern", where: str) -> int:
    if pattern.fullmatch(token) is None:
        raise VerificationError(
            "token", "%s: non-canonical integer %a" % (where, token[:40]))
    return int(token)


def parse_pair(line: str, where: str) -> tuple:
    fields = line.split(" ")
    if len(fields) != 2:
        raise VerificationError(
            "fields", "%s: expected two integers, one space" % where)
    return (parse_int(fields[0], NONNEG_RE, where),
            parse_int(fields[1], NONNEG_RE, where))


def parse_increasing(raw: bytes, count: int, pattern: "re.Pattern") -> list:
    lines = split_lines(raw)
    if len(lines) != count:
        raise VerificationError(
            "line-count", "%d lines, expected %d" % (len(lines), count))
    values = [parse_int(line, pattern, "line %d" % number)
              for number, line in enumerate(lines, 1)]
    for number in range(1, len(values)):
        if values[number - 1] >= values[number]:
            raise VerificationError(
                "order", "line %d is not strictly increasing" % (number + 1))
    return values


# --------------------------------------------------------------------------
# #614: bitmask adjacency rows
# --------------------------------------------------------------------------

def bits(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def build_masks(n: int, edges: list) -> list:
    mask = [0] * n
    for u, v in edges:
        mask[u] |= 1 << v
        mask[v] |= 1 << u
    return mask


def find_k23(mask: list) -> Optional[tuple]:
    """Two vertices with at least three common neighbours."""
    n = len(mask)
    for u in range(n):
        for v in range(u + 1, n):
            if (mask[u] & mask[v]).bit_count() > 2:
                return (u, v)
    return None


def find_butterfly(mask: list) -> Optional[tuple]:
    """A centre v whose neighbourhood induces two disjoint edges xy, zw."""
    for v, nb in enumerate(mask):
        for x in bits(nb):
            ex = mask[x] & nb & ~((1 << (x + 1)) - 1)
            for y in bits(ex):
                rem = nb & ~((1 << x) | (1 << y))
                for z in bits(rem):
                    hit = mask[z] & rem
                    if hit:
                        return (v, x, y, z, next(bits(hit)))
    return None


def find_c5(mask: list) -> Optional[tuple]:
    """An edge uv closed into a 5-cycle by a path u-a-b-c-v."""
    for u, row in enumerate(mask):
        for v in bits(row & ~((1 << (u + 1)) - 1)):
            uv = (1 << u) | (1 << v)
            for a in bits(row & ~(1 << v)):
                uva = uv | (1 << a)
                for c in bits(mask[v] & ~((1 << u) | (1 << a))):
                    hit = mask[a] & mask[c] & ~(uva | (1 << c))
                    if hit:
                        return (u, a, next(bits(hit)), c, v)
    return None


def verify_614(raw: bytes, n: int, edges: int, f_ub: int) -> str:
    lines = split_lines(raw)
    header = parse_pair(lines[0], "header")
    if header != (n, edges):
        raise VerificationError(
            "header", "header %r, expected %r" % (header, (n, edges)))
    if len(lines) != edges + 1:
        raise VerificationError(
            "line-count", "%d edge lines, expected %d" % (len(lines) - 1, edges))
    edge_list = []
    previous = (-1, -1)
    for number, line in enumerate(lines[1:], 2):
        u, v = parse_pair(line, "line %d" % number)
        if u >= v:
            raise VerificationError(
                "orientation", "line %d: need u < v, got %d %d" % (number, u, v))
        if v >= n:
            raise VerificationError(
                "range", "line %d: vertex %d >= n = %d" % (number, v, n))
        if (u, v) <= previous:
            raise VerificationError(
                "order", "line %d: edges not strictly sorted" % number)
        previous = (u, v)
        edge_list.append(previous)

    mask = build_masks(n, edge_list)
    if sum(row.bit_count() for row in mask) != 2 * edges:
        raise VerificationError("degree-sum", "degree sum is not 2m")
    for code, finder in (("k23", find_k23), ("butterfly", find_butterfly),
                         ("c5", find_c5)):
        found = finder(mask)
        if found is not None:
            raise VerificationError(
                code, "forbidden subgraph at vertices %r" % (found,))
    computed = n * (n - 1) // 2 - edges
    if f_ub != computed:
        raise VerificationError(
            "f_ub", "claimed f_ub %d, computed %d" % (f_ub, computed))
    return "n=%d m=%d f_ub=%d" % (n, edges, f_ub)


# --------------------------------------------------------------------------
# #787: exact independence number, memoized inclusion/exclusion with reductions
# --------------------------------------------------------------------------

def sorted_contains(values: list, target: int) -> bool:
    index = bisect.bisect_left(values, target)
    return index < len(values) and values[index] == target


def build_sum_graph(values: list) -> list:
    n = len(values)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if sorted_contains(values, values[i] + values[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def max_independent_set(adj: list) -> tuple:
    """Return (alpha, bitmask of an independent set of that size).

    Uses memoized exact inclusion/exclusion branching with degree-0/degree-1
    reductions on G_A (no greedy coloring or clique-partition bound).
    """
    n = len(adj)
    memo: dict[int, tuple[int, int]] = {}

    def solve(mask: int) -> tuple[int, int]:
        if mask == 0:
            return 0, 0
        cached = memo.get(mask)
        if cached is not None:
            return cached

        # Iteratively take forced vertices (degree 0 or degree 1 inside mask).
        forced_mask = 0
        forced_cnt = 0
        cur = mask
        while cur:
            # Find minimum-degree and maximum-degree vertices in cur.
            best_v = -1
            best_deg = -1
            min_v = -1
            min_deg = n + 1
            rem = cur
            while rem:
                low = rem & -rem
                v = low.bit_length() - 1
                rem ^= low
                d = (adj[v] & cur).bit_count()
                if d < min_deg:
                    min_deg = d
                    min_v = v
                    if d == 0:
                        break
                if d > best_deg:
                    best_deg = d
                    best_v = v
            if min_deg <= 1:
                forced_mask |= 1 << min_v
                forced_cnt += 1
                cur &= ~((1 << min_v) | adj[min_v])
                continue
            break

        if cur == 0:
            res = (forced_cnt, forced_mask)
            memo[mask] = res
            return res

        cached_cur = memo.get(cur)
        if cached_cur is not None:
            res = (forced_cnt + cached_cur[0], forced_mask | cached_cur[1])
            memo[mask] = res
            return res

        # Branch on maximum-degree vertex best_v: either exclude or include it.
        v_bit = 1 << best_v
        sz_inc, m_inc = solve(cur & ~(v_bit | adj[best_v]))
        sz_inc += 1
        m_inc |= v_bit
        sz_exc, m_exc = solve(cur & ~v_bit)
        if sz_inc >= sz_exc:
            sub = (sz_inc, m_inc)
        else:
            sub = (sz_exc, m_exc)
        memo[cur] = sub
        res = (forced_cnt + sub[0], forced_mask | sub[1])
        memo[mask] = res
        return res

    return solve((1 << n) - 1)


def check_independent(values: list, adj: list, chosen: int, size: int) -> None:
    if chosen >> len(values) or chosen.bit_count() != size:
        raise VerificationError("certificate", "independent set has wrong size")
    members = list(bits(chosen))
    for i, j in itertools.combinations(members, 2):
        if (adj[i] >> j) & 1 or sorted_contains(values, values[i] + values[j]):
            raise VerificationError(
                "certificate", "%d + %d is in A" % (values[i], values[j]))


def verify_787(raw: bytes, n: int, alpha: int, g_ub: int) -> str:
    values = parse_increasing(raw, n, SIGNED_RE)
    adj = build_sum_graph(values)
    size, chosen = max_independent_set(adj)
    check_independent(values, adj, chosen, size)
    if size != alpha:
        raise VerificationError(
            "alpha", "claimed alpha %d, computed %d" % (alpha, size))
    if size != g_ub:
        raise VerificationError(
            "g_ub", "claimed g_ub %d, computed alpha %d" % (g_ub, size))
    return "n=%d alpha=%d g_ub=%d" % (n, alpha, g_ub)


# --------------------------------------------------------------------------
# #1109: smallest-prime-factor sieve
# --------------------------------------------------------------------------

def build_spf(limit: int) -> list:
    """spf[m] is the smallest prime factor of m, for 2 <= m <= limit."""
    spf = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if spf[multiple] == multiple:
                    spf[multiple] = p
    return spf


def repeated_prime(value: int, spf: list) -> int:
    """Smallest prime whose square divides value, or 0 if squarefree."""
    previous = 0
    while value > 1:
        p = spf[value]
        if p == previous:
            return p
        previous = p
        value //= p
    return 0


def verify_1109(raw: bytes, N: int, K: int) -> str:
    values = parse_increasing(raw, K, NONNEG_RE)
    if len(values) != K or values[0] < 1 or values[-1] > N:
        raise VerificationError("range", "elements must lie in [1, %d]" % N)
    spf = build_spf(2 * N)
    for i, a in enumerate(values):
        for b in values[i:]:
            p = repeated_prime(a + b, spf)
            if p:
                raise VerificationError(
                    "square", "%d + %d is divisible by %d^2" % (a, b, p))
    return "N=%d K=%d sums=%d" % (N, K, K * (K + 1) // 2)


VERIFIERS = {"614": verify_614, "787": verify_787, "1109": verify_1109}


# --------------------------------------------------------------------------
# Manifest and filesystem
# --------------------------------------------------------------------------

def unique_object(pairs: list) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError("json", "duplicate JSON key %a" % key)
        result[key] = value
    return result


def reject_number(token: str) -> None:
    raise VerificationError("json", "non-integer JSON number %a" % token[:40])


def require_keys(obj: Any, expected: Any, where: str) -> None:
    if type(obj) is not dict:
        raise VerificationError("type", "%s must be an object" % where)
    missing = sorted(set(expected) - set(obj))
    extra = sorted(set(obj) - set(expected))
    if missing or extra:
        raise VerificationError(
            "keys", "%s: missing %a, unexpected %a" % (where, missing, extra))


def require_int(value: Any, where: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise VerificationError("type", "%s must be an integer" % where)
    if value < 0:
        raise VerificationError("type", "%s must be non-negative" % where)
    return value


def require_str(value: Any, where: str) -> str:
    if not isinstance(value, str):
        raise VerificationError("type", "%s must be a string" % where)
    return value


def require_safe_path(path: str) -> None:
    parts = path.split("/")
    if ("\\" in path or "\0" in path or path.startswith("/")
            or os.path.isabs(path)
            or any(part in ("", ".", "..") for part in parts)):
        raise VerificationError("path", "unsafe or non-normalized path %a" % path)
    if len(parts) != 2 or parts[0] != "witnesses":
        raise VerificationError("path", "%a is not witnesses/<name>" % path)


def validate_manifest(raw: bytes, catalog: Catalog) -> list:
    """Check the manifest against the catalog; return entries in its order."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("utf8", "manifest is not valid UTF-8") from exc
    try:
        data = json.loads(text, object_pairs_hook=unique_object,
                          parse_float=reject_number,
                          parse_constant=reject_number)
    except (ValueError, RecursionError) as exc:
        raise VerificationError("json", "manifest is not valid JSON") from exc

    require_keys(data, TOP_KEYS, "manifest")
    if require_str(data["wave"], "wave") != catalog.wave:
        raise VerificationError("wave", "wrong wave %a" % data["wave"])
    if (type(data["problems"]) is not list
            or data["problems"] != list(catalog.problems)):
        raise VerificationError("problems", "wrong problems list")
    count = require_int(data["witness_count"], "witness_count")
    entries = data["witnesses"]
    if type(entries) is not list:
        raise VerificationError("type", "witnesses must be a list")
    if count != len(catalog.entries) or len(entries) != count:
        raise VerificationError(
            "count", "witness_count %d with %d entries, expected %d"
            % (count, len(entries), len(catalog.entries)))

    pinned = {entry[0]: entry for entry in catalog.entries}
    seen = set()
    for index, entry in enumerate(entries):
        where = "witnesses[%d]" % index
        if type(entry) is not dict:
            raise VerificationError("type", "%s must be an object" % where)
        if "problem" not in entry:
            raise VerificationError("keys", "%s: missing 'problem'" % where)
        problem = require_str(entry["problem"], where + ".problem")
        if problem not in PARAM_KEYS:
            raise VerificationError(
                "catalog", "%s: unknown problem %a" % (where, problem))
        names = PARAM_KEYS[problem]
        require_keys(entry, COMMON_KEYS + names, where)
        path = require_str(entry["file"], where + ".file")
        require_safe_path(path)
        for name in ("bytes",) + names:
            require_int(entry[name], "%s.%s" % (where, name))
        digest = require_str(entry["sha256"], where + ".sha256")
        if SHA256_RE.fullmatch(digest) is None:
            raise VerificationError(
                "digest", "%s: sha256 is not 64 lowercase hex digits" % where)
        if path in seen:
            raise VerificationError("duplicate", "%a is listed twice" % path)
        seen.add(path)
        claimed = (path, problem) + tuple(entry[name] for name in names)
        if pinned.get(path) != claimed:
            raise VerificationError(
                "catalog", "%s does not match the pinned catalog" % where)
    if seen != set(pinned):
        raise VerificationError("catalog", "pinned witnesses are missing")
    return entries


def lstat_checked(path: str, directory: bool) -> os.stat_result:
    try:
        info = os.lstat(path)
    except (OSError, ValueError) as exc:
        raise VerificationError("missing", "cannot stat %a" % path) from exc
    if stat.S_ISLNK(info.st_mode):
        raise VerificationError("symlink", "%a is a symlink" % path)
    wanted = stat.S_ISDIR if directory else stat.S_ISREG
    if not wanted(info.st_mode):
        raise VerificationError("filetype", "%a has the wrong file type" % path)
    return info


def read_regular(path: str, limit: int) -> bytes:
    """Read at most limit + 1 bytes from a regular, non-symlink file."""
    before = lstat_checked(path, directory=False)
    flags = (os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
             | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_BINARY", 0))
    try:
        with os.fdopen(os.open(path, flags), "rb") as handle:
            if not os.path.samestat(before, os.fstat(handle.fileno())):
                raise VerificationError("filetype", "%a was replaced" % path)
            return handle.read(limit + 1)
    except OSError as exc:
        raise VerificationError("missing", "cannot read %a" % path) from exc


def load_manifest(manifest_path: str, catalog: Catalog) -> list:
    raw = read_regular(manifest_path, MAX_MANIFEST_BYTES)
    if len(raw) > MAX_MANIFEST_BYTES:
        raise VerificationError("json", "manifest is too large")
    return validate_manifest(raw, catalog)


MAX_WITNESS_BYTES = 16 * 1024 * 1024


def verify_entry(root: str, entry: dict) -> str:
    if entry["bytes"] > MAX_WITNESS_BYTES:
        raise VerificationError(
            "bytes", "declared byte size %d exceeds maximum %d" % (
                entry["bytes"], MAX_WITNESS_BYTES))
    folder, name = entry["file"].split("/")
    directory = os.path.join(root, folder)
    lstat_checked(directory, directory=True)
    raw = read_regular(os.path.join(directory, name), entry["bytes"])
    if len(raw) != entry["bytes"]:
        raise VerificationError(
            "bytes", "file size is not the declared %d bytes" % entry["bytes"])
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        raise VerificationError("sha256", "SHA-256 mismatch")
    problem = entry["problem"]
    return VERIFIERS[problem](
        raw, *(entry[name] for name in PARAM_KEYS[problem]))


def verify_packet(manifest_path: str, catalog: Catalog) -> int:
    """Verify everything, raising on the first failure (used by controls)."""
    entries = load_manifest(manifest_path, catalog)
    root = os.path.dirname(manifest_path)
    for entry in entries:
        verify_entry(root, entry)
    return len(entries)


# --------------------------------------------------------------------------
# Self-test harness
# --------------------------------------------------------------------------

class Suite:
    """Runs controls.  A negative control passes only on its expected code."""

    def __init__(self) -> None:
        self.names = set()
        self.total = {"negative": 0, "positive": 0}
        self.passed = {"negative": 0, "positive": 0}
        self.failures = []

    def _record(self, kind: str, name: str, problem: str) -> None:
        if (kind, name) in self.names:
            problem = "duplicate control name"
        self.names.add((kind, name))
        self.total[kind] += 1
        if problem:
            self.failures.append("%s control %s: %s" % (kind, name, problem))
        else:
            self.passed[kind] += 1

    def negative(self, name: str, code: str, run: Callable, *args: Any) -> None:
        try:
            run(*args)
            problem = "accepted, expected [%s]" % code
        except VerificationError as exc:
            problem = "" if exc.code == code else "expected [%s], got %s" % (code, exc)
        except Exception as exc:
            problem = "unexpected %s: %a" % (type(exc).__name__, str(exc))
        self._record("negative", name, problem)

    def positive(self, name: str, run: Callable, *args: Any) -> None:
        try:
            run(*args)
            problem = ""
        except Exception as exc:
            problem = "unexpected %s: %a" % (type(exc).__name__, str(exc))
        self._record("positive", name, problem)

    def ok(self) -> bool:
        return (not self.failures
                and self.passed == self.total
                and self.total["negative"] >= MIN_NEGATIVE
                and self.total["positive"] >= MIN_POSITIVE)


def graph_bytes(n: int, edges: Any) -> bytes:
    ordered = sorted({(min(e), max(e)) for e in edges})
    lines = ["%d %d" % (n, len(ordered))] + ["%d %d" % e for e in ordered]
    return ("\n".join(lines) + "\n").encode()


def list_bytes(values: Any) -> bytes:
    return "".join("%d\n" % value for value in values).encode()


def check_graph(n: int, edges: Any) -> None:
    m = len({(min(e), max(e)) for e in edges})
    verify_614(graph_bytes(n, edges), n, m, n * (n - 1) // 2 - m)


def check_alpha(values: Any, alpha: int) -> None:
    values = list(values)
    verify_787(list_bytes(values), len(values), alpha, alpha)


def check_squarefree(values: Any, N: int) -> None:
    values = list(values)
    verify_1109(list_bytes(values), N, len(values))


def cycle(*vertices: int) -> list:
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def complete(*vertices: int) -> list:
    return list(itertools.combinations(vertices, 2))


def bipartite(left: Any, right: Any) -> list:
    return list(itertools.product(left, right))


# Complement of the Fano incidence structure: a (7, 4, 2) biplane.
FANO = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
BIPLANE = [(p, 7 + b) for b in range(7) for p in range(7) if p not in FANO[b]]
HEAWOOD = [(p, 7 + b) for b in range(7) for p in range(7) if p in FANO[b]]
CUBE = [(i, i ^ (1 << k)) for i in range(8) for k in range(3) if i < i ^ (1 << k)]
PETERSEN = (cycle(0, 1, 2, 3, 4) + cycle(5, 7, 9, 6, 8)
            + [(i, i + 5) for i in range(5)])
PRISM = cycle(0, 1, 2) + cycle(3, 4, 5) + [(0, 3), (1, 4), (2, 5)]


def controls_614(suite: Suite) -> None:
    for name, n, edges in (
            ("single vertex", 1, []),
            ("empty graph on 6", 6, []),
            ("single edge", 2, [(0, 1)]),
            ("triangle", 3, complete(0, 1, 2)),
            ("C_4", 4, cycle(0, 1, 2, 3)),
            ("K_4 minus an edge", 4, complete(0, 1, 2, 3)[1:]),
            ("K_4", 4, complete(0, 1, 2, 3)),
            ("C_6", 6, cycle(0, 1, 2, 3, 4, 5)),
            ("C_7", 7, cycle(0, 1, 2, 3, 4, 5, 6)),
            ("path on 9", 9, [(i, i + 1) for i in range(8)]),
            ("star K_{1,8}", 9, [(4, i) for i in range(9) if i != 4]),
            ("three disjoint K_4", 12, complete(0, 1, 2, 3)
             + complete(4, 5, 6, 7) + complete(8, 9, 10, 11)),
            ("two triangles joined by an edge", 6,
             complete(0, 1, 2) + complete(3, 4, 5) + [(2, 3)]),
            ("cube Q_3", 8, CUBE),
            ("Heawood graph", 14, HEAWOOD),
            ("28-edge biplane graph", 14, BIPLANE)):
        suite.positive("614 " + name, check_graph, n, edges)

    for name, code, n, edges in (
            ("K_{2,3} hubs first", "k23", 5, bipartite((0, 1), (2, 3, 4))),
            ("K_{2,3} hubs last", "k23", 5, bipartite((3, 4), (0, 1, 2))),
            ("K_{2,3} hubs split", "k23", 5, bipartite((0, 4), (1, 2, 3))),
            ("K_{2,3} on the top labels of 40", "k23", 40,
             bipartite((36, 38), (35, 37, 39))),
            ("book of three triangles", "k23", 5,
             bipartite((0, 1), (2, 3, 4)) + [(0, 1)]),
            ("K_5", "k23", 5, complete(0, 1, 2, 3, 4)),
            ("K_{3,3} minus an edge", "k23", 6,
             bipartite((0, 1, 2), (3, 4, 5))[1:]),
            ("octahedron", "k23", 6,
             [e for e in complete(0, 1, 2, 3, 4, 5) if sum(e) != 5]),
            ("biplane plus an incidence", "k23", 14, BIPLANE + [HEAWOOD[0]]),
            ("butterfly centre 0", "butterfly", 5,
             complete(0, 1, 2) + complete(0, 3, 4)),
            ("butterfly centre 2", "butterfly", 5,
             complete(0, 1, 2) + complete(2, 3, 4)),
            ("butterfly centre 4", "butterfly", 5,
             complete(0, 2, 4) + complete(1, 3, 4)),
            ("butterfly on the top labels of 40", "butterfly", 40,
             complete(35, 37, 39) + complete(36, 37, 38)),
            ("butterfly with a joining edge", "butterfly", 5,
             complete(0, 1, 2) + complete(0, 3, 4) + [(1, 3)]),
            ("K_4 with a triangle at a vertex", "butterfly", 6,
             complete(0, 1, 2, 3) + complete(3, 4, 5)),
            ("friendship graph F_3", "butterfly", 7,
             complete(0, 1, 2) + complete(0, 3, 4) + complete(0, 5, 6)),
            ("C_5 in order", "c5", 5, cycle(0, 1, 2, 3, 4)),
            ("C_5 as pentagram", "c5", 5, cycle(0, 2, 4, 1, 3)),
            ("C_5 on the top labels of 40", "c5", 40,
             cycle(35, 38, 36, 39, 37)),
            ("C_5 with a chord", "c5", 5, cycle(0, 1, 2, 3, 4) + [(0, 2)]),
            ("C_5 beside a K_4", "c5", 9,
             complete(0, 1, 2, 3) + cycle(4, 5, 6, 7, 8)),
            ("Petersen graph", "c5", 10, PETERSEN),
            ("triangular prism", "c5", 6, PRISM),
            ("biplane plus a point-point edge", "c5", 14, BIPLANE + [(0, 1)])):
        suite.negative("614 " + name, code, check_graph, n, edges)

    # Valid base: the path 0-1-2-3 plus the isolated vertex 4.
    good = b"5 3\n0 1\n1 2\n2 3\n"
    suite.positive("614 literal path file", verify_614, good, 5, 3, 7)
    for name, code, raw in (
            ("self-loop", "orientation", b"5 3\n0 1\n1 1\n2 3\n"),
            ("reversed edge", "orientation", b"5 3\n0 1\n2 1\n2 3\n"),
            ("duplicate edge", "order", b"5 3\n0 1\n0 1\n2 3\n"),
            ("unsorted first coordinate", "order", b"5 3\n1 2\n0 1\n2 3\n"),
            ("unsorted second coordinate", "order", b"5 3\n0 2\n0 1\n2 3\n"),
            ("vertex equal to n", "range", b"5 3\n0 1\n1 2\n2 5\n"),
            ("negative vertex", "token", b"5 3\n-1 1\n1 2\n2 3\n"),
            ("wrong m in header", "header", b"5 4\n0 1\n1 2\n2 3\n"),
            ("wrong n in header", "header", b"6 3\n0 1\n1 2\n2 3\n"),
            ("missing header", "header", b"0 1\n1 2\n2 3\n"),
            ("missing edge line", "line-count", b"5 3\n0 1\n1 2\n"),
            ("extra edge line", "line-count", good + b"3 4\n"),
            ("trailing blank line", "blank", good + b"\n"),
            ("interior blank line", "blank", b"5 3\n0 1\n\n1 2\n2 3\n"),
            ("no trailing newline", "newline", good[:-1]),
            ("leading space", "fields", b"5 3\n 0 1\n1 2\n2 3\n"),
            ("trailing space", "fields", b"5 3\n0 1 \n1 2\n2 3\n"),
            ("double space", "fields", b"5 3\n0  1\n1 2\n2 3\n"),
            ("tab separator", "fields", b"5 3\n0\t1\n1 2\n2 3\n"),
            ("three fields", "fields", b"5 3\n0 1 2\n1 2\n2 3\n"),
            ("CRLF line endings", "token", good.replace(b"\n", b"\r\n")),
            ("leading zero", "token", b"5 3\n0 01\n1 2\n2 3\n"),
            ("plus sign", "token", b"5 3\n0 +1\n1 2\n2 3\n"),
            ("empty file", "empty", b""),
            ("non-UTF-8 byte", "utf8", b"5 3\n0 1\n1 2\n2 \xff\n"),
            ("byte order mark", "token", b"\xef\xbb\xbf" + good)):
        suite.negative("614 " + name, code, verify_614, raw, 5, 3, 7)
    suite.negative("614 f_ub too low", "f_ub", verify_614, good, 5, 3, 6)
    suite.negative("614 f_ub too high", "f_ub", verify_614, good, 5, 3, 8)


def controls_787(suite: Suite) -> None:
    for name, values, alpha in (
            ("singleton zero", [0], 1),
            ("negative singleton", [-7], 1),
            ("pair with no sum", [1, 2], 2),
            ("pair containing zero", [0, 9], 1),
            ("symmetric triple", [-1, 0, 1], 1),
            ("1, 2, 3", [1, 2, 3], 2),
            ("-2 to 2", range(-2, 3), 2),
            ("1 to 10", range(1, 11), 6),
            ("-10 to -1", range(-10, 0), 6),
            ("powers of two", [1 << i for i in range(12)], 12),
            ("odd numbers", range(1, 40, 2), 20)):
        suite.positive("787 " + name, check_alpha, values, alpha)

    good = b"-2\n-1\n0\n1\n2\n"
    for name, code, raw in (
            ("duplicate element", "order", b"-2\n-1\n0\n0\n2\n"),
            ("unsorted elements", "order", b"-2\n0\n-1\n1\n2\n"),
            ("negatives sorted by magnitude", "order", b"-1\n-2\n0\n1\n2\n"),
            ("element missing", "line-count", b"-2\n-1\n0\n1\n"),
            ("element added", "line-count", good + b"3\n"),
            ("minus zero", "token", b"-2\n-1\n-0\n1\n2\n"),
            ("plus sign", "token", b"-2\n-1\n0\n+1\n2\n"),
            ("leading zero", "token", b"-2\n-1\n0\n1\n02\n"),
            ("negative leading zero", "token", b"-02\n-1\n0\n1\n2\n"),
            ("float token", "token", b"-2\n-1\n0\n1.0\n2\n"),
            ("exponent token", "token", b"-2\n-1\n0\n1\n2e0\n"),
            ("underscore token", "token", b"-2\n-1\n0\n1\n1_0\n"),
            ("hexadecimal token", "token", b"-2\n-1\n0\n1\n0x2\n"),
            ("Arabic-Indic digit", "token", "-2\n-1\n0\n1\n\u0662\n".encode()),
            ("oversized integer", "token",
             b"-2\n-1\n0\n1\n" + b"9" * 5000 + b"\n"),
            ("trailing space", "token", b"-2\n-1\n0\n1 \n2\n"),
            ("carriage return", "token", b"-2\n-1\n0\n1\r\n2\n"),
            ("blank line", "blank", b"-2\n-1\n\n0\n1\n2\n"),
            ("empty file", "empty", b""),
            ("lone newline", "blank", b"\n"),
            ("no trailing newline", "newline", good[:-1]),
            ("non-UTF-8 byte", "utf8", b"-2\n-1\n0\n1\n\xc3\x28\n")):
        suite.negative("787 " + name, code, verify_787, raw, 5, 2, 2)
    suite.negative("787 alpha too low", "alpha", verify_787, good, 5, 1, 1)
    suite.negative("787 alpha too high", "alpha", verify_787, good, 5, 3, 3)
    suite.negative("787 g_ub too low", "g_ub", verify_787, good, 5, 2, 1)
    suite.negative("787 g_ub too high", "g_ub", verify_787, good, 5, 2, 3)
    suite.negative("787 1 to 10 claimed 5", "alpha",
                   check_alpha, range(1, 11), 5)
    suite.negative("787 2 to 11 claimed 7", "alpha",
                   check_alpha, range(2, 12), 7)
    values = [-2, -1, 0, 1, 2]
    adj = build_sum_graph(values)
    suite.negative("787 dependent certificate", "certificate",
                   check_independent, values, adj, 0b11000 | 0b1, 3)
    suite.negative("787 undersized certificate", "certificate",
                   check_independent, values, adj, 0b11000, 3)
    suite.negative("787 certificate outside A", "certificate",
                   check_independent, values, adj, 0b1010000, 2)


def controls_1109(suite: Suite) -> None:
    for name, values, N in (
            ("the set {1}", [1], 1),
            ("residue 1 pair", [1, 5], 5),
            ("residue 1 triple", [1, 5, 33], 40),
            ("residue 3 singleton", [3], 3),
            ("residue 3 pair", [3, 7], 7),
            ("residue 3 triple", [3, 7, 19], 19),
            ("sum equal to 2N", [15], 15)):
        suite.positive("1109 " + name, check_squarefree, values, N)

    for name, code, values, N in (
            ("even element", "square", [2], 10),
            ("mixed residues 1 and 3", "square", [1, 3], 10),
            ("double divisible by 9", "square", [9], 10),
            ("sum divisible by 9", "square", [1, 17], 20),
            ("sum divisible by 25", "square", [3, 47], 50),
            ("sum divisible by 49", "square", [1, 97], 100),
            ("sum divisible by 121", "square", [1, 241], 250),
            ("sum divisible by 169", "square", [1, 337], 340),
            ("sum divisible by 961", "square", [1, 1921], 2000),
            ("bad sum away from the first element", "square", [1, 5, 13], 13),
            ("zero element", "range", [0, 1], 10),
            ("element above N", "range", [1, 5], 4),
            ("duplicate element", "order", [1, 1], 10),
            ("unsorted elements", "order", [5, 1], 10)):
        suite.negative("1109 " + name, code, check_squarefree, values, N)
    for name, code, raw in (
            ("K too small", "line-count", b"1\n"),
            ("K too large", "line-count", b"1\n5\n33\n"),
            ("negative element", "token", b"-3\n5\n"),
            ("leading zero", "token", b"01\n5\n"),
            ("plus sign", "token", b"1\n+5\n"),
            ("two values on a line", "token", b"1 5\n33\n"),
            ("form feed", "token", b"1\n5\x0c\n"),
            ("blank line", "blank", b"1\n\n5\n"),
            ("empty file", "empty", b""),
            ("no trailing newline", "newline", b"1\n5"),
            ("UTF-16 file", "utf8", "1\n5\n".encode("utf-16"))):
        suite.negative("1109 " + name, code, verify_1109, raw, 40, 2)


# Exhaustive comparisons against definitions coded without the fast paths.

def compare_all_5_vertex_graphs() -> None:
    """On all 1024 labelled graphs, each finder must match subgraph copies."""
    slots = complete(0, 1, 2, 3, 4)
    index = {frozenset(edge): i for i, edge in enumerate(slots)}
    for finder, pattern, copies in (
            (find_k23, bipartite((0, 1), (2, 3, 4)), 10),
            (find_butterfly, complete(0, 1, 2) + complete(0, 3, 4), 15),
            (find_c5, cycle(0, 1, 2, 3, 4), 12)):
        images = {sum(1 << index[frozenset((perm[u], perm[v]))]
                      for u, v in pattern)
                  for perm in itertools.permutations(range(5))}
        if len(images) != copies:
            raise VerificationError("self-test", "wrong number of copies")
        for code in range(1 << len(slots)):
            edges = [slots[i] for i in range(len(slots)) if (code >> i) & 1]
            expected = any(image & code == image for image in images)
            if (finder(build_masks(5, edges)) is not None) != expected:
                raise VerificationError("self-test", "graph %d" % code)


def compare_small_sum_sets() -> None:
    """Exact alpha against full enumeration for every subset of [-4, 4]."""
    ground = range(-4, 5)
    for size in range(1, len(ground) + 1):
        for subset in itertools.combinations(ground, size):
            brute = max(
                r for r in range(1, size + 1)
                if any(all(x + y not in subset
                           for x, y in itertools.combinations(chosen, 2))
                       for chosen in itertools.combinations(subset, r)))
            check_alpha(subset, brute)


def compare_squarefree() -> None:
    """Sieve factorisation against direct division by all squares."""
    limit = 3000
    spf = build_spf(limit)
    for value in range(1, limit + 1):
        direct = next((d for d in range(2, math.isqrt(value) + 1)
                       if value % (d * d) == 0), 0)
        if repeated_prime(value, spf) != direct:
            raise VerificationError("self-test", "squarefree test at %d" % value)


# Manifest and filesystem controls.

TINY = Catalog(
    wave="tiny",
    problems=("614", "787", "1109"),
    entries=(
        ("witnesses/k4.txt", "614", 4, 6, 0),
        ("witnesses/sums.txt", "787", 3, 2, 2),
        ("witnesses/squarefree.txt", "1109", 5, 2),
    ),
)
TINY_FILES = {
    "witnesses/k4.txt": graph_bytes(4, complete(0, 1, 2, 3)),
    "witnesses/sums.txt": b"1\n2\n3\n",
    "witnesses/squarefree.txt": b"1\n5\n",
}


def manifest_data(catalog: Catalog, files: dict) -> dict:
    witnesses = []
    for entry in catalog.entries:
        raw = files.get(entry[0], b"placeholder\n")
        item = {"file": entry[0], "bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(), "problem": entry[1]}
        item.update(zip(PARAM_KEYS[entry[1]], entry[2:]))
        witnesses.append(item)
    return {"wave": catalog.wave, "problems": list(catalog.problems),
            "witness_count": len(witnesses), "witnesses": witnesses}


def check_tampered(change: Callable) -> None:
    data = manifest_data(PINNED, {})
    change(data)
    validate_manifest(json.dumps(data).encode(), PINNED)


def controls_manifest(suite: Suite) -> None:
    def top(key: str, value: Any) -> Callable:
        return lambda data: data.__setitem__(key, value)

    def field(index: int, key: str, value: Any) -> Callable:
        return lambda data: data["witnesses"][index].__setitem__(key, value)

    def drop(index: int, key: str) -> Callable:
        return lambda data: data["witnesses"][index].__delitem__(key)

    def duplicate_entry(data: dict) -> None:
        data["witnesses"][1] = dict(data["witnesses"][0])

    def extra_entry(data: dict) -> None:
        data["witnesses"].append(
            dict(data["witnesses"][0], file="witnesses/extra.txt"))
        data["witness_count"] += 1

    def missing_entry(data: dict) -> None:
        data["witnesses"].pop()
        data["witness_count"] -= 1

    def swap_files(data: dict) -> None:
        first, second = data["witnesses"][:2]
        first["file"], second["file"] = second["file"], first["file"]

    suite.positive("manifest pinned catalog", check_tampered, lambda data: None)
    suite.positive("manifest entries in another order", check_tampered,
                   lambda data: data["witnesses"].reverse())

    first = PINNED.entries[0][0]
    for name, code, change in (
            ("wrong wave", "wave", top("wave", "erdos_1227_w6")),
            ("null wave", "type", top("wave", None)),
            ("problem dropped", "problems", top("problems", ["614", "787"])),
            ("problems reordered", "problems",
             top("problems", ["787", "614", "1109"])),
            ("problems as integers", "problems",
             top("problems", [614, 787, 1109])),
            ("witness_count 14", "count", top("witness_count", 14)),
            ("witness_count true", "type", top("witness_count", True)),
            ("witness_count string", "type", top("witness_count", "15")),
            ("witnesses as object", "type", top("witnesses", {})),
            ("extra top-level key", "keys", top("note", "x")),
            ("missing top-level key", "keys", lambda d: d.__delitem__("wave")),
            ("missing entry", "count", missing_entry),
            ("extra entry", "count", extra_entry),
            ("entry dropped, count kept", "count",
             lambda d: d["witnesses"].pop()),
            ("duplicate entry", "duplicate", duplicate_entry),
            ("entry not an object", "type",
             lambda d: d["witnesses"].__setitem__(3, "x")),
            ("files swapped", "catalog", swap_files),
            ("extra entry key", "keys", field(0, "note", 1)),
            ("missing sha256", "keys", drop(0, "sha256")),
            ("missing problem", "keys", drop(0, "problem")),
            ("missing alpha", "keys", drop(5, "alpha")),
            ("missing K", "keys", drop(10, "K")),
            ("#787 key on a #614 entry", "keys", field(0, "alpha", 8)),
            ("parent traversal", "path",
             field(0, "file", "witnesses/../" + first)),
            ("leading parent", "path", field(0, "file", "../" + first)),
            ("absolute path", "path", field(0, "file", "/" + first)),
            ("backslash path", "path",
             field(0, "file", first.replace("/", "\\"))),
            ("backslash in the file name", "path",
             field(0, "file", "witnesses/..\\e614_n38_m118.txt")),
            ("parent as file name", "path", field(0, "file", "witnesses/..")),
            ("dot as file name", "path", field(0, "file", "witnesses/.")),
            ("empty file name", "path", field(0, "file", "witnesses/")),
            ("dot component", "path", field(0, "file", "./" + first)),
            ("double slash", "path",
             field(0, "file", first.replace("/", "//"))),
            ("NUL in path", "path", field(0, "file", first + "\0")),
            ("file outside witnesses", "path",
             field(0, "file", "solvers/e614_n38_m118.txt")),
            ("unknown file name", "catalog",
             field(0, "file", "witnesses/unknown.txt")),
            ("file not a string", "type", field(0, "file", 614)),
            ("bytes true", "type", field(0, "bytes", True)),
            ("bytes negative", "type", field(0, "bytes", -1)),
            ("n as string", "type", field(0, "n", "38")),
            ("alpha false", "type", field(5, "alpha", False)),
            ("K true", "type", field(10, "K", True)),
            ("sha256 uppercase", "digest", field(0, "sha256", "A" * 64)),
            ("sha256 short", "digest", field(0, "sha256", "a" * 63)),
            ("sha256 with newline", "digest",
             field(0, "sha256", "a" * 64 + "\n")),
            ("unknown problem", "catalog", field(0, "problem", "615")),
            ("problem as integer", "type", field(0, "problem", 614)),
            ("#614 n changed", "catalog", field(0, "n", 39)),
            ("#614 edges raised", "catalog", field(0, "edges", 119)),
            ("#614 f_ub lowered", "catalog", field(0, "f_ub", 584)),
            ("#787 n raised", "catalog", field(5, "n", 65)),
            ("#787 alpha lowered", "catalog", field(5, "alpha", 7)),
            ("#787 g_ub lowered", "catalog", field(5, "g_ub", 7)),
            ("#1109 N lowered", "catalog", field(10, "N", 4999)),
            ("#1109 K raised", "catalog", field(10, "K", 84))):
        suite.negative("manifest " + name, code, check_tampered, change)

    text = json.dumps(manifest_data(PINNED, {}))
    for name, code, raw in (
            ("not JSON", "json", b"wave: erdos_1227_w7\n"),
            ("empty", "json", b""),
            ("truncated", "json", text[:-1].encode()),
            ("trailing data", "json", (text + "{}").encode()),
            ("top-level array", "type", b"[]"),
            ("duplicate JSON key", "json",
             ('{"wave": "erdos_1227_w7", ' + text[1:]).encode()),
            ("NaN count", "json", text.replace(
                '"witness_count": 15', '"witness_count": NaN').encode()),
            ("float count", "json", text.replace(
                '"witness_count": 15', '"witness_count": 15.0').encode()),
            ("exponent parameter", "json", text.replace(
                '"n": 100', '"n": 1e2').encode()),
            ("non-UTF-8 byte", "utf8", b"\xff" + text.encode()),
            ("byte order mark", "json", b"\xef\xbb\xbf" + text.encode())):
        suite.negative("manifest " + name, code, validate_manifest, raw, PINNED)


def controls_filesystem(suite: Suite, scratch: str) -> None:
    numbers = itertools.count()

    def packet(prepare: Callable, files: Optional[dict] = None) -> None:
        """Write a valid tiny packet, let `prepare` damage it, verify it."""
        contents = dict(TINY_FILES, **(files or {}))
        root = os.path.join(scratch, "packet%d" % next(numbers))
        os.makedirs(os.path.join(root, "witnesses"))
        for name, raw in contents.items():
            with open(os.path.join(root, name), "wb") as handle:
                handle.write(raw)
        data = manifest_data(TINY, contents)
        manifest = os.path.join(root, "manifest.json")
        prepare(root, data)
        if not os.path.lexists(manifest):
            with open(manifest, "wb") as handle:
                handle.write(json.dumps(data).encode())
        verify_packet(manifest, TINY)

    def untouched(root: str, data: dict) -> None:
        return None

    def unlisted_file(root: str, data: dict) -> None:
        with open(os.path.join(root, "witnesses/notes.txt"), "wb") as handle:
            handle.write(b"not a witness\n")

    def write(root: str, raw: bytes) -> None:
        with open(os.path.join(root, "witnesses/sums.txt"), "wb") as handle:
            handle.write(raw)

    def wrong_digest(root: str, data: dict) -> None:
        data["witnesses"][1]["sha256"] = hashlib.sha256(b"").hexdigest()

    def size_off(delta: int) -> Callable:
        def prepare(root: str, data: dict) -> None:
            data["witnesses"][1]["bytes"] += delta
        return prepare

    def move_and_link(relative: str) -> Callable:
        def prepare(root: str, data: dict) -> None:
            path = os.path.join(root, relative)
            os.rename(path, path + ".real")
            os.symlink(path + ".real", path)
        return prepare

    def dangling_link(root: str, data: dict) -> None:
        path = os.path.join(root, "witnesses/sums.txt")
        os.remove(path)
        os.symlink(os.path.join(root, "nowhere"), path)

    def linked_manifest(root: str, data: dict) -> None:
        path = os.path.join(root, "manifest.json")
        with open(path + ".real", "wb") as handle:
            handle.write(json.dumps(data).encode())
        os.symlink(path + ".real", path)

    def missing_file(root: str, data: dict) -> None:
        os.remove(os.path.join(root, "witnesses/sums.txt"))

    def missing_directory(root: str, data: dict) -> None:
        os.rename(os.path.join(root, "witnesses"), os.path.join(root, "moved"))

    def directory_as_file(root: str, data: dict) -> None:
        missing_file(root, data)
        os.mkdir(os.path.join(root, "witnesses/sums.txt"))

    def manifest_directory(root: str, data: dict) -> None:
        os.mkdir(os.path.join(root, "manifest.json"))

    suite.positive("packet untouched", packet, untouched)
    suite.positive("packet with an unlisted file", packet, unlisted_file)
    for name, code, prepare in (
            ("wrong sha256", "sha256", wrong_digest),
            ("same-size content change", "sha256",
             lambda root, data: write(root, b"1\n2\n4\n")),
            ("declared size too small", "bytes", size_off(-1)),
            ("declared size too large", "bytes", size_off(1)),
            ("file appended to", "bytes",
             lambda root, data: write(root, b"1\n2\n3\n4\n")),
            ("file truncated to nothing", "bytes",
             lambda root, data: write(root, b"")),
            ("symlinked witness", "symlink", move_and_link("witnesses/sums.txt")),
            ("dangling symlink witness", "symlink", dangling_link),
            ("symlinked witness directory", "symlink", move_and_link("witnesses")),
            ("symlinked manifest", "symlink", linked_manifest),
            ("missing witness file", "missing", missing_file),
            ("missing witness directory", "missing", missing_directory),
            ("directory in place of witness", "filetype", directory_as_file),
            ("directory in place of manifest", "filetype", manifest_directory)):
        suite.negative("packet " + name, code, packet, prepare)

    # Consistent size and digest, but the mathematics or the encoding is wrong.
    for name, code, path, raw in (
            ("rehashed non-UTF-8 witness", "utf8", "witnesses/sums.txt",
             b"1\n2\n\xff\n"),
            ("rehashed wrong alpha", "alpha", "witnesses/sums.txt",
             b"1\n2\n4\n"),
            ("rehashed non-squarefree sum", "square", "witnesses/squarefree.txt",
             b"1\n3\n"),
            ("rehashed wrong graph", "header", "witnesses/k4.txt",
             graph_bytes(4, cycle(0, 1, 2, 3)))):
        suite.negative("packet " + name, code, packet, untouched, {path: raw})
    suite.negative("packet missing manifest", "missing", verify_packet,
                   os.path.join(scratch, "absent.json"), TINY)


def run_self_tests() -> Suite:
    suite = Suite()
    controls_614(suite)
    controls_787(suite)
    controls_1109(suite)
    suite.positive("exhaustive 5-vertex graphs", compare_all_5_vertex_graphs)
    suite.positive("exhaustive subsets of [-4, 4]", compare_small_sum_sets)
    suite.positive("squarefree test up to 3000", compare_squarefree)
    controls_manifest(suite)
    with tempfile.TemporaryDirectory() as scratch:
        controls_filesystem(suite, scratch)
    return suite


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------

def main(argv: list) -> int:
    if len(argv) != 2:
        print("usage: python3 -O verify_b.py manifest.json", file=sys.stderr)
        return 2
    manifest_path = argv[1]
    verified = 0
    if len(PINNED.entries) != PINNED_COUNT:
        print("FAIL  internal catalog does not have %d entries" % PINNED_COUNT)
        return 1
    try:
        entries = load_manifest(manifest_path, PINNED)
        print("PASS  manifest  %d entries match the pinned catalog" % len(entries))
    except VerificationError as exc:
        entries = []
        print("FAIL  manifest  %s" % exc)
    root = os.path.dirname(manifest_path)
    for entry in entries:
        try:
            detail = verify_entry(root, entry)
            verified += 1
            print("PASS  #%s  %s  %s" % (entry["problem"], entry["file"], detail))
        except VerificationError as exc:
            print("FAIL  #%s  %s  %s" % (entry["problem"], entry["file"], exc))

    suite = run_self_tests()
    for failure in suite.failures:
        print("FAIL  %s" % failure)

    print("Witnesses:         %d/%d passed" % (verified, PINNED_COUNT))
    for kind, minimum in (("negative", MIN_NEGATIVE), ("positive", MIN_POSITIVE)):
        print("%s controls: %d/%d passed (minimum %d)" % (
            kind.capitalize(), suite.passed[kind], suite.total[kind], minimum))
    success = verified == PINNED_COUNT and suite.ok()
    print("RESULT: %s" % ("PASS" if success else "FAIL"))
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
