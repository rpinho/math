#!/usr/bin/env python3
"""Verify the Erdős 1229 wave 12 lower-bound witnesses using Method A.

Run with Python 3.10+ on POSIX from the directory containing manifest.json.
The catalog binds exact_proved as metadata. No upper bounds are inferred.
Use --enumerate-all to audit #585 without the edge-count shortcut. This
can require millions of separate residual DPs even on one vertex set.
"""

import argparse
import hashlib
import json
import os
import stat
import sys
import tempfile
from collections.abc import Iterator
from contextlib import ExitStack, contextmanager
from itertools import combinations, product
from pathlib import Path
from time import perf_counter_ns


class VerificationError(ValueError):
    """A specific input or mathematical check failed."""


def rows(data: bytes, n: int, count: int) -> list[bytes]:
    lines = data.splitlines()
    if not lines or lines[0].split() != [str(n).encode(), str(count).encode()]:
        raise VerificationError(f"expected header {n} {count}")
    return lines[1:]


def parse_graph(data: bytes, n: int, m: int) -> list[int]:
    edges = rows(data, n, m)
    if len(edges) != m:
        raise VerificationError(f"expected {m} edge lines")
    adj = [0] * n
    for line_no, line in enumerate(edges, 2):
        fields = line.split()
        if len(fields) != 2 or not all(token.isdigit() for token in fields):
            raise VerificationError(f"invalid edge on line {line_no}")
        u, v = map(int, fields)
        if not 0 <= u < v < n:
            raise VerificationError(f"expected 0 <= u < v < {n} on line {line_no}")
        if adj[u] & (1 << v):
            raise VerificationError(f"duplicate edge {u} {v}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def verify_201(data: bytes, n: int, k: int) -> None:
    tokens = b" ".join(rows(data, n, k)).split()
    if len(tokens) != k or not all(token.isdigit() for token in tokens):
        raise VerificationError(f"expected {k} unsigned integers")
    values = list(map(int, tokens))
    previous = 0
    for value in values:
        if not previous < value <= n:
            raise VerificationError(f"expected strictly increasing values in 1..{n}")
        previous = value
    members: set[int] = set(values)
    for i, a in enumerate(values):
        for b in values[i + 1:]:
            d = b - a
            if b + d in members and b + 2 * d in members:
                raise VerificationError(f"4-AP {a}, {b}, {b + d}, {b + 2 * d}")


def verify_642(adj: list[int]) -> int:
    """Count each cycle once. Add each induced edge at its later endpoint."""
    count = 0

    def extend(v: int, seen: int, edges: int) -> None:
        nonlocal count
        if v > second and adj[v] & start_bit:
            count += 1
            if edges >= 2 * seen.bit_count():
                raise VerificationError(f"too many chords on cycle with mask {seen:#x}")
        choices = adj[v] & higher & ~seen
        while choices:
            bit = choices & -choices
            choices ^= bit
            w = bit.bit_length() - 1
            extend(w, seen | bit, edges + (adj[w] & seen).bit_count())

    for start, neighbors in enumerate(adj):
        start_bit = 1 << start
        higher = -(start_bit << 1)
        choices = neighbors & higher
        # The last neighbor has to be larger than the second vertex.
        while choices.bit_count() >= 2:
            bit = choices & -choices
            choices ^= bit
            second = bit.bit_length() - 1
            extend(second, start_bit | bit, 1)
    return count


def four_core_subsets(adj: list[int]) -> Iterator[int]:
    """Yield every nonempty induced subgraph of minimum degree >= 4 once."""

    def peel(vertices: int, pending: int, required: int) -> int:
        while pending:
            bit = pending & -pending
            pending ^= bit
            neighbors = adj[bit.bit_length() - 1] & vertices
            if neighbors.bit_count() < 4:
                if bit & required:
                    return 0
                vertices ^= bit
                pending |= neighbors
        return vertices

    def descend(vertices: int, required: int) -> Iterator[int]:
        yield vertices
        # Partition proper subsets by the first optional vertex omitted.
        # A required vertex of degree four forces all four neighbors.
        pending = required
        free = vertices ^ required
        while free:
            while pending:
                bit = pending & -pending
                pending ^= bit
                neighbors = adj[bit.bit_length() - 1] & vertices
                if neighbors.bit_count() == 4:
                    forced = neighbors & free
                    free ^= forced
                    required |= forced
                    pending |= forced
            if not free:
                break
            bit = free & -free
            free ^= bit
            affected = adj[bit.bit_length() - 1] & vertices
            child = peel(vertices ^ bit, affected, required)
            if child:
                yield from descend(child, required)
            required |= bit
            pending = bit

    full = (1 << len(adj)) - 1
    core = peel(full, full, 0)
    if core:
        yield from descend(core, 0)


def insufficient_edges(adj: list[int], vertices: int) -> bool:
    """Rule out a whole family of C1 choices by a necessary condition.

    Removing h vertices destroys at most 2h edges of EACH Hamiltonian
    cycle. Thus both cycles need at least 2(|U| - 2h) distinct edges
    inside the remaining vertices. Any removal order is sound. Greedily
    remove a highest-degree vertex to expose a deficit quickly.
    """
    twice_needed = 4 * vertices.bit_count()
    while twice_needed > 0:
        degree_sum = 0
        largest = 4
        remove = 0
        pending = vertices
        while pending:
            bit = pending & -pending
            pending ^= bit
            degree = (adj[bit.bit_length() - 1] & vertices).bit_count()
            degree_sum += degree
            if degree > largest:
                largest, remove = degree, bit
        if degree_sum < twice_needed:
            return True
        if not remove:
            break
        vertices ^= remove
        twice_needed -= 8
    return False


def held_karp(adj: list[int], vertices: int) -> bool:
    """Sparse Held–Karp DP on the residual induced graph.

    Each layer maps a visited set to the bitset of all possible last
    vertices of paths starting at the fixed root and visiting exactly
    that set. Only paths whose final endpoint sees the root can close.
    """
    if vertices.bit_count() < 3:
        return False
    root = vertices & -vertices
    layer = {root: root}
    for _ in range(vertices.bit_count() - 1):
        later: dict[int, int] = {}
        for seen, ends in layer.items():
            choices = 0
            while ends:
                bit = ends & -ends
                ends ^= bit
                choices |= adj[bit.bit_length() - 1]
            choices &= vertices ^ seen
            while choices:
                bit = choices & -choices
                choices ^= bit
                key = seen | bit
                later[key] = later.get(key, 0) | bit
        if not later:
            return False
        layer = later
    return bool(layer[vertices] & adj[root.bit_length() - 1])


def has_disjoint_cycles(adj: list[int], vertices: int) -> bool:
    """Search canonical C1 paths, deleting and restoring edges in both rows."""
    residual = adj.copy()
    root = vertices & -vertices
    start = root.bit_length() - 1

    def extend(v: int, left: int, second: int) -> bool:
        if not left:
            if v <= second or not adj[v] & root:
                return False
            residual[v] ^= root
            residual[start] ^= 1 << v
            found = held_karp(residual, vertices)
            residual[v] ^= root
            residual[start] ^= 1 << v
            return found

        choices = adj[v] & left
        if v != start:
            # Only a neighbor of the minimum vertex larger than the
            # second vertex can finish this orientation of the cycle.
            closing = adj[start] & left & -(2 << second)
            if not closing:
                return False
            if closing.bit_count() == 1 and left != closing:
                choices &= ~closing
        while choices:
            bit = choices & -choices
            choices ^= bit
            w = bit.bit_length() - 1
            residual[v] ^= bit
            residual[w] ^= 1 << v
            if extend(w, left ^ bit, w if v == start else second):
                return True
            residual[v] ^= bit
            residual[w] ^= 1 << v
        return False

    return extend(start, vertices ^ root, -1)


def verify_585(adj: list[int], enumerate_all: bool = False) -> int:
    """Two edge-disjoint cycles require four distinct neighbors at each vertex."""
    count = 0
    for vertices in four_core_subsets(adj):
        count += 1
        # Always run the full DFS and DP on small sets. On larger sets,
        # prune only if the edge bound rules out every C1 simultaneously.
        if not enumerate_all and vertices.bit_count() > 8 and insufficient_edges(adj, vertices):
            continue
        if has_disjoint_cycles(adj, vertices):
            raise VerificationError(f"edge-disjoint cycles on vertex mask {vertices:#x}")
    return count


# Independent pins: problem, n, m or k, exact_proved (absent for 201), bytes, SHA-256.
CATALOG = (
    ("585", 15, 48, True, 226, "b5b94913ad1f9a0d9f8b19ea0b3e7301364b34b30b0dc709f11a64c9f29139b5"),
    ("585", 16, 53, True, 251, "f00522b9c405fc54c9b53284fac6a83cd4f1c890adba89d0c2e1d852f569cef0"),
    ("585", 17, 58, False, 288, "9937196d4d2f4f62815566b94df498b528815bf878a92b99a9d0e7281de928c7"),
    ("585", 18, 62, False, 323, "4fd4e056923ad13bd93624bd8225a2425295af065adb96cf52ed7e19e2dab78e"),
    ("585", 19, 66, False, 350, "93e3f697ddd0721e433b256fae01a4228b7ffc1bfcf24cc3b4beebf4103ec535"),
    ("585", 20, 71, False, 372, "796d124053e10e179eae12f99063abbde9f8a67c1e9a24f5ef15f6a4a97c84ab"),
    ("642", 19, 50, True, 233, "77cf27ab6dec987e4974e37bbc32d616b9f62b2968a59c063c36fa68f92a27d9"),
    ("642", 20, 53, True, 248, "b79f1684230d1344f6f990b64b4a374952f1763a763b0d258c0e29a911220586"),
    ("642", 21, 56, True, 263, "bba03734a7037d359f461935b84ceb0b552d7e78637a7fc2d65e14bacf0c36fb"),
    ("642", 22, 59, True, 278, "7eac741eadf39c1a648262b4c5c449b732dcce4549949b036a21b224ca4f4881"),
    ("642", 23, 62, True, 293, "c5986762e2e90543d7e0d4680fb8f7b40626b30930b7069ec91d8c08476b57e0"),
    ("201", 160, 64, None, 218, "34cf0e65d3749e368c6fc8c0f9002083253885d4c6e6e24a13334781a5711a3c"),
    ("201", 180, 69, None, 237, "6e639424d50491a8f2ef736250a6eba8db6febd90735979eb1f007dd987b146f"),
    ("201", 200, 75, None, 264, "c5b79771a17d13e5d9afc148a7483d04dedb2b5d95d3f3200b5454ebd987bc4e"),
    ("201", 220, 80, None, 285, "a7c00710331200a5aff3160076e3ae9e3e45d2f7524706d5cf0b1d4def1c4339"),
    ("201", 250, 91, None, 333, "c31f20bf0a1f6e265f0486b10d30d95c845ab5e62f977f286d642d4b8526ddad"),
)


def catalog_entry(problem: str, n: int, count: int, exact: bool | None,
                  length: int, digest: str) -> dict:
    field = "k" if problem == "201" else "m"
    entry = {
        "problem": problem,
        "path": f"witnesses/e{problem}_n{n}_{field}{count}.txt",
        "n": n, field: count, "lower_bound": count,
        "bytes": length, "sha256": digest,
    }
    if exact is not None:
        entry["exact_proved"] = exact
    return entry


def unique_keys(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def reject_number(token: str) -> None:
    raise VerificationError(f"non-integer JSON number {token!r}")


def relative_parts(path: str) -> list[str]:
    parts = path.split("/")
    if ("\\" in path or ":" in path or "\x00" in path
            or any(part in ("", "..") for part in parts)):
        raise VerificationError(f"unsafe path {path!r}")
    return parts


def check_fields(actual: dict, expected: dict, source: str) -> None:
    if not isinstance(actual, dict) or actual.keys() != expected.keys():
        raise VerificationError(f"unexpected or missing fields in {source}")
    for key, value in expected.items():
        # In Python, True == 1 and False == 0.
        if type(actual[key]) is not type(value) or actual[key] != value:
            raise VerificationError(f"{source} has incorrect {key}")


def parse_manifest(raw: bytes) -> list[dict]:
    doc = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_keys,
                     parse_float=reject_number, parse_constant=reject_number)
    if not isinstance(doc, dict):
        raise VerificationError("manifest must be an object")
    entries = doc.pop("witnesses", None)
    check_fields(doc, {"wave": "erdos_1229_w12", "problems": ["585", "642", "201"],
                       "witness_count": len(CATALOG)}, "manifest")
    if not isinstance(entries, list) or len(entries) != len(CATALOG):
        raise VerificationError("expected exactly 16 witnesses")
    for entry, pin in zip(entries, CATALOG, strict=True):
        if not isinstance(entry, dict) or not isinstance(entry.get("path"), str):
            raise VerificationError("invalid witness entry")
        relative_parts(entry["path"])
        expected = catalog_entry(*pin)
        check_fields(entry, expected, expected["path"])
    return entries


@contextmanager
def directory(path: str, parent: int | None = None) -> Iterator[int]:
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
    try:
        yield fd
    finally:
        os.close(fd)


def read_regular(parent: int, name: str, limit: int) -> bytes:
    """Open a single component relative to a pinned directory descriptor."""
    if len(relative_parts(name)) != 1:
        raise VerificationError(f"expected a filename, got {name!r}")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        fd = os.open(name, flags, dir_fd=parent)
    except OSError as exc:
        raise VerificationError(f"cannot open {name!r} without following links ({exc})") from exc
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise VerificationError(f"{name!r} is not a regular file")
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise VerificationError(f"{name!r} exceeds byte-length limit {limit}")
    return data


def check_integrity(data: bytes, length: int, digest: str) -> None:
    if len(data) != length:
        raise VerificationError(f"byte-length mismatch, expected {length}, got {len(data)}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise VerificationError("SHA-256 mismatch")


def verify_bundle(parent: int, filename: str, enumerate_all: bool) -> None:
    entries = parse_manifest(read_regular(parent, filename, 65536))
    elapsed = dict.fromkeys(("585", "642", "201"), 0)
    with directory("witnesses", parent) as folder:
        if set(os.listdir(folder)) != {e["path"].split("/")[1] for e in entries}:
            raise VerificationError("witness directory differs from the pinned catalog")
        for entry in entries:
            path = entry["path"]
            problem, n = entry["problem"], entry["n"]
            start = perf_counter_ns()
            try:
                data = read_regular(folder, path.split("/")[1], entry["bytes"])
                check_integrity(data, entry["bytes"], entry["sha256"])
                if problem == "201":
                    verify_201(data, n, entry["k"])
                    detail = f"{entry['k']} terms"
                else:
                    graph = parse_graph(data, n, entry["m"])
                    if problem == "585":
                        detail = f"{verify_585(graph, enumerate_all)} subsets"
                    else:
                        detail = f"{verify_642(graph)} cycles"
            except VerificationError as exc:
                raise VerificationError(f"{path} — {exc}") from exc
            elapsed[problem] += perf_counter_ns() - start
            print(f"OK  {path}  ({detail})")
    for problem, ns in elapsed.items():
        print(f"#{problem}  {ns // 1_000_000} ms")


def verify_manifest(path: str, enumerate_all: bool = False) -> None:
    # Walk from the working directory without resolving symlinks at any level.
    *folders, name = relative_parts(path)
    with ExitStack() as stack:
        parent = stack.enter_context(directory("."))
        for folder in folders:
            parent = stack.enter_context(directory(folder, parent))
        verify_bundle(parent, name, enumerate_all)


def self_test() -> None:
    """Require the expected failure reason, including under python -O."""
    negatives = positives = 0

    def reject(reason, function, *args):
        nonlocal negatives
        try:
            function(*args)
        except VerificationError as exc:
            if reason not in str(exc):
                raise RuntimeError(f"{function.__name__} failed for the wrong reason") from exc
            negatives += 1
        else:
            raise RuntimeError(f"{function.__name__} missed {reason!r}")

    def accept(expected, function, *args):
        nonlocal positives
        if function(*args) != expected:
            raise RuntimeError(f"unexpected result from {function.__name__}")
        positives += 1

    def graph(n, edges):
        pairs = sorted((min(u, v), max(u, v)) for u, v in edges)
        data = f"{n} {len(pairs)}\n" + "".join(f"{u} {v}\n" for u, v in pairs)
        return parse_graph(data.encode(), n, len(pairs))

    k4 = graph(4, combinations(range(4), 2))
    k5 = graph(5, combinations(range(5), 2))
    accept(0, verify_585, k4)
    accept(7, verify_642, k4)
    accept(15, verify_642, graph(6, product(range(3), range(3, 6))))
    # Join K2 to a heptagon. Only the whole graph survives peeling.
    # Check the edge bound against the complete DFS and residual DP.
    joined = graph(9, [(0, 1), *product(range(2), range(2, 9)),
                       *((i + 2, (i + 1) % 7 + 2) for i in range(7))])
    accept(True, insufficient_edges, joined, (1 << 9) - 1)
    accept(1, verify_585, joined)
    accept(1, verify_585, joined, True)
    reject("edge-disjoint", verify_585, k5)
    reject("too many chords", verify_642, k5)
    reject("too many chords", verify_642, graph(8, product(range(4), range(4, 8))))
    # A proper support, and two Hamiltonian cycles above the pruning threshold.
    separate = [*combinations(range(5), 2), *combinations(range(5, 10), 2)]
    reject("edge-disjoint", verify_585, graph(10, separate))
    reject("edge-disjoint", verify_585,
           graph(9, ((i, (i + d) % 9) for i in range(9) for d in (1, 2))))
    reject("duplicate edge", parse_graph, b"3 2\n0 2\n0 2\n", 3, 2)
    for edge in (b"1 1", b"2 0", b"0 3"):
        reject("0 <= u < v", parse_graph, b"3 1\n" + edge, 3, 1)
    reject("edge lines", parse_graph, b"3 2\n0 1\n", 3, 2)
    reject("invalid edge", parse_graph, b"3 1\n0 1 2\n", 3, 1)
    reject("header", parse_graph, b"4 1\n0 1\n", 3, 1)

    good = b"6 5\n1 2 3 5 6\n"
    accept(None, verify_201, good, 6, 5)
    reject("4-AP", verify_201, b"10 4\n1 4 7 10\n", 10, 4)
    reject("4-AP", verify_201, good.replace(b"3 5", b"3 4"), 6, 5)
    for terms in (b"1 1", b"2 1", b"0 2", b"2 4"):
        reject("strictly increasing", verify_201, b"3 2\n" + terms, 3, 2)
    reject("unsigned integers", verify_201, b"3 2\n1\n", 3, 2)

    digest = hashlib.sha256(good).hexdigest()
    accept(None, check_integrity, good, len(good), digest)
    reject("SHA-256", check_integrity, good, len(good), "0" * 64)
    reject("byte-length", check_integrity, good, len(good) + 1, digest)
    reject("duplicate JSON key", parse_manifest, b'{"witnesses":[{"n":1,"n":1}]}')
    reject("non-integer", parse_manifest, b'{"n":1.0}')
    entries = [catalog_entry(*pin) for pin in CATALOG]
    doc = {"wave": "erdos_1229_w12", "problems": ["585", "642", "201"],
           "witness_count": 16, "witnesses": entries}
    accept(entries, parse_manifest, json.dumps(doc).encode())
    for field, changed in (("exact_proved", 1), ("lower_bound", 47), ("sha256", digest),
                           ("path", entries[1]["path"]), ("path", "../x"),
                           ("path", "/x"), ("path", r"witnesses\x")):
        original = entries[0][field]
        entries[0][field] = changed
        reason = "unsafe path" if field == "path" and changed != entries[1]["path"] else field
        reject(reason, parse_manifest, json.dumps(doc).encode())
        entries[0][field] = original

    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp, "good.txt")
        target.write_bytes(good)
        Path(tmp, "witness.txt").symlink_to(target.name)
        with directory(tmp) as folder:
            accept(good, read_regular, folder, target.name, len(good))
            reject("without following links", read_regular, folder, "witness.txt", len(good))
    print(f"Self-tests passed ({negatives} negative, {positives} positive)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all 16 wave 12 witnesses.")
    parser.add_argument("manifest", help="relative path to manifest.json")
    parser.add_argument("--enumerate-all", action="store_true",
                        help="run #585 DFS and Held–Karp even on edge-deficient sets (very slow)")
    args = parser.parse_args()
    start = perf_counter_ns()
    try:
        self_test()
        verify_manifest(args.manifest, args.enumerate_all)
    except (ValueError, OSError, RuntimeError) as exc:
        print(f"FAILED — {exc}", file=sys.stderr)
        return 1
    print(f"PASS  All {len(CATALOG)} witnesses verified in "
          f"{(perf_counter_ns() - start) // 1_000_000} ms including self-tests")
    return 0


if __name__ == "__main__":
    sys.exit(main())
