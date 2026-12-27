#!/usr/bin/env python3
"""verify_b.py - Method B verifier for Open Erdos Problems Wave 4 (erdos_1227_w4).

Usage: python3 -O verify_b.py [manifest.json]
       (default: manifest.json next to this script)

Method B:
  erdos_241  sorted list of all triple sums, strict monotonicity, cross-checked
             against a dense frequency table of length 3*N + 1
  erdos_572  neighbourhood bitmasks and Hall's Marriage Theorem on vertex triples
  erdos_819  dense table of length N + 1 over ordered pairs

The 15 witness filenames and their exact parameter tuples are pinned in
EXPECTED_CATALOG and EXPECTED_PARAMS below.

Standard library only, integer arithmetic only. All checks are explicit raises,
so they stay active under python3 -O.

Exit status: 0 all checks passed, 1 a check failed.
"""

import copy
import hashlib
import itertools
import json
import os
import sys
import tempfile

WAVE = "erdos_1227_w4"
DATE = "2026-12-27"
PROBLEMS = ["erdos_241", "erdos_572", "erdos_819"]
PER_PROBLEM = 5
WITNESS_COUNT = 15

# Pin the five exact manifest "path" strings for each problem here.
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

TOP_KEYS = ["wave", "date", "problems", "witness_count", "witnesses"]
COMMON_KEYS = ["problem", "path", "bytes", "sha256"]
PARAM_KEYS = {
    "erdos_241": ["N", "K"],
    "erdos_572": ["n", "edges"],
    "erdos_819": ["N", "K", "distinct_sums"],
}

MIN_NEGATIVE = 35
MIN_POSITIVE = 4
MAX_TOKEN_DIGITS = 40


class Reject(ValueError):
    """Raised when a manifest or witness fails a check."""

    def __init__(self, code, detail):
        super().__init__(code + ": " + detail)
        self.code = code


# ---------------------------------------------------------------------------
# Strict parsing
# ---------------------------------------------------------------------------

def parse_token(token):
    """Parse one canonical non-negative decimal integer from raw bytes."""
    if len(token) == 0:
        raise Reject("PARSE", "empty token (stray or repeated space, or blank line)")
    if len(token) > MAX_TOKEN_DIGITS:
        raise Reject("PARSE", "token too long")
    for byte in token:
        if byte < 48 or byte > 57:
            raise Reject("PARSE", "non-digit byte in token %r" % (token,))
    if len(token) > 1 and token[0] == 48:
        raise Reject("PARSE", "leading zero in token %r" % (token,))
    return int(token)


def strip_final_newline(raw):
    """Remove at most one trailing LF."""
    if raw.endswith(b"\n"):
        return raw[:-1]
    return raw


def parse_int_line(raw):
    """Parse a single line of space-separated integers."""
    body = strip_final_newline(raw)
    if len(body) == 0:
        raise Reject("PARSE", "empty witness")
    if b"\n" in body:
        raise Reject("PARSE", "expected exactly one line")
    return [parse_token(token) for token in body.split(b" ")]


def parse_edges(raw, expected):
    """Parse exactly 'expected' lines of the form 'u v'."""
    body = strip_final_newline(raw)
    if len(body) == 0:
        raise Reject("PARSE", "empty witness")
    lines = body.split(b"\n")
    if len(lines) != expected:
        raise Reject("EDGE_COUNT", "found %d lines, manifest says %d" % (len(lines), expected))
    pairs = []
    for line in lines:
        tokens = line.split(b" ")
        if len(tokens) != 2:
            raise Reject("PARSE", "edge line does not have two fields: %r" % (line[:80],))
        pairs.append((parse_token(tokens[0]), parse_token(tokens[1])))
    return pairs


def check_integer_set(values, limit, size):
    """Check cardinality, range [1, limit], and strict increase."""
    if len(values) != size:
        raise Reject("SET_SIZE", "found %d integers, manifest says K=%d" % (len(values), size))
    for value in values:
        if value < 1 or value > limit:
            raise Reject("RANGE", "value %d is outside [1, %d]" % (value, limit))
    for t in range(len(values) - 1):
        if not values[t] < values[t + 1]:
            raise Reject("ORDER", "not strictly increasing at index %d" % t)


# ---------------------------------------------------------------------------
# erdos_241: B_3 sets
# ---------------------------------------------------------------------------

def triple_sums_sorted(values):
    """Return (smallest repeated sum or 0, number of distinct sums) by sorting."""
    size = len(values)
    sums = []
    for i in range(size):
        for j in range(i, size):
            pair = values[i] + values[j]
            for m in range(j, size):
                sums.append(pair + values[m])
    if len(sums) != size * (size + 1) * (size + 2) // 6:
        raise RuntimeError("internal: wrong number of triple sums")
    sums.sort()
    repeated = 0
    distinct = 1
    for t in range(len(sums) - 1):
        if sums[t] < sums[t + 1]:
            distinct += 1
        elif repeated == 0:
            repeated = sums[t]
    return repeated, distinct


def triple_sums_dense(values, limit):
    """Return the same pair as triple_sums_sorted, from a frequency table."""
    table = bytearray(3 * limit + 1)
    repeated = 0
    for i in range(len(values) - 1, -1, -1):
        for j in range(i + 1):
            pair = values[i] + values[j]
            for m in range(j + 1):
                s = pair + values[m]
                count = table[s]
                if count == 0:
                    table[s] = 1
                else:
                    if count < 255:
                        table[s] = count + 1
                    if repeated == 0 or s < repeated:
                        repeated = s
    return repeated, len(table) - table.count(0)


def verify_241(entry, raw):
    limit = entry["N"]
    size = entry["K"]
    values = parse_int_line(raw)
    check_integer_set(values, limit, size)
    by_sort = triple_sums_sorted(values)
    by_table = triple_sums_dense(values, limit)
    if by_sort != by_table:
        raise RuntimeError("internal: sorted and dense B_3 checks disagree")
    repeated, distinct = by_sort
    if repeated != 0:
        raise Reject("B3_COLLISION", "triple sum %d occurs more than once" % repeated)
    if distinct != size * (size + 1) * (size + 2) // 6:
        raise RuntimeError("internal: distinct triple-sum count is inconsistent")


# ---------------------------------------------------------------------------
# erdos_572: C_6-free graphs
# ---------------------------------------------------------------------------

def build_adjacency(n, pairs):
    """Validate a sorted simple edge list and return neighbourhood bitmasks."""
    adj = [0] * n
    previous = None
    for u, v in pairs:
        if u == v:
            raise Reject("EDGE_LOOP", "self-loop at vertex %d" % u)
        if not (0 <= u < v < n):
            raise Reject("EDGE_RANGE", "edge (%d, %d) violates 0 <= u < v < %d" % (u, v, n))
        if previous is not None:
            if previous == (u, v):
                raise Reject("EDGE_DUPLICATE", "edge (%d, %d) is repeated" % (u, v))
            if not previous < (u, v):
                raise Reject("EDGE_ORDER", "edge (%d, %d) is out of order" % (u, v))
        previous = (u, v)
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def find_c6_triple(adj, n):
    """Return alternate vertices (a, b, c) of some 6-cycle, or None.

    A 6-cycle a-x-b-y-c-z-a exists iff the three common-neighbour sets, with
    a, b and c removed, have distinct representatives x, y, z. Hall's condition
    decides that. Triples are skipped early only when a pair has no common
    neighbour at all, in which case Hall's condition already fails.
    """
    for a in range(n - 2):
        na = adj[a]
        for b in range(a + 1, n - 1):
            nb = adj[b]
            ab = na & nb
            if ab == 0:
                continue
            for c in range(b + 1, n):
                nc = adj[c]
                bc = nb & nc
                if bc == 0:
                    continue
                ca = nc & na
                if ca == 0:
                    continue
                keep = ~((1 << a) | (1 << b) | (1 << c))
                sab = ab & keep
                sbc = bc & keep
                sca = ca & keep
                if (
                    sab != 0
                    and sbc != 0
                    and sca != 0
                    and (sab | sbc).bit_count() >= 2
                    and (sbc | sca).bit_count() >= 2
                    and (sca | sab).bit_count() >= 2
                    and (sab | sbc | sca).bit_count() >= 3
                ):
                    return (a, b, c)
    return None


def verify_572(entry, raw):
    n = entry["n"]
    pairs = parse_edges(raw, entry["edges"])
    adj = build_adjacency(n, pairs)
    if sum(mask.bit_count() for mask in adj) != 2 * entry["edges"]:
        raise RuntimeError("internal: degree sum is inconsistent")
    triple = find_c6_triple(adj, n)
    if triple is not None:
        raise Reject("C6", "6-cycle through alternate vertices %d, %d, %d" % triple)


# ---------------------------------------------------------------------------
# erdos_819: distinct sums inside [1, N]
# ---------------------------------------------------------------------------

def count_sums_dense(values, limit):
    """Compute |(A+A) cap [1, limit]| from a dense table over ordered pairs."""
    table = bytearray(limit + 1)
    for x in values:
        for y in values:
            s = x + y
            if s <= limit:
                table[s] = 1
    return sum(1 for s in range(1, limit + 1) if table[s] > 0)


def verify_819(entry, raw):
    limit = entry["N"]
    size = entry["K"]
    if not (size * size <= limit < (size + 1) * (size + 1)):
        raise Reject("ROOT", "K=%d is not floor(sqrt(%d))" % (size, limit))
    values = parse_int_line(raw)
    check_integer_set(values, limit, size)
    found = count_sums_dense(values, limit)
    if found != entry["distinct_sums"]:
        raise Reject(
            "DISTINCT_SUMS",
            "computed %d, manifest says %d" % (found, entry["distinct_sums"]),
        )


VERIFIERS = {
    "erdos_241": verify_241,
    "erdos_572": verify_572,
    "erdos_819": verify_819,
}


def verify_payload(entry, raw):
    VERIFIERS[entry["problem"]](entry, raw)


# ---------------------------------------------------------------------------
# Manifest handling
# ---------------------------------------------------------------------------

def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise Reject("JSON_DUPLICATE_KEY", "duplicate key %r" % (key,))
        result[key] = value
    return result


def reject_non_integer(text):
    raise Reject("JSON_NUMBER", "non-integer number %r" % (text,))


def parse_manifest(raw):
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=reject_duplicate_keys,
            parse_float=reject_non_integer,
            parse_constant=reject_non_integer,
        )
    except Reject:
        raise
    except (ValueError, RecursionError) as exc:
        raise Reject("JSON", "invalid manifest: %s" % exc) from exc


def check_path(path):
    """Require a canonical relative POSIX path that stays below the manifest."""
    if type(path) is not str or path == "":
        raise Reject("PATH", "path must be a non-empty string")
    if "\\" in path or ":" in path or "\x00" in path:
        raise Reject("PATH", "forbidden character in path %r" % (path,))
    for part in path.split("/"):
        if part in ("", ".", ".."):
            raise Reject("PATH", "path is not canonical and relative: %r" % (path,))


def check_entry(entry):
    if type(entry) is not dict:
        raise Reject("SCHEMA", "witness entry is not an object")
    problem = entry.get("problem")
    if type(problem) is not str or problem not in PARAM_KEYS:
        raise Reject("PROBLEM", "unknown problem %r" % (problem,))
    if sorted(entry) != sorted(COMMON_KEYS + PARAM_KEYS[problem]):
        raise Reject("SCHEMA", "wrong key set in a %s entry" % problem)
    for key in ["bytes"] + PARAM_KEYS[problem]:
        value = entry[key]
        minimum = 0 if key == "distinct_sums" else 1
        if type(value) is not int or value < minimum:
            raise Reject("TYPE", "%s must be an integer >= %d, got %r" % (key, minimum, value))
    check_path(entry["path"])
    digest = entry["sha256"]
    if type(digest) is not str or len(digest) != 64:
        raise Reject("SHA_FORMAT", "sha256 must be 64 lowercase hex digits")
    for char in digest:
        if char not in "0123456789abcdef":
            raise Reject("SHA_FORMAT", "sha256 must be 64 lowercase hex digits")


def check_manifest(data):
    """Check everything in the manifest except the pinned names."""
    if type(data) is not dict or sorted(data) != sorted(TOP_KEYS):
        raise Reject("SCHEMA", "wrong top-level structure")
    if data["wave"] != WAVE:
        raise Reject("WAVE", "expected %r" % WAVE)
    if data["date"] != DATE:
        raise Reject("DATE", "expected %r" % DATE)
    if data["problems"] != PROBLEMS:
        raise Reject("PROBLEMS", "expected %r" % PROBLEMS)
    if type(data["witness_count"]) is not int or data["witness_count"] != WITNESS_COUNT:
        raise Reject("COUNT", "witness_count must be %d" % WITNESS_COUNT)
    if type(data["witnesses"]) is not list or len(data["witnesses"]) != WITNESS_COUNT:
        raise Reject("COUNT", "witnesses must be a list of %d entries" % WITNESS_COUNT)
    for entry in data["witnesses"]:
        check_entry(entry)
    paths = sorted(entry["path"] for entry in data["witnesses"])
    for t in range(len(paths) - 1):
        if paths[t] == paths[t + 1]:
            raise Reject("DUPLICATE", "path listed twice: %r" % paths[t])


def observed_catalog(data):
    return {
        problem: tuple(
            sorted(e["path"] for e in data["witnesses"] if e["problem"] == problem)
        )
        for problem in PROBLEMS
    }


def check_catalog(data, catalog):
    observed = observed_catalog(data)
    for problem in PROBLEMS:
        names = observed[problem]
        if len(names) != PER_PROBLEM:
            raise Reject(
                "CATALOG", "%s has %d entries, expected %d" % (problem, len(names), PER_PROBLEM)
            )
        if names != tuple(sorted(catalog[problem])):
            raise Reject("CATALOG", "%s filenames differ from the pinned catalog" % problem)


def read_witness(base, entry):
    """Read raw bytes from disk and check their length and SHA-256."""
    current = base
    for part in entry["path"].split("/"):
        current = os.path.join(current, part)
        if os.path.islink(current):
            raise Reject("SYMLINK", "symbolic link in path %r" % entry["path"])
    if not os.path.isfile(current):
        raise Reject("FILE", "missing or not a regular file: %r" % entry["path"])
    with open(current, "rb") as handle:
        raw = handle.read(entry["bytes"] + 1)
    if len(raw) != entry["bytes"]:
        raise Reject("BYTES", "%s is not exactly %d bytes" % (entry["path"], entry["bytes"]))
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        raise Reject("SHA", "SHA-256 mismatch for %s" % entry["path"])
    return raw


def verify_bundle(data, base, catalog, expected_params=None):
    """Verify a parsed manifest and all its witness files."""
    check_manifest(data)
    check_catalog(data, catalog)
    verified = 0
    for entry in data["witnesses"]:
        if expected_params is not None:
            path = entry["path"]
            params = tuple(entry[k] for k in PARAM_KEYS[entry["problem"]])
            if path not in expected_params or params != expected_params[path]:
                raise Reject(
                    "CATALOG_PARAM",
                    "%s: expected params %r, got %r" % (path, expected_params.get(path), params),
                )
        raw = read_witness(base, entry)
        try:
            verify_payload(entry, raw)
        except Reject as exc:
            raise Reject(exc.code, "%s: %s" % (entry["path"], exc)) from exc
        verified += 1
    if verified != WITNESS_COUNT:
        raise RuntimeError("internal: verified witness count is inconsistent")
    return verified


def load_manifest(path):
    with open(path, "rb") as handle:
        return parse_manifest(handle.read())


def catalog_is_pinned():
    """Return False if wholly empty, True if complete, and raise otherwise."""
    if sorted(EXPECTED_CATALOG) != sorted(PROBLEMS):
        raise RuntimeError("EXPECTED_CATALOG has the wrong problem keys")
    names = [name for problem in PROBLEMS for name in EXPECTED_CATALOG[problem]]
    if len(names) == 0:
        return False
    for problem in PROBLEMS:
        if len(EXPECTED_CATALOG[problem]) != PER_PROBLEM:
            raise RuntimeError("EXPECTED_CATALOG must list 5 names for " + problem)
    if len(set(names)) != WITNESS_COUNT:
        raise RuntimeError("EXPECTED_CATALOG contains repeated names")
    return True


# ---------------------------------------------------------------------------
# Self-test fixtures
# ---------------------------------------------------------------------------

def int_line(values):
    return (" ".join(str(v) for v in values) + "\n").encode("ascii")


def edge_lines(pairs):
    return "".join("%d %d\n" % pair for pair in pairs).encode("ascii")


def normalize(pairs):
    return sorted((min(u, v), max(u, v)) for u, v in pairs)


def cycle(vertices):
    size = len(vertices)
    return normalize((vertices[i], vertices[(i + 1) % size]) for i in range(size))


def complete(vertices):
    return normalize(itertools.combinations(vertices, 2))


def bipartite(left, right):
    return normalize((u, v) for u in left for v in right)


def windmill(blades):
    """Copies of K_5 that all share vertex 0. Every block has 5 vertices."""
    pairs = []
    for blade in range(blades):
        pairs.extend(complete([0] + [4 * blade + offset for offset in range(1, 5)]))
    return normalize(pairs)


def petersen():
    pairs = []
    for i in range(5):
        pairs.append((i, (i + 1) % 5))
        pairs.append((i, i + 5))
        pairs.append((i + 5, (i + 2) % 5 + 5))
    return normalize(pairs)


def heawood():
    pairs = [(i, (i + 1) % 14) for i in range(14)]
    pairs.extend((i, (i + 5) % 14) for i in range(0, 14, 2))
    return normalize(pairs)


def case_241(limit, values, size=None, raw=None):
    entry = {
        "problem": "erdos_241",
        "N": limit,
        "K": len(values) if size is None else size,
    }
    return entry, int_line(values) if raw is None else raw


def case_572(n, pairs, edges=None, raw=None):
    entry = {
        "problem": "erdos_572",
        "n": n,
        "edges": len(pairs) if edges is None else edges,
    }
    return entry, edge_lines(pairs) if raw is None else raw


def case_819(limit, values, distinct, size=None):
    entry = {
        "problem": "erdos_819",
        "N": limit,
        "K": len(values) if size is None else size,
        "distinct_sums": distinct,
    }
    return entry, int_line(values)


def describe(entry, raw):
    """Set the byte length and digest that match raw."""
    entry["bytes"] = len(raw)
    entry["sha256"] = hashlib.sha256(raw).hexdigest()


def write_file(base, name, raw):
    with open(os.path.join(base, name), "wb") as handle:
        handle.write(raw)


def build_bundle(base):
    """Write a valid synthetic 15-witness bundle; return (data, catalog)."""
    cases = []
    for k in range(1, 6):
        cases.append(case_241(4 ** (k - 1), [4 ** i for i in range(k)]))
    for blades in range(1, 6):
        cases.append(case_572(4 * blades + 1, windmill(blades)))
    for k in range(2, 7):
        cases.append(case_819(k * k, list(range(1, k + 1)), 2 * k - 1))
    witnesses = []
    for index, (entry, raw) in enumerate(cases):
        entry["path"] = "selftest_%02d.txt" % index
        describe(entry, raw)
        write_file(base, entry["path"], raw)
        witnesses.append(entry)
    data = {
        "wave": WAVE,
        "date": DATE,
        "problems": list(PROBLEMS),
        "witness_count": WITNESS_COUNT,
        "witnesses": witnesses,
    }
    return data, observed_catalog(data)


def run_bundle(mutate=None, mutate_raw=None):
    """Build a fresh bundle, tamper with it, and verify it from disk."""
    with tempfile.TemporaryDirectory(prefix="verify_b_") as base:
        data, catalog = build_bundle(base)
        if mutate is not None:
            mutate(data, base)
        raw = json.dumps(data).encode("utf-8")
        if mutate_raw is not None:
            changed = mutate_raw(raw)
            if changed == raw:
                raise RuntimeError("self-test: manifest tampering had no effect")
            raw = changed
        write_file(base, "manifest.json", raw)
        parsed = load_manifest(os.path.join(base, "manifest.json"))
        return verify_bundle(parsed, base, catalog)


# ---------------------------------------------------------------------------
# Bundle mutations. Entries 0-4 are #241, 5-9 are #572, 10-14 are #819.
# ---------------------------------------------------------------------------

def set_top(key, value):
    def mutate(data, base):
        data[key] = value
    return mutate


def set_field(index, key, value):
    def mutate(data, base):
        data["witnesses"][index][key] = value
    return mutate


def add_to_field(index, key, delta):
    def mutate(data, base):
        data["witnesses"][index][key] += delta
    return mutate


def drop_field(index, key):
    def mutate(data, base):
        del data["witnesses"][index][key]
    return mutate


def drop_witness(data, base):
    data["witnesses"].pop()


def append_witness(data, base):
    extra = copy.deepcopy(data["witnesses"][0])
    extra["path"] = "selftest_extra.txt"
    data["witnesses"].append(extra)


def duplicate_witness(data, base):
    data["witnesses"][1] = copy.deepcopy(data["witnesses"][0])


def unbalance_problems(data, base):
    entry = copy.deepcopy(data["witnesses"][5])
    entry["path"] = data["witnesses"][0]["path"]
    data["witnesses"][0] = entry


def swap_paths(first, second):
    def mutate(data, base):
        a = data["witnesses"][first]
        b = data["witnesses"][second]
        a["path"], b["path"] = b["path"], a["path"]
    return mutate


def flip_digest(data, base):
    digest = data["witnesses"][7]["sha256"]
    data["witnesses"][7]["sha256"] = digest[:-1] + ("0" if digest[-1] != "0" else "1")


def bad_digest_alphabet(data, base):
    data["witnesses"][7]["sha256"] = "A" * 64


def remove_file(data, base):
    os.remove(os.path.join(base, data["witnesses"][3]["path"]))


def link_file(data, base):
    path = os.path.join(base, data["witnesses"][3]["path"])
    os.rename(path, path + ".real")
    os.symlink(path + ".real", path)


def edit_file_same_length(data, base):
    write_file(base, data["witnesses"][1]["path"], b"1 3\n")


def append_file_byte(data, base):
    path = os.path.join(base, data["witnesses"][1]["path"])
    with open(path, "ab") as handle:
        handle.write(b"\n")


def rehashed_bad_witness(data, base):
    raw = b"1 2 3\n"
    entry = data["witnesses"][2]
    write_file(base, entry["path"], raw)
    describe(entry, raw)


def replace_once(old, new):
    def mutate_raw(raw):
        return raw.replace(old, new, 1)
    return mutate_raw


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

def positive_payloads():
    return [
        ("B_3 powers of four", case_241(256, [1, 4, 16, 64, 256])),
        ("B_3 singleton reaching index 3N", case_241(7, [7])),
        ("K_5 windmill with three blades", case_572(13, windmill(3))),
        ("K_5 alone", case_572(5, complete(range(5)))),
        ("star: all three pairs share one vertex", case_572(7, bipartite([0], range(1, 7)))),
        (
            "two pairs share only one vertex, third pair has three",
            case_572(6, normalize([(0, 3), (1, 3), (2, 3), (0, 4), (2, 4), (0, 5), (2, 5)])),
        ),
        ("K_{2,5}: every pair shares the same two vertices", case_572(7, bipartite([0, 1], range(2, 7)))),
        ("5-cycle", case_572(5, cycle(list(range(5))))),
        ("7-cycle", case_572(7, cycle(list(range(7))))),
        ("#819 generic", case_819(10, [1, 2, 4], 6)),
        ("#819 perfect-square N, sum N+1 excluded", case_819(9, [1, 3, 9], 3)),
        ("#819 N one below a square, sum N included", case_819(8, [4, 8], 1)),
    ]


def negative_payloads():
    hexagon = cycle(list(range(6)))
    prism = normalize(
        [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    )
    one_shared = normalize([(0, 3), (1, 3), (2, 3), (1, 4), (2, 4), (2, 5), (0, 5)])
    two_shared = normalize(
        [(0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (2, 5), (0, 5)]
    )
    return [
        # B_3 collisions, by the shape of the coincidence
        ("B_3 a+c=2b", "B3_COLLISION", case_241(3, [1, 2, 3])),
        ("B_3 a+d=b+c", "B3_COLLISION", case_241(6, [1, 2, 5, 6])),
        ("B_3 3a=2b+c", "B3_COLLISION", case_241(7, [1, 3, 7])),
        ("B_3 3a=b+c+d", "B3_COLLISION", case_241(12, [1, 2, 5, 12])),
        ("B_3 2a+b=2c+d", "B3_COLLISION", case_241(10, [1, 2, 5, 10])),
        ("B_3 2a+b=c+d+e", "B3_COLLISION", case_241(16, [1, 2, 5, 10, 16])),
        ("B_3 a+b+c=d+e+f", "B3_COLLISION", case_241(18, [1, 2, 5, 11, 13, 18])),
        # Integer-set structure
        ("#241 zero element", "RANGE", case_241(16, [0, 1, 16])),
        ("#241 element N+1", "RANGE", case_241(16, [1, 4, 17])),
        ("#241 repeated element", "ORDER", case_241(16, [1, 4, 4])),
        ("#241 decreasing", "ORDER", case_241(16, [4, 1, 16])),
        ("#241 K too large", "SET_SIZE", case_241(16, [1, 4, 16], size=4)),
        ("#241 K too small", "SET_SIZE", case_241(16, [1, 4, 16], size=2)),
        # Parsing
        ("parse empty file", "PARSE", case_241(16, [1], raw=b"")),
        ("parse newline only", "PARSE", case_241(16, [1], raw=b"\n")),
        ("parse two lines", "PARSE", case_241(16, [1, 4], raw=b"1\n4\n")),
        ("parse extra blank line", "PARSE", case_241(16, [1, 4], raw=b"1 4\n\n")),
        ("parse double space", "PARSE", case_241(16, [1, 4], raw=b"1  4\n")),
        ("parse leading space", "PARSE", case_241(16, [1, 4], raw=b" 1 4\n")),
        ("parse trailing space", "PARSE", case_241(16, [1, 4], raw=b"1 4 \n")),
        ("parse tab", "PARSE", case_241(16, [1, 4], raw=b"1\t4\n")),
        ("parse CRLF", "PARSE", case_241(16, [1, 4], raw=b"1 4\r\n")),
        ("parse plus sign", "PARSE", case_241(16, [1, 4], raw=b"1 +4\n")),
        ("parse minus sign", "PARSE", case_241(16, [1, 4], raw=b"-1 4\n")),
        ("parse leading zero", "PARSE", case_241(16, [1, 4], raw=b"1 04\n")),
        ("parse decimal point", "PARSE", case_241(16, [1, 4], raw=b"1 4.0\n")),
        ("parse underscore", "PARSE", case_241(16, [1, 16], raw=b"1 1_6\n")),
        ("parse non-ASCII digit", "PARSE", case_241(16, [1, 4], raw=b"1 \xd9\xa4\n")),
        # 6-cycles
        ("C_6 alone", "C6", case_572(6, hexagon)),
        ("K_{3,3}: same three-vertex pool", "C6", case_572(6, bipartite(range(3), range(3, 6)))),
        ("K_6", "C6", case_572(6, complete(range(6)))),
        ("triangular prism", "C6", case_572(6, prism)),
        ("Hall tight: one shared, two private", "C6", case_572(6, one_shared)),
        ("Hall tight: two shared, one private", "C6", case_572(6, two_shared)),
        ("Petersen graph", "C6", case_572(10, petersen())),
        ("Heawood graph", "C6", case_572(14, heawood())),
        ("C_6 on labels above 63", "C6", case_572(80, cycle([64, 71, 66, 79, 70, 75]))),
        ("windmill with one joining edge", "C6", case_572(9, normalize(windmill(2) + [(2, 5)]))),
        # Graph structure
        ("graph self-loop", "EDGE_LOOP", case_572(5, [(0, 1), (2, 2)])),
        ("graph reversed edge", "EDGE_RANGE", case_572(5, [(0, 1), (3, 2)])),
        ("graph vertex equal to n", "EDGE_RANGE", case_572(5, [(0, 1), (2, 5)])),
        ("graph repeated edge", "EDGE_DUPLICATE", case_572(5, [(0, 1), (0, 1)])),
        ("graph unsorted edges", "EDGE_ORDER", case_572(5, [(1, 2), (0, 3)])),
        ("graph edge count too high", "EDGE_COUNT", case_572(5, [(0, 1), (0, 2)], edges=3)),
        ("graph edge count too low", "EDGE_COUNT", case_572(5, [(0, 1), (0, 2)], edges=1)),
        ("graph three fields", "PARSE", case_572(5, [(0, 1)], raw=b"0 1 2\n")),
        ("graph one field", "PARSE", case_572(5, [(0, 1)], raw=b"0\n")),
        # #819 boundaries
        ("#819 K below root at square N", "ROOT", case_819(9, [1, 2], 3)),
        ("#819 K above root below square", "ROOT", case_819(8, [1, 2, 4], 6)),
        ("#819 counts sum N+1", "DISTINCT_SUMS", case_819(9, [1, 3, 9], 4)),
        ("#819 omits sum N", "DISTINCT_SUMS", case_819(8, [4, 8], 0)),
        ("#819 counts multiplicity", "DISTINCT_SUMS", case_819(9, [1, 2, 3], 6)),
        ("#819 omits doubles x+x", "DISTINCT_SUMS", case_819(10, [1, 2, 4], 3)),
        ("#819 zero element", "RANGE", case_819(9, [0, 1, 3], 5)),
        ("#819 element N+1", "RANGE", case_819(9, [1, 3, 10], 3)),
        ("#819 repeated element", "ORDER", case_819(9, [1, 3, 3], 3)),
        ("#819 wrong set size", "SET_SIZE", case_819(9, [1, 3], 3, size=3)),
    ]


def negative_bundles():
    count_field = b'"witness_count": 15'
    wave_field = b'"wave": "erdos_1227_w4"'
    cases = [
        ("manifest wrong wave", "WAVE", set_top("wave", "erdos_1227_w3"), None),
        ("manifest wrong date", "DATE", set_top("date", "2026-12-26"), None),
        ("manifest problems reordered", "PROBLEMS", set_top("problems", PROBLEMS[::-1]), None),
        ("manifest wrong witness_count", "COUNT", set_top("witness_count", 14), None),
        ("manifest extra top-level key", "SCHEMA", set_top("note", "x"), None),
        ("manifest missing witness", "COUNT", drop_witness, None),
        ("manifest extra witness", "COUNT", append_witness, None),
        ("manifest duplicate witness", "DUPLICATE", duplicate_witness, None),
        ("manifest renamed witness", "CATALOG", set_field(0, "path", "renamed.txt"), None),
        ("manifest 4/6/5 problem split", "CATALOG", unbalance_problems, None),
        ("manifest paths swapped across problems", "CATALOG", swap_paths(0, 5), None),
        ("manifest paths swapped within problem", "BYTES", swap_paths(1, 2), None),
        ("manifest unknown problem", "PROBLEM", set_field(0, "problem", "erdos_242"), None),
        ("manifest parent traversal", "PATH", set_field(0, "path", "../selftest_00.txt"), None),
        ("manifest absolute path", "PATH", set_field(0, "path", "/selftest_00.txt"), None),
        ("manifest extra entry key", "SCHEMA", set_field(0, "note", "x"), None),
        ("manifest missing entry key", "SCHEMA", drop_field(0, "K"), None),
        ("manifest boolean K", "TYPE", set_field(0, "K", True), None),
        ("manifest string K", "TYPE", set_field(0, "K", "1"), None),
        ("manifest negative n", "TYPE", set_field(5, "n", -5), None),
        ("manifest bytes off by one", "BYTES", add_to_field(7, "bytes", 1), None),
        ("manifest digest altered", "SHA", flip_digest, None),
        ("manifest digest uppercase", "SHA_FORMAT", bad_digest_alphabet, None),
        ("manifest N too small", "RANGE", add_to_field(4, "N", -1), None),
        ("manifest edge count altered", "EDGE_COUNT", add_to_field(6, "edges", -1), None),
        ("manifest distinct_sums altered", "DISTINCT_SUMS", add_to_field(12, "distinct_sums", 1), None),
        ("file missing", "FILE", remove_file, None),
        ("file edited at same length", "SHA", edit_file_same_length, None),
        ("file with appended byte", "BYTES", append_file_byte, None),
        ("bad witness with matching digest", "B3_COLLISION", rehashed_bad_witness, None),
        (
            "JSON duplicate key", "JSON_DUPLICATE_KEY", None,
            replace_once(wave_field, wave_field + b", " + wave_field),
        ),
        ("JSON non-integer number", "JSON_NUMBER", None, replace_once(count_field, count_field + b".0")),
        ("JSON NaN", "JSON_NUMBER", None, replace_once(count_field, b'"witness_count": NaN')),
        ("JSON truncated", "JSON", None, lambda raw: raw[:-1]),
        ("JSON invalid UTF-8", "JSON", None, lambda raw: raw + b"\xff"),
        ("JSON top-level list", "SCHEMA", None, lambda raw: b"[" + raw + b"]"),
    ]
    if os.name == "posix":
        cases.append(("file replaced by symlink", "SYMLINK", link_file, None))
    return cases


def expect_reject(name, code, action):
    """Require rejection for the intended reason, not for any reason."""
    try:
        action()
    except Reject as exc:
        if exc.code != code:
            raise RuntimeError(
                "negative control %r: expected %s, got %s" % (name, code, exc)
            ) from exc
        return
    raise RuntimeError("negative control %r was accepted" % name)


def exhaustive_hall_check():
    """Compare the Hall test with explicit 6-cycles on every 6-vertex graph."""
    slots = list(itertools.combinations(range(6), 2))
    position = {pair: index for index, pair in enumerate(slots)}
    cycles = []
    for order in itertools.permutations(range(1, 6)):
        if order[0] < order[-1]:
            mask = 0
            for pair in cycle([0] + list(order)):
                mask |= 1 << position[pair]
            cycles.append(mask)
    if len(cycles) != 60:
        raise RuntimeError("self-test: expected 60 labelled 6-cycles")
    total = 1 << len(slots)
    for graph in range(total):
        adj = [0] * 6
        for index, (u, v) in enumerate(slots):
            if (graph >> index) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        explicit = any(graph & mask == mask for mask in cycles)
        if explicit != (find_c6_triple(adj, 6) is not None):
            raise RuntimeError("self-test: Hall test is wrong on 6-vertex graph %d" % graph)
    return total


def run_self_tests():
    """Run all controls; return (positive, negative, exhaustive graph) counts."""
    positive_names = []
    for name, (entry, raw) in positive_payloads():
        try:
            verify_payload(entry, raw)
        except Reject as exc:
            raise RuntimeError("positive control %r was rejected: %s" % (name, exc)) from exc
        positive_names.append(name)
    try:
        bundle_count = run_bundle()
    except Reject as exc:
        raise RuntimeError("positive control bundle was rejected: %s" % exc) from exc
    if bundle_count != WITNESS_COUNT:
        raise RuntimeError("positive control bundle has the wrong count")
    positive_names.append("complete synthetic bundle")

    negative_names = []
    for name, code, (entry, raw) in negative_payloads():
        expect_reject(name, code, lambda: verify_payload(entry, raw))
        negative_names.append(name)
    for name, code, mutate, mutate_raw in negative_bundles():
        expect_reject(name, code, lambda: run_bundle(mutate, mutate_raw))
        negative_names.append(name)

    def weakened_param_check():
        with tempfile.TemporaryDirectory(prefix="verify_b_param_") as tmp:
            data, cat = build_bundle(tmp)
            exp_p = {
                e["path"]: tuple(e[k] for k in PARAM_KEYS[e["problem"]])
                for e in data["witnesses"]
            }
            data["witnesses"][0]["N"] = data["witnesses"][0]["N"] + 100
            verify_bundle(data, tmp, cat, exp_p)

    expect_reject("manifest weakened pinned parameter", "CATALOG_PARAM", weakened_param_check)
    negative_names.append("manifest weakened pinned parameter")

    for names, minimum in ((positive_names, MIN_POSITIVE), (negative_names, MIN_NEGATIVE)):
        if len(set(names)) != len(names):
            raise RuntimeError("self-test: control names are not distinct")
        if len(names) < minimum:
            raise RuntimeError("self-test: too few controls ran")

    return len(positive_names), len(negative_names), exhaustive_hall_check()


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------

def main(argv):
    if sys.version_info < (3, 10):
        print("FAIL: Python 3.10 or newer is required", file=sys.stderr)
        return 1
    if len(argv) > 2:
        print("usage: python3 -O verify_b.py [manifest.json]", file=sys.stderr)
        return 1
    if len(argv) == 2:
        manifest_path = os.path.abspath(argv[1])
    else:
        script_dir = os.path.dirname(os.path.abspath(__file__))
        manifest_path = os.path.join(script_dir, "manifest.json")

    try:
        positive, negative, graphs = run_self_tests()
        pinned = catalog_is_pinned()
        data = load_manifest(manifest_path)
        check_manifest(data)
        catalog = EXPECTED_CATALOG if pinned else observed_catalog(data)
        verified = verify_bundle(
            data,
            os.path.dirname(manifest_path),
            catalog,
            EXPECTED_PARAMS if pinned else None,
        )
    except (ValueError, RuntimeError, OSError, MemoryError, OverflowError) as exc:
        print("FAIL: %s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        return 1

    counts = (
        "witnesses verified: %d/%d | positive controls: %d | negative controls: %d"
        " | exhaustive 6-vertex graphs: %d"
        % (verified, WITNESS_COUNT, positive, negative, graphs)
    )
    if not pinned:
        print("INCOMPLETE: " + counts, file=sys.stderr)
        print(
            "EXPECTED_CATALOG is not pinned, so exact filenames were NOT enforced.\n"
            "Names found in this manifest (compare with the release list first):",
            file=sys.stderr,
        )
        for problem in PROBLEMS:
            print("    %r: %r," % (problem, catalog[problem]), file=sys.stderr)
        return 2

    print("verify_b (Method B) %s: %s | ALL CHECKS PASSED" % (WAVE, counts))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
