#!/usr/bin/env python3
"""verify_b.py -- Method B verifier for Open Erdos Problems Wave 8 (erdos_1227_w8).

Usage:  python3 -O verify_b.py manifest.json

Independent re-verification of 15 pinned witness files:

  #714  K_{3,3}-free graphs          pair-pruned bitmask common-neighbourhood scan
  #712  K_5^(3)-free 3-graphs        complement ("missing triple") bitmask table,
                                     every 5-subset must contain a missing triple
  #159  C_4-free graphs, exact alpha codegree scan + exact maximum independent set
                                     (degree-0/1 reduction, max-degree branching,
                                     memoisation) with an explicit attaining set

Standard library only, pure integer arithmetic, and no 'assert' statements, so
behaviour is identical under 'python3 -O'.  Every failure raises VerifyBError.
A built-in self-test (negative and positive controls) runs on every invocation.
"""

import copy
import hashlib
import json
import os
import stat
import sys
import tempfile


# --------------------------------------------------------------------------
# Errors
# --------------------------------------------------------------------------

class VerifyBError(Exception):
    """Raised on any verification failure.  'code' classifies the failure."""

    def __init__(self, code, message):
        super().__init__("[%s] %s" % (code, message))
        self.code = code
        self.message = message


def fail(code, message):
    raise VerifyBError(code, message)


# --------------------------------------------------------------------------
# Pinned catalog
# --------------------------------------------------------------------------

WAVE = "erdos_1227_w8"
PROBLEMS = ("714", "712", "159")

ENTRY_KEYS = {
    "714": ("problem", "path", "bytes", "sha256", "n", "m"),
    "712": ("problem", "path", "bytes", "sha256", "n", "m", "missing"),
    "159": ("problem", "path", "bytes", "sha256", "n", "m",
            "alpha", "ramsey_k", "ramsey_lb"),
}

_ROWS_714 = (
    ("witnesses/e714_n22_m105.txt", 537,
     "27d806b07982d566c0996b49c9e11d95af46a2b983e018105d750da2c2d982f5", 22, 105),
    ("witnesses/e714_n24_m120.txt", 627,
     "1258e1a27b1fbe5c11b8de6ebfa64bfee436b06b544dce848f7e3ccdaa5fbe6a", 24, 120),
    ("witnesses/e714_n26_m131.txt", 691,
     "6c08b0f4927233712b84187c905f3712d50fb4b3ab3c85fc31206661f2adfea8", 26, 131),
    ("witnesses/e714_n28_m148.txt", 790,
     "9d14abdf670c67b2d8299573469743671cf72bd91668bb1b95f82cb8baa12436", 28, 148),
    ("witnesses/e714_n30_m168.txt", 905,
     "f6337141a8b2332f1c8b945dde3af13dd68acf85162c2497d8850b73957a5df7", 30, 168),
)

_ROWS_712 = (
    ("witnesses/e712_n19_m769.txt", 5716,
     "b1d05e1989cd142054af8dd5023a77fc5cf31000f38873a84691cfde28fcd097", 19, 769, 200),
    ("witnesses/e712_n21_m1048.txt", 7939,
     "edc6e196cfdce3e9dd18c354141e050c573df73dce06a2ac2701bb8a871f9131", 21, 1048, 282),
    ("witnesses/e712_n23_m1391.txt", 10713,
     "ce02b730c901ccebfa96b92ce4458713f836e45c0adb63d69160a1cdd220936b", 23, 1391, 380),
    ("witnesses/e712_n25_m1798.txt", 14031,
     "54212c0dcbe87814d82065af82c03ffef03dfc9a7a578b61ad04f1b642c05453", 25, 1798, 502),
    ("witnesses/e712_n27_m2277.txt", 17972,
     "2f26165ce5371c0d870f2bbd2d162ab78e1cb6beb2b724c7d09d22ebf264efac", 27, 2277, 648),
)

_ROWS_159 = (
    ("witnesses/e159_n37_a10.txt", 625,
     "561b6e56816ff2fac4e1ad7f845d7e079efbe9a398ae19dd55d7687255d8ad9c", 37, 113, 10, 11, 38),
    ("witnesses/e159_n40_a11.txt", 695,
     "abf271d8880533e81d16b42d6a036389c9705d243e7ead9dbdffdc15b7698375", 40, 125, 11, 12, 41),
    ("witnesses/e159_n44_a12.txt", 749,
     "b5c0726dcc5663ece8a7795db4d60fa9e9384ddd748de9521f6564a998c1a251", 44, 133, 12, 13, 45),
    ("witnesses/e159_n47_a13.txt", 850,
     "e3fd0106197d9866a0623df6c01ee64949a06b955896fd1f87aa0cda6e77fba1", 47, 151, 13, 14, 48),
    ("witnesses/e159_n51_a14.txt", 949,
     "ea74565f77f7bc7d03f9d46e26a29536d88fddf423245b85495c78f1532a6234", 51, 168, 14, 15, 52),
)


def _build_catalog():
    out = []
    for problem, rows in (("714", _ROWS_714), ("712", _ROWS_712), ("159", _ROWS_159)):
        keys = ENTRY_KEYS[problem]
        for row in rows:
            entry = {"problem": problem}
            for key, value in zip(keys[1:], row):
                entry[key] = value
            out.append(entry)
    return tuple(out)


CATALOG = _build_catalog()

MAX_N = 4096                  # sanity bound on vertex counts
MAX_INT_DIGITS = 9            # sanity bound on integer tokens
MAX_MANIFEST_BYTES = 1 << 20
MIN_NEGATIVE_CONTROLS = 135
MIN_POSITIVE_CONTROLS = 35


# --------------------------------------------------------------------------
# Strict witness parsing
# --------------------------------------------------------------------------

_DIGITS = frozenset("0123456789")


def parse_canonical_int(token, what):
    """Canonical non-negative decimal: '0' or [1-9][0-9]*, ASCII digits only."""
    if type(token) is not str or token == "":
        fail("parse", "%s: empty integer token" % what)
    for ch in token:
        if ch not in _DIGITS:
            fail("parse", "%s: non-canonical integer token %r" % (what, token))
    if len(token) > 1 and token[0] == "0":
        fail("parse", "%s: leading zero in integer token %r" % (what, token))
    if len(token) > MAX_INT_DIGITS:
        fail("parse", "%s: integer token too long" % what)
    return int(token)


def split_lines(data, what):
    if type(data) is not bytes:
        fail("parse", "%s: witness data must be bytes" % what)
    if len(data) == 0:
        fail("parse", "%s: empty file" % what)
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        fail("parse", "%s: non-ASCII byte in file" % what)
    if not text.endswith("\n"):
        fail("parse", "%s: file does not end with a newline" % what)
    return text[:-1].split("\n")


def parse_fields(line, count, what):
    parts = line.split(" ")
    if len(parts) != count:
        fail("parse", "%s: expected %d space-separated fields, got %d"
             % (what, count, len(parts)))
    return tuple(parse_canonical_int(p, what) for p in parts)


def parse_witness(data, header_len, arity, what):
    """Parse 'header / m sorted records'.  Returns (header, records)."""
    lines = split_lines(data, what)
    header = parse_fields(lines[0], header_len, what + " header")
    n = header[0]
    m = header[1]
    if n > MAX_N:
        fail("parse", "%s: n=%d exceeds supported bound" % (what, n))
    if len(lines) != m + 1:
        fail("parse", "%s: header says m=%d but file has %d record lines"
             % (what, m, len(lines) - 1))
    records = []
    prev = None
    for idx in range(1, m + 1):
        where = "%s line %d" % (what, idx + 1)
        rec = parse_fields(lines[idx], arity, where)
        for j in range(arity):
            if rec[j] >= n:
                fail("parse", "%s: vertex %d out of range [0,%d)" % (where, rec[j], n))
        for j in range(arity - 1):
            if rec[j] == rec[j + 1]:
                fail("parse", "%s: repeated vertex (self-loop / degenerate record)" % where)
            if rec[j] > rec[j + 1]:
                fail("parse", "%s: vertices not strictly increasing" % where)
        if prev is not None:
            if rec == prev:
                fail("parse", "%s: duplicate record" % where)
            if rec < prev:
                fail("parse", "%s: records not strictly sorted" % where)
        prev = rec
        records.append(rec)
    return header, records


def check_header(header, expected, names, what):
    for got, want, name in zip(header, expected, names):
        if got != want:
            fail("header", "%s: header %s=%d does not match pinned %s=%d"
                 % (what, name, got, name, want))


def check_param(value, name, what):
    if type(value) is not int or value < 0:
        fail("param", "%s: parameter %s must be a non-negative integer" % (what, name))


def build_adjacency(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def lowest_bit_index(x):
    return (x & -x).bit_length() - 1


# --------------------------------------------------------------------------
# Problem 714: K_{3,3}-free graphs  (pair-pruned bitmask scan)
# --------------------------------------------------------------------------

def check_k33_free(n, adj, what):
    """A K_{3,3} is three vertices u<v<w with >= 3 common neighbours.

    For each pair u<v form pair_mask = N(u) & N(v); only pairs with at least
    three common neighbours can be extended, and then every w > v is tested.
    """
    for u in range(n):
        au = adj[u]
        if au.bit_count() < 3:
            continue
        for v in range(u + 1, n):
            pair_mask = au & adj[v]
            if pair_mask.bit_count() >= 3:
                for w in range(v + 1, n):
                    common = pair_mask & adj[w]
                    if common.bit_count() > 2:
                        fail("k33", "%s: K_{3,3} found: {%d,%d,%d} have %d common neighbours"
                             % (what, u, v, w, common.bit_count()))


def verify_714(data, n, m, what="#714"):
    check_param(n, "n", what)
    check_param(m, "m", what)
    header, edges = parse_witness(data, 2, 2, what)
    check_header(header, (n, m), ("n", "m"), what)
    adj = build_adjacency(n, edges)
    total_degree = 0
    for mask in adj:
        total_degree += mask.bit_count()
    if total_degree != 2 * m:
        fail("parse", "%s: adjacency degree sum %d != 2m" % (what, total_degree))
    check_k33_free(n, adj, what)
    return "n=%d m=%d K_{3,3}-free" % (n, m)


# --------------------------------------------------------------------------
# Problem 712: K_5^(3)-free 3-uniform hypergraphs  (complement bitmask table)
# --------------------------------------------------------------------------

def comb3(n):
    return n * (n - 1) * (n - 2) // 6


def check_k53_free(n, m, triples, what):
    """miss[a][b] has bit c set iff a<b<c and {a,b,c} is NOT an edge.

    The hypergraph is K_5^(3)-free iff every 5-subset contains a missing triple.
    Returns the number of missing triples.
    """
    full = (1 << n) - 1
    high = [full & ~((1 << (i + 1)) - 1) for i in range(n)]   # bits > i
    miss = [[(high[b] if b > a else 0) for b in range(n)] for a in range(n)]
    for a, b, c in triples:
        bit = 1 << c
        if not (miss[a][b] & bit):
            fail("parse", "%s: triple (%d,%d,%d) listed twice" % (what, a, b, c))
        miss[a][b] ^= bit
    total_missing = 0
    for row in miss:
        for mask in row:
            total_missing += mask.bit_count()
    if total_missing != comb3(n) - m:
        fail("missing", "%s: complement holds %d triples, expected C(n,3)-m=%d"
             % (what, total_missing, comb3(n) - m))
    for a in range(n):
        ma = miss[a]
        for b in range(a + 1, n):
            mab = ma[b]
            mb = miss[b]
            for c in range(b + 1, n):
                if (mab >> c) & 1:
                    continue                      # {a,b,c} missing
                abc = mab | ma[c] | mb[c]         # bit x: a triple of {a,b,c,x} with x is missing
                mc = miss[c]
                for d in range(c + 1, n - 1):
                    if (abc >> d) & 1:
                        continue                  # {a,b,d}, {a,c,d} or {b,c,d} missing
                    cover = abc | ma[d] | mb[d] | mc[d]
                    hd = high[d]
                    if cover & hd != hd:
                        e = lowest_bit_index(hd & ~cover)
                        fail("k53", "%s: K_5^(3) found on {%d,%d,%d,%d,%d}"
                             % (what, a, b, c, d, e))
    return total_missing


def verify_712(data, n, m, missing, what="#712"):
    check_param(n, "n", what)
    check_param(m, "m", what)
    check_param(missing, "missing", what)
    header, triples = parse_witness(data, 2, 3, what)
    check_header(header, (n, m), ("n", "m"), what)
    if comb3(n) - m != missing:
        fail("missing", "%s: C(%d,3)-m = %d but pinned missing = %d"
             % (what, n, comb3(n) - m, missing))
    total_missing = check_k53_free(n, m, triples, what)
    if total_missing != missing:
        fail("missing", "%s: complement holds %d triples, pinned missing = %d"
             % (what, total_missing, missing))
    return "n=%d m=%d missing=%d K_5^(3)-free" % (n, m, missing)


# --------------------------------------------------------------------------
# Problem 159: C_4-free graphs with exact independence number
# --------------------------------------------------------------------------

def check_c4_free(n, adj, what):
    """C_4-free iff every pair of vertices has at most one common neighbour."""
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            if (au & adj[v]).bit_count() > 1:
                fail("c4", "%s: C_4 found: vertices %d and %d share %d neighbours"
                     % (what, u, v, (au & adj[v]).bit_count()))


def exact_independence(n, adj):
    """Exact maximum independent set of G itself.  Returns (alpha, set_mask).

    Reductions: a degree-0 vertex is taken; a degree-1 vertex is taken and its
    neighbour removed (both are always safe).  Otherwise branch on a vertex v
    of maximum degree: either v is in the set (drop N[v]) or it is not (drop v).
    Results are memoised on the remaining-vertex bitmask.
    """
    memo = {}

    def solve(mask):
        hit = memo.get(mask)
        if hit is not None:
            return hit
        cur = mask
        size = 0
        chosen = 0
        best_v = -1
        best_d = 0
        while True:
            changed = False
            best_v = -1
            best_d = 0
            rest = cur
            while rest:
                low = rest & -rest
                rest ^= low
                if not (cur & low):
                    continue
                v = low.bit_length() - 1
                nb = adj[v] & cur
                if nb == 0:
                    chosen |= low
                    size += 1
                    cur ^= low
                elif nb & (nb - 1) == 0:
                    chosen |= low
                    size += 1
                    cur &= ~(low | nb)
                    changed = True
                else:
                    d = nb.bit_count()
                    if d > best_d:
                        best_d = d
                        best_v = v
            if not changed:
                break
        if cur:
            bit = 1 << best_v
            s_in, c_in = solve(cur & ~(adj[best_v] | bit))
            s_in += 1
            s_out, c_out = solve(cur ^ bit)
            if s_in >= s_out:
                size += s_in
                chosen |= c_in | bit
            else:
                size += s_out
                chosen |= c_out
        result = (size, chosen)
        memo[mask] = result
        return result

    return solve((1 << n) - 1)


def verify_159(data, n, m, alpha, ramsey_k, ramsey_lb, what="#159"):
    check_param(n, "n", what)
    check_param(m, "m", what)
    check_param(alpha, "alpha", what)
    check_param(ramsey_k, "ramsey_k", what)
    check_param(ramsey_lb, "ramsey_lb", what)
    if ramsey_k != alpha + 1:
        fail("ramsey", "%s: ramsey_k=%d must equal alpha+1=%d" % (what, ramsey_k, alpha + 1))
    if ramsey_lb != n + 1:
        fail("ramsey", "%s: ramsey_lb=%d must equal n+1=%d" % (what, ramsey_lb, n + 1))
    header, edges = parse_witness(data, 3, 2, what)
    check_header(header, (n, m, alpha), ("n", "m", "alpha"), what)
    adj = build_adjacency(n, edges)
    check_c4_free(n, adj, what)
    size, set_mask = exact_independence(n, adj)
    # Explicit check of the recovered attaining independent set.
    if set_mask < 0 or set_mask >> n:
        fail("alpha", "%s: recovered set leaves the vertex range" % what)
    members = [v for v in range(n) if (set_mask >> v) & 1]
    if len(members) != size:
        fail("alpha", "%s: recovered set has %d vertices, solver reported %d"
             % (what, len(members), size))
    inside = 0
    for u, v in edges:
        if (set_mask >> u) & 1 and (set_mask >> v) & 1:
            inside += 1
    if inside != 0:
        fail("alpha", "%s: recovered set contains %d edges" % (what, inside))
    for v in members:
        if adj[v] & set_mask:
            fail("alpha", "%s: recovered set is not independent at vertex %d" % (what, v))
    if size != alpha:
        fail("alpha", "%s: exact independence number is %d, claimed alpha=%d"
             % (what, size, alpha))
    if len(members) != alpha:
        fail("alpha", "%s: attaining set size %d != alpha=%d" % (what, len(members), alpha))
    return ("n=%d m=%d C_4-free, alpha=%d exact (attaining set checked) => R(C_4,K_%d) >= %d"
            % (n, m, alpha, ramsey_k, ramsey_lb))


# --------------------------------------------------------------------------
# Manifest, catalog and filesystem checks
# --------------------------------------------------------------------------

_HEX = frozenset("0123456789abcdef")


def check_rel_path(path):
    """Validate a manifest-relative path; return its components."""
    if type(path) is not str or path == "":
        fail("path", "witness path must be a non-empty string")
    if "\x00" in path:
        fail("path", "null byte in witness path")
    if "\\" in path:
        fail("path", "backslash in witness path %r" % path)
    if path.startswith("/") or os.path.isabs(path):
        fail("path", "absolute witness path %r" % path)
    if len(path) > 1 and path[1] == ":":
        fail("path", "drive-qualified witness path %r" % path)
    parts = path.split("/")
    for part in parts:
        if part == "" or part == "." or part == "..":
            fail("path", "forbidden path component in %r" % path)
    return parts


def validate_entry_schema(entry, where):
    if type(entry) is not dict:
        fail("manifest", "%s: witness entry must be an object" % where)
    problem = entry.get("problem")
    if type(problem) is not str or problem not in ENTRY_KEYS:
        fail("manifest", "%s: unknown problem %r" % (where, problem))
    keys = ENTRY_KEYS[problem]
    if set(entry.keys()) != set(keys):
        fail("manifest", "%s: entry keys %s differ from required %s"
             % (where, sorted(entry.keys()), sorted(keys)))
    check_rel_path(entry["path"])
    sha = entry["sha256"]
    if type(sha) is not str or len(sha) != 64:
        fail("manifest", "%s: sha256 must be 64 hex characters" % where)
    for ch in sha:
        if ch not in _HEX:
            fail("manifest", "%s: sha256 must be lowercase hex" % where)
    for key in keys:
        if key in ("problem", "path", "sha256"):
            continue
        value = entry[key]
        if type(value) is not int or value < 0:
            fail("manifest", "%s: field %s must be a non-negative integer" % (where, key))


def validate_catalog(catalog):
    seen = set()
    for idx, entry in enumerate(catalog):
        validate_entry_schema(entry, "catalog[%d]" % idx)
        if entry["path"] in seen:
            fail("manifest", "catalog: duplicate path %r" % entry["path"])
        seen.add(entry["path"])


def load_json_strict(raw):
    def pairs_hook(pairs):
        out = {}
        for key, value in pairs:
            if key in out:
                fail("manifest", "duplicate JSON key %r" % key)
            out[key] = value
        return out

    def bad_constant(name):
        fail("manifest", "forbidden JSON constant %r" % name)

    try:
        text = raw.decode("utf-8")
        return json.loads(text, object_pairs_hook=pairs_hook, parse_constant=bad_constant)
    except VerifyBError:
        raise
    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
        fail("manifest", "manifest is not valid JSON: %s" % exc)


def validate_manifest(obj, wave, problems, catalog):
    """Manifest must match the pinned catalog exactly (content and order)."""
    validate_catalog(catalog)
    if type(obj) is not dict:
        fail("manifest", "manifest top level must be an object")
    want_top = {"wave", "problems", "witness_count", "witnesses"}
    if set(obj.keys()) != want_top:
        fail("manifest", "manifest top-level keys %s differ from %s"
             % (sorted(obj.keys()), sorted(want_top)))
    if type(obj["wave"]) is not str or obj["wave"] != wave:
        fail("manifest", "wave must be %r" % wave)
    probs = obj["problems"]
    if type(probs) is not list or len(probs) != len(problems):
        fail("manifest", "problems must be the list %s" % list(problems))
    for got, want in zip(probs, problems):
        if type(got) is not str or got != want:
            fail("manifest", "problems must be the list %s" % list(problems))
    count = obj["witness_count"]
    if type(count) is not int or count != len(catalog):
        fail("manifest", "witness_count must be the integer %d" % len(catalog))
    witnesses = obj["witnesses"]
    if type(witnesses) is not list:
        fail("manifest", "witnesses must be a list")
    if len(witnesses) != count:
        fail("manifest", "witnesses has %d entries, witness_count is %d"
             % (len(witnesses), count))
    seen = set()
    for idx, entry in enumerate(witnesses):
        where = "witnesses[%d]" % idx
        validate_entry_schema(entry, where)
        if entry["path"] in seen:
            fail("manifest", "%s: duplicate path %r" % (where, entry["path"]))
        seen.add(entry["path"])
        pinned = catalog[idx]
        if set(entry.keys()) != set(pinned.keys()):
            fail("manifest", "%s: keys differ from pinned catalog entry" % where)
        for key in pinned:
            got = entry[key]
            want = pinned[key]
            if type(got) is not type(want) or got != want:
                fail("manifest", "%s: field %s=%r differs from pinned %r"
                     % (where, key, got, want))


def read_witness(base_dir, rel_path, nbytes, sha256_hex):
    """Read a witness without following symlinks; check exact length and hash."""
    parts = check_rel_path(rel_path)
    cur = base_dir
    last = len(parts) - 1
    for idx, part in enumerate(parts):
        cur = os.path.join(cur, part)
        try:
            st = os.lstat(cur)
        except (OSError, ValueError) as exc:
            fail("file", "cannot stat %r: %s" % (rel_path, exc))
        if stat.S_ISLNK(st.st_mode):
            fail("symlink", "symlink in witness path %r (component %r)" % (rel_path, part))
        if idx < last:
            if not stat.S_ISDIR(st.st_mode):
                fail("file", "path component %r of %r is not a directory" % (part, rel_path))
        elif not stat.S_ISREG(st.st_mode):
            fail("file", "witness %r is not a regular file" % rel_path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
    try:
        fd = os.open(cur, flags)
    except OSError as exc:
        fail("file", "cannot open %r: %s" % (rel_path, exc))
    try:
        with os.fdopen(fd, "rb") as handle:
            st = os.fstat(handle.fileno())
            if not stat.S_ISREG(st.st_mode):
                fail("file", "witness %r is not a regular file" % rel_path)
            data = handle.read(nbytes + 1)
    except OSError as exc:
        fail("file", "cannot read %r: %s" % (rel_path, exc))
    if len(data) != nbytes:
        fail("bytes", "witness %r has %s bytes on disk, pinned %d"
             % (rel_path, (">%d" % nbytes) if len(data) > nbytes else str(len(data)), nbytes))
    digest = hashlib.sha256(data).hexdigest()
    if digest != sha256_hex:
        fail("sha256", "witness %r sha256 %s differs from pinned %s"
             % (rel_path, digest, sha256_hex))
    return data


def verify_entry(entry, data):
    problem = entry["problem"]
    what = "#%s %s" % (problem, entry["path"])
    if problem == "714":
        return verify_714(data, entry["n"], entry["m"], what)
    if problem == "712":
        return verify_712(data, entry["n"], entry["m"], entry["missing"], what)
    if problem == "159":
        return verify_159(data, entry["n"], entry["m"], entry["alpha"],
                          entry["ramsey_k"], entry["ramsey_lb"], what)
    fail("manifest", "unknown problem %r" % problem)


def verify_wave(manifest_path, wave, problems, catalog):
    """Full pipeline.  Returns a list of (problem, path, description)."""
    try:
        st = os.lstat(manifest_path)
    except (OSError, ValueError) as exc:
        fail("file", "cannot lstat manifest %r: %s" % (manifest_path, exc))
    if stat.S_ISLNK(st.st_mode):
        fail("symlink", "manifest %r must not be a symlink" % (manifest_path,))
    if not stat.S_ISREG(st.st_mode):
        fail("file", "manifest %r is not a regular file" % (manifest_path,))
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(manifest_path, flags)
    except (OSError, ValueError) as exc:
        fail("file", "cannot open manifest %r: %s" % (manifest_path, exc))
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            fail("file", "opened manifest %r is not a regular file" % (manifest_path,))
        with os.fdopen(fd, "rb") as handle:
            fd = -1
            raw = handle.read(MAX_MANIFEST_BYTES + 1)
    except VerifyBError:
        raise
    except (OSError, ValueError) as exc:
        fail("file", "cannot read manifest %r: %s" % (manifest_path, exc))
    finally:
        if fd >= 0:
            os.close(fd)
    if len(raw) > MAX_MANIFEST_BYTES:
        fail("manifest", "manifest is too large")
    obj = load_json_strict(raw)
    validate_manifest(obj, wave, problems, catalog)
    base_dir = os.path.dirname(os.path.abspath(manifest_path))
    results = []
    for entry in catalog:
        data = read_witness(base_dir, entry["path"], entry["bytes"], entry["sha256"])
        results.append((entry["problem"], entry["path"], verify_entry(entry, data)))
    return results


# --------------------------------------------------------------------------
# Self-test helpers (construction of small graphs and hypergraphs)
# --------------------------------------------------------------------------

def _norm_edges(pairs):
    out = set()
    for u, v in pairs:
        if u != v:
            out.add((u, v) if u < v else (v, u))
    return sorted(out)


def _doc(header, records):
    lines = [" ".join(str(x) for x in header)]
    for rec in records:
        lines.append(" ".join(str(x) for x in rec))
    return ("\n".join(lines) + "\n").encode("ascii")


def _g714(n, pairs):
    edges = _norm_edges(pairs)
    return _doc((n, len(edges)), edges), n, len(edges)


def _g159(n, pairs, alpha):
    edges = _norm_edges(pairs)
    return _doc((n, len(edges), alpha), edges), n, len(edges)


def _h712(n, triples):
    recs = sorted(set(tuple(sorted(t)) for t in triples))
    return _doc((n, len(recs)), recs), n, len(recs)


def _kab(a, b, offset=0):
    return [(offset + i, offset + a + j) for i in range(a) for j in range(b)]


def _bip(part_a, part_b):
    return [(x, y) for x in part_a for y in part_b]


def _cycle(n, offset=0):
    return [(offset + i, offset + (i + 1) % n) for i in range(n)]


def _path(n):
    return [(i, i + 1) for i in range(n - 1)]


def _star(leaves):
    return [(0, i) for i in range(1, leaves + 1)]


def _complete(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def _petersen():
    out = []
    for i in range(5):
        out.append((i, (i + 1) % 5))
        out.append((i, i + 5))
        out.append((5 + i, 5 + (i + 2) % 5))
    return out


def _heawood():
    out = []
    for i in range(14):
        out.append((i, (i + 1) % 14))
        if i % 2 == 0:
            out.append((i, (i + 5) % 14))
    return out


def _octahedron():
    return [(i, j) for i in range(6) for j in range(i + 1, 6) if i + j != 5]


def _friendship(k):
    out = []
    for i in range(k):
        a = 1 + 2 * i
        out.extend([(0, a), (0, a + 1), (a, a + 1)])
    return out


def _all_triples(vertices):
    vs = sorted(vertices)
    return [(vs[i], vs[j], vs[k]) for i in range(len(vs))
            for j in range(i + 1, len(vs)) for k in range(j + 1, len(vs))]


def _two_part_triples(n, split):
    """All triples meeting both {0..split-1} and {split..n-1}: K_5^(3)-free."""
    out = []
    for t in _all_triples(range(n)):
        low = sum(1 for x in t if x < split)
        if 0 < low < 3:
            out.append(t)
    return out


def _is_c4_free(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & adj[v]).bit_count() > 1:
                return False
    return True


def _pseudo_c4_free(n, seed):
    """Deterministic greedy C_4-free graph from a linear congruential stream."""
    pairs = _complete(n)
    state = seed
    for i in range(len(pairs) - 1, 0, -1):
        state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        j = (state >> 33) % (i + 1)
        pairs[i], pairs[j] = pairs[j], pairs[i]
    adj = [0] * n
    kept = []
    for u, v in pairs:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        if _is_c4_free(n, adj):
            kept.append((u, v))
        else:
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
    return kept


def _brute_alpha(n, pairs):
    """Independent subset-enumeration cross-check (self-test only, small n)."""
    adj = build_adjacency(n, _norm_edges(pairs))
    ok = bytearray(1 << n)
    ok[0] = 1
    best = 0
    for mask in range(1, 1 << n):
        low = mask & -mask
        v = low.bit_length() - 1
        if ok[mask ^ low] and not (adj[v] & mask):
            ok[mask] = 1
            size = mask.bit_count()
            if size > best:
                best = size
    return best


def _parser_attacks(header, recs, arity):
    """Byte-level corruptions of a valid witness; each must be rejected."""
    n = header[0]
    head = " ".join(str(x) for x in header)
    rows = [" ".join(str(x) for x in r) for r in recs]
    first = recs[0]
    last = recs[-1]

    def doc(h, rs):
        return ("\n".join([h] + rs) + "\n").encode("utf-8")

    def hm(delta):
        hh = list(header)
        hh[1] += delta
        return " ".join(str(x) for x in hh)

    def rep(idx, line):
        rs = list(rows)
        rs[idx] = line
        return rs

    def tok(rec, j, text):
        parts = [str(x) for x in rec]
        parts[j] = text
        return " ".join(parts)

    good = doc(head, rows)
    return [
        ("empty-file", b""),
        ("lone-newline", b"\n"),
        ("no-trailing-newline", good[:-1]),
        ("header-trailing-space", doc(head + " ", rows)),
        ("header-leading-space", doc(" " + head, rows)),
        ("header-leading-zero", doc("0" + head, rows)),
        ("header-plus-sign", doc("+" + head, rows)),
        ("header-minus-sign", doc("-" + head, rows)),
        ("header-double-space", doc(head.replace(" ", "  ", 1), rows)),
        ("header-missing-field", doc(head.rsplit(" ", 1)[0], rows)),
        ("header-extra-field", doc(head + " 0", rows)),
        ("header-tab-separator", doc(head.replace(" ", "\t", 1), rows)),
        ("header-carriage-return", doc(head + "\r", rows)),
        ("header-m-too-large", doc(hm(1), rows)),
        ("header-m-too-small", doc(hm(-1), rows)),
        ("extra-blank-line-at-end", good + b"\n"),
        ("blank-line-in-middle", doc(head, rows[:1] + [""] + rows[1:])),
        ("blank-line-at-start", b"\n" + good),
        ("space-only-line", doc(hm(1), rows + [" "])),
        ("duplicate-last-record", doc(hm(1), rows + [rows[-1]])),
        ("duplicate-first-record", doc(hm(1), [rows[0]] + rows)),
        ("self-loop-record", doc(head, rep(-1, tok(last, arity - 1, str(last[arity - 2]))))),
        ("unsorted-records", doc(head, [rows[1], rows[0]] + rows[2:])),
        ("reversed-record", doc(head, rep(0, " ".join(str(x) for x in reversed(first))))),
        ("vertex-equal-n", doc(head, rep(-1, tok(last, arity - 1, str(n))))),
        ("vertex-far-out-of-range", doc(head, rep(-1, tok(last, arity - 1, str(n + 100))))),
        ("negative-vertex", doc(head, rep(0, tok(first, 0, "-1")))),
        ("noncanonical-leading-zero", doc(head, rep(0, tok(first, arity - 1,
                                                           "0" + str(first[arity - 1]))))),
        ("noncanonical-plus-sign", doc(head, rep(0, tok(first, arity - 1,
                                                        "+" + str(first[arity - 1]))))),
        ("noncanonical-double-zero", doc(head, rep(0, tok(first, 0, "0" + str(first[0]))))),
        ("record-trailing-space", doc(head, rep(0, rows[0] + " "))),
        ("record-leading-space", doc(head, rep(0, " " + rows[0]))),
        ("record-double-space", doc(head, rep(0, rows[0].replace(" ", "  ", 1)))),
        ("record-tab-separator", doc(head, rep(0, rows[0].replace(" ", "\t", 1)))),
        ("crlf-line-endings", good.replace(b"\n", b"\r\n")),
        ("non-ascii-byte", good[:-1] + b"\xff\n"),
        ("nul-byte", good[:-1] + b"\x00\n"),
        ("extra-token-in-record", doc(head, rep(-1, rows[-1] + " " + str(n - 1)))),
        ("missing-token-in-record", doc(head, rep(0, rows[0].rsplit(" ", 1)[0]))),
        ("hex-token", doc(head, rep(0, tok(first, arity - 1, "0x" + str(first[arity - 1]))))),
        ("float-token", doc(head, rep(0, tok(first, arity - 1, str(first[arity - 1]) + ".0")))),
        ("unicode-digit-token", doc(head, rep(0, tok(first, arity - 1, "\u0663")))),
        ("oversized-integer-token", doc(head, rep(-1, tok(last, arity - 1, "1" + "0" * 30)))),
        ("underscore-integer-token", doc(head, rep(0, tok(first, arity - 1,
                                                          str(first[arity - 1]) + "_0")))),
    ]


def _write_file(path, data):
    parent = os.path.dirname(path)
    if not os.path.isdir(parent):
        os.makedirs(parent)
    with open(path, "wb") as handle:
        handle.write(data)


def _mk_entry(problem, path, data, params):
    entry = {"problem": problem, "path": path, "bytes": len(data),
             "sha256": hashlib.sha256(data).hexdigest()}
    entry.update(params)
    return entry


_TEST_WAVE = "selftest_wave"
_TEST_PROBLEMS = ("714", "712", "159")


def _manifest_obj(wave, problems, catalog):
    return {"wave": wave, "problems": list(problems), "witness_count": len(catalog),
            "witnesses": [dict(e) for e in catalog]}


# --------------------------------------------------------------------------
# Self-test
# --------------------------------------------------------------------------

def run_self_test():
    """Run all controls.  Returns (negative_count, positive_count)."""
    negatives = []      # (name, allowed_codes, callable)
    positives = []      # (name, callable)

    def neg(name, codes, fn):
        negatives.append((name, codes, fn))

    def pos(name, fn):
        positives.append((name, fn))

    # ---------------- positive controls: #714 ----------------
    k23 = _g714(5, _kab(2, 3))
    p714 = [
        ("empty-n0", _g714(0, [])),
        ("single-vertex", _g714(1, [])),
        ("edgeless-n7", _g714(7, [])),
        ("K_{2,3}", k23),
        ("K_{3,3}-minus-edge", _g714(6, [e for e in _kab(3, 3) if e != (2, 5)])),
        ("K_{2,5}", _g714(7, _kab(2, 5))),
        ("K_5", _g714(5, _complete(5))),
        ("C_6", _g714(6, _cycle(6))),
        ("Petersen", _g714(10, _petersen())),
        ("octahedron", _g714(6, _octahedron())),
        ("star-K_{1,6}", _g714(7, _star(6))),
        ("Heawood", _g714(14, _heawood())),
        ("K_{2,3}-with-isolated-vertices", _g714(9, _kab(2, 3))),
    ]
    for name, (data, n, m) in p714:
        pos("714/" + name, lambda data=data, n=n, m=m: verify_714(data, n, m))

    # ---------------- positive controls: #712 ----------------
    k53_minus = _h712(5, _all_triples(range(5))[:-1])
    p712 = [
        ("empty-n0", _h712(0, [])),
        ("empty-n2", _h712(2, [])),
        ("single-triple-n3", _h712(3, [(0, 1, 2)])),
        ("complete-n4", _h712(4, _all_triples(range(4)))),
        ("K_5^3-minus-edge", k53_minus),
        ("K_5^3-minus-first-edge", _h712(5, _all_triples(range(5))[1:])),
        ("edgeless-n6", _h712(6, [])),
        ("two-part-n6", _h712(6, _two_part_triples(6, 3))),
        ("two-part-n7", _h712(7, _two_part_triples(7, 3))),
        ("two-part-n8", _h712(8, _two_part_triples(8, 4))),
        ("two-part-n9", _h712(9, _two_part_triples(9, 4))),
        ("two-part-n10", _h712(10, _two_part_triples(10, 5))),
    ]
    for name, (data, n, m) in p712:
        pos("712/" + name,
            lambda data=data, n=n, m=m: verify_712(data, n, m, comb3(n) - m))

    # ---------------- positive controls: #159 ----------------
    c5 = _g159(5, _cycle(5), 2)
    fixed159 = [
        ("empty-n0", 0, [], 0),
        ("single-vertex", 1, [], 1),
        ("edgeless-n5", 5, [], 5),
        ("K_2", 2, [(0, 1)], 1),
        ("K_3", 3, _complete(3), 1),
        ("P_4", 4, _path(4), 2),
        ("C_5", 5, _cycle(5), 2),
        ("C_6", 6, _cycle(6), 3),
        ("C_7", 7, _cycle(7), 3),
        ("star-K_{1,4}", 5, _star(4), 4),
        ("Petersen", 10, _petersen(), 4),
        ("Heawood", 14, _heawood(), 7),
        ("friendship-3", 7, _friendship(3), 3),
        ("two-triangles", 6, _complete(3) + [(3, 4), (3, 5), (4, 5)], 2),
        ("C_5-plus-C_7", 12, _cycle(5) + _cycle(7, 5), 5),
    ]
    for name, n, pairs, alpha in fixed159:
        data, n2, m = _g159(n, pairs, alpha)
        pos("159/" + name, lambda data=data, n=n2, m=m, alpha=alpha:
            verify_159(data, n, m, alpha, alpha + 1, n + 1))
        if n <= 14:
            brute = _brute_alpha(n, pairs)
            if brute != alpha:
                fail("selftest", "brute-force alpha %d != expected %d for %s"
                     % (brute, alpha, name))
    pseudo = []
    for n, seed in ((6, 11), (8, 23), (9, 37), (10, 41), (11, 53), (12, 67), (13, 79)):
        pairs = _pseudo_c4_free(n, seed)
        alpha = _brute_alpha(n, pairs)
        pseudo.append((n, pairs, alpha))
        data, n2, m = _g159(n, pairs, alpha)
        pos("159/pseudo-random-c4-free-n%d" % n, lambda data=data, n=n2, m=m, alpha=alpha:
            verify_159(data, n, m, alpha, alpha + 1, n + 1))

    # ---------------- negative controls: parser attacks ----------------
    k23_edges = _norm_edges(_kab(2, 3))
    for name, data in _parser_attacks((5, 6), k23_edges, 2):
        neg("714/parse/" + name, ("parse",), lambda data=data: verify_714(data, 5, 6))
    neg("714/header-n-mismatch", ("header",), lambda: verify_714(k23[0], 6, 6))
    neg("714/header-m-mismatch", ("header",), lambda: verify_714(k23[0], 5, 7))
    neg("714/param-bool", ("param",), lambda: verify_714(k23[0], True, 6))
    neg("714/data-not-bytes", ("parse",), lambda: verify_714(k23[0].decode("ascii"), 5, 6))

    k53_recs = _all_triples(range(5))[:-1]
    for name, data in _parser_attacks((5, 9), k53_recs, 3):
        neg("712/parse/" + name, ("parse",), lambda data=data: verify_712(data, 5, 9, 1))
    neg("712/header-n-mismatch", ("header",), lambda: verify_712(k53_minus[0], 6, 9, 11))
    neg("712/header-m-mismatch", ("header",), lambda: verify_712(k53_minus[0], 5, 8, 2))

    c5_edges = _norm_edges(_cycle(5))
    for name, data in _parser_attacks((5, 5, 2), c5_edges, 2):
        neg("159/parse/" + name, ("parse",), lambda data=data: verify_159(data, 5, 5, 2, 3, 6))
    neg("159/header-n-mismatch", ("header",), lambda: verify_159(c5[0], 6, 5, 2, 3, 7))
    neg("159/header-m-mismatch", ("header",), lambda: verify_159(c5[0], 5, 6, 2, 3, 6))
    neg("159/two-field-header", ("parse",),
        lambda: verify_159(_doc((5, 5), c5_edges), 5, 5, 2, 3, 6))
    neg("714/three-field-header", ("parse",), lambda: verify_714(c5[0], 5, 5))

    # ---------------- negative controls: #714 mathematics ----------------
    for n in range(6, 13):
        data, n2, m = _g714(n, _bip((0, 1, 2), (n - 3, n - 2, n - 1)))
        neg("714/K33-on-%d-vertices" % n, ("k33",),
            lambda data=data, n=n2, m=m: verify_714(data, n, m))
    inject714 = [
        ("K33-interleaved-parts", 6, _bip((0, 2, 4), (1, 3, 5))),
        ("K33-injected-into-Petersen", 10, _petersen() + _bip((0, 2, 8), (1, 3, 7))),
        ("K33-injected-into-C12", 12, _cycle(12) + _bip((1, 5, 9), (3, 7, 11))),
        ("K33-injected-into-star", 13, _star(12) + _bip((4, 5, 6), (10, 11, 12))),
        ("K33-injected-into-Heawood", 14, _heawood() + _bip((0, 6, 13), (3, 8, 11))),
        ("K33-injected-into-K25", 10, _kab(2, 5) + _bip((2, 3, 4), (7, 8, 9))),
        ("K_{3,4}", 7, _kab(3, 4)),
        ("K_{4,4}", 8, _kab(4, 4)),
        ("K_6", 6, _complete(6)),
        ("K_7", 7, _complete(7)),
        ("K33-plus-pendant-path", 9, _kab(3, 3) + [(5, 6), (6, 7), (7, 8)]),
        ("octahedron-plus-apex", 7, _octahedron() + [(6, i) for i in range(6)]),
    ]
    for name, n, pairs in inject714:
        data, n2, m = _g714(n, pairs)
        neg("714/" + name, ("k33",), lambda data=data, n=n2, m=m: verify_714(data, n, m))

    # ---------------- negative controls: #712 mathematics ----------------
    for n in range(5, 9):
        data, n2, m = _h712(n, _all_triples(range(5)))
        neg("712/K53-on-%d-vertices" % n, ("k53",),
            lambda data=data, n=n2, m=m: verify_712(data, n, m, comb3(n) - m))
    for n in range(6, 9):
        data, n2, m = _h712(n, _all_triples(range(n)))
        neg("712/complete-3-graph-n%d" % n, ("k53",),
            lambda data=data, n=n2, m=m: verify_712(data, n, m, 0))
    inject712 = [
        ("K53-on-last-five-of-8", 8, _all_triples(range(3, 8))),
        ("K53-on-scattered-set-n9", 9, _all_triples((0, 2, 4, 6, 8))),
        ("K53-injected-into-two-part-n7", 7,
         _two_part_triples(7, 3) + _all_triples((0, 1, 2, 3, 4))),
        ("K53-injected-into-two-part-n8", 8,
         _two_part_triples(8, 4) + _all_triples((3, 4, 5, 6, 7))),
        ("K53-injected-into-two-part-n9", 9,
         _two_part_triples(9, 4) + _all_triples((0, 1, 4, 5, 6))),
        ("K53-injected-into-two-part-n10", 10,
         _two_part_triples(10, 5) + _all_triples((5, 6, 7, 8, 9))),
        ("K_6^3-minus-edge", 6, _all_triples(range(6))[:-1]),
    ]
    for name, n, triples in inject712:
        data, n2, m = _h712(n, triples)
        neg("712/" + name, ("k53",),
            lambda data=data, n=n2, m=m: verify_712(data, n, m, comb3(n) - m))
    tp8 = _h712(8, _two_part_triples(8, 4))
    neg("712/missing-count-too-high", ("missing",),
        lambda: verify_712(tp8[0], tp8[1], tp8[2], comb3(8) - tp8[2] + 1))
    neg("712/missing-count-too-low", ("missing",),
        lambda: verify_712(tp8[0], tp8[1], tp8[2], comb3(8) - tp8[2] - 1))
    neg("712/missing-count-zero", ("missing",),
        lambda: verify_712(k53_minus[0], 5, 9, 0))
    neg("712/missing-count-equals-m", ("missing",),
        lambda: verify_712(k53_minus[0], 5, 9, 9))

    # ---------------- negative controls: #159 mathematics ----------------
    c4_cases = [
        ("C_4", 4, _cycle(4)),
        ("K_{2,3}", 5, _kab(2, 3)),
        ("K_4", 4, _complete(4)),
        ("C4-injected-into-C5", 5, _cycle(5) + [(0, 2)]),
        ("C4-injected-into-Petersen", 10, _petersen() + [(0, 2)]),
        ("C4-injected-into-Heawood", 14, _heawood() + [(0, 3)]),
        ("C4-injected-into-C7", 7, _cycle(7) + [(0, 3), (0, 4)]),
        ("C4-plus-isolated-vertices", 9, _cycle(4, 5)),
        ("C4-injected-into-friendship", 7, _friendship(3) + [(1, 3)]),
    ]
    for name, n, pairs in c4_cases:
        alpha = _brute_alpha(n, pairs)
        data, n2, m = _g159(n, pairs, alpha)
        neg("159/" + name, ("c4",), lambda data=data, n=n2, m=m, alpha=alpha:
            verify_159(data, n, m, alpha, alpha + 1, n + 1))
    alpha_cases = [("C_5", 5, _cycle(5), 2), ("Petersen", 10, _petersen(), 4),
                   ("edgeless-n5", 5, [], 5), ("P_4", 4, _path(4), 2),
                   ("Heawood", 14, _heawood(), 7), ("friendship-3", 7, _friendship(3), 3)]
    alpha_cases.append(("pseudo-n12", pseudo[5][0], pseudo[5][1], pseudo[5][2]))
    for name, n, pairs, alpha in alpha_cases:
        for label, claimed in (("too-low", alpha - 1), ("too-high", alpha + 1)):
            data, n2, m = _g159(n, pairs, claimed)
            neg("159/alpha-%s-%s" % (label, name), ("alpha",),
                lambda data=data, n=n2, m=m, claimed=claimed:
                verify_159(data, n, m, claimed, claimed + 1, n + 1))
    neg("159/ramsey_k-too-high", ("ramsey",), lambda: verify_159(c5[0], 5, 5, 2, 4, 6))
    neg("159/ramsey_k-equals-alpha", ("ramsey",), lambda: verify_159(c5[0], 5, 5, 2, 2, 6))
    neg("159/ramsey_lb-equals-n", ("ramsey",), lambda: verify_159(c5[0], 5, 5, 2, 3, 5))
    neg("159/ramsey_lb-too-high", ("ramsey",), lambda: verify_159(c5[0], 5, 5, 2, 3, 7))
    neg("159/ramsey-fields-swapped", ("ramsey",), lambda: verify_159(c5[0], 5, 5, 2, 6, 3))

    # ---------------- controls on the pinned catalog (in memory) ----------------
    def pinned():
        return _manifest_obj(WAVE, PROBLEMS, CATALOG)

    def pinned_case(mutate):
        obj = pinned()
        mutate(obj)
        validate_manifest(obj, WAVE, PROBLEMS, CATALOG)

    def flip_hash(obj, idx):
        sha = obj["witnesses"][idx]["sha256"]
        obj["witnesses"][idx]["sha256"] = ("0" if sha[0] != "0" else "1") + sha[1:]

    def swap_entries(obj, i, j):
        w = obj["witnesses"]
        w[i], w[j] = w[j], w[i]

    def bump(obj, idx, key, delta):
        obj["witnesses"][idx][key] += delta

    pos("pinned/catalog-is-self-consistent", lambda: pinned_case(lambda obj: None))
    pos("pinned/catalog-json-round-trip", lambda: validate_manifest(
        load_json_strict(json.dumps(pinned()).encode("utf-8")), WAVE, PROBLEMS, CATALOG))
    if len(CATALOG) != 15:
        fail("selftest", "pinned catalog must hold exactly 15 witnesses")
    neg("pinned/drop-last-witness", ("manifest",),
        lambda: pinned_case(lambda obj: obj["witnesses"].pop()))
    neg("pinned/drop-first-witness-and-fix-count", ("manifest",),
        lambda: pinned_case(lambda obj: (obj["witnesses"].pop(0),
                                         obj.__setitem__("witness_count", 14))))
    neg("pinned/flip-hash-e714", ("manifest",), lambda: pinned_case(lambda obj: flip_hash(obj, 0)))
    neg("pinned/flip-hash-e712", ("manifest",), lambda: pinned_case(lambda obj: flip_hash(obj, 7)))
    neg("pinned/flip-hash-e159", ("manifest",), lambda: pinned_case(lambda obj: flip_hash(obj, 14)))
    neg("pinned/bytes-plus-one", ("manifest",),
        lambda: pinned_case(lambda obj: bump(obj, 3, "bytes", 1)))
    neg("pinned/n-plus-one", ("manifest",), lambda: pinned_case(lambda obj: bump(obj, 4, "n", 1)))
    neg("pinned/m-minus-one", ("manifest",), lambda: pinned_case(lambda obj: bump(obj, 9, "m", -1)))
    neg("pinned/missing-plus-one", ("manifest",),
        lambda: pinned_case(lambda obj: bump(obj, 5, "missing", 1)))
    neg("pinned/alpha-minus-one", ("manifest",),
        lambda: pinned_case(lambda obj: bump(obj, 12, "alpha", -1)))
    neg("pinned/swap-two-entries", ("manifest",),
        lambda: pinned_case(lambda obj: swap_entries(obj, 0, 1)))
    neg("pinned/rename-witness-file", ("manifest",), lambda: pinned_case(
        lambda obj: obj["witnesses"][2].__setitem__("path", "witnesses/e714_n26_m132.txt")))
    neg("pinned/duplicate-entry", ("manifest",), lambda: pinned_case(
        lambda obj: obj["witnesses"].__setitem__(1, dict(obj["witnesses"][0]))))

    # ---------------- direct path-safety controls ----------------
    for name, path in (("dotdot-prefix", "../x.txt"), ("dotdot-inside", "witnesses/../x.txt"),
                       ("absolute", "/etc/passwd"), ("backslash", "witnesses\\x.txt"),
                       ("nul-byte", "witnesses/x\x00.txt"), ("dot-component", "./witnesses/x.txt"),
                       ("empty-component", "witnesses//x.txt"), ("empty", ""),
                       ("trailing-slash", "witnesses/x.txt/"), ("drive-letter", "C:/x.txt")):
        neg("path/" + name, ("path",), lambda path=path: check_rel_path(path))
    neg("path/not-a-string", ("path",), lambda: check_rel_path(7))
    pos("path/plain-relative", lambda: check_rel_path("witnesses/e714_n22_m105.txt"))

    # ---------------- filesystem / manifest tampering controls ----------------
    base_files = (
        ("714", "witnesses/t714.txt", k23[0], {"n": 5, "m": 6}),
        ("712", "witnesses/t712.txt", k53_minus[0], {"n": 5, "m": 9, "missing": 1}),
        ("159", "witnesses/t159.txt", c5[0],
         {"n": 5, "m": 5, "alpha": 2, "ramsey_k": 3, "ramsey_lb": 6}),
    )
    k33_bytes = _g714(6, _kab(3, 3))[0]
    counter = [0]

    def fs_case(root, mutate):
        """Build a fresh mini wave, apply 'mutate', run the full pipeline."""
        outer = os.path.join(root, "case%03d" % counter[0])
        counter[0] += 1
        wave_dir = os.path.join(outer, "wave")
        os.makedirs(os.path.join(wave_dir, "witnesses"))
        catalog = []
        for problem, rel, data, params in base_files:
            _write_file(os.path.join(wave_dir, *rel.split("/")), data)
            catalog.append(_mk_entry(problem, rel, data, params))
        state = {"outer": outer, "dir": wave_dir, "catalog": catalog,
                 "manifest": None, "raw": None, "skip_manifest": False}
        state["manifest"] = _manifest_obj(_TEST_WAVE, _TEST_PROBLEMS, catalog)
        mutate(state)
        manifest_path = os.path.join(wave_dir, "manifest.json")
        if not state["skip_manifest"]:
            raw = state["raw"]
            if raw is None:
                raw = json.dumps(state["manifest"], indent=2).encode("utf-8")
            if state.get("symlink_manifest"):
                real_m = os.path.join(state["outer"], "real_manifest.json")
                _write_file(real_m, raw)
                os.symlink(real_m, manifest_path)
            elif state.get("dir_manifest"):
                os.mkdir(manifest_path)
            else:
                _write_file(manifest_path, raw)
        return verify_wave(manifest_path, _TEST_WAVE, _TEST_PROBLEMS, tuple(state["catalog"]))

    def wit(state, idx):
        return state["manifest"]["witnesses"][idx]

    def disk(state, idx):
        return os.path.join(state["dir"], *state["catalog"][idx]["path"].split("/"))

    def set_field(idx, key, value):
        return lambda state: wit(state, idx).__setitem__(key, value)

    def set_top(key, value):
        return lambda state: state["manifest"].__setitem__(key, value)

    def set_raw(raw):
        return lambda state: state.__setitem__("raw", raw)

    def m_missing_entry(state):
        state["manifest"]["witnesses"].pop()

    def m_missing_entry_count_fixed(state):
        state["manifest"]["witnesses"].pop(0)
        state["manifest"]["witness_count"] = 2

    def m_extra_entry(state):
        data = _g714(1, [])[0]
        _write_file(os.path.join(state["dir"], "witnesses", "extra.txt"), data)
        state["manifest"]["witnesses"].append(
            _mk_entry("714", "witnesses/extra.txt", data, {"n": 1, "m": 0}))

    def m_extra_entry_count_fixed(state):
        m_extra_entry(state)
        state["manifest"]["witness_count"] = 4

    def m_duplicate_appended(state):
        state["manifest"]["witnesses"].append(dict(wit(state, 0)))
        state["manifest"]["witness_count"] = 4

    def m_duplicate_replacing(state):
        state["manifest"]["witnesses"][1] = dict(wit(state, 0))

    def m_duplicate_in_catalog_too(state):
        state["manifest"]["witnesses"][1] = dict(wit(state, 0))
        state["catalog"][1] = dict(state["catalog"][0])

    def m_reorder(state):
        w = state["manifest"]["witnesses"]
        w[0], w[2] = w[2], w[0]

    def m_wrong_hash(state):
        sha = wit(state, 0)["sha256"]
        wit(state, 0)["sha256"] = ("0" if sha[0] != "0" else "1") + sha[1:]

    def m_uppercase_hash(state):
        wit(state, 0)["sha256"] = wit(state, 0)["sha256"].upper()
        state["catalog"][0]["sha256"] = state["catalog"][0]["sha256"].upper()

    def m_extra_key(state):
        wit(state, 0)["note"] = "x"

    def m_missing_key(state):
        del wit(state, 2)["ramsey_lb"]

    def m_extra_top_key(state):
        state["manifest"]["comment"] = "x"

    def m_missing_top_key(state):
        del state["manifest"]["wave"]

    def m_no_manifest(state):
        state["skip_manifest"] = True

    def m_duplicate_json_key(state):
        text = json.dumps(state["manifest"])
        state["raw"] = ('{"wave": "other", ' + text[1:]).encode("utf-8")

    def m_trailing_garbage(state):
        state["raw"] = json.dumps(state["manifest"]).encode("utf-8") + b"\n{}"

    def m_nan(state):
        text = json.dumps(state["manifest"])
        state["raw"] = text.replace('"witness_count": 3', '"witness_count": NaN').encode("utf-8")

    def d_alter_same_length(state):
        data = state_bytes(state, 0)
        _write_file(disk(state, 0), data.replace(b"0 2\n", b"0 1\n", 1))

    def state_bytes(state, idx):
        with open(disk(state, idx), "rb") as handle:
            return handle.read()

    def d_append_byte(state):
        _write_file(disk(state, 1), state_bytes(state, 1) + b"\n")

    def d_truncate(state):
        _write_file(disk(state, 2), state_bytes(state, 2)[:-1])

    def d_empty(state):
        _write_file(disk(state, 2), b"")

    def d_missing_file(state):
        os.unlink(disk(state, 1))

    def d_symlink_witness(state):
        target = os.path.join(state["dir"], "witnesses", "real714.txt")
        os.replace(disk(state, 0), target)
        os.symlink("real714.txt", disk(state, 0))

    def d_symlink_witness_absolute_target(state):
        target = os.path.join(state["outer"], "real159.txt")
        os.replace(disk(state, 2), target)
        os.symlink(target, disk(state, 2))

    def d_symlink_subdir(state):
        os.replace(os.path.join(state["dir"], "witnesses"), os.path.join(state["dir"], "real_w"))
        os.symlink("real_w", os.path.join(state["dir"], "witnesses"), target_is_directory=True)

    def d_symlink_nested_subdir(state):
        data = state_bytes(state, 0)
        _write_file(os.path.join(state["dir"], "witnesses", "real_sub", "t714.txt"), data)
        os.symlink("real_sub", os.path.join(state["dir"], "witnesses", "sub"),
                   target_is_directory=True)
        repath(state, 0, "witnesses/sub/t714.txt")

    def d_witness_is_directory(state):
        os.unlink(disk(state, 0))
        os.mkdir(disk(state, 0))

    def repath(state, idx, new_path):
        state["catalog"][idx]["path"] = new_path
        wit(state, idx)["path"] = new_path

    def p_dotdot(state):
        _write_file(os.path.join(state["outer"], "outside.txt"), state_bytes(state, 0))
        repath(state, 0, "../outside.txt")

    def p_dotdot_inside(state):
        repath(state, 0, "witnesses/../witnesses/t714.txt")

    def p_absolute(state):
        repath(state, 0, os.path.abspath(disk(state, 0)).replace("\\", "/"))

    def p_backslash(state):
        repath(state, 0, "witnesses\\t714.txt")

    def p_nul(state):
        repath(state, 0, "witnesses/t714.txt\x00")

    def p_dot_component(state):
        repath(state, 0, "./witnesses/t714.txt")

    def p_empty_component(state):
        repath(state, 0, "witnesses//t714.txt")

    def p_empty(state):
        repath(state, 0, "")

    def p_trailing_slash(state):
        repath(state, 0, "witnesses/")

    def p_file_as_directory(state):
        repath(state, 0, "witnesses/t712.txt/t714.txt")

    def p_nested_ok(state):
        data = state_bytes(state, 0)
        _write_file(os.path.join(state["dir"], "witnesses", "deep", "er", "t714.txt"), data)
        repath(state, 0, "witnesses/deep/er/t714.txt")

    def e_replace_witness(idx, problem, data, params):
        def mutate(state):
            _write_file(disk(state, idx), data)
            entry = _mk_entry(problem, state["catalog"][idx]["path"], data, params)
            state["catalog"][idx] = entry
            state["manifest"]["witnesses"][idx] = dict(entry)
        return mutate

    def e_catalog_param(idx, key, value):
        def mutate(state):
            state["catalog"][idx][key] = value
            wit(state, idx)[key] = value
        return mutate

    fs_negatives = [
        ("manifest/missing-entry", ("manifest",), m_missing_entry),
        ("manifest/missing-entry-count-adjusted", ("manifest",), m_missing_entry_count_fixed),
        ("manifest/extra-entry", ("manifest",), m_extra_entry),
        ("manifest/extra-entry-count-adjusted", ("manifest",), m_extra_entry_count_fixed),
        ("manifest/duplicate-entry-appended", ("manifest",), m_duplicate_appended),
        ("manifest/duplicate-entry-replacing", ("manifest",), m_duplicate_replacing),
        ("manifest/duplicate-entry-also-in-catalog", ("manifest",), m_duplicate_in_catalog_too),
        ("manifest/reordered-entries", ("manifest",), m_reorder),
        ("manifest/wrong-hash", ("manifest",), m_wrong_hash),
        ("manifest/uppercase-hash", ("manifest",), m_uppercase_hash),
        ("manifest/wrong-bytes", ("manifest",), set_field(0, "bytes", len(k23[0]) + 1)),
        ("manifest/wrong-n", ("manifest",), set_field(0, "n", 6)),
        ("manifest/wrong-m", ("manifest",), set_field(0, "m", 5)),
        ("manifest/wrong-missing", ("manifest",), set_field(1, "missing", 2)),
        ("manifest/wrong-alpha", ("manifest",), set_field(2, "alpha", 3)),
        ("manifest/wrong-ramsey_k", ("manifest",), set_field(2, "ramsey_k", 4)),
        ("manifest/wrong-ramsey_lb", ("manifest",), set_field(2, "ramsey_lb", 7)),
        ("manifest/wrong-problem-label", ("manifest",), set_field(0, "problem", "159")),
        ("manifest/unknown-problem-label", ("manifest",), set_field(0, "problem", "999")),
        ("manifest/altered-filename", ("manifest",), set_field(0, "path", "witnesses/u714.txt")),
        ("manifest/n-as-float", ("manifest",), set_field(0, "n", 5.0)),
        ("manifest/n-as-string", ("manifest",), set_field(0, "n", "5")),
        ("manifest/n-as-bool", ("manifest",), set_field(0, "n", True)),
        ("manifest/n-negative", ("manifest",), set_field(0, "n", -5)),
        ("manifest/bytes-null", ("manifest",), set_field(0, "bytes", None)),
        ("manifest/sha256-not-string", ("manifest",), set_field(0, "sha256", 0)),
        ("manifest/path-not-string", ("path",), set_field(0, "path", 3)),
        ("manifest/extra-key-in-entry", ("manifest",), m_extra_key),
        ("manifest/missing-key-in-entry", ("manifest",), m_missing_key),
        ("manifest/entry-not-object", ("manifest",),
         lambda state: state["manifest"]["witnesses"].__setitem__(0, "witnesses/t714.txt")),
        ("manifest/wrong-wave", ("manifest",), set_top("wave", "erdos_1227_w7")),
        ("manifest/problems-reordered", ("manifest",), set_top("problems", ["712", "714", "159"])),
        ("manifest/problems-extra", ("manifest",), set_top("problems", ["714", "712", "159", "1"])),
        ("manifest/problems-as-ints", ("manifest",), set_top("problems", [714, 712, 159])),
        ("manifest/witness_count-wrong", ("manifest",), set_top("witness_count", 4)),
        ("manifest/witness_count-string", ("manifest",), set_top("witness_count", "3")),
        ("manifest/witness_count-float", ("manifest",), set_top("witness_count", 3.0)),
        ("manifest/witnesses-not-list", ("manifest",), set_top("witnesses", {})),
        ("manifest/extra-top-level-key", ("manifest",), m_extra_top_key),
        ("manifest/missing-top-level-key", ("manifest",), m_missing_top_key),
        ("manifest/top-level-list", ("manifest",), set_raw(b"[]")),
        ("manifest/invalid-json", ("manifest",), set_raw(b"{\"wave\": ")),
        ("manifest/empty-file", ("manifest",), set_raw(b"")),
        ("manifest/invalid-utf8", ("manifest",), set_raw(b"\xff\xfe{}")),
        ("manifest/duplicate-json-key", ("manifest",), m_duplicate_json_key),
        ("manifest/trailing-garbage", ("manifest",), m_trailing_garbage),
        ("manifest/nan-constant", ("manifest",), m_nan),
        ("manifest/file-absent", ("file",), m_no_manifest),
        ("disk/content-altered-same-length", ("sha256",), d_alter_same_length),
        ("disk/byte-appended", ("bytes",), d_append_byte),
        ("disk/file-truncated", ("bytes",), d_truncate),
        ("disk/file-emptied", ("bytes",), d_empty),
        ("disk/file-missing", ("file",), d_missing_file),
        ("disk/witness-is-directory", ("file",), d_witness_is_directory),
        ("disk/symlink-manifest", ("symlink",),
         lambda state: state.__setitem__("symlink_manifest", True)),
        ("disk/manifest-is-directory", ("file",),
         lambda state: state.__setitem__("dir_manifest", True)),
        ("disk/symlink-witness", ("symlink",), d_symlink_witness),
        ("disk/symlink-witness-absolute-target", ("symlink",), d_symlink_witness_absolute_target),
        ("disk/symlink-subdir", ("symlink",), d_symlink_subdir),
        ("disk/symlink-nested-subdir", ("symlink",), d_symlink_nested_subdir),
        ("fspath/dotdot-to-existing-file", ("path",), p_dotdot),
        ("fspath/dotdot-inside-path", ("path",), p_dotdot_inside),
        ("fspath/absolute-path-to-existing-file", ("path",), p_absolute),
        ("fspath/backslash-separator", ("path",), p_backslash),
        ("fspath/nul-byte", ("path",), p_nul),
        ("fspath/dot-component", ("path",), p_dot_component),
        ("fspath/empty-component", ("path",), p_empty_component),
        ("fspath/empty-path", ("path",), p_empty),
        ("fspath/trailing-slash", ("path",), p_trailing_slash),
        ("fspath/regular-file-as-directory", ("file",), p_file_as_directory),
        ("e2e/hash-consistent-K33-witness", ("k33",),
         e_replace_witness(0, "714", k33_bytes, {"n": 6, "m": 9})),
        ("e2e/hash-consistent-K53-witness", ("k53",),
         e_replace_witness(1, "712", _h712(5, _all_triples(range(5)))[0],
                           {"n": 5, "m": 10, "missing": 0})),
        ("e2e/hash-consistent-C4-witness", ("c4",),
         e_replace_witness(2, "159", _g159(4, _cycle(4), 2)[0],
                           {"n": 4, "m": 4, "alpha": 2, "ramsey_k": 3, "ramsey_lb": 5})),
        ("e2e/hash-consistent-wrong-alpha-witness", ("alpha",),
         e_replace_witness(2, "159", _g159(5, _cycle(5), 3)[0],
                           {"n": 5, "m": 5, "alpha": 3, "ramsey_k": 4, "ramsey_lb": 6})),
        ("e2e/catalog-wrong-missing", ("missing",), e_catalog_param(1, "missing", 2)),
        ("e2e/catalog-wrong-ramsey_k", ("ramsey",), e_catalog_param(2, "ramsey_k", 2)),
        ("e2e/catalog-wrong-ramsey_lb", ("ramsey",), e_catalog_param(2, "ramsey_lb", 5)),
        ("e2e/catalog-wrong-n", ("header",), e_catalog_param(0, "n", 6)),
        ("e2e/witness-under-wrong-problem", ("parse", "header"),
         e_replace_witness(0, "714", c5[0], {"n": 5, "m": 5})),
    ]
    fs_positives = [
        ("e2e/mini-wave-baseline", lambda state: None),
        ("e2e/mini-wave-nested-directories", p_nested_ok),
        ("e2e/mini-wave-compact-json",
         lambda state: state.__setitem__(
             "raw", json.dumps(state["manifest"], separators=(",", ":")).encode("utf-8"))),
    ]

    # ---------------- execute ----------------
    names = set()
    for name, _codes, _fn in negatives:
        names.add("N:" + name)
    for name, _fn in positives:
        names.add("P:" + name)
    for name, _codes, _fn in fs_negatives:
        names.add("N:" + name)
    for name, _fn in fs_positives:
        names.add("P:" + name)
    total_neg = len(negatives) + len(fs_negatives)
    total_pos = len(positives) + len(fs_positives)
    if len(names) != total_neg + total_pos:
        fail("selftest", "control names are not distinct")
    if total_neg < MIN_NEGATIVE_CONTROLS:
        fail("selftest", "only %d negative controls defined" % total_neg)
    if total_pos < MIN_POSITIVE_CONTROLS:
        fail("selftest", "only %d positive controls defined" % total_pos)

    def run_negative(name, codes, fn):
        try:
            fn()
        except VerifyBError as exc:
            if exc.code not in codes:
                fail("selftest", "negative control %r rejected for the wrong reason: %s"
                     % (name, exc))
            return
        fail("selftest", "negative control %r was NOT rejected" % name)

    def run_positive(name, fn):
        try:
            fn()
        except VerifyBError as exc:
            fail("selftest", "positive control %r failed: %s" % (name, exc))

    neg_done = 0
    pos_done = 0
    for name, fn in positives:
        run_positive(name, fn)
        pos_done += 1
    for name, codes, fn in negatives:
        run_negative(name, codes, fn)
        neg_done += 1
    with tempfile.TemporaryDirectory(prefix="verify_b_selftest_") as root:
        root = os.path.realpath(root)
        for name, mutate in fs_positives:
            run_positive(name, lambda mutate=mutate: fs_case(root, mutate))
            pos_done += 1
        for name, codes, mutate in fs_negatives:
            run_negative(name, codes, lambda mutate=mutate: fs_case(root, mutate))
            neg_done += 1
    if neg_done != total_neg or pos_done != total_pos:
        fail("selftest", "not every control was executed")
    return neg_done, pos_done


# --------------------------------------------------------------------------
# Command line
# --------------------------------------------------------------------------

def main(argv):
    if len(argv) != 2:
        sys.stderr.write("usage: python3 -O verify_b.py manifest.json\n")
        return 2
    if sys.getrecursionlimit() < 20000:
        sys.setrecursionlimit(20000)
    try:
        neg_done, pos_done = run_self_test()
        results = verify_wave(argv[1], WAVE, PROBLEMS, CATALOG)
        if len(results) != len(CATALOG):
            fail("manifest", "not every pinned witness was verified")
    except VerifyBError as exc:
        sys.stderr.write("FAIL: %s\n" % exc)
        return 1
    except Exception as exc:        # any unexpected error is also a failure
        sys.stderr.write("FAIL: unexpected %s: %s\n" % (type(exc).__name__, exc))
        return 3
    print("verify_b.py (Method B)  wave=%s  problems=%s" % (WAVE, ",".join(PROBLEMS)))
    for problem, path, text in results:
        print("  [OK] #%s %s: %s" % (problem, path, text))
    print("self-test: %d negative controls rejected, %d positive controls passed"
          % (neg_done, pos_done))
    print("PASS: %d/%d witnesses verified (bytes, SHA-256, structure, extremal property)"
          % (len(results), len(CATALOG)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
