#!/usr/bin/env python3
"""Standalone Method A verifier for the erdos_1227_w9 witnesses (#112, #791, #170).

Usage:  python3 -O verify_a.py [manifest.json]

Exit status: 0 = every witness and every built-in control passed,
             1 = something failed, 2 = bad command line.

Standard library only, integer arithmetic only.  Every check raises Reject
explicitly, so running under -O removes nothing.

Method A:
  #112  TT_3-freeness by out-neighbourhood set disjointness; independence
        number by Tomita-style branch and bound for a maximum clique of the
        complement, bounded by greedy sequential colouring.
  #791  set of all pairwise sums must contain 0..N.
  #170  set of all pairwise differences must equal 1..N.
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
from itertools import combinations, permutations

WAVE = "erdos_1227_w9"
PROBLEMS = ["112", "791", "170"]
WITNESS_COUNT = 15
MIN_NEGATIVE = 220
MIN_POSITIVE = 30
MAX_MANIFEST_BYTES = 1 << 20
MAX_WITNESS_BYTES = 1 << 24


class Reject(Exception):
    """A verification failure with a stable machine-readable code."""

    def __init__(self, code, detail=""):
        super().__init__(code + (": " + detail if detail else ""))
        self.code = code
        self.detail = detail


def p112(path, n, m, alpha):
    return {"problem": "112", "path": path, "n": n, "m": m, "alpha": alpha,
            "ramsey_n": alpha + 1, "ramsey_lb": n + 1}


def pset(problem, path, n, k):
    return {"problem": problem, "path": path, "n": n, "k": k}


CATALOG = (
    p112("witnesses/e112_n28_a5.txt", 28, 140, 5),
    p112("witnesses/e112_n38_a6.txt", 38, 228, 6),
    p112("witnesses/e112_n46_a7.txt", 46, 322, 7),
    p112("witnesses/e112_n60_a8.txt", 60, 480, 8),
    p112("witnesses/e112_n67_a9.txt", 67, 603, 9),
    pset("791", "witnesses/e791_n100_k17.txt", 100, 17),
    pset("791", "witnesses/e791_n150_k21.txt", 150, 21),
    pset("791", "witnesses/e791_n200_k25.txt", 200, 25),
    pset("791", "witnesses/e791_n250_k28.txt", 250, 28),
    pset("791", "witnesses/e791_n300_k31.txt", 300, 31),
    pset("170", "witnesses/e170_n250_k27.txt", 250, 27),
    pset("170", "witnesses/e170_n300_k31.txt", 300, 31),
    pset("170", "witnesses/e170_n350_k32.txt", 350, 32),
    pset("170", "witnesses/e170_n400_k35.txt", 400, 35),
    pset("170", "witnesses/e170_n450_k38.txt", 450, 38),
)

# --------------------------------------------------------------------------
# Text parsing
# --------------------------------------------------------------------------

NUM = r"(0|[1-9][0-9]{0,8})"
RE_NUM = re.compile(NUM)
RE_ARC = re.compile(NUM + " " + NUM)
RE_LIST = re.compile(NUM + "(?: " + NUM + ")*")
RE_H112 = re.compile("# problem=112 n=" + NUM + " m=" + NUM + " alpha=" + NUM
                     + " ramsey_n=" + NUM + " ramsey_lb=" + NUM)
RE_HSET = {p: re.compile("# problem=" + p + " n=" + NUM + " k=" + NUM)
           for p in ("791", "170")}
MIS_PREFIX = "# max_independent_set: "


def split_lines(raw):
    if not raw:
        raise Reject("file-empty")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise Reject("not-ascii") from None
    if not text.endswith("\n"):
        raise Reject("final-newline")
    return text[:-1].split("\n")


def parse_header(line, regex, fields, expected):
    match = regex.fullmatch(line)
    if match is None:
        raise Reject("header-format", repr(line[:80]))
    values = dict(zip(fields, map(int, match.groups())))
    for name in fields:
        if values[name] != expected[name]:
            raise Reject("header-mismatch", "%s=%d, manifest says %d"
                         % (name, values[name], expected[name]))
    return values


def parse_int_list(text, code):
    if RE_LIST.fullmatch(text) is None:
        raise Reject(code, repr(text[:80]))
    return [int(tok) for tok in text.split(" ")]


def check_increasing(values, prefix):
    for a, b in zip(values, values[1:]):
        if a == b:
            raise Reject(prefix + "-duplicate", str(a))
        if a > b:
            raise Reject(prefix + "-order", "%d before %d" % (a, b))


# --------------------------------------------------------------------------
# Erdos #112
# --------------------------------------------------------------------------

def parse_arcs(lines, n):
    arcs = []
    seen = set()
    prev = None
    for line in lines:
        match = RE_ARC.fullmatch(line)
        if match is None:
            raise Reject("arc-format", repr(line[:80]))
        u, v = int(match.group(1)), int(match.group(2))
        if u >= n or v >= n:
            raise Reject("arc-range", line)
        if u == v:
            raise Reject("arc-loop", line)
        if (u, v) in seen:
            raise Reject("arc-duplicate", line)
        if prev is not None and (u, v) < prev:
            raise Reject("arc-order", line)
        if (v, u) in seen:
            raise Reject("arc-bidirected", line)
        prev = (u, v)
        seen.add(prev)
        arcs.append(prev)
    return arcs


def check_tt3_free(n, arcs):
    out_adj = [set() for _ in range(n)]
    for u, v in arcs:
        out_adj[u].add(v)
    for u, v in arcs:
        if not out_adj[u].isdisjoint(out_adj[v]):
            w = min(out_adj[u] & out_adj[v])
            raise Reject("tt3", "%d->%d->%d" % (u, v, w))


def undirected(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def maximum_independent_set(n, adj):
    """Exact: maximum clique of the complement, Tomita-style."""
    everything = set(range(n))
    comp = [everything - adj[v] - {v} for v in range(n)]
    best = []

    def colour_order(cand):
        # Vertices in one class are pairwise non-adjacent in comp, so a clique
        # inside the first c classes has at most c vertices.
        classes = []
        for v in cand:
            for cls in classes:
                if comp[v].isdisjoint(cls):
                    cls.append(v)
                    break
            else:
                classes.append([v])
        return [(v, c) for c, cls in enumerate(classes, 1) for v in cls]

    def expand(clique, cand):
        nonlocal best
        if len(clique) > len(best):
            best = list(clique)
        alive = set(cand)
        for v, colour in reversed(colour_order(cand)):
            if len(clique) + colour <= len(best):
                return
            alive.discard(v)
            keep = alive & comp[v]
            clique.append(v)
            expand(clique, [w for w in cand if w in keep])
            clique.pop()

    expand([], sorted(range(n), key=lambda v: (-len(comp[v]), v)))
    return sorted(best)


def check_independent(vertices, adj):
    for a, b in combinations(vertices, 2):
        if b in adj[a]:
            raise Reject("mis-dependent", "%d and %d are adjacent" % (a, b))


def check_alpha(n, adj, alpha):
    found = maximum_independent_set(n, adj)
    check_independent(found, adj)
    if len(found) != alpha:
        raise Reject("alpha-mismatch",
                     "computed %d, claimed %d" % (len(found), alpha))


def verify_112(raw, expected):
    lines = split_lines(raw)
    head = parse_header(lines[0], RE_H112,
                        ("n", "m", "alpha", "ramsey_n", "ramsey_lb"), expected)
    n, m, alpha = head["n"], head["m"], head["alpha"]
    if n < 1 or alpha < 1:
        raise Reject("header-domain", "need n >= 1 and alpha >= 1")
    if head["ramsey_n"] != alpha + 1 or head["ramsey_lb"] != n + 1:
        raise Reject("header-ramsey", lines[0])
    if len(lines) != m + 2:
        raise Reject("line-count", "%d lines, expected %d"
                     % (len(lines), m + 2))
    if not lines[-1].startswith(MIS_PREFIX):
        raise Reject("mis-format", repr(lines[-1][:80]))
    arcs = parse_arcs(lines[1:-1], n)
    mis = parse_int_list(lines[-1][len(MIS_PREFIX):], "mis-format")
    if len(mis) != alpha:
        raise Reject("mis-size", "%d vertices, alpha=%d" % (len(mis), alpha))
    if max(mis) >= n:
        raise Reject("mis-range", str(max(mis)))
    check_increasing(mis, "mis")

    check_tt3_free(n, arcs)
    adj = undirected(n, arcs)
    check_independent(mis, adj)
    check_alpha(n, adj, alpha)
    return "n=%d m=%d TT_3-free, alpha=%d exactly" % (n, m, alpha)


# --------------------------------------------------------------------------
# Erdos #791 and #170
# --------------------------------------------------------------------------

def parse_set_file(raw, problem, expected):
    lines = split_lines(raw)
    head = parse_header(lines[0], RE_HSET[problem], ("n", "k"), expected)
    if len(lines) != 2:
        raise Reject("line-count", "%d lines, expected 2" % len(lines))
    values = parse_int_list(lines[1], "element-format")
    if len(values) != head["k"]:
        raise Reject("element-count", "%d elements, k=%d"
                     % (len(values), head["k"]))
    if max(values) > head["n"]:
        raise Reject("element-range", str(max(values)))
    check_increasing(values, "element")
    return head["n"], head["k"], values


def verify_791(raw, expected):
    n, k, basis = parse_set_file(raw, "791", expected)
    sums = {a + b for a in basis for b in basis}
    target = set(range(n + 1))
    if not target.issubset(sums):
        raise Reject("sums-missing", "first=%d" % min(target - sums))
    return "n=%d k=%d all sums 0..%d present" % (n, k, n)


def verify_170(raw, expected):
    n, k, marks = parse_set_file(raw, "170", expected)
    if marks[0] != 0:
        raise Reject("endpoint-zero", "first mark is %d" % marks[0])
    if marks[-1] != n:
        raise Reject("endpoint-n", "last mark is %d" % marks[-1])
    diffs = {a - b for i, b in enumerate(marks) for a in marks[i + 1:]}
    target = set(range(1, n + 1))
    if diffs != target:
        raise Reject("diffs-mismatch", "first=%d" % min(diffs ^ target))
    return "n=%d k=%d differences are exactly 1..%d" % (n, k, n)


VERIFIERS = {"112": verify_112, "791": verify_791, "170": verify_170}

# --------------------------------------------------------------------------
# Manifest structure
# --------------------------------------------------------------------------


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise Reject("json-duplicate-key", repr(key))
        result[key] = value
    return result


def strict_json_int(token):
    if RE_NUM.fullmatch(token) is None:
        raise Reject("json-number", token[:40])
    return int(token)


def no_json_number(token):
    raise Reject("json-number", token[:40])


def check_path(path):
    if type(path) is not str:
        raise Reject("path-type")
    if not path:
        raise Reject("path-empty")
    if "\0" in path:
        raise Reject("path-nul")
    if "\\" in path:
        raise Reject("path-backslash", repr(path))
    if path.startswith("/") or re.match("[A-Za-z]:", path):
        raise Reject("path-absolute", repr(path))
    if any(part in ("", ".", "..") for part in path.split("/")):
        raise Reject("path-segment", repr(path))


def check_entry(entry, pinned):
    if type(entry) is not dict:
        raise Reject("entry-type")
    if "path" in entry:
        check_path(entry["path"])
    if set(entry) != set(pinned) | {"bytes", "sha256"}:
        raise Reject("entry-keys", ",".join(map(ascii, sorted(entry))))
    for key, want in pinned.items():
        if type(entry[key]) is not type(want):
            raise Reject("entry-value-type", key)
        if entry[key] != want:
            raise Reject("catalog", "%s: %s is %s, pinned %s"
                         % (pinned["path"], key, ascii(entry[key]),
                            ascii(want)))
    if type(entry["bytes"]) is not int or not (
            1 <= entry["bytes"] <= MAX_WITNESS_BYTES):
        raise Reject("bytes-field", ascii(entry["bytes"]))
    digest = entry["sha256"]
    if type(digest) is not str or not re.fullmatch("[0-9a-f]{64}", digest):
        raise Reject("sha256-field", ascii(digest))


def parse_manifest(raw, catalog=CATALOG):
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise Reject("json-encoding") from None
    try:
        doc = json.loads(text, object_pairs_hook=unique_object,
                         parse_int=strict_json_int, parse_float=no_json_number,
                         parse_constant=no_json_number)
    except (ValueError, RecursionError) as exc:
        raise Reject("json-syntax", type(exc).__name__) from None
    if type(doc) is not dict:
        raise Reject("manifest-type")
    if set(doc) != {"wave", "problems", "witness_count", "witnesses"}:
        raise Reject("manifest-keys", ",".join(map(ascii, sorted(doc))))
    if doc["wave"] != WAVE:
        raise Reject("manifest-wave", ascii(doc["wave"]))
    if doc["problems"] != PROBLEMS:
        raise Reject("manifest-problems", ascii(doc["problems"]))
    if type(doc["witness_count"]) is not int or (
            doc["witness_count"] != WITNESS_COUNT):
        raise Reject("manifest-count", ascii(doc["witness_count"]))
    entries = doc["witnesses"]
    if type(entries) is not list:
        raise Reject("witnesses-type")
    if len(entries) != WITNESS_COUNT or len(catalog) != WITNESS_COUNT:
        raise Reject("witnesses-length", str(len(entries)))
    for entry, pinned in zip(entries, catalog):
        check_entry(entry, pinned)
    return entries


# --------------------------------------------------------------------------
# Filesystem access
# --------------------------------------------------------------------------

def lstat_or_reject(path, prefix):
    try:
        return os.lstat(path)
    except (OSError, ValueError) as exc:
        raise Reject(prefix + "-missing", type(exc).__name__) from None


def read_regular(path, prefix, limit):
    """Read a regular file without ever following a final symlink."""
    before = lstat_or_reject(path, prefix)
    if stat.S_ISLNK(before.st_mode):
        raise Reject(prefix + "-symlink", ascii(path))
    if not stat.S_ISREG(before.st_mode):
        raise Reject(prefix + "-nonregular", ascii(path))
    flags = os.O_RDONLY
    for name in ("O_NOFOLLOW", "O_NONBLOCK", "O_CLOEXEC", "O_BINARY"):
        flags |= getattr(os, name, 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise Reject(prefix + "-open", type(exc).__name__) from None
    with os.fdopen(fd, "rb") as handle:
        after = os.fstat(handle.fileno())
        if not stat.S_ISREG(after.st_mode):
            raise Reject(prefix + "-nonregular", ascii(path))
        if (before.st_dev, before.st_ino) != (after.st_dev, after.st_ino):
            raise Reject(prefix + "-replaced", ascii(path))
        try:
            raw = handle.read(limit + 1)
        except OSError as exc:
            raise Reject(prefix + "-read", type(exc).__name__) from None
    if len(raw) > limit:
        raise Reject(prefix + "-bytes", "more than %d bytes" % limit)
    return raw


def read_witness(base, entry):
    check_path(entry["path"])
    parts = entry["path"].split("/")
    current = base
    for part in parts[:-1]:
        current = os.path.join(current, part)
        mode = lstat_or_reject(current, "witness").st_mode
        if stat.S_ISLNK(mode):
            raise Reject("witness-symlink", ascii(current))
        if not stat.S_ISDIR(mode):
            raise Reject("witness-parent", ascii(current))
    raw = read_regular(os.path.join(current, parts[-1]), "witness",
                       entry["bytes"])
    if len(raw) != entry["bytes"]:
        raise Reject("witness-bytes", "%d on disk, manifest says %d"
                     % (len(raw), entry["bytes"]))
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        raise Reject("witness-sha256", entry["path"])
    return raw


def verify_tree(manifest_path, catalog=CATALOG):
    entries = parse_manifest(
        read_regular(manifest_path, "manifest", MAX_MANIFEST_BYTES), catalog)
    base = os.path.dirname(manifest_path) or os.curdir
    report = []
    for entry in entries:
        try:
            raw = read_witness(base, entry)
            note = VERIFIERS[entry["problem"]](raw, entry)
        except Reject as exc:
            raise Reject(exc.code, "%s [%s]"
                         % (exc.detail, entry["path"])) from None
        report.append((entry["problem"], entry["path"], note))
    return report


# --------------------------------------------------------------------------
# Built-in controls
# --------------------------------------------------------------------------

class Suite:
    """Runs controls.  A negative passes only on its expected Reject code."""

    def __init__(self):
        self.negative = 0
        self.positive = 0
        self.failures = []
        self.names = set()
        self.inputs = set()

    def _register(self, name, key):
        fresh = name not in self.names and key not in self.inputs
        self.names.add(name)
        self.inputs.add(key)
        if not fresh:
            self.failures.append(name + ": control is not distinct")
        return fresh

    def reject(self, name, code, key, func, *args, detail=None):
        if not self._register(name, key):
            return
        try:
            func(*args)
        except Reject as exc:
            if exc.code != code:
                self.failures.append("%s: expected %s, got %s"
                                     % (name, code, exc))
            elif detail is not None and exc.detail != detail:
                self.failures.append("%s: expected detail %r, got %r"
                                     % (name, detail, exc.detail))
            else:
                self.negative += 1
        except Exception as exc:  # a crash is not a clean rejection
            self.failures.append("%s: crashed with %r" % (name, exc))
        else:
            self.failures.append(name + ": wrongly ACCEPTED")

    def accept(self, name, key, func, *args):
        if not self._register(name, key):
            return
        try:
            func(*args)
        except Exception as exc:
            self.failures.append("%s: wrongly rejected: %r" % (name, exc))
        else:
            self.positive += 1

    def file(self, problem, name, code, raw, expected, detail=None):
        """Control on a whole witness file; code None means must accept."""
        if type(raw) is str:
            raw = raw.encode("utf-8")
        name = problem + " " + name
        key = (problem, raw, tuple(sorted(expected.items())))
        if code is None:
            self.accept(name, key, VERIFIERS[problem], raw, expected)
        else:
            self.reject(name, code, key, VERIFIERS[problem], raw, expected,
                        detail=detail)


def text_112(n, arcs, alpha, mis):
    lines = ["# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d"
             % (n, len(arcs), alpha, alpha + 1, n + 1)]
    lines += ["%d %d" % arc for arc in arcs]
    lines.append(MIS_PREFIX + " ".join(map(str, mis)))
    return "\n".join(lines) + "\n"


def text_set(problem, n, values):
    return "# problem=%s n=%d k=%d\n%s\n" % (
        problem, n, len(values), " ".join(map(str, values)))


def cycle(n):
    return sorted((i, (i + 1) % n) for i in range(n))


def blowup(size):
    """Cyclic triangle with each vertex replaced by `size` twins."""
    return sorted((p * size + i, (p + 1) % 3 * size + j)
                  for p in range(3) for i in range(size) for j in range(size))


def brute_mis(n, arcs):
    masks = [0] * n
    for u, v in arcs:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    best = 0
    for subset in range(1 << n):
        if subset.bit_count() > best.bit_count() and all(
                not (subset >> v & 1 and masks[v] & subset)
                for v in range(n)):
            best = subset
    return [v for v in range(n) if best >> v & 1]


def random_tt3_free(n, seed, attempts):
    """Deterministic pseudo-random TT_3-free oriented graph."""
    arcs = set()
    state = seed
    for _ in range(attempts):
        state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        u, v = (state >> 33) % n, (state >> 48) % n
        if u == v or (u, v) in arcs or (v, u) in arcs:
            continue
        trial = arcs | {(u, v)}
        if not any((u2, w) in trial for u2, v2 in trial
                   for v3, w in trial if v3 == v2):
            arcs = trial
    return sorted(arcs)


def bad_encodings(good):
    """Byte-level corruptions shared by all three file formats."""
    first, rest = good.split("\n", 1)
    return [
        ("empty file", "file-empty", b""),
        ("lone newline", "header-format", b"\n"),
        ("no final newline", "final-newline", good[:-1]),
        ("CR instead of final LF", "final-newline", good[:-1] + "\r"),
        ("CRLF line endings", "header-format", good.replace("\n", "\r\n")),
        ("UTF-8 BOM", "not-ascii", b"\xef\xbb\xbf" + good.encode()),
        ("invalid UTF-8 byte", "not-ascii", good.encode()[:-1] + b"\xff\n"),
        ("UTF-16 encoding", "not-ascii", good.encode("utf-16")),
        ("Arabic-Indic digit", "not-ascii", first + "\n\u0661" + rest),
        ("NUL in header", "header-format", first + "\0\n" + rest),
        ("leading blank line", "header-format", "\n" + good),
        ("header only", "line-count", first + "\n"),
        ("trailing blank line", "line-count", good + "\n"),
        ("trailing garbage line", "line-count", good + "garbage\n"),
        ("trailing comment line", "line-count", good + "# end\n"),
        ("blank line after header", "line-count", first + "\n\n" + rest),
        ("duplicated header", "line-count", first + "\n" + good),
        ("header missing", "header-format", rest),
    ]


def bad_headers(header):
    """Malformed variants of a valid header line."""
    return [
        ("no hash", header[2:]),
        ("no space after hash", "#" + header[2:]),
        ("double hash", "#" + header),
        ("leading space", " " + header),
        ("trailing space", header + " "),
        ("trailing field", header + " x=1"),
        ("double space", header.replace(" n=", "  n=")),
        ("tab separator", header.replace(" n=", "\tn=")),
        ("uppercase key", header.replace(" n=", " N=")),
        ("other problem", re.sub("problem=[0-9]+", "problem=113", header)),
        ("no problem", re.sub("problem=[0-9]+ ", "", header)),
        ("no n", re.sub(" n=[0-9]+", "", header)),
        ("repeated n", re.sub("( n=[0-9]+)", r"\1\1", header)),
        ("empty n", re.sub(" n=[0-9]+", " n=", header)),
        ("leading zero", header.replace(" n=", " n=0")),
        ("plus sign", header.replace(" n=", " n=+")),
        ("negative n", header.replace(" n=", " n=-")),
        ("hex n", header.replace(" n=", " n=0x")),
        ("decimal n", re.sub("( n=[0-9]+)", r"\1.0", header)),
        ("exponent n", re.sub("( n=[0-9]+)", r"\1e0", header)),
        ("underscore n", re.sub("( n=[0-9]+)", r"\1_0", header)),
        ("huge n", header.replace(" n=", " n=" + "9" * 5000)),
        ("colon for equals", header.replace(" n=", " n:")),
        ("comma separated", header.replace(" n=", ", n=")),
    ]


def controls_112(suite):
    def case(name, code, n, arcs, alpha, mis, detail=None):
        suite.file("112", name, code, text_112(n, arcs, alpha, mis),
                   p112("x", n, len(arcs), alpha), detail)

    # ----- positives: hand-known graphs
    case("single vertex", None, 1, [], 1, [0])
    case("two isolated vertices", None, 2, [], 2, [0, 1])
    case("one arc", None, 2, [(0, 1)], 1, [1])
    case("one backward arc", None, 2, [(1, 0)], 1, [0])
    case("empty graph on 25", None, 25, [], 25, list(range(25)))
    case("cyclic triangle", None, 3, [(0, 1), (1, 2), (2, 0)], 1, [0])
    case("reversed cyclic triangle", None, 3, [(0, 2), (1, 0), (2, 1)], 1, [2])
    for n in range(4, 11):
        case("directed cycle C%d" % n, None, n, cycle(n), n // 2,
             list(range(0, n - 1, 2)))
    for size in range(2, 7):
        case("cyclic blow-up %d" % size, None, 3 * size, blowup(size), size,
             list(range(size)))
    case("complete bipartite 4+6", None, 10,
         [(u, v) for u in range(4) for v in range(4, 10)], 6,
         list(range(4, 10)))
    case("directed path on 9", None, 9, [(i, i + 1) for i in range(8)], 5,
         [0, 2, 4, 6, 8])
    petersen = sorted([(i, (i + 1) % 5) for i in range(5)]
                      + [(i, i + 5) for i in range(5)]
                      + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    case("Petersen", None, 10, petersen, 4, [0, 2, 8, 9])
    # ----- positives: solver against exhaustive subset enumeration
    for seed in range(1, 11):
        n = 8 + seed % 5
        arcs = random_tt3_free(n, seed, 60)
        mis = brute_mis(n, arcs)
        case("random graph %d vs brute force" % seed, None, n, arcs,
             len(mis), mis)

    # ----- negatives: encoding and header
    c5 = cycle(5)
    good = text_112(5, c5, 2, [0, 2])
    want = p112("x", 5, 5, 2)
    header, body = good.split("\n", 1)
    for name, code, raw in bad_encodings(good):
        suite.file("112", name, code, raw, want)
    lines = [(name, line) for name, line in bad_headers(header)] + [
        ("no alpha", header.replace(" alpha=2", "")),
        ("no m", header.replace(" m=5", "")),
        ("no ramsey_n", header.replace(" ramsey_n=3", "")),
        ("no ramsey_lb", header.replace(" ramsey_lb=6", "")),
        ("n and m swapped", header.replace("n=5 m=5", "m=5 n=5")),
    ]
    for name, line in lines:
        suite.file("112", "header: " + name, "header-format",
                   line + "\n" + body, want)
    for field in ("n", "m", "alpha", "ramsey_n", "ramsey_lb"):
        for step in (-1, 1):
            suite.file("112", "manifest %s off by %+d" % (field, step),
                       "header-mismatch", good,
                       dict(want, **{field: want[field] + step}))
    for field, value in (("ramsey_n", 2), ("ramsey_n", 4),
                         ("ramsey_lb", 5), ("ramsey_lb", 7)):
        suite.file("112", "inconsistent %s=%d" % (field, value),
                   "header-ramsey",
                   re.sub(field + "=[0-9]+", "%s=%d" % (field, value), good),
                   dict(want, **{field: value}))
    suite.file("112", "n=0", "header-domain",
               "# problem=112 n=0 m=0 alpha=1 ramsey_n=2 ramsey_lb=1\n"
               + MIS_PREFIX + "0\n", p112("x", 0, 0, 1))
    suite.file("112", "alpha=0", "header-domain",
               "# problem=112 n=1 m=0 alpha=0 ramsey_n=1 ramsey_lb=2\n"
               + MIS_PREFIX + "\n", p112("x", 1, 0, 0))

    # ----- negatives: arc lines
    for name, line in (
            ("tab", "1\t2"), ("two spaces", "1  2"), ("comma", "1,2"),
            ("arrow", "1->2"), ("one number", "1"), ("three numbers", "1 2 3"),
            ("negative", "1 -2"), ("plus", "1 +2"), ("leading zero", "1 02"),
            ("decimal", "1 2.0"), ("letter", "1 b"), ("blank", ""),
            ("leading space", " 1 2"), ("trailing space", "1 2 "),
            ("comment", "# 1 2"), ("form feed", "1 2\f"),
            ("ten digits", "1 1000000000")):
        suite.file("112", "arc line: " + name, "arc-format",
                   good.replace("\n1 2\n", "\n" + line + "\n"), want)
    for name, code, arcs in (
            ("arc head = n", "arc-range", [(0, 1), (1, 5)]),
            ("arc tail = n", "arc-range", [(0, 1), (5, 1)]),
            ("arc far out of range", "arc-range", [(0, 999999999)]),
            ("self-loop at 0", "arc-loop", [(0, 0), (0, 1)]),
            ("self-loop in middle", "arc-loop", [(0, 1), (2, 2), (3, 4)]),
            ("self-loop at last vertex", "arc-loop", [(0, 1), (4, 4)]),
            ("duplicate first arc", "arc-duplicate", [(0, 1), (0, 1), (1, 2)]),
            ("duplicate last arc", "arc-duplicate", [(0, 1), (3, 4), (3, 4)]),
            ("non-adjacent duplicate", "arc-duplicate",
             [(0, 1), (1, 2), (0, 1)]),
            ("tails out of order", "arc-order", [(1, 2), (0, 1)]),
            ("heads out of order", "arc-order", [(0, 3), (0, 1)]),
            ("late arc out of order", "arc-order", [(0, 1), (2, 3), (1, 4)]),
            ("fully reversed list", "arc-order", list(reversed(c5))),
            ("2-cycle 0-1", "arc-bidirected", [(0, 1), (1, 0)]),
            ("2-cycle 3-4", "arc-bidirected", [(0, 1), (3, 4), (4, 3)]),
            ("2-cycle 0-4 far apart", "arc-bidirected",
             [(0, 4), (1, 2), (2, 3), (4, 0)])):
        case(name, code, 5, arcs, 2, [0, 2])
    # numeric order, not string order: "10 0" < "9 0" as text
    case("string-sorted arcs", "arc-order", 11, [(10, 0), (9, 0)], 9,
         list(range(1, 9)) + [10])
    for name, m, arcs in (("m too large", 6, c5), ("m too small", 4, c5),
                          ("m=0 with arcs", 0, c5), ("arc removed", 5, c5[1:]),
                          ("all arcs removed", 5, [])):
        suite.file("112", "arc count: " + name, "line-count",
                   re.sub(" m=[0-9]+", " m=%d" % m,
                          text_112(5, arcs, 2, [0, 2])), p112("x", 5, m, 2))

    # ----- negatives: planted transitive triangles
    for a, b, c in permutations(range(3)):
        case("TT_3 %d>%d>%d" % (a, b, c), "tt3", 3,
             sorted([(a, b), (b, c), (a, c)]), 1, [0],
             "%d->%d->%d" % (a, b, c))
    for size in (2, 3, 4, 5):
        # An arc between twins makes a TT_3 with every common out-neighbour.
        for u, v in ((0, 1), (size + 1, size), (3 * size - 2, 3 * size - 1)):
            case("TT_3 from twin arc %d>%d in blow-up %d" % (u, v, size),
                 "tt3", 3 * size, sorted(blowup(size) + [(u, v)]), size,
                 list(range(size)))
    for u, v, w in ((0, 1, 2), (7, 3, 5), (8, 6, 0), (2, 8, 4)):
        base = [(i, i + 9) for i in range(9)]
        case("TT_3 hidden in sparse graph %d>%d>%d" % (u, v, w), "tt3", 18,
             sorted(base + [(u, v), (v, w), (u, w)]), 9,
             list(range(9, 18)), "%d->%d->%d" % (u, v, w))
    case("transitive tournament on 5", "tt3", 5,
         list(combinations(range(5), 2)), 1, [0])
    case("cyclic triangle plus dominating source", "tt3", 4,
         [(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2)], 1, [0])

    # ----- negatives: independent-set line
    for name, line in (
            ("missing colon", "# max_independent_set 0 2"),
            ("no space after colon", "# max_independent_set:0 2"),
            ("wrong label", "# independent_set: 0 2"),
            ("no hash", "max_independent_set: 0 2"),
            ("empty list", "# max_independent_set: "),
            ("no list", "# max_independent_set:"),
            ("two spaces", "# max_independent_set: 0  2"),
            ("comma list", "# max_independent_set: 0,2"),
            ("bracket list", "# max_independent_set: [0 2]"),
            ("trailing space", "# max_independent_set: 0 2 "),
            ("negative vertex", "# max_independent_set: -1 2"),
            ("leading zero", "# max_independent_set: 0 02"),
            ("non-number", "# max_independent_set: 0 x"),
            ("replaced by an arc", "4 1")):
        suite.file("112", "set line: " + name, "mis-format",
                   good.replace("# max_independent_set: 0 2", line), want)
    for name, code, mis in (
            ("too small", "mis-size", [0]),
            ("too large", "mis-size", [0, 2, 4]),
            ("vertex = n", "mis-range", [0, 5]),
            ("vertex far out of range", "mis-range", [0, 123456]),
            ("repeated vertex", "mis-duplicate", [2, 2]),
            ("unsorted", "mis-order", [2, 0]),
            ("adjacent by arc 0>1", "mis-dependent", [0, 1]),
            ("adjacent by arc 3>4", "mis-dependent", [3, 4]),
            ("adjacent by backward arc 4>0", "mis-dependent", [0, 4])):
        case("set " + name, code, 5, c5, 2, mis)
    case("Petersen set with one edge", "mis-dependent", 10, petersen, 4,
         [0, 2, 7, 9])

    # ----- negatives: wrong alpha, in full files
    for n in (4, 5, 6, 7, 9, 12):
        low = n // 2 - 1
        case("alpha too low, C%d" % n, "alpha-mismatch", n, cycle(n), low,
             list(range(0, 2 * low, 2)),
             "computed %d, claimed %d" % (n // 2, low))
        case("alpha too high, C%d" % n, "mis-dependent", n, cycle(n),
             n // 2 + 1, list(range(0, n - 1, 2)) + [n - 1])
    case("alpha too low, Petersen", "alpha-mismatch", 10, petersen, 3,
         [0, 2, 8], "computed 4, claimed 3")
    case("alpha too low, maximal but not maximum set", "alpha-mismatch", 7,
         [(0, v) for v in range(1, 7)], 1, [0], "computed 6, claimed 1")
    case("alpha too low, empty graph", "alpha-mismatch", 6, [], 5,
         [0, 1, 2, 3, 4], "computed 6, claimed 5")
    # The solver's own verdict, without the explicit set as a safety net.
    for name, n, arcs, alpha in (("C7", 7, cycle(7), 3),
                                 ("C11", 11, cycle(11), 5),
                                 ("Petersen", 10, petersen, 4),
                                 ("blow-up 5", 15, blowup(5), 5)):
        for claim in (alpha - 1, alpha + 1):
            suite.reject("112 solver refuses alpha=%d for %s" % (claim, name),
                         "alpha-mismatch", ("alpha", name, claim),
                         check_alpha, n, undirected(n, arcs), claim)


def controls_sets(suite):
    samples = {
        "791": (8, [0, 1, 3, 4]),
        "170": (6, [0, 1, 4, 6]),
    }
    for problem, (n, values) in samples.items():
        good = text_set(problem, n, values)
        want = pset(problem, "x", n, len(values))
        header, body = good.split("\n", 1)
        for name, code, raw in bad_encodings(good):
            suite.file(problem, name, code, raw, want)
        for name, line in bad_headers(header) + [
                ("no k", header.replace(" k=4", "")),
                ("k before n", "# problem=%s k=4 n=%d" % (problem, n)),
                ("swapped problem", header.replace(
                    problem, "170" if problem == "791" else "791"))]:
            suite.file(problem, "header: " + name, "header-format",
                       line + "\n" + body, want)
        for field in ("n", "k"):
            for step in (-1, 1):
                suite.file(problem, "manifest %s off by %+d" % (field, step),
                           "header-mismatch", good,
                           dict(want, **{field: want[field] + step}))
        for name, line in (
                ("tab", "0\t1 3 4"), ("two spaces", "0 1  3 4"),
                ("commas", "0,1,3,4"), ("leading space", " 0 1 3 4"),
                ("trailing space", "0 1 3 4 "), ("negative", "-1 0 3 4"),
                ("minus zero", "-0 1 3 4"), ("plus", "0 +1 3 4"),
                ("leading zero", "0 01 3 4"), ("decimal", "0 1.0 3 4"),
                ("letter", "0 1 3 x"), ("brackets", "[0 1 3 4]"),
                ("comment", "# 0 1 3 4"), ("empty", ""),
                ("vertical tab", "0 1 3 4\v"), ("ten digits", "0 1 3 1" + "0" * 9)):
            suite.file(problem, "elements: " + name, "element-format",
                       header + "\n" + line + "\n", want)
        for name, code, line in (
                ("one missing", "element-count", values[:-1]),
                ("one extra", "element-count", values[:1] + [2] + values[1:]),
                ("above n", "element-range", values[:-1] + [n + 1]),
                ("far above n", "element-range", values[:-1] + [999999999]),
                ("duplicate zero", "element-duplicate", [0, 0] + values[2:]),
                ("duplicate last", "element-duplicate",
                 values[:-2] + [values[-1]] * 2),
                ("first pair swapped", "element-order", [1, 0] + values[2:]),
                ("last pair swapped", "element-order",
                 values[:2] + [values[3], values[2]]),
                ("reversed", "element-order", values[::-1])):
            suite.file(problem, "elements: " + name, code,
                       header + "\n" + " ".join(map(str, line)) + "\n", want)
        suite.file(problem, "elements split over two lines", "line-count",
                   header + "\n0 1\n3 4\n", want)

    def case(problem, n, values, code=None, first=None):
        label = "n=%d {%s}" % (n, ",".join(map(str, values)))
        if len(label) > 60:
            label = label[:56] + "...}"
        suite.file(problem, label, code, text_set(problem, n, values),
                   pset(problem, "x", n, len(values)),
                   None if first is None else "first=%d" % first)

    # ----- #791 positives, including sums that overshoot N
    for n, values in ((0, [0]), (1, [0, 1]), (2, [0, 1]), (3, [0, 1, 2]),
                      (4, [0, 1, 2]), (4, [0, 1, 3]), (8, [0, 1, 3, 4]),
                      (12, [0, 1, 3, 5, 6]), (5, [0, 1, 2, 5]),
                      (30, list(range(16)))):
        case("791", n, values)
    # ----- #791 negatives: smallest missing sum worked out by hand
    for n, values, first in (
            (1, [0], 1), (2, [0, 2], 1), (3, [0, 1], 3),
            (5, [0, 1, 2], 5), (5, [0, 1, 3], 5),
            (4, [1, 2, 3], 0), (8, [1, 3, 4], 0), (8, [0, 3, 4, 5], 1),
            (8, [0, 1, 4, 5], 3), (8, [0, 1, 2, 5], 8), (9, [0, 1, 3, 4], 9),
            (13, [0, 1, 3, 5, 6], 13), (12, [0, 1, 3, 5, 7], 9),
            (12, [0, 1, 4, 5, 6], 3), (10, [0, 2, 4, 6, 8, 10], 1),
            (31, list(range(16)), 31), (30, list(range(1, 17)), 0),
            (30, [v for v in range(17) if v != 1], 1),
            (30, list(range(15)) + [30], 29)):
        case("791", n, values, "sums-missing", first)
    # ----- #170 positives
    for n, values in ((0, [0]), (1, [0, 1]), (2, [0, 1, 2]), (3, [0, 1, 3]),
                      (3, [0, 2, 3]), (6, [0, 1, 4, 6]), (6, [0, 2, 5, 6]),
                      (9, [0, 1, 2, 6, 9]), (13, [0, 1, 2, 6, 10, 13]),
                      (23, [0, 1, 4, 10, 16, 18, 21, 23]),
                      (20, list(range(21)))):
        case("170", n, values)
    # ----- #170 negatives
    for n, values, first in (
            (2, [0, 2], 1), (3, [0, 3], 1), (4, [0, 1, 4], 2),
            (4, [0, 2, 4], 1), (5, [0, 1, 5], 2), (6, [0, 1, 3, 6], 4),
            (6, [0, 1, 5, 6], 2), (6, [0, 3, 5, 6], 4), (7, [0, 1, 4, 7], 2),
            (9, [0, 1, 2, 5, 9], 6), (9, [0, 1, 4, 6, 9], 7),
            (13, [0, 1, 2, 6, 11, 13], 3), (10, [0, 2, 4, 6, 8, 10], 1),
            (23, [0, 1, 4, 10, 16, 18, 20, 23], 11),
            (20, [0] + list(range(11, 21)), 10)):
        case("170", n, values, "diffs-mismatch", first)
    for n, values in ((6, [1, 2, 5, 6]), (6, [2, 3, 5, 6]), (1, [1]),
                      (13, [1, 2, 6, 10, 13]), (20, list(range(1, 21)))):
        case("170", n, values, "endpoint-zero")
    for n, values in ((7, [0, 1, 4, 6]), (6, [0, 1, 4, 5]), (1, [0]),
                      (13, [0, 1, 2, 6, 10]), (20, list(range(20)))):
        case("170", n, values, "endpoint-n")


def controls_manifest(suite):
    def fresh():
        return {
            "wave": WAVE, "problems": list(PROBLEMS),
            "witness_count": WITNESS_COUNT,
            "witnesses": [dict(entry, bytes=100 + i, sha256="%064x" % i)
                          for i, entry in enumerate(CATALOG)],
        }

    def raw_case(name, code, raw):
        if type(raw) is str:
            raw = raw.encode("utf-8")
        name = "manifest " + name
        if code is None:
            suite.accept(name, ("manifest", raw), parse_manifest, raw)
        else:
            suite.reject(name, code, ("manifest", raw), parse_manifest, raw)

    def edit(name, code, change):
        doc = fresh()
        change(doc)
        raw_case(name, code, json.dumps(doc))

    def entry_edit(name, code, index, **changes):
        edit(name, code, lambda d: d["witnesses"][index].update(changes))

    good = json.dumps(fresh())
    raw_case("compact", None, good)
    raw_case("indented", None, json.dumps(fresh(), indent=2) + "\n")
    raw_case("sorted keys", None, json.dumps(fresh(), sort_keys=True))

    # ----- JSON level
    for name, code, raw in (
            ("empty", "json-syntax", ""), ("truncated", "json-syntax", good[:-1]),
            ("trailing data", "json-syntax", good + "{}"),
            ("trailing comma", "json-syntax", good[:-1] + ",}"),
            ("single quotes", "json-syntax", good.replace('"', "'")),
            ("comment", "json-syntax", "// x\n" + good),
            ("BOM", "json-syntax", "\ufeff" + good),
            ("deep nesting", "json-syntax", "[" * 200000),
            ("invalid UTF-8", "json-encoding", good.encode() + b"\xff"),
            ("array", "manifest-type", "[]"), ("null", "manifest-type", "null"),
            ("string", "manifest-type", '"x"'),
            ("empty object", "manifest-keys", "{}"),
            ("float count", "json-number",
             good.replace('_count": 15', '_count": 15.0')),
            ("exponent count", "json-number",
             good.replace('_count": 15', '_count": 15e0')),
            ("NaN", "json-number", good.replace('_count": 15', '_count": NaN')),
            ("Infinity", "json-number",
             good.replace('_count": 15', '_count": Infinity')),
            ("negative count", "json-number",
             good.replace('_count": 15', '_count": -15')),
            ("huge integer", "json-number",
             good.replace('_count": 15', '_count": 1' + "0" * 6000))):
        raw_case(name, code, raw)
    for key, text in (("wave", '"%s"' % WAVE), ("witness_count", "15"),
                      ("problems", "[]"), ("witnesses", "[]")):
        raw_case("duplicate top-level " + key, "json-duplicate-key",
                 '{"%s": %s, %s' % (key, text, good[1:]))
    for key, text in (("path", '"x"'), ("sha256", '"0"'), ("bytes", "1"),
                      ("n", "28"), ("problem", '"112"')):
        raw_case("duplicate entry " + key, "json-duplicate-key",
                 good.replace('[{"problem"', '[{"%s": %s, "problem"'
                              % (key, text), 1))
    raw_case("duplicate key by escape", "json-duplicate-key",
             '{"\\u0077ave": "%s", %s' % (WAVE, good[1:]))

    # ----- top-level fields
    for key in ("wave", "problems", "witness_count", "witnesses"):
        edit("without " + key, "manifest-keys", lambda d, k=key: d.pop(k))
    edit("extra top-level key", "manifest-keys", lambda d: d.update(note="x"))
    for value in ("erdos_1227_w8", "ERDOS_1227_W9", "erdos_1227_w9 ", None, 9):
        edit("wave %r" % (value,), "manifest-wave",
             lambda d, v=value: d.update(wave=v))
    for value in (["112", "791"], ["112", "170", "791"], [112, 791, 170],
                  ["112", "791", "170", "170"], "112,791,170", []):
        edit("problems %r" % (value,), "manifest-problems",
             lambda d, v=value: d.update(problems=v))
    for value in (14, 16, 0, "15", True, None):
        edit("witness_count %r" % (value,), "manifest-count",
             lambda d, v=value: d.update(witness_count=v))
    for value in ({}, None, "x"):
        edit("witnesses %r" % (value,), "witnesses-type",
             lambda d, v=value: d.update(witnesses=v))

    # ----- catalogue
    edit("first witness missing", "witnesses-length",
         lambda d: d["witnesses"].pop(0))
    edit("last witness missing", "witnesses-length",
         lambda d: d["witnesses"].pop())
    edit("no witnesses", "witnesses-length", lambda d: d["witnesses"].clear())
    edit("extra witness", "witnesses-length",
         lambda d: d["witnesses"].append(dict(d["witnesses"][0], path="w/x")))
    edit("repeated extra witness", "witnesses-length",
         lambda d: d["witnesses"].append(d["witnesses"][0]))
    edit("missing witness with count adjusted", "manifest-count",
         lambda d: (d["witnesses"].pop(), d.update(witness_count=14)))
    edit("extra witness with count adjusted", "manifest-count",
         lambda d: (d["witnesses"].append(d["witnesses"][0]),
                    d.update(witness_count=16)))
    edit("witness replaced by a repeat", "catalog",
         lambda d: d["witnesses"].__setitem__(1, d["witnesses"][0]))
    edit("first two witnesses swapped", "catalog",
         lambda d: d["witnesses"].insert(0, d["witnesses"].pop(1)))
    edit("last two witnesses swapped", "catalog",
         lambda d: d["witnesses"].insert(13, d["witnesses"].pop()))
    edit("witness list reversed", "entry-keys",
         lambda d: d["witnesses"].reverse())
    edit("entry is a list", "entry-type",
         lambda d: d["witnesses"].__setitem__(0, []))
    edit("entry is null", "entry-type",
         lambda d: d["witnesses"].__setitem__(14, None))
    for index, key in ((0, "alpha"), (0, "ramsey_lb"), (1, "sha256"),
                       (2, "bytes"), (3, "path"), (5, "k"), (10, "n"),
                       (11, "problem")):
        edit("entry %d without %s" % (index, key), "entry-keys",
             lambda d, i=index, k=key: d["witnesses"][i].pop(k))
    entry_edit("entry with extra key", "entry-keys", 0, note="x")
    entry_edit("#791 entry with alpha", "entry-keys", 5, alpha=1)
    for index, key, value in (
            (0, "n", 29), (0, "m", 141), (1, "alpha", 7), (2, "ramsey_n", 9),
            (3, "ramsey_lb", 62), (4, "alpha", 8), (5, "k", 16), (6, "n", 151),
            (10, "k", 26), (14, "n", 451), (0, "problem", "791"),
            (5, "problem", "170"), (0, "path", "witnesses/other.txt"),
            (0, "path", "witnesses/E112_n28_a5.txt"),
            (0, "path", "witnesses/e112_n28_a5.txt "),
            (0, "path", "witnesses/\ud800.txt")):
        entry_edit("entry %d %s=%r" % (index, key, value), "catalog", index,
                   **{key: value})
    for index, key, value in ((0, "n", "28"), (0, "problem", 112),
                              (0, "alpha", None), (5, "k", True),
                              (10, "n", [250])):
        entry_edit("entry %d %s mistyped as %r" % (index, key, value),
                   "entry-value-type", index, **{key: value})
    for value in (0, "835", None, True, MAX_WITNESS_BYTES + 1):
        entry_edit("bytes %r" % (value,), "bytes-field", 0, bytes=value)
    for name, value in (("uppercase", "A" * 64), ("short", "a" * 63),
                        ("long", "a" * 65), ("non-hex", "g" * 64),
                        ("empty", ""), ("prefixed", "0x" + "a" * 62),
                        ("newline", "a" * 64 + "\n"), ("null", None),
                        ("fullwidth digits", "\uff11" * 64)):
        entry_edit("sha256 " + name, "sha256-field", 0, sha256=value)

    # ----- unsafe paths
    real = CATALOG[0]["path"]
    for code, values in (
            ("path-type", (None, 7, ["witnesses"])),
            ("path-empty", ("",)),
            ("path-nul", ("\0", real + "\0", "witnesses\0/x")),
            ("path-backslash", ("witnesses\\e112_n28_a5.txt", "..\\x",
                                "\\\\host\\share", real + "\\")),
            ("path-absolute", ("/etc/passwd", "/" + real, "//" + real,
                               "C:/x.txt")),
            ("path-segment", ("..", ".", "../" + real, "./" + real,
                              "witnesses/../" + real,
                              "witnesses/./e112_n28_a5.txt",
                              "witnesses//e112_n28_a5.txt", real + "/",
                              real + "/..", "witnesses/../../x"))):
        for value in values:
            entry_edit("path %r" % (value,), code, 0, path=value)


def controls_tree(suite):
    """End-to-end runs on real files: 15 tiny witnesses in a scratch tree."""
    contents = []
    for i, n in enumerate((4, 5, 6, 7, 8)):
        folder = "witnesses/deep/" if i == 4 else "witnesses/"
        contents.append((
            p112(folder + "c%d.txt" % n, n, n, n // 2),
            text_112(n, cycle(n), n // 2, list(range(0, n - 1, 2)))))
    for problem, sets in (
            ("791", ((2, [0, 1]), (3, [0, 1, 2]), (4, [0, 1, 3]),
                     (8, [0, 1, 3, 4]), (12, [0, 1, 3, 5, 6]))),
            ("170", ((1, [0, 1]), (3, [0, 1, 3]), (6, [0, 1, 4, 6]),
                     (9, [0, 1, 2, 6, 9]), (13, [0, 1, 2, 6, 10, 13])))):
        for n, values in sets:
            contents.append((
                pset(problem, "witnesses/s%s_%d.txt" % (problem, n), n,
                     len(values)), text_set(problem, n, values)))
    catalog = tuple(pinned for pinned, _ in contents)

    def write(path, text):
        with open(path, "wb") as handle:
            handle.write(text.encode("ascii"))

    with tempfile.TemporaryDirectory(prefix="verify_a_") as scratch:
        def run(name, code, change=None, manifest="manifest.json"):
            root = os.path.join(scratch, "t%d" % len(suite.names))
            os.makedirs(os.path.join(root, "witnesses", "deep"))
            entries = []
            for pinned, text in contents:
                write(os.path.join(root, pinned["path"]), text)
                entries.append(dict(
                    pinned, bytes=len(text),
                    sha256=hashlib.sha256(text.encode("ascii")).hexdigest()))
            doc = {"wave": WAVE, "problems": PROBLEMS,
                   "witness_count": WITNESS_COUNT, "witnesses": entries}
            if change is not None:
                change(root, entries)
            target = os.path.join(root, "manifest.json")
            if not os.path.lexists(target):
                write(target, json.dumps(doc))
            args = (os.path.join(root, manifest), catalog)
            name = "tree " + name
            if code is None:
                suite.accept(name, name, verify_tree, *args)
            else:
                suite.reject(name, code, name, verify_tree, *args)

        first = catalog[0]["path"]
        deep = catalog[4]["path"]

        def swap(path, make):
            """Move `path` aside (contents intact) and put `make` in place."""
            def change(root, _entries):
                full = os.path.join(root, path)
                os.rename(full, full + ".real")
                make(full, full + ".real")
            return change

        def link(full, real):
            os.symlink(os.path.basename(real), full)

        def abs_link(full, real):
            os.symlink(real, full)

        def content(index, text):
            """Replace a witness and re-hash it, so only the maths can fail."""
            def change(root, entries):
                write(os.path.join(root, entries[index]["path"]), text)
                entries[index]["bytes"] = len(text)
                entries[index]["sha256"] = hashlib.sha256(
                    text.encode("ascii")).hexdigest()
            return change

        def field(index, key, func):
            def change(_root, entries):
                entries[index][key] = func(entries[index][key])
            return change

        def disk(index, func):
            def change(root, entries):
                write(os.path.join(root, entries[index]["path"]),
                      func(contents[index][1]))
            return change

        def early_manifest(make):
            def change(root, _entries):
                make(os.path.join(root, "manifest.json"))
            return change

        run("untouched", None)
        run("unrelated extra file on disk", None,
            lambda root, _e: write(os.path.join(root, "witnesses/x"), "x"))

        # ----- integrity
        flip = lambda h: ("1" if h[0] == "0" else "0") + h[1:]
        for index in (0, 7, 14):
            run("wrong sha256 %d" % index, "witness-sha256",
                field(index, "sha256", flip))
            run("bytes too small %d" % index, "witness-bytes",
                field(index, "bytes", lambda b: b - 1))
            run("bytes too large %d" % index, "witness-bytes",
                field(index, "bytes", lambda b: b + 1))
            run("same-length edit on disk %d" % index, "witness-sha256",
                disk(index, lambda t: t[:-2] + "9\n"))
            run("truncated on disk %d" % index, "witness-bytes",
                disk(index, lambda t: t[:-1]))
            run("appended on disk %d" % index, "witness-bytes",
                disk(index, lambda t: t + "\n"))
        run("emptied on disk", "witness-bytes", disk(3, lambda t: ""))
        run("sha256 of two witnesses swapped", "witness-sha256",
            lambda _r, e: e[0].update(sha256=e[1]["sha256"]))

        # ----- correctly hashed files with false claims
        run("re-hashed file with one arc too many", "line-count",
            content(0, text_112(4, cycle(4) + [(3, 1)], 2, [0, 2])
                    .replace("m=5", "m=4")))
        run("re-hashed dependent set", "mis-dependent",
            content(1, text_112(5, cycle(5), 2, [0, 1])))
        run("re-hashed TT_3 witness", "tt3",
            content(0, text_112(4, [(0, 1), (0, 2), (1, 2), (2, 3)], 2,
                                [0, 3])))
        run("re-hashed non-basis", "sums-missing",
            content(8, text_set("791", 8, [0, 1, 2, 4])))
        run("re-hashed incomplete ruler", "diffs-mismatch",
            content(12, text_set("170", 6, [0, 1, 3, 6])))
        run("re-hashed file of another problem", "header-format",
            content(12, contents[8][1]))

        # ----- witness file types
        run("witness missing", "witness-missing",
            lambda root, _e: os.rename(os.path.join(root, first),
                                       os.path.join(root, "gone")))
        run("witness directory missing", "witness-missing",
            lambda root, _e: os.rename(os.path.join(root, "witnesses"),
                                       os.path.join(root, "gone")))
        run("witness relative symlink", "witness-symlink", swap(first, link))
        run("witness absolute symlink", "witness-symlink",
            swap(first, abs_link))
        run("witness dangling symlink", "witness-symlink",
            swap(first, lambda full, _r: os.symlink("nowhere", full)))
        run("witness symlink loop", "witness-symlink",
            swap(first, lambda full, _r: os.symlink(
                os.path.basename(full), full)))
        run("nested witness symlink", "witness-symlink", swap(deep, link))
        run("symlinked witnesses directory", "witness-symlink",
            swap("witnesses", link))
        run("symlinked nested directory", "witness-symlink",
            swap("witnesses/deep", link))
        run("absolute symlinked nested directory", "witness-symlink",
            swap("witnesses/deep", abs_link))
        run("witness is a directory", "witness-nonregular",
            swap(first, lambda full, _r: os.mkdir(full)))
        run("parent is a regular file", "witness-parent",
            swap("witnesses/deep", lambda full, _r: write(full, "x")))
        run("witness is a FIFO", "witness-nonregular",
            swap(first, lambda full, _r: os.mkfifo(full)))
        run("nested witness is a FIFO", "witness-nonregular",
            swap(deep, lambda full, _r: os.mkfifo(full)))
        run("parent is a FIFO", "witness-parent",
            swap("witnesses/deep", lambda full, _r: os.mkfifo(full)))

        # ----- manifest file types
        run("manifest is a directory", "manifest-nonregular",
            early_manifest(os.mkdir))
        run("manifest is a FIFO", "manifest-nonregular",
            early_manifest(os.mkfifo))
        run("manifest is a dangling symlink", "manifest-symlink",
            early_manifest(lambda p: os.symlink("nowhere", p)))
        run("manifest is a symlink to a good one", "manifest-symlink",
            lambda root, _e: os.symlink("manifest.json",
                                        os.path.join(root, "link.json")),
            manifest="link.json")
        run("manifest missing", "manifest-missing", manifest="absent.json")
        run("manifest path with NUL", "manifest-missing",
            manifest="manifest.json\0")
        run("manifest oversized", "manifest-bytes",
            early_manifest(lambda p: write(p, " " * (MAX_MANIFEST_BYTES + 1))))


def run_controls():
    suite = Suite()
    for group in (controls_112, controls_sets, controls_manifest,
                  controls_tree):
        try:
            group(suite)
        except Exception as exc:  # never let a broken group pass silently
            suite.failures.append("%s aborted: %r" % (group.__name__, exc))
    if suite.negative < MIN_NEGATIVE:
        suite.failures.append("only %d negative controls passed, need %d"
                              % (suite.negative, MIN_NEGATIVE))
    if suite.positive < MIN_POSITIVE:
        suite.failures.append("only %d positive controls passed, need %d"
                              % (suite.positive, MIN_POSITIVE))
    return suite


def count_own_asserts():
    with open(os.path.abspath(__file__), "rb") as handle:
        tree = ast.parse(handle.read())
    return sum(isinstance(node, ast.Assert) for node in ast.walk(tree))


def main(argv):
    if len(argv) > 2:
        print("usage: python3 -O verify_a.py [manifest.json]", file=sys.stderr)
        return 2
    start = time.perf_counter_ns()
    ok = True

    try:
        report = verify_tree(argv[1] if len(argv) == 2 else "manifest.json")
    except Reject as exc:
        ok = False
        print("FAIL manifest/witnesses: %s" % exc)
    else:
        for problem, path, note in report:
            print("PASS #%s %s: %s" % (problem, path, note))
        print("witnesses verified: %d/%d" % (len(report), WITNESS_COUNT))

    suite = run_controls()
    for failure in suite.failures:
        ok = False
        print("FAIL control: " + ascii(failure))
    print("negative controls rejected as expected: %d" % suite.negative)
    print("positive controls accepted: %d" % suite.positive)

    asserts = count_own_asserts()
    print("ast.Assert count: %d" % asserts)
    if asserts != 0:
        ok = False

    millis = (time.perf_counter_ns() - start) // 1000000
    print("runtime: %d.%03d s" % divmod(millis, 1000))
    print("RESULT: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
