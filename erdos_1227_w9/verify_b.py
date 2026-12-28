#!/usr/bin/env python3
# verify_b.py -- Method B verifier for wave erdos_1227_w9 (Erdos #112, #791, #170).
#
# Standalone: Python 3.10+, standard library only, pure integer arithmetic,
# no assert statements (every check raises VerifyError, so it is safe under -O).
#
# Method B algorithms:
#   #112  TT_3-freeness by out/in bitmasks; exact independence number by memoized
#         include/exclude branching with degree-0 / degree-1 reductions (no colouring
#         bound, no clique search on the complement).
#   #791  sum coverage by integer shifts      covered |= mask << x
#   #170  difference coverage by int shifts   diffs   |= mask >> x
#
# Usage:  python3 -O verify_b.py [manifest.json]
# Exit 0 only if the manifest, all 15 witnesses and the built-in control suite pass.

import ast
import errno
import hashlib
import itertools
import json
import os
import re
import shutil
import stat
import sys
import tempfile
import time

WAVE = "erdos_1227_w9"
PROBLEMS = ["112", "791", "170"]
WITNESS_COUNT = 15

KEYS_TOP = ("wave", "problems", "witness_count", "witnesses")
KEYS_112 = ("problem", "path", "bytes", "sha256", "n", "m", "alpha", "ramsey_n", "ramsey_lb")
KEYS_BASIS = ("problem", "path", "bytes", "sha256", "n", "k")
PARAMS_112 = ("n", "m", "alpha", "ramsey_n", "ramsey_lb")
PARAMS_BASIS = ("n", "k")

# Pinned catalog: (problem, path, parameters), in manifest order.
CATALOG = (
    ("112", "witnesses/e112_n28_a5.txt", {"n": 28, "m": 140, "alpha": 5, "ramsey_n": 6, "ramsey_lb": 29}),
    ("112", "witnesses/e112_n38_a6.txt", {"n": 38, "m": 228, "alpha": 6, "ramsey_n": 7, "ramsey_lb": 39}),
    ("112", "witnesses/e112_n46_a7.txt", {"n": 46, "m": 322, "alpha": 7, "ramsey_n": 8, "ramsey_lb": 47}),
    ("112", "witnesses/e112_n60_a8.txt", {"n": 60, "m": 480, "alpha": 8, "ramsey_n": 9, "ramsey_lb": 61}),
    ("112", "witnesses/e112_n67_a9.txt", {"n": 67, "m": 603, "alpha": 9, "ramsey_n": 10, "ramsey_lb": 68}),
    ("791", "witnesses/e791_n100_k17.txt", {"n": 100, "k": 17}),
    ("791", "witnesses/e791_n150_k21.txt", {"n": 150, "k": 21}),
    ("791", "witnesses/e791_n200_k25.txt", {"n": 200, "k": 25}),
    ("791", "witnesses/e791_n250_k28.txt", {"n": 250, "k": 28}),
    ("791", "witnesses/e791_n300_k31.txt", {"n": 300, "k": 31}),
    ("170", "witnesses/e170_n250_k27.txt", {"n": 250, "k": 27}),
    ("170", "witnesses/e170_n300_k31.txt", {"n": 300, "k": 31}),
    ("170", "witnesses/e170_n350_k32.txt", {"n": 350, "k": 32}),
    ("170", "witnesses/e170_n400_k35.txt", {"n": 400, "k": 35}),
    ("170", "witnesses/e170_n450_k38.txt", {"n": 450, "k": 38}),
)

MAX_MANIFEST_BYTES = 1 << 20
MAX_WITNESS_BYTES = 1 << 24
MAX_N_112 = 2000
MAX_N_BASIS = 10 ** 6
MAX_INT_DIGITS = 100   # every legal value is far below 10**100; longer tokens are rejected unparsed

INT = r"(0|[1-9][0-9]*)"
RE_HDR_112 = re.compile(r"# problem=112 n=" + INT + r" m=" + INT + r" alpha=" + INT
                        + r" ramsey_n=" + INT + r" ramsey_lb=" + INT)
RE_ARC = re.compile(INT + " " + INT)
RE_MIS = re.compile(r"# max_independent_set:((?: " + INT + r")+)")
RE_INTS = re.compile(INT + r"(?: " + INT + r")*")
RE_SHA = re.compile(r"[0-9a-f]{64}")
RE_SEG = re.compile(r"[A-Za-z0-9._-]+")


class VerifyError(Exception):
    def __init__(self, code, msg=""):
        Exception.__init__(self, "%s: %s" % (code, msg))
        self.code = code


def fail(code, msg=""):
    raise VerifyError(code, msg)


def to_int(tok):
    """Convert a decimal token already matched by INT.  The digit count is bounded first,
    so int() can neither hit the interpreter's string-digit limit nor run for long."""
    if type(tok) is not str or len(tok) > MAX_INT_DIGITS:
        fail("INT_SIZE", "integer token with more than %d digits" % MAX_INT_DIGITS)
    try:
        return int(tok)
    except ValueError as e:
        fail("INT_SIZE", "integer token cannot be converted: %s" % e)


# ----------------------------------------------------------------------------
# Filesystem layer
# ----------------------------------------------------------------------------

def check_rel_path(p):
    """Validate a manifest witness path string; return its segments."""
    if type(p) is not str or p == "":
        fail("PATH", "path must be a non-empty string")
    if "\x00" in p:
        fail("PATH", "null byte in path")
    if "\\" in p:
        fail("PATH", "backslash in path")
    if p.startswith("/") or os.path.isabs(p):
        fail("PATH", "absolute path")
    segs = p.split("/")
    for s in segs:
        if s == "" or s == "." or s == "..":
            fail("PATH", "empty, '.' or '..' segment in %r" % p)
        if RE_SEG.fullmatch(s) is None:
            fail("PATH", "illegal characters in segment %r" % s)
    return segs


def read_regular(path, limit, ident=None):
    """Read a file that must be a regular non-symlink file (lstat + fstat).
    If ident=(st_dev, st_ino) is given, the opened file must be exactly that file."""
    try:
        st = os.lstat(path)
    except (OSError, ValueError) as e:
        fail("MISSING", "cannot lstat %r: %s" % (path, e))
    if stat.S_ISLNK(st.st_mode):
        fail("SYMLINK", "%r is a symlink" % path)
    if not stat.S_ISREG(st.st_mode):
        fail("NOT_REGULAR", "%r is not a regular file" % path)
    flags = os.O_RDONLY
    for name in ("O_NOFOLLOW", "O_NONBLOCK", "O_CLOEXEC", "O_BINARY", "O_NOCTTY"):
        flags |= getattr(os, name, 0)
    try:
        fd = os.open(path, flags)
    except OSError as e:
        if e.errno in (errno.ELOOP, getattr(errno, "EMLINK", -1)):
            fail("SYMLINK", "%r became a symlink" % path)
        fail("MISSING", "cannot open %r: %s" % (path, e))
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            fail("NOT_REGULAR", "%r: opened fd is not a regular file" % path)
        if (fst.st_dev, fst.st_ino) != (st.st_dev, st.st_ino):
            fail("NOT_REGULAR", "%r changed between lstat and open" % path)
        if ident is not None and (fst.st_dev, fst.st_ino) != ident:
            fail("PATH", "%r is not the file named by the supplied manifest path" % path)
        if fst.st_size > limit:
            fail("SIZE", "%r is larger than %d bytes" % (path, limit))
        chunks = []
        total = 0
        while True:
            c = os.read(fd, 65536)
            if not c:
                break
            total += len(c)
            if total > limit:
                fail("SIZE", "%r is larger than %d bytes" % (path, limit))
            chunks.append(c)
    finally:
        os.close(fd)
    return b"".join(chunks)


def read_manifest(manifest_path):
    """Return (raw bytes, real directory of the manifest).

    The supplied path is given one meaning only, the kernel's: its last component must be
    a regular file and not a symlink (lstat); the path is then resolved physically with
    os.path.realpath, and both the manifest bytes and the witness base directory come from
    that resolved path.  No lexical normalisation (os.path.abspath / normpath) is used, so
    'link/../manifest.json' cannot read the manifest from one directory and the witnesses
    from another.  The file read through the resolved path must be the very file (device,
    inode) that the supplied path names."""
    try:
        st = os.lstat(manifest_path)
    except (OSError, ValueError) as e:
        fail("MISSING", "cannot lstat %r: %s" % (manifest_path, e))
    if stat.S_ISLNK(st.st_mode):
        fail("SYMLINK", "%r is a symlink" % manifest_path)
    if not stat.S_ISREG(st.st_mode):
        fail("NOT_REGULAR", "%r is not a regular file" % manifest_path)
    try:
        real = os.path.realpath(manifest_path)
    except (OSError, ValueError) as e:
        fail("MISSING", "cannot resolve %r: %s" % (manifest_path, e))
    base = os.path.dirname(real)
    if not os.path.isabs(real) or base == "" or os.path.basename(real) == "":
        fail("PATH", "cannot resolve %r to a file inside a directory" % manifest_path)
    raw = read_regular(real, MAX_MANIFEST_BYTES, ident=(st.st_dev, st.st_ino))
    return raw, base


def read_witness(base_dir, segs):
    """lstat every component below base_dir, then read the final regular file."""
    cur = base_dir
    last = len(segs) - 1
    for i, seg in enumerate(segs):
        cur = os.path.join(cur, seg)
        try:
            st = os.lstat(cur)
        except (OSError, ValueError) as e:
            fail("MISSING", "cannot lstat %r: %s" % (cur, e))
        if stat.S_ISLNK(st.st_mode):
            fail("SYMLINK", "path component %r is a symlink" % cur)
        if i < last:
            if not stat.S_ISDIR(st.st_mode):
                fail("NOT_REGULAR", "intermediate component %r is not a directory" % cur)
        elif not stat.S_ISREG(st.st_mode):
            fail("NOT_REGULAR", "%r is not a regular file" % cur)
    return read_regular(cur, MAX_WITNESS_BYTES)


# ----------------------------------------------------------------------------
# Manifest layer
# ----------------------------------------------------------------------------

def _pairs_no_dup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            fail("DUP_KEY", "duplicate JSON key %r" % k)
        d[k] = v
    return d


def _no_float(s):
    fail("JSON", "non-integer number %r" % s)


def _no_const(s):
    fail("JSON", "illegal JSON constant %r" % s)


def is_int(x):
    return type(x) is int


def parse_manifest(raw):
    """Strictly parse manifest bytes; return list of (problem, segs, bytes, sha, params)."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        fail("JSON", "manifest is not UTF-8")
    try:
        obj = json.loads(text, object_pairs_hook=_pairs_no_dup,
                         parse_float=_no_float, parse_constant=_no_const)
    except VerifyError:
        raise
    except (ValueError, RecursionError) as e:
        fail("JSON", "manifest is not valid JSON: %s" % e)
    if type(obj) is not dict:
        fail("SCHEMA", "manifest top level must be an object")
    if sorted(obj.keys()) != sorted(KEYS_TOP):
        fail("SCHEMA", "manifest keys must be exactly %s" % (KEYS_TOP,))
    if type(obj["wave"]) is not str or obj["wave"] != WAVE:
        fail("SCHEMA", "wave must be %r" % WAVE)
    pr = obj["problems"]
    if type(pr) is not list or len(pr) != len(PROBLEMS):
        fail("SCHEMA", "problems must be %r" % PROBLEMS)
    for a, b in zip(pr, PROBLEMS):
        if type(a) is not str or a != b:
            fail("SCHEMA", "problems must be %r" % PROBLEMS)
    if not is_int(obj["witness_count"]) or obj["witness_count"] != WITNESS_COUNT:
        fail("SCHEMA", "witness_count must be %d" % WITNESS_COUNT)
    ws = obj["witnesses"]
    if type(ws) is not list or len(ws) != WITNESS_COUNT or len(ws) != len(CATALOG):
        fail("SCHEMA", "witnesses must be a list of exactly %d entries" % WITNESS_COUNT)
    out = []
    seen = set()
    for idx, (w, cat) in enumerate(zip(ws, CATALOG)):
        if type(w) is not dict:
            fail("SCHEMA", "witness %d is not an object" % idx)
        prob = w.get("problem")
        if type(prob) is not str or prob not in PROBLEMS:
            fail("SCHEMA", "witness %d has a bad problem field" % idx)
        keys = KEYS_112 if prob == "112" else KEYS_BASIS
        pkeys = PARAMS_112 if prob == "112" else PARAMS_BASIS
        if sorted(w.keys()) != sorted(keys):
            fail("SCHEMA", "witness %d keys must be exactly %s" % (idx, keys))
        segs = check_rel_path(w["path"])
        if not is_int(w["bytes"]) or w["bytes"] < 1 or w["bytes"] > MAX_WITNESS_BYTES:
            fail("SCHEMA", "witness %d: bad bytes field" % idx)
        if type(w["sha256"]) is not str or RE_SHA.fullmatch(w["sha256"]) is None:
            fail("SCHEMA", "witness %d: sha256 must be 64 lowercase hex digits" % idx)
        params = {}
        for k in pkeys:
            if not is_int(w[k]) or w[k] < 0:
                fail("SCHEMA", "witness %d: %s must be a non-negative integer" % (idx, k))
            params[k] = w[k]
        cprob, cpath, cparams = cat
        if prob != cprob or w["path"] != cpath or params != cparams:
            fail("CATALOG", "witness %d does not match pinned catalog entry %s" % (idx, cpath))
        if w["path"] in seen:
            fail("CATALOG", "duplicate witness path %s" % w["path"])
        seen.add(w["path"])
        out.append((prob, w["path"], segs, w["bytes"], w["sha256"], params))
    return out


# ----------------------------------------------------------------------------
# Witness text layer
# ----------------------------------------------------------------------------

def split_lines(data):
    if type(data) is not bytes:
        fail("FORMAT", "witness data must be bytes")
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError:
        fail("ENCODING", "witness is not pure ASCII")
    if not text.endswith("\n"):
        fail("FORMAT", "witness must end with a newline")
    return text[:-1].split("\n")


def check_params(found, expect):
    if expect is not None:
        for k in found:
            if k not in expect or expect[k] != found[k]:
                fail("PARAM", "header %s=%d does not match manifest" % (k, found[k]))
        if len(expect) != len(found):
            fail("PARAM", "parameter set mismatch")


# ---- Erdos #112 --------------------------------------------------------------

def tt3_check(n, arcs):
    """Bitmask TT_3-freeness: no 2-cycle, and no u->v with a common out-neighbour."""
    out_mask = [0] * n
    in_mask = [0] * n
    for u, v in arcs:
        out_mask[u] |= 1 << v
        in_mask[v] |= 1 << u
    for u in range(n):
        if (out_mask[u] >> u) & 1:
            fail("ARC_LOOP", "loop at %d" % u)
        if (out_mask[u] & in_mask[u]) != 0:
            fail("TWO_CYCLE", "2-cycle through vertex %d" % u)
    for u, v in arcs:
        common = out_mask[u] & out_mask[v]
        if common != 0:
            w = (common & -common).bit_length() - 1
            fail("TT3", "transitive triangle %d->%d, %d->%d, %d->%d" % (u, v, u, w, v, w))
    return [out_mask[u] | in_mask[u] for u in range(n)]


def alpha_exact(n, adj):
    """Exact independence number: memoized include/exclude branching on a vertex of
    maximum degree, after exhaustive degree-0 and degree-1 reductions. State = bitmask."""
    memo = {}
    need = 4 * n + 1000
    if sys.getrecursionlimit() < need:
        sys.setrecursionlimit(need)

    def solve(mask):
        extra = 0
        bestv = -1
        while True:
            if mask == 0:
                return extra
            changed = False
            best = -1
            m = mask
            while m:
                b = m & -m
                m ^= b
                if (mask & b) == 0:
                    continue
                v = b.bit_length() - 1
                nb = adj[v] & mask
                if nb == 0:
                    extra += 1
                    mask ^= b
                    changed = True
                elif (nb & (nb - 1)) == 0:
                    extra += 1
                    mask &= ~(b | nb)
                    changed = True
                else:
                    d = nb.bit_count()
                    if d > best:
                        best = d
                        bestv = v
            if not changed:
                break
        r = memo.get(mask)
        if r is None:
            b = 1 << bestv
            r_ex = solve(mask & ~b)
            r_in = 1 + solve(mask & ~(b | adj[bestv]))
            r = r_ex if r_ex >= r_in else r_in
            memo[mask] = r
        return extra + r

    return solve((1 << n) - 1)


def check_112(data, expect=None):
    lines = split_lines(data)
    m0 = RE_HDR_112.fullmatch(lines[0])
    if m0 is None:
        fail("HEADER", "bad #112 header line")
    n, m, alpha, rn, rlb = (to_int(g) for g in m0.groups())
    if n < 1 or n > MAX_N_112 or alpha < 1:
        fail("HEADER", "n or alpha out of supported range")
    if rn != alpha + 1 or rlb != n + 1:
        fail("HDR_RAMSEY", "need ramsey_n=alpha+1 and ramsey_lb=n+1")
    check_params({"n": n, "m": m, "alpha": alpha, "ramsey_n": rn, "ramsey_lb": rlb}, expect)
    if len(lines) < 2:
        fail("MIS_LINE", "missing max_independent_set line")
    mm = RE_MIS.fullmatch(lines[-1])
    if mm is None:
        fail("MIS_LINE", "last line must be '# max_independent_set: v0 ...'")
    arc_lines = lines[1:-1]
    arcs = []
    arcset = set()
    prev = None
    for ln in arc_lines:
        ma = RE_ARC.fullmatch(ln)
        if ma is None:
            fail("ARC_SYNTAX", "bad arc line %r" % ln)
        u = to_int(ma.group(1))
        v = to_int(ma.group(2))
        if u >= n or v >= n:
            fail("ARC_RANGE", "arc %d %d out of range" % (u, v))
        if u == v:
            fail("ARC_LOOP", "loop %d %d" % (u, v))
        if prev is not None and not (prev < (u, v)):
            fail("ARC_ORDER", "arcs not strictly sorted at %d %d" % (u, v))
        prev = (u, v)
        arcset.add((u, v))
        arcs.append((u, v))
    for u, v in arcs:
        if (v, u) in arcset:
            fail("ARC_REVERSE", "both %d %d and %d %d present" % (u, v, v, u))
    if len(arcs) != m:
        fail("M_COUNT", "header m=%d but %d arcs" % (m, len(arcs)))
    adj = tt3_check(n, arcs)
    mis = [to_int(t) for t in mm.group(1).split(" ")[1:]]
    if len(mis) != alpha:
        fail("MIS_LEN", "independent set has %d vertices, header alpha=%d" % (len(mis), alpha))
    mis_mask = 0
    for i, v in enumerate(mis):
        if v >= n:
            fail("MIS_RANGE", "independent set vertex %d out of range" % v)
        if i > 0 and mis[i - 1] >= v:
            fail("MIS_ORDER", "independent set not strictly increasing")
        mis_mask |= 1 << v
    for v in mis:
        if (adj[v] & mis_mask) != 0:
            fail("MIS_ADJ", "independent set vertex %d has a neighbour in the set" % v)
    got = alpha_exact(n, adj)
    if got != alpha:
        fail("ALPHA", "independence number is %d, header claims %d" % (got, alpha))
    return {"n": n, "m": m, "alpha": alpha, "arcs": arcs, "mis": mis}


# ---- Erdos #791 / #170 -------------------------------------------------------

def check_basis(data, problem, expect=None):
    lines = split_lines(data)
    m0 = re.fullmatch(r"# problem=" + problem + r" n=" + INT + r" k=" + INT, lines[0])
    if m0 is None:
        fail("HEADER", "bad #%s header line" % problem)
    n = to_int(m0.group(1))
    k = to_int(m0.group(2))
    if n > MAX_N_BASIS or k < 1:
        fail("HEADER", "n or k out of supported range")
    check_params({"n": n, "k": k}, expect)
    if len(lines) != 2:
        fail("LINES", "expected exactly 2 lines, found %d" % len(lines))
    if RE_INTS.fullmatch(lines[1]) is None:
        fail("SYNTAX", "bad element line")
    xs = [to_int(t) for t in lines[1].split(" ")]
    if len(xs) != k:
        fail("K_COUNT", "header k=%d but %d elements" % (k, len(xs)))
    for i, x in enumerate(xs):
        if x > n:
            fail("RANGE", "element %d exceeds n=%d" % (x, n))
        if i > 0 and xs[i - 1] >= x:
            fail("ORDER", "elements not strictly increasing")
    full = (1 << (n + 1)) - 1
    mask = 0
    for x in xs:
        mask |= 1 << x
    acc = 0
    if problem == "791":
        for x in xs:
            acc |= mask << x
    elif problem == "170":
        if xs[0] != 0 or xs[-1] != n:
            fail("ENDPOINT", "need a[0]=0 and a[-1]=n")
        for x in xs:
            acc |= mask >> x
    else:
        fail("HEADER", "unknown basis problem %r" % problem)
    if (acc & full) != full:
        missing = (~acc) & full
        t = (missing & -missing).bit_length() - 1
        fail("COVER", "%d is not represented (and %d values in total)" % (t, missing.bit_count()))
    return {"n": n, "k": k, "xs": xs}


def check_content(problem, data, expect):
    if problem == "112":
        return check_112(data, expect)
    return check_basis(data, problem, expect)


# ----------------------------------------------------------------------------
# Full pipeline
# ----------------------------------------------------------------------------

def verify_manifest(manifest_path, log=None):
    raw, base = read_manifest(manifest_path)
    entries = parse_manifest(raw)
    loaded = []
    for prob, path, segs, nbytes, sha, params in entries:
        data = read_witness(base, segs)
        if len(data) != nbytes:
            fail("SIZE", "%s: %d bytes on disk, manifest says %d" % (path, len(data), nbytes))
        if hashlib.sha256(data).hexdigest() != sha:
            fail("SHA", "%s: sha256 mismatch" % path)
        loaded.append((prob, path, data, params))
    for prob, path, data, params in loaded:
        t0 = time.perf_counter()
        info = check_content(prob, data, params)
        if log is not None:
            if prob == "112":
                desc = "TT_3-free digraph n=%d m=%d, alpha=%d exact => R(TT_3 ; K_%d) lower-bound witness on %d vertices" % (
                    info["n"], info["m"], info["alpha"], info["alpha"] + 1, info["n"])
            elif prob == "791":
                desc = "A+A covers [0,%d] with |A|=%d" % (info["n"], info["k"])
            else:
                desc = "A-A covers [0,%d] with |A|=%d" % (info["n"], info["k"])
            log("  PASS %-30s %s  (%.3fs)" % (path, desc, time.perf_counter() - t0))
    return raw, loaded


# ----------------------------------------------------------------------------
# Built-in control suite
# ----------------------------------------------------------------------------

class Suite:
    def __init__(self):
        self.neg = []      # (name, codes, thunk)
        self.pos = []      # (name, thunk)
        self.keys = set()
        self.dups = 0
        self.problems = []
        self.neg_ok = 0    # negative controls rejected with an expected code (set by run)
        self.pos_ok = 0    # positive controls accepted (set by run)

    def _fresh(self, key):
        if key in self.keys:
            self.dups += 1
            return False
        self.keys.add(key)
        return True

    def neg_data(self, name, kind, data, codes, expect=None):
        key = ("N", kind, hashlib.sha256(data).hexdigest(), repr(expect))
        if ("P",) + key[1:] in self.keys:
            self.problems.append("control %s is registered both positive and negative" % name)
        if self._fresh(key):
            self.neg.append((name, tuple(codes), lambda: check_content(kind, data, expect)))

    def pos_data(self, name, kind, data, expect=None):
        key = ("P", kind, hashlib.sha256(data).hexdigest(), repr(expect))
        if ("N",) + key[1:] in self.keys:
            self.problems.append("control %s is registered both positive and negative" % name)
        if self._fresh(key):
            self.pos.append((name, lambda: check_content(kind, data, expect)))

    def neg_fn(self, name, codes, thunk):
        if self._fresh(("NF", name)):
            self.neg.append((name, tuple(codes), thunk))
        else:
            self.problems.append("duplicate control name %s" % name)

    def pos_fn(self, name, thunk):
        if self._fresh(("PF", name)):
            self.pos.append((name, thunk))
        else:
            self.problems.append("duplicate control name %s" % name)

    def run(self):
        bad = list(self.problems)
        self.neg_ok = 0
        self.pos_ok = 0
        for name, codes, thunk in self.neg:
            try:
                thunk()
            except VerifyError as e:
                if e.code in codes:
                    self.neg_ok += 1
                else:
                    bad.append("NEG %s: rejected with %s, expected one of %s" % (name, e.code, codes))
            except Exception as e:  # a crash is not a clean rejection
                bad.append("NEG %s: crashed with %r" % (name, e))
            else:
                bad.append("NEG %s: was ACCEPTED" % name)
        for name, thunk in self.pos:
            try:
                thunk()
            except Exception as e:
                bad.append("POS %s: rejected with %r" % (name, e))
            else:
                self.pos_ok += 1
        return bad


def fmt112(n, arcs, alpha, mis, m=None, rn=None, rlb=None, header=None, mis_line=None):
    if header is None:
        header = "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (
            n, len(arcs) if m is None else m, alpha,
            alpha + 1 if rn is None else rn, n + 1 if rlb is None else rlb)
    if mis_line is None:
        mis_line = "# max_independent_set: " + " ".join(str(v) for v in mis)
    body = "".join("%d %d\n" % a for a in arcs)
    return (header + "\n" + body + mis_line + "\n").encode("ascii")


def fmt_basis(problem, n, xs, k=None):
    return ("# problem=%s n=%d k=%d\n%s\n" % (
        problem, n, len(xs) if k is None else k, " ".join(str(x) for x in xs))).encode("ascii")


# Independent brute-force oracles (sets / itertools; used only by the control suite).

def oracle_basis(problem, n, k, xs):
    if k != len(xs) or len(xs) == 0:
        return False
    if any(x < 0 or x > n for x in xs):
        return False
    if any(xs[i] >= xs[i + 1] for i in range(len(xs) - 1)):
        return False
    if problem == "791":
        got = {a + b for a in xs for b in xs}
    else:
        if xs[0] != 0 or xs[-1] != n:
            return False
        got = {a - b for a in xs for b in xs}
    return all(t in got for t in range(n + 1))


def oracle_tt3(n, arcs):
    s = set(arcs)
    for a, b, c in itertools.permutations(range(n), 3):
        if (a, b) in s and (a, c) in s and (b, c) in s:
            return True
    return False


def oracle_mis(n, arcs):
    s = set(arcs)
    for size in range(n, 0, -1):
        for comb in itertools.combinations(range(n), size):
            ok = True
            for a, b in itertools.combinations(comb, 2):
                if (a, b) in s or (b, a) in s:
                    ok = False
                    break
            if ok:
                return list(comb)
    return []


class Lcg:
    def __init__(self, seed):
        self.x = seed

    def next(self, mod):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.x >> 33) % mod


SEM_BASIS = ("K_COUNT", "ORDER", "RANGE", "ENDPOINT", "COVER")


def add_basis_auto(S, name, problem, n, xs, k=None):
    """Register an instance as positive or negative according to the set-based oracle."""
    data = fmt_basis(problem, n, xs, k)
    if oracle_basis(problem, n, len(xs) if k is None else k, xs):
        S.pos_data(name, problem, data)
    else:
        S.neg_data(name, problem, data, SEM_BASIS)


def controls_basis_synthetic(S):
    for problem in ("791", "170"):
        for n in range(0, 9):
            S.pos_data("%s full set n=%d" % (problem, n), problem, fmt_basis(problem, n, list(range(n + 1))))
    for n, xs in ((2, [0, 1]), (4, [0, 1, 2]), (8, [0, 1, 3, 4]), (12, [0, 1, 3, 5, 6]),
                  (16, [0, 1, 3, 4, 5, 8]), (6, [0, 1, 2, 3]), (10, [0, 1, 2, 5])):
        add_basis_auto(S, "791 small basis n=%d" % n, "791", n, xs)
    for n, xs in ((3, [0, 1, 3]), (6, [0, 1, 4, 6]), (9, [0, 1, 2, 6, 9]), (13, [0, 1, 2, 6, 10, 13]),
                  (17, [0, 1, 2, 3, 8, 13, 17]), (11, [0, 1, 4, 9, 11]), (7, [0, 1, 3, 7])):
        add_basis_auto(S, "170 small ruler n=%d" % n, "170", n, xs)
    # exhaustive small differential test against the oracle
    for problem in ("791", "170"):
        for n in range(1, 6):
            for bits in range(1, 1 << (n + 1)):
                xs = [i for i in range(n + 1) if (bits >> i) & 1]
                add_basis_auto(S, "%s exhaustive n=%d bits=%d" % (problem, n, bits), problem, n, xs)
    S.neg_data("791 empty set k=0", "791", b"# problem=791 n=0 k=0\n\n", ("HEADER", "SYNTAX"))
    S.neg_data("170 empty set k=0", "170", b"# problem=170 n=0 k=0\n\n", ("HEADER", "SYNTAX"))


def controls_basis_witness(S, problem, data, params):
    n = params["n"]
    info = check_basis(data, problem, params)
    xs = info["xs"]
    k = len(xs)
    tag = "%s n=%d" % (problem, n)
    other = "170" if problem == "791" else "791"
    S.pos_data(tag + " witness (unit)", problem, data, params)
    for i in range(k):
        add_basis_auto(S, tag + " drop element #%d" % i, problem, n, xs[:i] + xs[i + 1:])
    for i in range(k):
        if xs[i] + 1 <= n and (i + 1 == k or xs[i + 1] != xs[i] + 1):
            add_basis_auto(S, tag + " shift element #%d by +1" % i, problem, n, xs[:i] + [xs[i] + 1] + xs[i + 1:])
    S.neg_data(tag + " element n+1 appended", problem, fmt_basis(problem, n, xs + [n + 1]), ("RANGE",))
    S.neg_data(tag + " huge element appended", problem, fmt_basis(problem, n, xs + [10 ** 30]), ("RANGE",))
    sw = xs[:2][::-1] + xs[2:]
    S.neg_data(tag + " first two swapped", problem, fmt_basis(problem, n, sw), ("ORDER",))
    sw = xs[:-2] + xs[-2:][::-1]
    S.neg_data(tag + " last two swapped", problem, fmt_basis(problem, n, sw), ("ORDER", "RANGE"))
    S.neg_data(tag + " duplicate element", problem, fmt_basis(problem, n, xs[:3] + [xs[2]] + xs[3:]), ("ORDER",))
    S.neg_data(tag + " reversed list", problem, fmt_basis(problem, n, xs[::-1]), ("ORDER",))
    S.neg_data(tag + " header k+1", problem, fmt_basis(problem, n, xs, k + 1), ("K_COUNT",))
    S.neg_data(tag + " header k-1", problem, fmt_basis(problem, n, xs, k - 1), ("K_COUNT",))
    add_basis_auto(S, tag + " header n+1", problem, n + 1, xs)
    add_basis_auto(S, tag + " header n-1", problem, n - 1, xs)
    add_basis_auto(S, tag + " header 2n+1", problem, 2 * n + 1, xs)
    add_basis_auto(S, tag + " header 2n+2", problem, 2 * n + 2, xs)
    if problem == "170":
        S.neg_data(tag + " missing endpoint 0", problem, fmt_basis(problem, n, xs[1:]), ("ENDPOINT",))
        S.neg_data(tag + " missing endpoint n", problem, fmt_basis(problem, n, xs[:-1]), ("ENDPOINT",))
        S.neg_data(tag + " endpoint n replaced by n-1 gap", problem,
                   fmt_basis(problem, n, [x for x in xs[:-1] if x != n - 1] + [n - 1],
                             k=len([x for x in xs[:-1] if x != n - 1]) + 1), ("ENDPOINT",))
        S.neg_data(tag + " endpoint 0 replaced by interior", problem,
                   fmt_basis(problem, n, [x for x in xs[1:]] , k=k - 1), ("ENDPOINT",))
    text = data.decode("ascii")
    hdr, body = text[:-1].split("\n")
    muts = (
        ("header of other problem", "# problem=%s n=%d k=%d\n%s\n" % (other, n, k, body), ("HEADER",)),
        ("header problem=112", "# problem=112 n=%d k=%d\n%s\n" % (n, k, body), ("HEADER",)),
        ("header leading zero n", "# problem=%s n=0%d k=%d\n%s\n" % (problem, n, k, body), ("HEADER",)),
        ("header leading zero k", "# problem=%s n=%d k=0%d\n%s\n" % (problem, n, k, body), ("HEADER",)),
        ("header missing k", "# problem=%s n=%d\n%s\n" % (problem, n, body), ("HEADER",)),
        ("header missing n", "# problem=%s k=%d\n%s\n" % (problem, k, body), ("HEADER",)),
        ("header k before n", "# problem=%s k=%d n=%d\n%s\n" % (problem, k, n, body), ("HEADER",)),
        ("header extra field", hdr + " extra=1\n" + body + "\n", ("HEADER",)),
        ("header trailing space", hdr + " \n" + body + "\n", ("HEADER",)),
        ("header no hash", hdr[2:] + "\n" + body + "\n", ("HEADER",)),
        ("header uppercase", hdr.upper() + "\n" + body + "\n", ("HEADER",)),
        ("header double space", hdr.replace(" n=", "  n=") + "\n" + body + "\n", ("HEADER",)),
        ("header negative n", "# problem=%s n=-%d k=%d\n%s\n" % (problem, n, k, body), ("HEADER",)),
        ("header missing entirely", body + "\n", ("HEADER",)),
        ("header duplicated", hdr + "\n" + hdr + "\n" + body + "\n", ("LINES",)),
        ("leading blank line", "\n" + text, ("HEADER",)),
        ("CRLF line endings", text.replace("\n", "\r\n"), ("HEADER",)),
        ("CR at end of elements", hdr + "\n" + body + "\r\n", ("SYNTAX",)),
        ("no final newline", text[:-1], ("FORMAT",)),
        ("extra trailing newline", text + "\n", ("LINES",)),
        ("extra element line", text + "0 1\n", ("LINES",)),
        ("trailing comment line", text + "# verified\n", ("LINES",)),
        ("trailing garbage line", text + "garbage\n", ("LINES",)),
        ("only header", hdr + "\n", ("LINES",)),
        ("empty element line", hdr + "\n\n", ("SYNTAX",)),
        ("trailing space on elements", hdr + "\n" + body + " \n", ("SYNTAX",)),
        ("leading space on elements", hdr + "\n " + body + "\n", ("SYNTAX",)),
        ("double space in elements", hdr + "\n" + body.replace(" ", "  ", 1) + "\n", ("SYNTAX",)),
        ("tab separator", hdr + "\n" + body.replace(" ", "\t", 1) + "\n", ("SYNTAX",)),
        ("comma separator", hdr + "\n" + body.replace(" ", ",") + "\n", ("SYNTAX",)),
        ("garbage token", hdr + "\n" + body + " x\n", ("SYNTAX",)),
        ("negative element", hdr + "\n-1 " + body + "\n", ("SYNTAX",)),
        ("plus sign element", hdr + "\n+" + body + "\n", ("SYNTAX",)),
        ("leading zero element", hdr + "\n0" + body + "\n", ("SYNTAX",)),
        ("decimal element", hdr + "\n" + body.replace(" ", ".0 ", 1) + "\n", ("SYNTAX",)),
        ("hex element", hdr + "\n" + body + " 0x10\n", ("SYNTAX",)),
        ("NUL byte in elements", hdr + "\n" + body + "\x00\n", ("SYNTAX",)),
        ("truncated mid elements", text[:len(text) - 7], ("FORMAT",)),
    )
    for name, t, codes in muts:
        S.neg_data(tag + " " + name, problem, t.encode("ascii"), codes)
    big = "1" + "0" * 4999
    hk1 = "# problem=%s n=%d k=%d\n" % (problem, n, k + 1)
    muts_int = (
        ("5000-digit element appended", hk1 + body + " " + big + "\n", ("INT_SIZE",)),
        ("5000-digit element appended, header k kept", hdr + "\n" + body + " " + big + "\n", ("INT_SIZE",)),
        ("101-digit element appended", hk1 + body + " " + "9" * (MAX_INT_DIGITS + 1) + "\n", ("INT_SIZE",)),
        ("100-digit element appended", hk1 + body + " " + "9" * MAX_INT_DIGITS + "\n", ("RANGE",)),
        ("5000-digit header n", "# problem=%s n=%s k=%d\n%s\n" % (problem, big, k, body), ("INT_SIZE",)),
        ("5000-digit header k", "# problem=%s n=%d k=%s\n%s\n" % (problem, n, big, body), ("INT_SIZE",)),
    )
    for name, t, codes in muts_int:
        S.neg_data(tag + " " + name, problem, t.encode("ascii"), codes)
    S.neg_data(tag + " non-ASCII byte", problem, data[:-1] + b"\xc2\xa0\n", ("ENCODING",))
    S.neg_data(tag + " UTF-8 BOM", problem, b"\xef\xbb\xbf" + data, ("ENCODING",))
    S.neg_data(tag + " empty file", problem, b"", ("FORMAT",))
    S.neg_data(tag + " manifest n mismatch", problem, data, ("PARAM",), {"n": n + 1, "k": k})
    S.neg_data(tag + " manifest k mismatch", problem, data, ("PARAM",), {"n": n, "k": k - 1})
    S.neg_data(tag + " checked as other problem", other, data, ("HEADER",))


def add_112_auto(S, name, n, arcs):
    """Small digraph, classified by brute-force oracles; also derives alpha controls."""
    arcs = sorted(arcs)
    mis = oracle_mis(n, arcs)
    a = len(mis)
    data = fmt112(n, arcs, a, mis)
    if oracle_tt3(n, arcs):
        S.neg_data(name + " [TT_3 present]", "112", data, ("TT3",))
        return
    S.pos_data(name, "112", data)
    if a >= 2:
        S.neg_data(name + " [alpha underclaimed]", "112", fmt112(n, arcs, a - 1, mis[:-1]), ("ALPHA",))
    rest = [v for v in range(n) if v not in mis]
    if rest:
        S.neg_data(name + " [alpha overclaimed]", "112", fmt112(n, arcs, a + 1, sorted(mis + rest[:1])), ("MIS_ADJ",))


def controls_112_synthetic(S):
    for n in range(1, 5):
        add_112_auto(S, "112 empty digraph n=%d" % n, n, [])
    for n in range(3, 11):
        add_112_auto(S, "112 directed cycle n=%d" % n, n, [(i, (i + 1) % n) for i in range(n)])
    for n in range(2, 8):
        add_112_auto(S, "112 directed path n=%d" % n, n, [(i, i + 1) for i in range(n - 1)])
    for n in range(2, 7):
        add_112_auto(S, "112 out-star n=%d" % n, n, [(0, i) for i in range(1, n)])
        add_112_auto(S, "112 in-star n=%d" % n, n, [(i, 0) for i in range(1, n)])
    for a, b in ((2, 2), (2, 3), (3, 3), (3, 4)):
        add_112_auto(S, "112 K_{%d,%d} oriented" % (a, b), a + b, [(i, a + j) for i in range(a) for j in range(b)])
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    add_112_auto(S, "112 Petersen oriented", 10, pet)
    for n in range(3, 8):
        add_112_auto(S, "112 transitive tournament n=%d" % n, n, [(i, j) for i in range(n) for j in range(i + 1, n)])
    add_112_auto(S, "112 single transitive triangle", 3, [(0, 1), (0, 2), (1, 2)])
    add_112_auto(S, "112 transitive triangle relabelled", 3, [(2, 1), (2, 0), (1, 0)])
    add_112_auto(S, "112 TT_3 plus pendant", 4, [(1, 2), (1, 3), (2, 3), (0, 1)])
    add_112_auto(S, "112 two disjoint 3-cycles", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])
    add_112_auto(S, "112 Paley-like circulant n=7", 7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)])
    add_112_auto(S, "112 circulant n=8 {1,3}", 8, [(i, (i + d) % 8) for i in range(8) for d in (1, 3)])
    add_112_auto(S, "112 circulant n=9 {1,2}", 9, [(i, (i + d) % 9) for i in range(9) for d in (1, 2)])
    rng = Lcg(1227)
    for t in range(70):
        n = 4 + rng.next(6)
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.next(100) < 34:
                    arcs.append((i, j) if rng.next(2) else (j, i))
        add_112_auto(S, "112 random digraph #%d n=%d" % (t, n), n, arcs)
    # direct unit controls on the bitmask TT_3 routine (parser forbids these shapes earlier)
    S.neg_fn("tt3_check 2-cycle n=2", ("TWO_CYCLE",), lambda: tt3_check(2, [(0, 1), (1, 0)]))
    S.neg_fn("tt3_check 2-cycle inside path", ("TWO_CYCLE",), lambda: tt3_check(4, [(0, 1), (1, 2), (2, 1), (2, 3)]))
    S.neg_fn("tt3_check loop", ("ARC_LOOP",), lambda: tt3_check(3, [(0, 1), (1, 1)]))
    S.neg_fn("tt3_check TT_3", ("TT3",), lambda: tt3_check(3, [(0, 1), (1, 2), (0, 2)]))
    # small hand-written text controls
    S.neg_data("112 n=0", "112", b"# problem=112 n=0 m=0 alpha=0 ramsey_n=1 ramsey_lb=1\n# max_independent_set:\n", ("HEADER", "MIS_LINE"))
    S.neg_data("112 alpha=0", "112", b"# problem=112 n=1 m=0 alpha=0 ramsey_n=1 ramsey_lb=2\n# max_independent_set: 0\n", ("HEADER",))
    S.neg_data("112 2-cycle text", "112", fmt112(2, [(0, 1), (1, 0)], 1, [0]), ("ARC_REVERSE",))
    S.neg_data("112 loop text", "112", fmt112(2, [(0, 0)], 1, [1]), ("ARC_LOOP",))


def picks_112(n, arcs, mis):
    """Label-independent choices for the #112 mutations, derived from the parsed witness
    with set lookups only.  Returns a dict:
      tri    (u, v, w): u->v and v->w are arcs and u, w are non-adjacent (u->w plants a TT_3)
      spare  an arc other than u->v and v->w (removing it keeps the planted triangle)
      x, y   x outside the independent set, y inside it, x adjacent to y
      z      a member of the independent set other than y
      nonind a sorted list of len(mis) vertices that contains an adjacent pair
      busy   a vertex that lies on at least one arc
    A verified witness always has all of these; anything else is a harness error."""
    aset = set(arcs)
    misset = set(mis)

    def adjacent(a, b):
        return (a, b) in aset or (b, a) in aset

    tris = []
    for u, v in arcs:
        for v2, w in arcs:
            if v2 == v and w != u and not adjacent(u, w):
                tris.append((u, v, w))
                break
    if not tris:
        fail("HARNESS", "no directed 2-path with non-adjacent ends")
    u, v, w = tris[0]
    spare = [a for a in arcs if a != (u, v) and a != (v, w)]
    if not spare:
        fail("HARNESS", "no spare arc")
    x = y = None
    for c in range(n):
        if c not in misset:
            hits = [t for t in mis if adjacent(c, t)]
            if hits:
                x, y = c, hits[0]
                break
    others = [t for t in mis if t != y]
    if x is None or not others:
        fail("HARNESS", "no vertex outside the independent set with a neighbour inside it")
    size = len(mis)
    cand = [list(range(st, st + size)) for st in range(0, n - size + 1)]
    a0, b0 = arcs[len(arcs) // 2]
    cand.append(sorted([a0, b0] + [c for c in range(n) if c != a0 and c != b0][:size - 2]))
    nonind = None
    for c in cand:
        if len(c) == size and any(adjacent(p, q) for p in c for q in c):
            nonind = c
            break
    if nonind is None or sorted(nonind) == sorted(mis):
        fail("HARNESS", "no non-independent vertex set of the right size")
    return {"tris": tris, "tri": (u, v, w), "spare": spare[-1], "x": x, "y": y, "z": others[0],
            "nonind": nonind, "busy": arcs[len(arcs) // 2][0]}


def controls_112_witness(S, data, params, heavy):
    info = check_112(data, params)
    n, arcs, A, mis = info["n"], info["arcs"], info["alpha"], info["mis"]
    m = len(arcs)
    aset = set(arcs)
    tag = "112 n=%d" % n
    S.pos_data(tag + " witness (unit)", "112", data, params)

    def adjacent(u, v):
        return (u, v) in aset or (v, u) in aset

    pk = picks_112(n, arcs, mis)
    x, z = pk["x"], pk["z"]

    # planted transitive triangles: u->v->w plus new arc u->w
    cands = pk["tris"]
    planted = {}
    for u, v, w in (cands[0], cands[len(cands) // 3], cands[len(cands) // 2], cands[-1]):
        planted[(u, w)] = v
    for u, w in sorted(planted):
        S.neg_data(tag + " planted TT_3 via arc %d->%d" % (u, w), "112",
                   fmt112(n, sorted(arcs + [(u, w)]), A, mis), ("TT3",))
    u, v, w = pk["tri"]
    S.neg_data(tag + " planted TT_3 with m preserved", "112",
               fmt112(n, sorted([a for a in arcs if a != pk["spare"]] + [(u, w)]), A, mis), ("TT3",))
    u0, v0 = arcs[m // 2]
    S.neg_data(tag + " reverse arc added (2-cycle)", "112", fmt112(n, sorted(arcs + [(v0, u0)]), A, mis), ("ARC_REVERSE",))
    # an arc flipped where it stands, chosen so that the flipped pair is out of order there
    order = list(range(m // 2, m)) + list(range(m // 2))
    for i in order:
        fl = (arcs[i][1], arcs[i][0])
        if (i > 0 and not (arcs[i - 1] < fl)) or (i + 1 < m and not (fl < arcs[i + 1])):
            S.neg_data(tag + " arc flipped in place", "112", fmt112(n, arcs[:i] + [fl] + arcs[i + 1:], A, mis), ("ARC_ORDER",))
            break

    # an arc flipped and the list re-sorted, chosen (by set lookups) so that the new arc
    # closes a transitive triangle
    def closes_tt3(a, b):
        for c in range(n):
            if c != a and c != b:
                if ((a, c) in aset and (b, c) in aset) or ((c, a) in aset and (c, b) in aset) \
                        or ((a, c) in aset and (c, b) in aset):
                    return True
        return False

    for i in order:
        a, b = arcs[i]
        if closes_tt3(b, a):
            S.neg_data(tag + " arc %d->%d flipped and re-sorted (TT_3)" % (a, b), "112",
                       fmt112(n, sorted(arcs[:i] + [(b, a)] + arcs[i + 1:]), A, mis), ("TT3",))
            break
    i = m // 3
    S.neg_data(tag + " duplicate arc", "112", fmt112(n, arcs[:i + 1] + [arcs[i]] + arcs[i + 1:], A, mis), ("ARC_ORDER",))
    i = (m // 2) - 1
    S.neg_data(tag + " adjacent arcs swapped", "112", fmt112(n, arcs[:i] + [arcs[i + 1], arcs[i]] + arcs[i + 2:], A, mis, m=m), ("ARC_ORDER",))
    S.neg_data(tag + " arcs reversed order", "112", fmt112(n, arcs[::-1], A, mis), ("ARC_ORDER",))
    lv = pk["busy"]
    S.neg_data(tag + " loop inserted", "112", fmt112(n, sorted(arcs + [(lv, lv)]), A, mis), ("ARC_LOOP",))
    S.neg_data(tag + " arc head = n", "112", fmt112(n, arcs + [(n - 1, n)], A, mis), ("ARC_RANGE",))
    S.neg_data(tag + " arc tail = n", "112", fmt112(n, arcs + [(n, 0)], A, mis), ("ARC_RANGE",))
    S.neg_data(tag + " huge vertex", "112", fmt112(n, arcs + [(n - 1, 10 ** 40)], A, mis), ("ARC_RANGE",))
    S.neg_data(tag + " header m+1", "112", fmt112(n, arcs, A, mis, m=m + 1), ("M_COUNT",))
    S.neg_data(tag + " header m-1", "112", fmt112(n, arcs, A, mis, m=m - 1), ("M_COUNT",))
    S.neg_data(tag + " arc removed, header kept", "112", fmt112(n, arcs[:-1], A, mis, m=m), ("M_COUNT",))
    S.neg_data(tag + " no arcs, header kept", "112", fmt112(n, [], A, mis, m=m), ("M_COUNT",))
    # alpha claims: x is outside the certified set and adjacent to its member y; z is another member
    S.neg_data(tag + " alpha overclaimed (set + neighbour)", "112", fmt112(n, arcs, A + 1, sorted(mis + [x])), ("MIS_ADJ",))
    S.neg_data(tag + " alpha overclaimed, short set", "112", fmt112(n, arcs, A + 1, mis), ("MIS_LEN",))
    S.neg_data(tag + " independent set vertex swapped for neighbour", "112",
               fmt112(n, arcs, A, sorted([t for t in mis if t != z] + [x])), ("MIS_ADJ",))
    S.neg_data(tag + " independent set replaced by a set containing an arc", "112", fmt112(n, arcs, A, pk["nonind"]), ("MIS_ADJ",))
    S.neg_data(tag + " independent set unsorted", "112", fmt112(n, arcs, A, [mis[1], mis[0]] + mis[2:]), ("MIS_ORDER",))
    S.neg_data(tag + " independent set duplicate vertex", "112", fmt112(n, arcs, A, [mis[0], mis[0]] + mis[2:]), ("MIS_ORDER",))
    S.neg_data(tag + " independent set vertex = n", "112", fmt112(n, arcs, A, mis[:-1] + [n]), ("MIS_RANGE",))
    S.neg_data(tag + " independent set too short", "112", fmt112(n, arcs, A, mis[:-1]), ("MIS_LEN",))
    S.neg_data(tag + " independent set too long", "112", fmt112(n, arcs, A, sorted(mis + [x])), ("MIS_LEN",))
    if heavy:
        S.neg_data(tag + " alpha underclaimed by 1", "112", fmt112(n, arcs, A - 1, mis[:-1]), ("ALPHA",))
        outside = [v for v in range(n) if v not in mis]
        for v in (outside[0], outside[-1]):
            iso = [a for a in arcs if v not in a]
            S.neg_data(tag + " vertex %d isolated (alpha grows)" % v, "112", fmt112(n, iso, A, mis), ("ALPHA",))
    text = data.decode("ascii")
    lines = text[:-1].split("\n")
    hdr = lines[0]
    body = "\n".join(lines[1:-1]) + "\n"
    misl = lines[-1]
    f = (n, m, A, A + 1, n + 1)
    muts = (
        ("header ramsey_n = alpha", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n, m, A, A, n + 1), ("HDR_RAMSEY",)),
        ("header ramsey_n = alpha+2", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n, m, A, A + 2, n + 1), ("HDR_RAMSEY",)),
        ("header ramsey_lb = n", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n, m, A, A + 1, n), ("HDR_RAMSEY",)),
        ("header ramsey_lb = n+2", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n, m, A, A + 1, n + 2), ("HDR_RAMSEY",)),
        ("header problem=113", hdr.replace("problem=112", "problem=113"), ("HEADER",)),
        ("header problem=791", hdr.replace("problem=112", "problem=791"), ("HEADER",)),
        ("header missing m", "# problem=112 n=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n, A, A + 1, n + 1), ("HEADER",)),
        ("header missing ramsey_lb", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d" % f[:4], ("HEADER",)),
        ("header fields reordered", "# problem=112 m=%d n=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (m, n, A, A + 1, n + 1), ("HEADER",)),
        ("header leading zero", hdr.replace(" n=", " n=0"), ("HEADER",)),
        ("header negative alpha", hdr.replace("alpha=", "alpha=-"), ("HEADER",)),
        ("header extra field", hdr + " note=1", ("HEADER",)),
        ("header trailing space", hdr + " ", ("HEADER",)),
        ("header no hash prefix", hdr[2:], ("HEADER",)),
        ("header uppercase", hdr.upper(), ("HEADER",)),
        ("header double space", hdr.replace(" m=", "  m="), ("HEADER",)),
        ("header tab", hdr.replace(" m=", "\tm="), ("HEADER",)),
        # vertex n-1 lies on an arc, or else it is isolated and so belongs to the certified set
        ("header n too small", "# problem=112 n=%d m=%d alpha=%d ramsey_n=%d ramsey_lb=%d" % (n - 1, m, A, A + 1, n), ("ARC_RANGE", "MIS_RANGE")),
    )
    for name, h, codes in muts:
        S.neg_data(tag + " " + name, "112", (h + "\n" + body + misl + "\n").encode("ascii"), codes)
    first = lines[1]
    muts2 = (
        ("header missing entirely", body + misl + "\n", ("HEADER",)),
        ("leading blank line", "\n" + text, ("HEADER",)),
        ("CRLF line endings", text.replace("\n", "\r\n"), ("HEADER",)),
        ("no final newline", text[:-1], ("FORMAT",)),
        ("extra trailing newline", text + "\n", ("MIS_LINE",)),
        ("trailing garbage line", text + "garbage\n", ("MIS_LINE",)),
        ("trailing arc after set line", text + first + "\n", ("MIS_LINE",)),
        ("set line duplicated", text + misl + "\n", ("ARC_SYNTAX",)),
        ("set line missing", hdr + "\n" + body, ("MIS_LINE",)),
        ("set line wrong prefix", hdr + "\n" + body + misl.replace("max_independent_set", "independent_set") + "\n", ("MIS_LINE",)),
        ("set line no colon", hdr + "\n" + body + misl.replace(":", "") + "\n", ("MIS_LINE",)),
        ("set line empty", hdr + "\n" + body + "# max_independent_set:\n", ("MIS_LINE",)),
        ("set line trailing space", hdr + "\n" + body + misl + " \n", ("MIS_LINE",)),
        ("set line leading zero", hdr + "\n" + body + misl.replace(": ", ": 0", 1) + "\n", ("MIS_LINE",)),
        ("set line negative vertex", hdr + "\n" + body + misl.replace(": ", ": -", 1) + "\n", ("MIS_LINE",)),
        ("set line comma separated", hdr + "\n" + body + misl.replace(" ", ",") + "\n", ("MIS_LINE",)),
        ("only header", hdr + "\n", ("MIS_LINE",)),
        ("blank line among arcs", hdr + "\n" + first + "\n\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("comment among arcs", hdr + "\n" + first + "\n# c\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("garbage among arcs", hdr + "\n" + first + "\nfoo bar\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with tab", hdr + "\n" + body.replace(" ", "\t", 1) + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with double space", hdr + "\n" + body.replace(" ", "  ", 1) + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with trailing space", hdr + "\n" + first + " \n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with leading space", hdr + "\n " + body + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with three numbers", hdr + "\n" + first + " 1\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with one number", hdr + "\n" + first.split(" ")[0] + "\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("arc with arrow", hdr + "\n" + first.replace(" ", "->") + "\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("arc negative vertex", hdr + "\n-" + body + misl + "\n", ("ARC_SYNTAX",)),
        ("arc leading zero vertex", hdr + "\n0" + body + misl + "\n", ("ARC_SYNTAX",)),
        ("arc plus sign", hdr + "\n+" + body + misl + "\n", ("ARC_SYNTAX",)),
        ("NUL byte in arc", hdr + "\n" + first + "\x00\n" + body[len(first) + 1:] + misl + "\n", ("ARC_SYNTAX",)),
        ("truncated half", text[:len(text) // 2], ("FORMAT", "MIS_LINE", "ARC_SYNTAX")),
    )
    for name, t, codes in muts2:
        S.neg_data(tag + " " + name, "112", t.encode("ascii"), codes)
    big = "1" + "0" * 4999
    muts_int = (
        ("5000-digit arc head", hdr + "\n" + body + "%d %s\n" % (n - 1, big) + misl + "\n", ("INT_SIZE",)),
        ("5000-digit arc tail", hdr + "\n" + body + "%s 0\n" % big + misl + "\n", ("INT_SIZE",)),
        ("101-digit arc head", hdr + "\n" + body + "%d %s\n" % (n - 1, "9" * (MAX_INT_DIGITS + 1)) + misl + "\n", ("INT_SIZE",)),
        ("100-digit arc head", hdr + "\n" + body + "%d %s\n" % (n - 1, "9" * MAX_INT_DIGITS) + misl + "\n", ("ARC_RANGE",)),
        ("5000-digit independent-set vertex", hdr + "\n" + body + misl + " " + big + "\n", ("INT_SIZE",)),
        ("5000-digit header n", hdr.replace(" n=%d " % n, " n=%s " % big) + "\n" + body + misl + "\n", ("INT_SIZE",)),
        ("5000-digit header m", hdr.replace(" m=%d " % m, " m=%s " % big) + "\n" + body + misl + "\n", ("INT_SIZE",)),
    )
    for name, t, codes in muts_int:
        S.neg_data(tag + " " + name, "112", t.encode("ascii"), codes)
    S.neg_data(tag + " non-ASCII byte", "112", data + b"\xff\n", ("ENCODING",))
    S.neg_data(tag + " UTF-8 BOM", "112", b"\xef\xbb\xbf" + data, ("ENCODING",))
    S.neg_data(tag + " empty file", "112", b"", ("FORMAT",))
    for key in PARAMS_112:
        p2 = dict(params)
        p2[key] += 1
        S.neg_data(tag + " manifest %s mismatch" % key, "112", data, ("PARAM",), p2)
    S.neg_data(tag + " checked as #791", "791", data, ("HEADER",))
    S.neg_data(tag + " checked as #170", "170", data, ("HEADER",))


def controls_paths(S):
    bad = ("", "/etc/passwd", "/witnesses/e791_n100_k17.txt", "witnesses\\e791_n100_k17.txt",
           "witnesses/e791_n100_k17.txt\x00", "witnesses/\x00/x", "../witnesses/e791_n100_k17.txt",
           "witnesses/../witnesses/e791_n100_k17.txt", "witnesses/..", "..", ".", "./witnesses/e791_n100_k17.txt",
           "witnesses/./e791_n100_k17.txt", "witnesses//e791_n100_k17.txt", "witnesses/e791_n100_k17.txt/",
           "witnesses/e791_n100_k17.txt/.", "//witnesses/x", "C:\\witnesses\\x", "witnesses/e791 n100.txt",
           "witnesses/e791\n.txt", "witnesses/\u2024\u2024/x", "~/x", "witnesses/*.txt", "witnesses/e791_n100_k17.txt\\")
    for i, p in enumerate(bad):
        S.neg_fn("path string #%d %r" % (i, p), ("PATH",), (lambda q: (lambda: check_rel_path(q)))(p))
    for i, p in enumerate((None, 5, b"witnesses/x", ["witnesses", "x"])):
        S.neg_fn("path non-string #%d" % i, ("PATH",), (lambda q: (lambda: check_rel_path(q)))(p))
    for _, p, _ in CATALOG[:3]:
        S.pos_fn("path string ok %s" % p, (lambda q: (lambda: check_rel_path(q)))(p))


def controls_fs(S, root, manifest_raw, loaded):
    """Controls that run the full pipeline on mutated copies of the real bundle."""
    counter = [0]
    files = {path: data for _, path, data, _ in loaded}
    P791 = CATALOG[5][1]
    P170 = CATALOG[10][1]
    P112 = CATALOG[0][1]

    def fixture():
        counter[0] += 1
        d = os.path.join(root, "fx%04d" % counter[0])
        os.mkdir(d)
        os.mkdir(os.path.join(d, "witnesses"))
        for path, data in files.items():
            with open(os.path.join(d, path), "wb") as fh:
                fh.write(data)
        with open(os.path.join(d, "manifest.json"), "wb") as fh:
            fh.write(manifest_raw)
        return d

    def load(d):
        with open(os.path.join(d, "manifest.json"), "rb") as fh:
            return json.loads(fh.read().decode("utf-8"))

    def save(d, obj):
        with open(os.path.join(d, "manifest.json"), "wb") as fh:
            fh.write(json.dumps(obj, indent=1).encode("utf-8"))

    def save_raw(d, raw):
        with open(os.path.join(d, "manifest.json"), "wb") as fh:
            fh.write(raw)

    # Byte-level manifest mutations start from a fresh compact canonical serialisation, never
    # from the supplied bytes: it has no lexical escapes (a supplied "\u0065rdos..." cannot
    # make a byte replacement a no-op) and is far below MAX_MANIFEST_BYTES (a supplied
    # manifest padded up to the limit cannot turn a JSON control into a SIZE one).
    compact_bytes = json.dumps(json.loads(manifest_raw.decode("utf-8")), separators=(",", ":")).encode("ascii")
    if len(compact_bytes) + 16 > MAX_MANIFEST_BYTES:
        fail("HARNESS", "compact manifest leaves no headroom below MAX_MANIFEST_BYTES")

    def cmut(fn, size=None):
        """Write fn(compact_bytes); the result must differ and (optionally) have a given size."""
        def mut(d):
            new = fn(compact_bytes)
            if new == compact_bytes:
                fail("HARNESS", "compact manifest mutation changed nothing")
            if size is None and len(new) > MAX_MANIFEST_BYTES:
                fail("HARNESS", "compact manifest mutation exceeds MAX_MANIFEST_BYTES")
            if size is not None and len(new) != size:
                fail("HARNESS", "compact manifest mutation has %d bytes, not %d" % (len(new), size))
            save_raw(d, new)
        return mut

    def entry(obj, path):
        for w in obj["witnesses"]:
            if w["path"] == path:
                return w
        return None

    def run(mut):
        d = fixture()
        mp = mut(d)
        verify_manifest(os.path.join(d, "manifest.json") if mp is None else mp)

    def neg(name, codes, mut):
        S.neg_fn("fs: " + name, codes, lambda: run(mut))

    def pos(name, mut):
        S.pos_fn("fs: " + name, lambda: run(mut))

    def mobj(fn, must_change=True):
        def mut(d):
            obj = load(d)
            before = json.dumps(obj, sort_keys=True)
            r = fn(obj)
            new = obj if r is None else r
            if must_change and json.dumps(new, sort_keys=True) == before:
                fail("HARNESS", "manifest mutation changed nothing")
            save(d, new)
        return mut

    def setk(path, key, val):
        def fn(obj):
            entry(obj, path)[key] = val
        return mobj(fn)

    def delk(path, key):
        def fn(obj):
            del entry(obj, path)[key]
        return mobj(fn)

    def top(key, val):
        def fn(obj):
            obj[key] = val
        return mobj(fn)

    def jdump(obj, edit, where=()):
        """Serialise obj as JSON text.  Every object is emitted from a list of
        (key, value text) pairs that edit(where, pairs) may replace, so duplicate keys and
        illegal value tokens can be written into one chosen object whatever its key order."""
        if type(obj) is dict:
            pairs = edit(where, [(k, jdump(v, edit, where + (k,))) for k, v in obj.items()])
            return "{" + ", ".join(json.dumps(k) + ": " + t for k, t in pairs) + "}"
        if type(obj) is list:
            return "[" + ", ".join(jdump(v, edit, where + (i,)) for i, v in enumerate(obj)) + "]"
        return json.dumps(obj)

    def rawmut(target, fn):
        """Rewrite the manifest with fn applied to the pair list of one object: the top-level
        object (target None) or the witness entry whose path is target."""
        def mut(d):
            obj = load(d)
            if target is None:
                at = ()
            else:
                idx = [i for i, w in enumerate(obj["witnesses"]) if w["path"] == target]
                if len(idx) != 1:
                    fail("HARNESS", "no unique manifest entry for %s" % target)
                at = ("witnesses", idx[0])
            hits = [0]

            def edit(where, pairs):
                if where != at:
                    return pairs
                new = fn(list(pairs))
                if new == pairs:
                    fail("HARNESS", "raw manifest mutation changed nothing")
                hits[0] += 1
                return new

            text = jdump(obj, edit)
            if hits[0] != 1 or text == jdump(obj, lambda where, pairs: pairs):
                fail("HARNESS", "raw manifest mutation was not applied exactly once")
            save_raw(d, text.encode("utf-8"))
        return mut

    def dupkey(key, pos, value_text=None):
        """Add a second copy of key (same value text unless given): first, last or adjacent."""
        def fn(pairs):
            at = [i for i, kv in enumerate(pairs) if kv[0] == key]
            if len(at) != 1:
                fail("HARNESS", "key %r is not present exactly once" % key)
            extra = (key, pairs[at[0]][1] if value_text is None else value_text)
            if pos == "first":
                return [extra] + pairs
            if pos == "last":
                return pairs + [extra]
            return pairs[:at[0] + 1] + [extra] + pairs[at[0] + 1:]
        return fn

    def rawval(key, value_text):
        """Replace the value text of key by a raw token."""
        def fn(pairs):
            if len([1 for kv in pairs if kv[0] == key]) != 1:
                fail("HARNESS", "key %r is not present exactly once" % key)
            return [(k, value_text if k == key else t) for k, t in pairs]
        return fn

    def flip_digit(b, i):
        """Change the decimal digit at byte offset i (same length, different content)."""
        c = b[i:i + 1]
        if not c.isdigit():
            fail("HARNESS", "byte %d is not a digit" % i)
        return b[:i] + (b"3" if c != b"3" else b"4") + b[i + 1:]

    def wfile(path, fn):
        def mut(d):
            new = fn(files[path])
            if new == files[path]:
                fail("HARNESS", "witness mutation changed nothing in %s" % path)
            with open(os.path.join(d, path), "wb") as fh:
                fh.write(new)
        return mut

    def rehash(path, newdata):
        def mut(d):
            if newdata == files[path]:
                fail("HARNESS", "re-hashed witness is identical to the original %s" % path)
            with open(os.path.join(d, path), "wb") as fh:
                fh.write(newdata)
            obj = load(d)
            e = entry(obj, path)
            e["bytes"] = len(newdata)
            e["sha256"] = hashlib.sha256(newdata).hexdigest()
            save(d, obj)
        return mut

    # ---- positives
    pos("pristine copy of the bundle", lambda d: None)
    pos("manifest re-serialised (whitespace, same content)", mobj(lambda obj: None, False))
    pos("manifest keys reordered inside objects",
        mobj(lambda obj: {k: ([dict(reversed(list(w.items()))) for w in obj[k]] if k == "witnesses" else obj[k])
                          for k in reversed(list(obj.keys()))}, False))
    pos("manifest keys sorted in every object", mobj(lambda obj: json.loads(json.dumps(obj, sort_keys=True)), False))
    pos("manifest keys reverse-sorted in every object",
        mobj(lambda obj: {k: ([{q: w[q] for q in sorted(w, reverse=True)} for w in obj[k]] if k == "witnesses" else obj[k])
                          for k in sorted(obj, reverse=True)}, False))
    pos("manifest compact, no whitespace",
        lambda d: save_raw(d, json.dumps(load(d), separators=(",", ":")).encode("utf-8")))
    wave_plain = json.dumps(WAVE).encode("ascii")
    wave_escaped = b'"\\u%04x' % ord(WAVE[0]) + wave_plain[2:]
    pos("manifest wave string written with a \\uXXXX escape",
        cmut(lambda b: b.replace(b":" + wave_plain, b":" + wave_escaped, 1)))
    pos("manifest padded with spaces to exactly MAX_MANIFEST_BYTES",
        cmut(lambda b: b + b" " * (MAX_MANIFEST_BYTES - len(b)), size=MAX_MANIFEST_BYTES))

    # ---- manifest structure
    neg("wave changed", ("SCHEMA",), top("wave", "erdos_1227_w8"))
    neg("wave not a string", ("SCHEMA",), top("wave", 9))
    neg("wave key missing", ("SCHEMA",), mobj(lambda o: o.pop("wave") and None))
    neg("problems reordered", ("SCHEMA",), top("problems", ["112", "170", "791"]))
    neg("problems as integers", ("SCHEMA",), top("problems", [112, 791, 170]))
    neg("problems with extra entry", ("SCHEMA",), top("problems", ["112", "791", "170", "1"]))
    neg("problems truncated", ("SCHEMA",), top("problems", ["112", "791"]))
    neg("problems not a list", ("SCHEMA",), top("problems", "112,791,170"))
    neg("witness_count 14", ("SCHEMA",), top("witness_count", 14))
    neg("witness_count 16", ("SCHEMA",), top("witness_count", 16))
    neg("witness_count as string", ("SCHEMA",), top("witness_count", "15"))
    neg("witness_count as float", ("JSON",), rawmut(None, rawval("witness_count", "15.0")))
    neg("witness_count as exponent", ("JSON",), rawmut(None, rawval("witness_count", "15e0")))
    neg("witness_count as bool", ("SCHEMA",), top("witness_count", True))
    neg("witness_count null", ("SCHEMA",), top("witness_count", None))
    neg("extra top-level key", ("SCHEMA",), top("note", "x"))
    neg("witnesses not a list", ("SCHEMA",), top("witnesses", {}))
    neg("witnesses empty", ("SCHEMA",), top("witnesses", []))
    neg("last witness dropped", ("SCHEMA",), mobj(lambda o: o["witnesses"].pop() and None))
    neg("first witness dropped, count fixed", ("SCHEMA",),
        mobj(lambda o: (o["witnesses"].pop(0), o.__setitem__("witness_count", 14)) and None))
    neg("witness entry duplicated (16)", ("SCHEMA",), mobj(lambda o: o["witnesses"].append(dict(o["witnesses"][0]))))
    neg("last entry replaced by copy of first", ("CATALOG",),
        mobj(lambda o: o["witnesses"].__setitem__(14, dict(o["witnesses"][13], path=o["witnesses"][13]["path"]))))
    neg("two entries swapped", ("CATALOG",),
        mobj(lambda o: o["witnesses"].__setitem__(slice(5, 7), [o["witnesses"][6], o["witnesses"][5]])))
    neg("entries reversed", ("CATALOG",), mobj(lambda o: o["witnesses"].reverse()))
    neg("witness entry is a list", ("SCHEMA",), mobj(lambda o: o["witnesses"].__setitem__(3, [])))
    neg("witness entry is a string", ("SCHEMA",), mobj(lambda o: o["witnesses"].__setitem__(3, P791)))
    neg("#112 n changed", ("CATALOG",), setk(P112, "n", 29))
    neg("#112 m changed", ("CATALOG",), setk(P112, "m", 139))
    neg("#112 alpha lowered", ("CATALOG",), setk(P112, "alpha", 4))
    neg("#112 ramsey_n changed", ("CATALOG",), setk(P112, "ramsey_n", 7))
    neg("#112 ramsey_lb raised", ("CATALOG",), setk(P112, "ramsey_lb", 30))
    neg("#791 n raised", ("CATALOG",), setk(P791, "n", 101))
    neg("#791 k lowered", ("CATALOG",), setk(P791, "k", 16))
    neg("#170 n raised", ("CATALOG",), setk(P170, "n", 251))
    neg("#170 k lowered", ("CATALOG",), setk(P170, "k", 26))
    neg("#791 relabelled as #170", ("CATALOG",), setk(P791, "problem", "170"))
    neg("#170 relabelled as #791", ("CATALOG",), setk(P170, "problem", "791"))
    neg("#791 relabelled as #112", ("SCHEMA",), setk(P791, "problem", "112"))
    neg("problem as integer", ("SCHEMA",), setk(P791, "problem", 791))
    neg("unknown problem", ("SCHEMA",), setk(P791, "problem", "792"))
    neg("entry extra key", ("SCHEMA",), setk(P791, "note", 1))
    neg("#791 entry with alpha key", ("SCHEMA",), setk(P791, "alpha", 1))
    for key in ("problem", "path", "bytes", "sha256", "n", "k"):
        neg("entry missing %s" % key, ("SCHEMA",), delk(P170, key))
    neg("#112 entry missing m", ("SCHEMA",), delk(P112, "m"))
    neg("n as string", ("SCHEMA",), setk(P791, "n", "100"))
    neg("n as bool", ("SCHEMA",), setk(P791, "n", True))
    neg("n negative", ("SCHEMA",), setk(P791, "n", -100))
    neg("n as float", ("JSON",), rawmut(P791, rawval("n", "100.0")))
    neg("k null", ("SCHEMA",), setk(P791, "k", None))
    neg("bytes + 1", ("SIZE",), setk(P791, "bytes", len(files[P791]) + 1))
    neg("bytes - 1", ("SIZE",), setk(P791, "bytes", len(files[P791]) - 1))
    neg("bytes zero", ("SCHEMA",), setk(P791, "bytes", 0))
    neg("bytes negative", ("SCHEMA",), setk(P791, "bytes", -70))
    neg("bytes as string", ("SCHEMA",), setk(P791, "bytes", "70"))
    neg("bytes enormous", ("SCHEMA",), setk(P791, "bytes", 10 ** 30))
    sha = hashlib.sha256(files[P791]).hexdigest()
    neg("sha256 one digit flipped", ("SHA",), setk(P791, "sha256", ("0" if sha[0] != "0" else "1") + sha[1:]))
    neg("sha256 last digit flipped", ("SHA",), setk(P791, "sha256", sha[:-1] + ("0" if sha[-1] != "0" else "1")))
    neg("sha256 of another witness", ("SHA",), setk(P791, "sha256", hashlib.sha256(files[P170]).hexdigest()))
    neg("sha256 uppercase", ("SCHEMA",), setk(P791, "sha256", sha.upper()))
    neg("sha256 truncated", ("SCHEMA",), setk(P791, "sha256", sha[:63]))
    neg("sha256 too long", ("SCHEMA",), setk(P791, "sha256", sha + "0"))
    neg("sha256 with prefix", ("SCHEMA",), setk(P791, "sha256", "sha256:" + sha))
    neg("sha256 null", ("SCHEMA",), setk(P791, "sha256", None))
    neg("sha256 is sha1-length", ("SCHEMA",), setk(P791, "sha256", hashlib.sha1(files[P791]).hexdigest()))

    # ---- JSON syntax
    neg("duplicate top-level key wave (other value first)", ("DUP_KEY",), rawmut(None, dupkey("wave", "first", '"x"')))
    neg("duplicate top-level key wave (other value last)", ("DUP_KEY",), rawmut(None, dupkey("wave", "last", '"x"')))
    neg("duplicate top-level key wave (same value, adjacent)", ("DUP_KEY",), rawmut(None, dupkey("wave", "adjacent")))
    neg("duplicate top-level key witnesses", ("DUP_KEY",), rawmut(None, dupkey("witnesses", "first", "[]")))
    neg("duplicate top-level key problems", ("DUP_KEY",), rawmut(None, dupkey("problems", "last")))
    neg("duplicate key witness_count", ("DUP_KEY",), rawmut(None, dupkey("witness_count", "adjacent")))
    neg("duplicate nested key n", ("DUP_KEY",), rawmut(P112, dupkey("n", "adjacent")))
    neg("duplicate nested key alpha (other value last)", ("DUP_KEY",), rawmut(P112, dupkey("alpha", "last", "4")))
    neg("duplicate nested key sha256", ("DUP_KEY",), rawmut(P791, dupkey("sha256", "adjacent")))
    neg("duplicate nested key path", ("DUP_KEY",), rawmut(P170, dupkey("path", "first")))
    neg("duplicate nested key problem", ("DUP_KEY",), rawmut(P170, dupkey("problem", "last")))
    neg("manifest top-level array", ("SCHEMA",), mobj(lambda o: [o]))
    neg("manifest top-level string", ("SCHEMA",), lambda d: save_raw(d, b'"erdos_1227_w9"'))
    neg("manifest truncated", ("JSON",), cmut(lambda b: b[:len(b) // 2]))
    neg("manifest trailing garbage", ("JSON",), cmut(lambda b: b + b"\n{}\n"))
    neg("manifest empty", ("JSON",), lambda d: save_raw(d, b""))
    neg("manifest NaN constant", ("JSON",), rawmut(None, rawval("witness_count", "NaN")))
    neg("manifest Infinity constant", ("JSON",), rawmut(P791, rawval("n", "Infinity")))
    neg("manifest invalid UTF-8", ("JSON",), cmut(lambda b: b.replace(b"erdos", b"erd\xffs", 1)))
    neg("manifest with BOM", ("JSON",), cmut(lambda b: b"\xef\xbb\xbf" + b))
    neg("manifest single quotes", ("JSON",), cmut(lambda b: b.replace(b'"', b"'")))
    neg("manifest trailing comma", ("JSON",), rawmut(None, rawval("witness_count", "15,")))
    neg("manifest deeply nested", ("JSON", "SCHEMA"), lambda d: save_raw(d, b"[" * 100000 + b"]" * 100000))

    # ---- path strings in the manifest
    neg("path absolute", ("PATH",), lambda d: setk(P791, "path", os.path.join(d, P791))(d))
    neg("path traversal ../", ("PATH",), setk(P791, "path", "../" + P791))
    neg("path traversal inside", ("PATH",), setk(P791, "path", "witnesses/../" + P791))
    neg("path leading ./", ("PATH",), setk(P791, "path", "./" + P791))
    neg("path inner /./", ("PATH",), setk(P791, "path", P791.replace("/", "/./")))
    neg("path double slash", ("PATH",), setk(P791, "path", P791.replace("/", "//")))
    neg("path trailing slash", ("PATH",), setk(P791, "path", P791 + "/"))
    neg("path backslash", ("PATH",), setk(P791, "path", P791.replace("/", "\\")))
    neg("path null byte", ("PATH",), setk(P791, "path", P791 + "\x00"))
    neg("path null byte inside", ("PATH",), setk(P791, "path", "witnesses/\x00" + P791[10:]))
    neg("path not a string", ("PATH",), setk(P791, "path", 5))
    neg("path empty", ("PATH",), setk(P791, "path", ""))
    neg("path of another witness", ("CATALOG",), setk(P791, "path", P170))
    neg("path case changed", ("CATALOG",), setk(P791, "path", P791.upper()))
    neg("path without directory", ("CATALOG",), setk(P791, "path", P791[10:]))

    # ---- filesystem objects
    def m_symlink(d):
        os.rename(os.path.join(d, P791), os.path.join(d, "real.txt"))
        os.symlink(os.path.join(d, "real.txt"), os.path.join(d, P791))
    neg("witness is a symlink to identical content", ("SYMLINK",), m_symlink)

    def m_symlink_rel(d):
        os.rename(os.path.join(d, P112), os.path.join(d, "witnesses", "moved.txt"))
        os.symlink("moved.txt", os.path.join(d, P112))
    neg("witness is a relative symlink", ("SYMLINK",), m_symlink_rel)

    def m_symlink_dangling(d):
        os.unlink(os.path.join(d, P170))
        os.symlink("nowhere.txt", os.path.join(d, P170))
    neg("witness is a dangling symlink", ("SYMLINK",), m_symlink_dangling)

    def m_dirlink(d):
        os.rename(os.path.join(d, "witnesses"), os.path.join(d, "real_witnesses"))
        os.symlink("real_witnesses", os.path.join(d, "witnesses"))
    neg("intermediate directory is a symlink", ("SYMLINK",), m_dirlink)

    def m_dirlink_abs(d):
        os.rename(os.path.join(d, "witnesses"), os.path.join(root, "outside%d" % counter[0]))
        os.symlink(os.path.join(root, "outside%d" % counter[0]), os.path.join(d, "witnesses"))
    neg("intermediate directory is a symlink leaving the bundle", ("SYMLINK",), m_dirlink_abs)

    def m_dir(d):
        os.unlink(os.path.join(d, P791))
        os.mkdir(os.path.join(d, P791))
    neg("witness is a directory", ("NOT_REGULAR",), m_dir)

    def m_fifo(d):
        os.unlink(os.path.join(d, P791))
        os.mkfifo(os.path.join(d, P791))
    neg("witness is a FIFO", ("NOT_REGULAR",), m_fifo)

    def m_fifo112(d):
        os.unlink(os.path.join(d, P112))
        os.mkfifo(os.path.join(d, P112))
    neg("#112 witness is a FIFO", ("NOT_REGULAR",), m_fifo112)

    neg("witness missing", ("MISSING",), lambda d: os.unlink(os.path.join(d, P170)))

    def m_nodir(d):
        shutil.rmtree(os.path.join(d, "witnesses"))
    neg("witnesses directory missing", ("MISSING",), m_nodir)

    def m_dirfile(d):
        shutil.rmtree(os.path.join(d, "witnesses"))
        with open(os.path.join(d, "witnesses"), "wb") as fh:
            fh.write(b"x")
    neg("witnesses directory is a file", ("NOT_REGULAR",), m_dirfile)

    def m_dirfifo(d):
        shutil.rmtree(os.path.join(d, "witnesses"))
        os.mkfifo(os.path.join(d, "witnesses"))
    neg("witnesses directory is a FIFO", ("NOT_REGULAR",), m_dirfifo)

    def m_msym(d):
        os.symlink("manifest.json", os.path.join(d, "m2.json"))
        return os.path.join(d, "m2.json")
    neg("manifest is a symlink", ("SYMLINK",), m_msym)

    def m_msym_abs(d):
        os.rename(os.path.join(d, "manifest.json"), os.path.join(d, "real_manifest.json"))
        os.symlink(os.path.join(d, "real_manifest.json"), os.path.join(d, "manifest.json"))
    neg("manifest.json replaced by absolute symlink", ("SYMLINK",), m_msym_abs)

    def m_msym_dangling(d):
        os.symlink("none.json", os.path.join(d, "m3.json"))
        return os.path.join(d, "m3.json")
    neg("manifest is a dangling symlink", ("SYMLINK",), m_msym_dangling)

    # A manifest path whose kernel meaning and lexical meaning are different directories:
    #   lexical/link -> real/child, supplied path lexical/link/../manifest.json
    # The kernel opens real/manifest.json; lexical normalisation would say lexical/.
    # The witnesses must be taken from real/, never from lexical/.
    def split_dirs(in_real, in_lexical, decoy=False, tamper_real=False, rel_link=False, rel_path=False):
        def mut(d):
            real = os.path.join(d, "real")
            lex = os.path.join(d, "lexical")
            os.mkdir(real)
            os.mkdir(os.path.join(real, "child"))
            os.mkdir(lex)
            os.symlink(os.path.join("..", "real", "child") if rel_link else os.path.join(real, "child"),
                       os.path.join(lex, "link"))
            if decoy:
                shutil.copyfile(os.path.join(d, "manifest.json"), os.path.join(lex, "manifest.json"))
            os.rename(os.path.join(d, "manifest.json"), os.path.join(real, "manifest.json"))
            if in_lexical:
                shutil.copytree(os.path.join(d, "witnesses"), os.path.join(lex, "witnesses"))
            if in_real:
                os.rename(os.path.join(d, "witnesses"), os.path.join(real, "witnesses"))
                if tamper_real:
                    with open(os.path.join(real, P791), "wb") as fh:
                        fh.write(flip_digit(files[P791], len(files[P791]) - 2))
            else:
                shutil.rmtree(os.path.join(d, "witnesses"))
            top_dir = lex
            if rel_path:
                top_dir = os.path.relpath(os.path.realpath(lex), os.path.realpath(os.getcwd()))
            mp = os.path.join(top_dir, "link", "..", "manifest.json")
            # the fixture must really be the mismatch scenario
            if not os.path.samefile(mp, os.path.join(real, "manifest.json")):
                fail("HARNESS", "kernel does not resolve %r to real/manifest.json" % mp)
            if not os.path.samefile(os.path.dirname(os.path.abspath(mp)), lex):
                fail("HARNESS", "lexical parent of %r is not lexical/" % mp)
            if os.path.samefile(real, lex) or os.path.exists(os.path.join(real, "witnesses")) != in_real \
                    or os.path.exists(os.path.join(lex, "witnesses")) != in_lexical:
                fail("HARNESS", "split-directory fixture is not as intended")
            return mp
        return mut

    neg("link/../manifest.json: real/witnesses missing, valid witnesses only in lexical/", ("MISSING",),
        split_dirs(False, True))
    neg("link/../manifest.json: same, with a decoy manifest in lexical/", ("MISSING",),
        split_dirs(False, True, decoy=True))
    neg("link/../manifest.json: same, relative symlink", ("MISSING",),
        split_dirs(False, True, rel_link=True))
    neg("link/../manifest.json: same, relative manifest path", ("MISSING",),
        split_dirs(False, True, rel_path=True))
    neg("link/../manifest.json: tampered witness in real/, valid ones in lexical/", ("SHA",),
        split_dirs(True, True, tamper_real=True))
    pos("link/../manifest.json: witnesses beside the real manifest, none in lexical/", split_dirs(True, False))
    pos("link/../manifest.json: witnesses beside the real manifest, relative path and symlink",
        split_dirs(True, False, rel_link=True, rel_path=True))

    def m_dir_via_link(d):
        os.symlink(d, os.path.join(root, "alias%d" % counter[0]))
        return os.path.join(root, "alias%d" % counter[0], "manifest.json")
    pos("bundle reached through a symlinked parent directory", m_dir_via_link)

    neg("manifest path is a directory", ("NOT_REGULAR",), lambda d: d)
    neg("manifest path is the witnesses directory", ("NOT_REGULAR",), lambda d: os.path.join(d, "witnesses"))

    def m_mfifo(d):
        os.unlink(os.path.join(d, "manifest.json"))
        os.mkfifo(os.path.join(d, "manifest.json"))
    neg("manifest is a FIFO", ("NOT_REGULAR",), m_mfifo)

    neg("manifest missing", ("MISSING",), lambda d: os.path.join(d, "nope.json"))
    neg("manifest path with null byte", ("MISSING",), lambda d: os.path.join(d, "manifest.json\x00"))

    def m_mbig(d):
        save_raw(d, manifest_raw + b" " * (MAX_MANIFEST_BYTES + 1))
    neg("manifest oversized", ("SIZE",), m_mbig)
    neg("manifest padded with spaces to exactly MAX_MANIFEST_BYTES + 1", ("SIZE",),
        cmut(lambda b: b + b" " * (MAX_MANIFEST_BYTES + 1 - len(b)), size=MAX_MANIFEST_BYTES + 1))

    # ---- witness bytes
    neg("witness byte appended", ("SIZE",), wfile(P791, lambda b: b + b"\n"))
    neg("witness truncated to zero", ("SIZE",), wfile(P791, lambda b: b""))
    neg("witness last byte removed", ("SIZE",), wfile(P170, lambda b: b[:-1]))
    neg("witness one byte changed", ("SHA",), wfile(P791, lambda b: flip_digit(b, len(b) - 2)))
    neg("#112 witness one arc digit changed", ("SHA",), wfile(P112, lambda b: flip_digit(b, b.index(b"\n", b.index(b"\n") + 1) - 1)))
    neg("witness space to tab", ("SHA",), wfile(P170, lambda b: b.replace(b" ", b"\t", 1)))
    neg("witness LF to CR", ("SHA",), wfile(P170, lambda b: b[:-1] + b"\r"))
    neg("witness replaced by another of the catalog", ("SIZE", "SHA"), wfile(P791, lambda b: files[CATALOG[6][1]]))
    neg("two #112 witnesses exchanged", ("SIZE", "SHA"), lambda d: (wfile(P112, lambda b: files[CATALOG[1][1]])(d),
                                                                   wfile(CATALOG[1][1], lambda b: files[P112])(d)) and None)

    # ---- consistent tampering (witness changed AND manifest re-hashed): content checks must catch it
    i112 = check_112(files[P112], None)
    n, arcs, A, mis = i112["n"], i112["arcs"], i112["alpha"], i112["mis"]
    pk = picks_112(n, arcs, mis)
    tu, tv, tw = pk["tri"]
    tri = (tu, tw)
    drop = pk["spare"]
    rev = [a for a in arcs if a != drop][0]
    busy = pk["busy"]
    neg("re-hashed #112 with planted TT_3 (m preserved)", ("TT3",),
        rehash(P112, fmt112(n, sorted([a for a in arcs if a != drop] + [tri]), A, mis)))
    neg("re-hashed #112 with extra arc (m changes)", ("PARAM",), rehash(P112, fmt112(n, sorted(arcs + [tri]), A, mis)))
    neg("re-hashed #112 with 2-cycle (m preserved)", ("ARC_REVERSE",),
        rehash(P112, fmt112(n, sorted([a for a in arcs if a != drop] + [(rev[1], rev[0])]), A, mis)))
    neg("re-hashed #112 with invalid independent set", ("MIS_ADJ",),
        rehash(P112, fmt112(n, arcs, A, sorted([t for t in mis if t != pk["z"]] + [pk["x"]]))))
    neg("re-hashed #112 with non-independent vertex set", ("MIS_ADJ",),
        rehash(P112, fmt112(n, arcs, A, pk["nonind"])))
    neg("re-hashed #112 with a vertex isolated and padded arcs header", ("M_COUNT",),
        rehash(P112, fmt112(n, [a for a in arcs if busy not in a], A, mis, m=len(arcs))))
    neg("re-hashed #112 without independent-set line", ("MIS_LINE",),
        rehash(P112, fmt112(n, arcs, A, mis).rsplit(b"#", 1)[0]))
    big = b"1" + b"0" * 4999
    neg("re-hashed #112 with a 5000-digit arc vertex", ("INT_SIZE",),
        rehash(P112, files[P112].replace(b"\n# max_independent_set", b"\n%d %s\n# max_independent_set" % (n - 1, big), 1)))
    neg("re-hashed #791 with a 5000-digit element", ("INT_SIZE",), rehash(P791, files[P791][:-1] + b" " + big + b"\n"))
    neg("re-hashed #170 with a 5000-digit element", ("INT_SIZE",), rehash(P170, files[P170][:-1] + b" " + big + b"\n"))
    for P, prob in ((P791, "791"), (P170, "170")):
        info = check_basis(files[P], prob, None)
        xs = info["xs"]
        nn = info["n"]
        broken = None
        for i in range(1, len(xs) - 1):
            if xs[i] + 1 != xs[i + 1]:
                c = xs[:i] + [xs[i] + 1] + xs[i + 1:]
                if not oracle_basis(prob, nn, len(c), c):
                    broken = c
                    break
        if broken is None:
            S.problems.append("could not build a coverage-breaking mutation for %s" % P)
        else:
            neg("re-hashed #%s with a shifted element (coverage gap)" % prob, ("COVER",), rehash(P, fmt_basis(prob, nn, broken)))
        neg("re-hashed #%s with element dropped, header k kept" % prob, ("K_COUNT",),
            rehash(P, fmt_basis(prob, nn, xs[:3] + xs[4:], k=len(xs))))
        neg("re-hashed #%s with element dropped, header k lowered" % prob, ("PARAM",),
            rehash(P, fmt_basis(prob, nn, xs[:3] + xs[4:])))
        neg("re-hashed #%s with trailing garbage" % prob, ("LINES",), rehash(P, files[P] + b"junk\n"))
        neg("re-hashed #%s relabelled header" % prob, ("HEADER",),
            rehash(P, files[P].replace(b"problem=" + prob.encode(), b"problem=" + (b"170" if prob == "791" else b"791"))))
    i170 = check_basis(files[P170], "170", None)
    neg("re-hashed #170 without endpoint n, header k kept", ("K_COUNT",),
        rehash(P170, fmt_basis("170", i170["n"], i170["xs"][:-1], k=i170["k"])))
    neg("re-hashed #170 with endpoint n moved to n+1", ("RANGE",),
        rehash(P170, fmt_basis("170", i170["n"], i170["xs"][:-1] + [i170["n"] + 1])))


def run_suite(manifest_raw, loaded, log):
    S = Suite()
    controls_paths(S)
    controls_basis_synthetic(S)
    controls_112_synthetic(S)
    for prob, path, data, params in loaded:
        if prob == "112":
            controls_112_witness(S, data, params, heavy=True)
        else:
            controls_basis_witness(S, prob, data, params)
    root = tempfile.mkdtemp(prefix="verify_b_controls_")
    try:
        controls_fs(S, root, manifest_raw, loaded)
        bad = S.run()
    finally:
        shutil.rmtree(root, ignore_errors=True)
    for b in bad:
        log("  CONTROL FAILURE: " + b)
    return {"neg": len(S.neg), "neg_ok": S.neg_ok, "pos": len(S.pos), "pos_ok": S.pos_ok,
            "dups": S.dups, "harness": len(S.problems)}, bad


def count_asserts():
    with open(os.path.abspath(__file__), "rb") as fh:
        tree = ast.parse(fh.read())
    return sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))


def main(argv):
    t_start = time.perf_counter()

    def log(s):
        sys.stdout.write(s + "\n")

    if len(argv) > 2:
        log("usage: verify_b.py [manifest.json]")
        return 2
    manifest_path = argv[1] if len(argv) == 2 else "manifest.json"
    log("verify_b.py (Method B: bitmask + direct branching)  wave=%s  python=%s  optimize=%d" % (
        WAVE, sys.version.split()[0], sys.flags.optimize))
    log("[1] manifest and witnesses: %s" % manifest_path)
    try:
        manifest_raw, loaded = verify_manifest(manifest_path, log)
    except VerifyError as e:
        log("  FAIL %s" % e)
        log("RESULT: FAIL")
        return 1
    t_main = time.perf_counter() - t_start
    log("  all %d witnesses verified (%.3fs)" % (len(loaded), t_main))
    log("[2] built-in control suite")
    t0 = time.perf_counter()
    try:
        cnt, bad = run_suite(manifest_raw, loaded, log)
    except Exception as e:
        log("  FAIL control suite could not be built or run: %r" % (e,))
        log("RESULT: FAIL")
        return 1
    t_suite = time.perf_counter() - t0
    n_assert = count_asserts()
    ok = True
    if bad:
        ok = False
    n_neg, n_pos = cnt["neg"], cnt["pos"]
    if cnt["neg_ok"] != n_neg or cnt["pos_ok"] != n_pos or cnt["harness"] != 0:
        ok = False
    if n_neg < 220:
        log("  FAIL fewer than 220 negative controls")
        ok = False
    if n_pos < 30:
        log("  FAIL fewer than 30 positive controls")
        ok = False
    if n_assert != 0:
        log("  FAIL source contains assert statements")
        ok = False
    log("  negative controls: %d distinct registered, %d rejected with an expected error class, %d NOT" % (
        n_neg, cnt["neg_ok"], n_neg - cnt["neg_ok"]))
    log("  positive controls: %d distinct registered, %d accepted, %d NOT" % (
        n_pos, cnt["pos_ok"], n_pos - cnt["pos_ok"]))
    log("  duplicate candidate controls skipped (not counted): %d" % cnt["dups"])
    log("  control-suite construction problems: %d" % cnt["harness"])
    log("  control failures: %d  (%.3fs)" % (len(bad), t_suite))
    log("[3] ast.Assert count in verify_b.py: %d" % n_assert)
    log("runtime: %.3fs" % (time.perf_counter() - t_start))
    log("RESULT: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        code = main(sys.argv)
    except VerifyError as e:
        sys.stdout.write("FAIL %s\nRESULT: FAIL\n" % e)
        code = 1
    except Exception as e:
        sys.stdout.write("FAIL unexpected error: %r\nRESULT: FAIL\n" % (e,))
        code = 2
    sys.exit(code)
