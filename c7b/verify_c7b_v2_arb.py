#!/usr/bin/env python3
"""verify_c7b_v2_arb.py -- independent verifier for the Wave 36 C_7b witness (Pin2026-7b).

Shares no code with verify_c7b_v1.py. Uses python-flint arb balls at ctx.dps = 80 and
exact Python ints / Fractions elsewhere. Zero assert statements and zero float literals
(verified by AST self-check at startup), so python3 -O behaves identically.

Upstream Lean 4 analytic core: prajaybasu/gamma-measure
@ commit 8ffad0435afe6242861db27f26575a1fe916c532 (PALOMAR-2026-11-29-000123 v1):
DiskCell.valid, DiskCell.Margins, clipped_count_lower/upper, clipped_node_energy_upper,
strip_disk_lower, disk_centroid_uniform, separation_of_cell_margins_direct,
and concrete_conversion.

Negative controls rerun the named check. Each control must make its named check fail.
The unmutated witness must fail none of them.

Exit codes: 0 PASS, 1 REJECT or self-test failure.
Usage: python3 -O verify_c7b_v2_arb.py [witness_c7b.json]
"""

import ast
import copy
import json
import os
import sys
from collections import Counter
from fractions import Fraction
from math import isqrt

from flint import arb, ctx

ctx.dps = 80

# --------------------------------------------------------------------------
# Spec hooks (filled below, after the implementations). No float literals allowed.
# --------------------------------------------------------------------------
SPEC = {
    "diskcell_valid": None,  # f(w: dict, consts: dict) -> bool
    "lemma2": None,          # f(lat: dict) -> {"eta0","CL","BL","C1","C2"} -> arb
    "e0": None,              # f(t: arb, w: dict) -> arb   (rounding step at t)
    "pad": None,             # f(w: dict) -> arb
    "lam": None,             # f(w: dict) -> arb           (out_iv = lam * r_iv)
    "slack1": None,          # f(env: dict) -> arb
    "slack2": None,          # f(env: dict) -> arb
    "slack2_basu": None,     # f(env: dict) -> arb  (Basu-literal certificateNeighborSum)
}

MAX_DEPTH = 48
BOX_BUDGET = 400000
BRUTE_WINDOW = 100000

DEFAULT_WITNESS = {
    "constant": "C_7b",
    "version": "Pin2026-7b",
    "prior_record_bound": 381151996067599438053,
    "prior_record_reference": "Tir2026-7b-v2",
    "schedule": {
        "t_min": 55,
        "param_den": 1000,
        "Mc_num": 30874,
        "Wc_num": 37198,
        "bs_num": 1513934,
        "T_num": 9076,
        "rank_tenths": 18,
        "outer_tenths": 36,
        "slope_num": 12332956,
        "slope_den": 1000,
        "slope_offset": 3,
        "lattice_k0": 500,
    },
    "conversion": {
        "D": 39063941316,
        "K": 2437596421,
        "U": 2437620797,
        "c": 4,
        "m": 29298560650,
        "J": 380895342088234883453,
    },
    "t_partition": [
        55, 70, 95, 130, 190, 280, 420, 650, 1000, 1600, 2600, 4200, 7000,
        12000, 20000, 35000, 60000, 100000, 140000, 165000, 180000, 190000,
        194000, 196000, 197000, 197646,
    ],
}

SCHED_KEYS = (
    "t_min", "param_den", "Mc_num", "Wc_num", "bs_num", "T_num", "rank_tenths",
    "outer_tenths", "slope_num", "slope_den", "slope_offset", "lattice_k0",
)
CONV_KEYS = ("D", "K", "U", "c", "m", "J")
LEMMA2_KEYS = ("eta0", "CL", "BL", "C1", "C2")


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------
class Report:
    def __init__(self):
        self.items = []

    def add(self, cid, ok, detail=""):
        self.items.append((cid, ok, detail))
        return ok

    def get(self, cid):
        for c, ok, _ in self.items:
            if c == cid:
                return ok
        return "missing"

    def failed(self):
        return [c for c, ok, _ in self.items if ok is False]

    def unspecified(self):
        return [c for c, ok, _ in self.items if ok is None]

    def dump(self, indent="  "):
        for cid, ok, detail in self.items:
            tag = "PASS" if ok is True else ("FAIL" if ok is False else "UNSPECIFIED")
            print("%s[%-11s] %-28s %s" % (indent, tag, cid, detail))


# --------------------------------------------------------------------------
# arb helpers (no floats anywhere)
# --------------------------------------------------------------------------
def A(num, den=1):
    return arb(num) / arb(den)


def AF(fr):
    return arb(fr.numerator) / arb(fr.denominator)


def ball(lo, hi):
    """Arb ball enclosing [lo, hi] (lo, hi are arb; union also absorbs their radii)."""
    return lo.union(hi)


def fmt(x):
    try:
        return x.str(20)
    except Exception:
        return str(x)


def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


# --------------------------------------------------------------------------
# Self-check: no asserts, no float literals
# --------------------------------------------------------------------------
def ast_self_check():
    try:
        with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
            src = fh.read()
    except OSError as exc:
        print("[AST] cannot read own source: %s" % exc)
        return False
    tree = ast.parse(src)
    n_assert = 0
    n_float = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float += 1
    ok = (n_assert == 0 and n_float == 0)
    print("[AST] ast.Assert count = %d, float/complex literal count = %d -> %s"
          % (n_assert, n_float, "PASS" if ok else "FAIL"))
    return ok


# --------------------------------------------------------------------------
# Witness loading / shape
# --------------------------------------------------------------------------
def _no_float(s):
    raise ValueError("non-integer numeric literal in witness JSON: %s" % s)


def load_witness(argv):
    if len(argv) > 1:
        with open(argv[1], "r", encoding="utf-8") as fh:
            w = json.load(fh, parse_float=_no_float, parse_constant=_no_float)
        print("[witness] loaded from %s" % argv[1])
        return w
    print("[witness] using embedded copy")
    return copy.deepcopy(DEFAULT_WITNESS)


def check_shape(w, rep):
    bad = []
    if not isinstance(w, dict):
        bad.append("witness is not an object")
    else:
        s = w.get("schedule")
        cv = w.get("conversion")
        tp = w.get("t_partition")
        if not isinstance(s, dict):
            bad.append("schedule missing")
        else:
            for k in SCHED_KEYS:
                if not is_int(s.get(k)):
                    bad.append("schedule.%s not int" % k)
        if not isinstance(cv, dict):
            bad.append("conversion missing")
        else:
            for k in CONV_KEYS:
                if not is_int(cv.get(k)):
                    bad.append("conversion.%s not int" % k)
        if not is_int(w.get("prior_record_bound")):
            bad.append("prior_record_bound not int")
        if not (isinstance(tp, list) and len(tp) >= 2 and all(is_int(v) for v in tp)):
            bad.append("t_partition must be a list of >= 2 ints")
        if not bad:
            if s["t_min"] < 1:
                bad.append("t_min < 1")
            if s["param_den"] < 1 or s["slope_den"] < 1:
                bad.append("non-positive denominator")
            if s["slope_offset"] < 0:
                bad.append("slope_offset < 0")
            if s["lattice_k0"] < 2:
                bad.append("lattice_k0 < 2")
            if cv["D"] < 2:
                bad.append("D < 2")
    return rep.add("W.shape", not bad, "; ".join(bad) if bad else "all fields present, integer-valued")


# --------------------------------------------------------------------------
# Layer 1: unit-step schedule, degree-to-slope domination, K domination
# --------------------------------------------------------------------------
def t_of(d, t_min):
    return max(t_min, isqrt(d - 1) + 1)


def layer1(w, rep, brute=True):
    s, cv = w["schedule"], w["conversion"]
    t_min, D, K = s["t_min"], cv["D"], cv["K"]
    sn, sd, off = s["slope_num"], s["slope_den"], s["slope_offset"]

    t_D = t_of(D, t_min)
    cap = max(t_min * t_min * t_min, t_D + off)  # exact slope_scale_cap for unit-step t(d)^3 <= cap * d
    rep.add("L1.params", True,
            "t_D=t(D)=%d  isqrt(D)=%d  slope_scale_cap=t_D+offset=%d" % (t_D, isqrt(D), cap))

    # Exact block-wise domination t(d)^3 <= cap*d for all 1 <= d <= D.
    #   d <= t_min^2           : t = t_min, worst case d = 1.
    #   d in [s^2+1, (s+1)^2]  : t = s+1 for s >= t_min, worst case d = s^2+1 (<= D).
    ok = True
    first_bad = None
    tight_val = cap * 1 - t_min ** 3
    tight_d = 1
    if t_min ** 3 > cap:
        ok = False
        first_bad = 1
    s_hi = isqrt(D - 1)
    if ok:
        for sq in range(t_min, s_hi + 1):
            t = sq + 1
            d = sq * sq + 1
            gap = cap * d - t * t * t
            if gap < tight_val:
                tight_val, tight_d = gap, d
            if gap < 0:
                ok = False
                first_bad = d
                break
    if ok:
        detail = "all d in [1,%d] (blocks up to s=%d); min cap*d - t^3 = %d at d=%d" % (
            D, s_hi, tight_val, tight_d)
    else:
        detail = "violated at d=%d (t=%d, cap*d=%d)" % (
            first_bad, t_of(first_bad, t_min), cap * first_bad)
    rep.add("L1.domination", ok, detail)

    if brute:
        bad = None
        ranges = (range(1, min(D, BRUTE_WINDOW) + 1),
                  range(max(1, D - BRUTE_WINDOW + 1), D + 1))
        for rg in ranges:
            for d in rg:
                t = t_of(d, t_min)
                if t * t * t > cap * d:
                    bad = d
                    break
            if bad is not None:
                break
        rep.add("L1.domination_brute", bad is None,
                "direct scan of first/last %d degrees%s" % (
                    BRUTE_WINDOW, "" if bad is None else ", violated at d=%d" % bad))

    k1 = (sn * t_min ** 3 + sd - 1) // sd
    rep.add("L1.K_dom_d1", k1 <= K, "ceil(slope_num*t_min^3/slope_den)=%d <= K=%d" % (k1, K))
    lhs = 2 * (K * sd - sn * cap)
    rep.add("L1.K_dom_d2", lhs >= sd - 1,
            "2*(K*slope_den - slope_num*cap)=%d >= slope_den-1=%d" % (lhs, sd - 1))
    return {"t_D": t_D, "cap": cap}


# --------------------------------------------------------------------------
# Layer 2: exact Gauss-circle prefix + arb lattice sums
# --------------------------------------------------------------------------
def lattice_prefix_box(n_pts):
    """Smallest n_pts norms of Z^2 minus {0}, by brute force on a disc known to be complete."""
    R = 2
    while True:
        R2 = R * R
        norms = []
        for x in range(-R, R + 1):
            for y in range(-R, R + 1):
                n = x * x + y * y
                if 0 < n <= R2:
                    norms.append(n)
        if len(norms) >= n_pts:
            norms.sort()
            return norms[:n_pts], R
        R *= 2


def r2(n):
    """r_2(n) = 4*(d_1(n) - d_3(n)), the independent divisor-sum route."""
    c1 = 0
    c3 = 0
    for dv in range(1, isqrt(n) + 1):
        if n % dv == 0:
            for e in {dv, n // dv}:
                if e % 4 == 1:
                    c1 += 1
                elif e % 4 == 3:
                    c3 += 1
    return 4 * (c1 - c3)


def lattice_prefix_r2(n_pts):
    out = []
    n = 0
    while len(out) < n_pts:
        n += 1
        k = r2(n)
        out.extend([n] * min(k, n_pts - len(out)))
    return out


def layer2(w, rep):
    k0 = w["schedule"]["lattice_k0"]
    n_pts = k0 - 1
    box, R = lattice_prefix_box(n_pts)
    via_r2 = lattice_prefix_r2(n_pts)
    boundary = box[-1]
    in_shell = box.count(boundary)
    full_shell = r2(boundary)
    rep.add("L2.enum_crosscheck", box == via_r2,
            "%d points; box radius %d vs r_2 shells agree; boundary norm %d (%d of %d shell points taken)"
            % (n_pts, R, boundary, in_shell, full_shell))

    shells = sorted(Counter(box).items())
    Lp = arb(0)
    S1p = arb(0)
    S2p = arb(0)
    for n, mult in shells:
        an = arb(n)
        Lp += arb(mult) * an.log()
        S1p += arb(mult) / an.sqrt()
        S2p += arb(mult) / an
    Lp = Lp * A(1, 2)

    prod = 1
    for n in box:
        prod *= n
    Lp_alt = arb(prod).log() * A(1, 2)
    S1p_alt = arb(0)
    for n in box:
        S1p_alt += (-(arb(n).log()) * A(1, 2)).exp()
    S2_exact = sum((Fraction(1, n) for n in box), Fraction(0))
    S2p_alt = AF(S2_exact)

    tol = arb(1) / arb(10) ** 60
    rep.add("L2.Lp_crosscheck", abs(Lp - Lp_alt).upper() < tol, "Lp = %s" % fmt(Lp))
    rep.add("L2.S1p_crosscheck", abs(S1p - S1p_alt).upper() < tol, "S1p = %s" % fmt(S1p))
    rep.add("L2.S2p_crosscheck", abs(S2p - S2p_alt).upper() < tol, "S2p = %s" % fmt(S2p))

    lat = {"k0": k0, "n_pts": n_pts, "norms": tuple(box), "boundary_norm": boundary,
           "Lp": Lp, "S1p": S1p, "S2p": S2p}

    if SPEC["lemma2"] is None:
        rep.add("L2.lemma2", None, "eta0, CL, BL, C1, C2: formulas not specified")
        return lat, None
    try:
        consts = SPEC["lemma2"](lat)
    except Exception as exc:
        rep.add("L2.lemma2", False, "lemma2 hook raised: %r" % (exc,))
        return lat, None
    big = arb(10) ** 100
    bad = []
    for k in LEMMA2_KEYS:
        v = consts.get(k) if isinstance(consts, dict) else None
        if not isinstance(v, arb) or not (abs(v).upper() < big):
            bad.append(k)
    if bad:
        rep.add("L2.lemma2", False, "missing/non-finite: %s" % ", ".join(bad))
        return lat, None
    rep.add("L2.lemma2", True, "  ".join("%s=%s" % (k, fmt(consts[k])) for k in LEMMA2_KEYS))
    return lat, consts


def diskcell_valid(w, consts, rep):
    if SPEC["diskcell_valid"] is None:
        rep.add("L1.DiskCell.valid", None, "predicate not specified")
        return
    if consts is None:
        rep.add("L1.DiskCell.valid", None, "needs Lemma 2 constants")
        return
    try:
        ok = SPEC["diskcell_valid"](w, consts)
    except Exception as exc:
        rep.add("L1.DiskCell.valid", False, "hook raised: %r" % (exc,))
        return
    rep.add("L1.DiskCell.valid", ok is True, "hook returned %r" % (ok,))


# --------------------------------------------------------------------------
# Layer 3: partition coverage + rigorous margins on every subinterval
# --------------------------------------------------------------------------
def layer3_structure(w, t_D, rep):
    tp = w["t_partition"]
    t_min = w["schedule"]["t_min"]
    inc = all(tp[i] < tp[i + 1] for i in range(len(tp) - 1))
    rep.add("L3.partition_increasing", inc, "%d breakpoints, %d subintervals" % (len(tp), len(tp) - 1))
    cov = tp[0] <= t_min and tp[-1] >= t_D
    rep.add("L3.coverage", cov, "[%d,%d] must cover [t_min,t_D]=[%d,%d]" % (tp[0], tp[-1], t_min, t_D))


def build_env(a, b, w, consts, t_D, cap):
    s = w["schedule"]
    den = s["param_den"]
    t = ball(AF(a), AF(b))
    Mc = A(s["Mc_num"], den)
    Wc = A(s["Wc_num"], den)
    bs = A(s["bs_num"], den)
    T = A(s["T_num"], den)
    e0 = SPEC["e0"](t, w)
    pad = SPEC["pad"](w)
    lam = SPEC["lam"](w)
    half = A(1, 2)
    W2 = Wc * half
    M2 = Mc * half
    r_iv = ball(W2 + half / AF(b), W2 + e0 * A(3, 2))
    return {
        "t": t, "t_lo": a, "t_hi": b, "t_D": t_D, "slope_scale_cap": cap,
        "Mc": Mc, "Wc": Wc, "bs": bs, "T": T,
        "rank": A(s["rank_tenths"], 10), "outer": A(s["outer_tenths"], 10),
        "slope": A(s["slope_num"], s["slope_den"]),
        "e0": e0, "pad": pad, "lam": lam,
        "ri": W2 - (half + pad) * e0,
        "ro": W2 + (A(51, 100) + pad) * e0,
        "hi": M2 - e0,
        "ho": M2 + half * e0,
        "T_iv": ball(T - e0, T),
        "bs_iv": ball(bs - e0, bs),
        "M_norm_iv": ball(Mc - e0, Mc + e0),
        "rad_iv": ball(W2 - e0 * half, W2 + e0 * half),
        "r_iv": r_iv,
        "out_iv": lam * r_iv,
        "consts": consts,
        "pi": arb.pi(),
    }


def layer3_margins(w, consts, t_D, cap, rep):
    missing = [k for k in ("e0", "pad", "lam", "slack1", "slack2", "slack2_basu") if SPEC[k] is None]
    if consts is None:
        missing.append("Lemma 2 constants")
    if missing:
        rep.add("L3.margins", None, "not specified: " + ", ".join(missing))
        return
    tp = w["t_partition"]
    lo_end = Fraction(w["schedule"]["t_min"])
    hi_end = Fraction(t_D)
    budget = BOX_BUDGET
    nboxes = 0
    min1 = None
    min2 = None
    min2_basu = None
    for i in range(len(tp) - 1):
        a0 = max(Fraction(tp[i]), lo_end)
        b0 = min(Fraction(tp[i + 1]), hi_end)
        if a0 > b0:
            continue
        stack = [(a0, b0, 0)]
        while stack:
            a, b, dep = stack.pop()
            budget -= 1
            if budget < 0:
                rep.add("L3.margins", False, "box budget exhausted near [%s,%s]" % (a, b))
                return
            try:
                env = build_env(a, b, w, consts, t_D, cap)
                s1 = SPEC["slack1"](env)
                s2 = SPEC["slack2"](env)
                s2b = SPEC["slack2_basu"](env)
            except Exception as exc:
                rep.add("L3.margins", False, "hook raised on [%s,%s]: %r" % (a, b, exc))
                return
            if not (isinstance(s1, arb) and isinstance(s2, arb) and isinstance(s2b, arb)):
                rep.add("L3.margins", False, "slack hooks must return arb")
                return
            if s1.lower() > 0 and s2.lower() > 0 and s2b.lower() > 0:
                nboxes += 1
                if min1 is None or s1.lower() < min1:
                    min1 = s1.lower()
                if min2 is None or s2.lower() < min2:
                    min2 = s2.lower()
                if min2_basu is None or s2b.lower() < min2_basu:
                    min2_basu = s2b.lower()
                continue
            if s1.upper() <= 0 or s2.upper() <= 0 or s2b.upper() <= 0:
                rep.add("L3.margins", False, "slack certainly <= 0 on [%s,%s]: slack1=%s slack2=%s slack2_basu=%s"
                        % (a, b, fmt(s1), fmt(s2), fmt(s2b)))
                return
            if dep >= MAX_DEPTH:
                rep.add("L3.margins", False, "undecided at max depth on [%s,%s]" % (a, b))
                return
            mid = (a + b) / 2
            stack.append((mid, b, dep + 1))
            stack.append((a, mid, dep + 1))
    rep.add("L3.margins", nboxes > 0,
            "%d certified boxes; min lower(slack1)=%s, min lower(slack2)=%s, min lower(slack2_basu)=%s"
            % (nboxes, fmt(min1) if min1 is not None else "-",
               fmt(min2) if min2 is not None else "-",
               fmt(min2_basu) if min2_basu is not None else "-"))


# --------------------------------------------------------------------------
# Layer 4: exact concrete conversion
# --------------------------------------------------------------------------
def layer4(w, rep):
    cv = w["conversion"]
    D, K, U, c, m, J = (cv[k] for k in CONV_KEYS)
    P = w["prior_record_bound"]
    rep.add("L4.D_cap", D + 1 <= 2 ** 40, "D+1=%d <= 2^40" % (D + 1))
    rep.add("L4.c_exact", c == 4, "c=%d == 4 (quarter-gamma square chart)" % c)
    rep.add("L4.m_min", m >= 10 ** 9, "m=%d >= 10^9" % m)
    rep.add("L4.K_range", 0 <= K <= U, "0 <= K=%d <= U=%d" % (K, U))
    lhs = 10 * K + 100
    rhs = (U - K) * 10 ** 6
    rep.add("L4.KU_gap", lhs <= rhs, "10K+100=%d <= (U-K)*10^6=%d" % (lhs, rhs))
    Jc = U * D + c * K * m + 1
    rep.add("L4.J_identity", J == Jc, "U*D + c*K*m + 1 = %d" % Jc)
    rep.add("L4.625J", 625 * J < 208 * D * m, "208*D*m - 625*J = %d" % (208 * D * m - 625 * J))
    rep.add("L4.record", J < P, "J=%d < prior=%d (gap %d)" % (J, P, P - J))


# --------------------------------------------------------------------------
# Spec hook implementations (DiskCell.Margins, Lemma 2, geometry constants).
# Source: prajaybasu/gamma-measure PALOMAR-2026-11-29-000123 v1.
# All constants built from arb(int)/arb(int) or arb.pi() -- no float literals.
# --------------------------------------------------------------------------
def _require(cond, msg):
    if not cond:
        raise ValueError(msg)


def _clip_area_moment(R, h):
    u = (h / R).asin()
    two_u = u * 2
    four_u = u * 4
    area = R ** 2 * (two_u + two_u.sin())
    moment = R ** 4 * (u + two_u.sin() / 3 - four_u.sin() / 12)
    return area, moment


def _imax(a_, b_):
    """Rigorous interval max of two arb balls: [max(lo), max(hi)]."""
    alo, ahi = a_.lower(), a_.upper()
    blo, bhi = b_.lower(), b_.upper()
    lo = blo if blo > alo else alo
    hi = bhi if bhi > ahi else ahi
    return ball(lo, hi)


def _e0(t, w):
    # Rounding step at the left endpoint: e0 = 1 / t_lo.
    return arb(1) / t.lower()


def _pad(w):
    # pad = sqrt(2)/2.
    return arb(2).sqrt() / 2


def _lam(w):
    # lam = outer_tenths / 10.
    return A(w["schedule"]["outer_tenths"], 10)


def _basu_primL(u, c_basu):
    v = u.log()
    return u * u * (v / 2 - A(1, 4)) + c_basu * u * (v - 1)


def _lemma2(lat):
    k0 = lat["k0"]
    Lp = lat["Lp"]
    pi = arb.pi()
    eta0 = (pi / arb(2 * (k0 + 1))).sqrt()
    one_minus = 1 - eta0
    CL = (2 * pi).sqrt() / one_minus
    BL = (arb(k0) * (arb(k0).log() - 1) - arb(k0 - 1) * pi.log()) / 2 - Lp
    C1 = 2 * pi.sqrt() / one_minus
    C2 = pi / one_minus ** 2
    # Basu-literal certificateNeighborSum constants (GammaNeighborSums.lean:137-146):
    # exact 196 short vectors (norm^2 <= 64), radius-8 cutoff, correction c_basu = 9/10.
    short = [n for n in lat["norms"] if n <= 64]
    _require(len(short) == 196, "expected 196 short lattice vectors with norm^2 <= 64")
    s_shells = sorted(Counter(short).items())
    b_Lp = arb(0)
    b_S1p = arb(0)
    b_S2p = arb(0)
    for n, mult in s_shells:
        an = arb(n)
        b_Lp += arb(mult) * an.log()
        b_S1p += arb(mult) / an.sqrt()
        b_S2p += arb(mult) / an
    b_Lp = b_Lp * A(1, 2)
    c_basu = A(9, 10)
    mid = pi * (arb(8) + c_basu) ** 2 - 1
    b_baseL = b_Lp + (mid - 196) * arb(8).log()
    b_F8 = _basu_primL(arb(8), c_basu)
    b_base1 = b_S1p + (mid - 196) / 8
    b_base2 = b_S2p + (mid - 196) / 64
    b_p1 = arb(8) + c_basu * arb(8).log()
    b_p2 = arb(8).log() - c_basu / 8
    return {"eta0": eta0, "CL": CL, "BL": BL, "C1": C1, "C2": C2,
            "S1p": lat["S1p"], "S2p": lat["S2p"],
            "b_c": c_basu, "b_baseL": b_baseL, "b_F8": b_F8,
            "b_base1": b_base1, "b_base2": b_base2, "b_p1": b_p1, "b_p2": b_p2}


def _diskcell_valid(w, consts):
    s = w["schedule"]
    c = w["conversion"]
    q_den = s["param_den"]
    t_min = s["t_min"]
    t_D = isqrt(c["D"] - 1) + 1
    k0 = s["lattice_k0"]
    if not (s["rank_tenths"] > 10 and s["outer_tenths"] > 10):
        return False
    if not all(s[k] > 0 for k in ("Mc_num", "Wc_num", "bs_num", "T_num")):
        return False
    if not (s["Mc_num"] <= s["Wc_num"] and s["Mc_num"] < s["bs_num"]):
        return False
    rows_min = 2 * ((s["Mc_num"] * t_min) // (2 * q_den)) + 1
    width_min = 2 * ((s["Wc_num"] * t_min) // (2 * q_den)) + 1
    width_max = 2 * ((s["Wc_num"] * t_D) // (2 * q_den)) + 1
    b_min = (s["bs_num"] * t_min) // q_den
    if not (3 <= rows_min <= width_min and width_max <= 200000000):
        return False
    if not (rows_min <= b_min and 1 + rows_min * rows_min <= width_min * width_min):
        return False
    if not (rows_min >= max(401, k0 + 1)):
        return False
    if not (t_min * t_min * t_min <= t_D + s["slope_offset"]):
        return False
    eta0 = consts["eta0"]
    if not (eta0.lower() > 0 and (1 - eta0).lower() > 0):
        return False
    if not (consts["CL"].lower() > 0 and consts["C1"].lower() > 0 and consts["C2"].lower() > 0):
        return False
    return True


def _compute_margins(env):
    pi = env["pi"]
    t_iv = env["t"]
    e = arb(1) / t_iv
    e2 = e * e

    Mc = env["Mc"]; Wc = env["Wc"]; bs = env["bs"]; T = env["T"]
    rL = env["rank"]; lam = env["lam"]
    q = arb(1) / (rL - 1)
    one_plus_q = 1 + q

    lx = A(5, 4).log()
    ln3 = arb(3).log()
    ln4 = arb(4).log()
    ln8 = arb(8).log()
    ln64 = arb(64).log()
    ln87 = A(8, 7).log()
    rs_const = A(103883, 100000)
    million = arb(1000000)
    d_iv = ball(arb(0), arb(1))
    m1_iv = arb(0)
    omega_iv = ball(arb(2), arb(6))
    slope_iv = env["slope"]

    # --- clipped-disk geometry + preconditions ---
    ri = env["ri"]; ro = env["ro"]; hi = env["hi"]; ho = env["ho"]
    _require(ri.lower() > 0, "0 < ri.lo violated")
    _require(ro.lower() > 0, "0 < ro.lo violated")
    _require(not (hi.lower() < 0), "0 <= hi.lo violated")
    _require(hi.upper() < ri.lower(), "hi.hi < ri.lo violated")
    _require(ho.upper() < ro.lower(), "ho.hi < ro.lo violated")
    ai, _mi = _clip_area_moment(ri, hi)
    ao, mo = _clip_area_moment(ro, ho)
    _require(ai.lower() > 0, "ai.lo > 0 violated")
    N_iv = ball(ai.lower(), ao.upper())
    m2_iv = ball(arb(0), (mo / ai).upper())

    T_iv = env["T_iv"]
    bs_iv = env["bs_iv"]
    M_norm_iv = env["M_norm_iv"]
    T_million_iv = T_iv * million
    x_iv = T_million_iv * t_iv
    b_iv = bs_iv * t_iv
    K_iv = M_norm_iv * t_iv + 4

    A_iv = rL * M_norm_iv / (bs_iv + e) + arb(1) / x_iv
    Z_iv = (4 * A_iv * bs_iv + 3 * bs_iv / x_iv) / M_norm_iv + arb(1) / x_iv

    rho_iv = ln4 + A_iv * lx + bs_iv * (4 * K_iv).log() / T_million_iv
    col_iv = A_iv * lx + bs_iv / T_iv + bs_iv * (3 * K_iv).log() / T_million_iv
    ell_iv = ln4 + rs_const * (1 + b_iv.log())

    cost_iv = (
        d_iv * (one_plus_q * col_iv + (Z_iv + q) * ell_iv)
        + q * rho_iv * e2
        + one_plus_q * (d_iv + e2) * ((A_iv * x_iv + 1) * (b_iv + 1)).log() / (2 * x_iv)
        + ln3 * e2 / x_iv
    )

    rad_iv = env["rad_iv"]
    r_iv = env["r_iv"]
    out_iv = env["out_iv"]

    def sigma(w_):
        return ln8 * e2 + pi * (w_ + e / omega_iv) ** 2 / 2

    cf_iv = 2 * A_iv + bs_iv / T_million_iv
    growth_iv = (
        cf_iv * sigma(out_iv)
        + A_iv * ln3 * e2
        + (bs_iv / T_million_iv) * (1 + 2 * omega_iv * t_iv * out_iv).log() * e2
    )
    common_iv = (
        cf_iv * sigma(r_iv)
        + A_iv * lx * e2
        + (ln87 + b_iv.log()) * e2 / x_iv
        + (bs_iv / T_million_iv) * (4 * K_iv).log() * e2
    )

    def V(w_):
        return w_ ** 2 + m2_iv + 2 * w_ * m1_iv

    vs_iv = arb(1) / (lam ** 2 * r_iv)
    denom_vs = 1 - vs_iv * rad_iv
    _require(denom_vs.lower() > 0, "denom_vs.lo > 0 violated")
    gain_iv = N_iv * (
        (out_iv / V(r_iv).sqrt()).log()
        - vs_iv * m1_iv
        - vs_iv ** 2 * m2_iv / (2 * denom_vs)
    )

    n_iv = N_iv - e2
    _require(n_iv.lower() > 0, "n_iv.lo > 0 violated")
    sqrt_N_e_iv = N_iv.sqrt() * e

    consts = env["consts"]
    CL = consts["CL"]; BL = consts["BL"]; C1 = consts["C1"]; C2 = consts["C2"]
    S1p = consts["S1p"]; S2p = consts["S2p"]

    def X(w_):
        return (
            n_iv * (((1 + e2 / n_iv) * pi * V(w_) / n_iv).log() / 2 + A(1, 2))
            + CL * sqrt_N_e_iv
            + e2 * (BL + (omega_iv * (w_ + rad_iv) * t_iv).log())
        )

    s1_norm_iv = (S1p * e2 + C1 * sqrt_N_e_iv) / 2
    s2_norm_iv = (S2p * e2 + C2 * (N_iv * t_iv ** 2).log() * e2) / 4

    hermite_iv = (
        _imax(X(r_iv), X(out_iv) - gain_iv)
        + s1_norm_iv + s2_norm_iv
        + (2 * N_iv * t_iv ** 2 * x_iv ** 2).log() * e2 / x_iv
    )
    err_iv = _imax(hermite_iv + ln64 * e2, Z_iv * ln64 * e2) + common_iv

    slack1_iv = gain_iv - cost_iv - growth_iv
    slack2_iv = slope_iv - (T_iv + e / million) * (cost_iv + err_iv)

    # Basu-literal unchanged certificateNeighborSum separation slack:
    # Monotone in N: d/dN [(N-1)/2 log(t^2 V) - L_basu(N)] = log(sqrt(V)/u_scaled) > 0,
    # and S1_basu, S2_basu increase in N, so evaluating at N_hi = N_iv.upper() is rigorous.
    # Algebraically cancel log(t) via 2*pi*primL(u,c) = (N - pi*c^2)*log(u) - pi/2*u^2 - 2*pi*c*u.
    N_hi = N_iv.upper()
    n_hi = N_hi - e2
    c_b = consts["b_c"]
    u_scaled = (N_hi / pi).sqrt() - c_b * e
    u_basu = u_scaled * t_iv
    _require(u_basu.lower() > 8, "Basu tail u(N) > 8 violated")
    S1_basu = consts["b_base1"] + 2 * pi * (u_basu + c_b * u_basu.log() - consts["b_p1"])
    S2_basu = consts["b_base2"] + 2 * pi * (u_basu.log() - c_b / u_basu - consts["b_p2"])
    basu_const_term = (consts["b_baseL"] - 2 * pi * consts["b_F8"]) * e2
    basu_tail_core = (
        -(N_hi - pi * c_b ** 2 * e2) * u_scaled.log()
        + (pi * c_b ** 2 - 1) * e2 * t_iv.log()
        + pi * u_scaled ** 2 / 2
        + 2 * pi * c_b * e * u_scaled
        - basu_const_term
    )

    def X_basu(w_):
        Vw = V(w_)
        _require(Vw.sqrt().lower() > u_scaled.upper(), "Basu X monotonicity violated")
        return (
            n_hi * ((1 + e2 / n_hi).log() + Vw.log()) / 2
            + basu_tail_core
            + (omega_iv * (w_ + rad_iv) * t_iv).log() * e2
        )

    N_cell_hi = N_hi * t_iv ** 2
    hermite_basu_iv = (
        _imax(X_basu(r_iv), X_basu(out_iv) - gain_iv)
        + (S1_basu * e2) / 2
        + (S2_basu * e2) / 4
        + (2 * N_cell_hi * x_iv ** 2).log() * e2 / x_iv
    )
    err_basu_iv = _imax(hermite_basu_iv + ln64 * e2, Z_iv * ln64 * e2) + common_iv
    slack2_basu_iv = slope_iv - (T_iv + e / million) * (cost_iv + err_basu_iv)

    return slack1_iv, slack2_iv, slack2_basu_iv


def _ensure_slacks(env):
    cached = env.get("_slacks")
    if cached is None:
        cached = _compute_margins(env)
        env["_slacks"] = cached
    return cached


SPEC["diskcell_valid"] = _diskcell_valid
SPEC["lemma2"] = _lemma2
SPEC["e0"] = _e0
SPEC["pad"] = _pad
SPEC["lam"] = _lam
SPEC["slack1"] = lambda env: _ensure_slacks(env)[0]
SPEC["slack2"] = lambda env: _ensure_slacks(env)[1]
SPEC["slack2_basu"] = lambda env: _ensure_slacks(env)[2]


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------
def run_checks(w, full=True):
    rep = Report()
    if not check_shape(w, rep):
        return rep
    info = layer1(w, rep, brute=True)
    consts = None
    if full:
        _lat, consts = layer2(w, rep)
        diskcell_valid(w, consts, rep)
    layer3_structure(w, info["t_D"], rep)
    if full:
        layer3_margins(w, consts, info["t_D"], info["cap"], rep)
    layer4(w, rep)
    return rep


def _recompute_J(w):
    cv = w["conversion"]
    cv["J"] = cv["U"] * cv["D"] + cv["c"] * cv["K"] * cv["m"] + 1


def _m_offset(w):
    w["schedule"]["slope_offset"] = 2


def _m_K(w):
    w["conversion"]["K"] -= 1


def _m_slope(w):
    w["schedule"]["slope_num"] += 1


def _m_J(w):
    w["conversion"]["J"] += 1


def _m_U_gap(w):
    w["conversion"]["U"] -= 1
    _recompute_J(w)


def _m_U_lt_K(w):
    w["conversion"]["U"] = w["conversion"]["K"] - 1
    _recompute_J(w)


def _m_m(w):
    w["conversion"]["m"] -= 1
    _recompute_J(w)


def _m_prior(w):
    w["prior_record_bound"] = w["conversion"]["J"]


def _m_cover(w):
    w["t_partition"][-1] -= 1


def _m_swap(w):
    tp = w["t_partition"]
    tp[8], tp[9] = tp[9], tp[8]


def _m_slack1(w):
    # Inflate rank: rL (hence A, Z, cost, cf, growth) blows up while gain is fixed,
    # driving slack1 = gain - cost - growth certainly below 0.
    w["schedule"]["rank_tenths"] = 1000


def _m_slack2(w):
    # Collapse the slope budget: slope_iv -> ~1/1000, far below (T+..)*(cost+err),
    # so slack2 is certainly below 0 (Layer 1 K-checks still pass).
    w["schedule"]["slope_num"] = 1


def _m_c3(w):
    # Red-team control: mutate c=4 -> 3 with adjusted m, J (invalid for square chart).
    w["conversion"]["c"] = 3
    w["conversion"]["m"] = 16741958327
    _recompute_J(w)


CONTROLS = (
    ("slope_offset 3 -> 2 (cap too small)", _m_offset, "L1.domination", False),
    ("K -> K - 1", _m_K, "L1.K_dom_d2", False),
    ("slope_num -> slope_num + 1", _m_slope, "L1.K_dom_d2", False),
    ("J -> J + 1", _m_J, "L4.J_identity", False),
    ("U -> U - 1, J recomputed", _m_U_gap, "L4.KU_gap", False),
    ("U -> K - 1, J recomputed", _m_U_lt_K, "L4.K_range", False),
    ("m -> m - 1, J recomputed", _m_m, "L4.625J", False),
    ("c -> 3, m adjusted, J recomputed", _m_c3, "L4.c_exact", False),
    ("prior_record_bound -> J", _m_prior, "L4.record", False),
    ("t_partition end -> end - 1", _m_cover, "L3.coverage", False),
    ("t_partition entries 8/9 swapped", _m_swap, "L3.partition_increasing", False),
    ("rank_tenths -> 1000 (slack1 collapses)", _m_slack1, "L3.margins", True),
    ("slope_num -> 1 (slack2 collapses)", _m_slack2, "L3.margins", True),
)


def run_controls(base):
    print("\n[controls] baseline (implemented checks only)")
    b = run_checks(copy.deepcopy(base), full=False)
    if b.failed():
        print("  baseline already fails %s: controls are not meaningful" % b.failed())
        return False
    print("  baseline: no implemented check fails")
    names = set()
    all_ok = True
    for name, mut, expect, full in CONTROLS:
        names.add(name)
        w = copy.deepcopy(base)
        mut(w)
        rep = run_checks(w, full=full)
        rejected = rep.get(expect) is False
        all_ok = all_ok and rejected
        print("  [%s] %-42s expect %-24s failed: %s"
              % ("REJECTED" if rejected else "ACCEPTED!", name, expect, ", ".join(rep.failed()) or "none"))
    distinct = len(names) == 13 and len(CONTROLS) == 13
    if not distinct:
        print("  control set is not 13 distinct mutations")
    return all_ok and distinct


def main(argv):
    print("verify_c7b_v2_arb.py  (python-flint arb, ctx.dps=%d)" % ctx.dps)
    ast_ok = ast_self_check()
    w = load_witness(argv)
    print("\n[verification] %s %s" % (w.get("constant"), w.get("version")))
    rep = run_checks(w, full=True)
    rep.dump()
    ctl_ok = run_controls(w)

    failed = rep.failed()
    unspec = rep.unspecified()
    print("")
    if not ast_ok or not ctl_ok or failed or unspec:
        if not ast_ok:
            print("VERDICT: REJECT (AST self-check failed)")
        elif not ctl_ok:
            print("VERDICT: REJECT (negative-control self-test failed)")
        elif failed:
            print("VERDICT: REJECT (failed: %s)" % ", ".join(failed))
        else:
            print("VERDICT: REJECT (unresolved checks: %s)" % ", ".join(unspec))
        return 1
    print("VERDICT: PASS (all 4 layers certified, 13/13 negative controls rejected)")
    return 0


if __name__ == "__main__":
    try:
        code = main(sys.argv)
    except Exception as exc:
        print("VERDICT: REJECT (unexpected error: %r)" % (exc,))
        code = 1
    sys.exit(code)
