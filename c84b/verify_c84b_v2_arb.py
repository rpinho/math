#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_c84b_v2_arb.py -- standalone, independent interval-arithmetic verifier (python-flint / Arb)
for the Wave 38 C_84b witness (SDP2026c field tower + Legendre-perturbed convex product shell
+ LP Gaussian-mixture atoms).

Usage:
    python3 -O -I verify_c84b_v2_arb.py [witness_c84b.json]

Stages
  1  Convexity      Q(y) = 1 - sum_j j(j+1) d_j P_j(y) > 0 on [-1, 1]   (G'' = L(1-L) Q(2L-1)).
  2  Gibbs          Z(G), N_rem, E_G[phi_rem], toll, C_tot   (rigorous acb.integral + endpoint enclosures).
  3  Margin         margin.lo > 1/10^6 (and > reserve), 2 - c < 949471/500000, claimed bound == 2 - c.
  4  Tail           4a exact Fraction check, 4b gamma_tail > 0, 4c adaptive box cover of u + v >= R_cut
                    in angle coordinates theta = arctan(u), where the log term is -2 log sin(theta_u + theta_v).
  5  Compact        adaptive box cover of {0 <= u <= v, u + v <= R_cut} using monotonicity of M(z),
                    with M(z) cached per exact z (shared lattice of box corners and centres).
Then 10 planted-error negative controls; each must be rejected by the intended check.

Design rules: zero assert statements, zero float literals (AST self-audit at startup), witness entries must
be exact JSON integers, every inequality is decided by an exact Fraction comparison or a certain
Arb ball comparison (lower/upper bounds), never by a midpoint.
"""

import ast
import copy
import json
import os
import re
import sys
import time
import traceback
from fractions import Fraction

try:
    import flint
    from flint import arb, acb, ctx
except ImportError as _exc:
    sys.stderr.write(
        "python-flint is required (pip install python-flint). Note that python3 -I ignores user "
        "site-packages and PYTHON* environment variables. Import error: %s\n" % (_exc,)
    )
    sys.exit(2)

ctx.dps = 60

# --------------------------------------------------------------------------------------------------
# Constants (all exact)
# --------------------------------------------------------------------------------------------------
DEFAULT_WITNESS = "witness_c84b.json"
N_PSI = 12
N_PHI = 14
RECORD = Fraction(949471, 500000)          # live record 1.898942
MIN_MARGIN = Fraction(1, 10 ** 6)
SERIES_SWITCH = Fraction(25)
DELTA = Fraction(1, 2 ** 40)               # endpoint cut for the Stage 2 integrals (exact dyadic)
TIME_BUDGET_S = 15
S1_MAX_LEVEL = 60
S4_MAX_LEVEL = 36
S5_MAX_LEVEL = 32
S4_BUDGET = 250000
S5_BUDGET = 400000
PRUNE, OK, CEX, SPLIT = "prune", "ok", "cex", "split"


def A(q):
    """Exact rational -> Arb ball (exact when the denominator is a power of two)."""
    q = Fraction(q)
    return arb(q.numerator) / q.denominator


SERIES_EPS = A(Fraction(1, 2 ** 230))


def fmt(x, n=12):
    try:
        return x.str(n, radius=False)
    except TypeError:
        return str(x)


def fmtb(x, n=12):
    try:
        return x.str(n)
    except TypeError:
        return str(x)


def fq(q, n=12):
    return f"{q} (~{fmt(A(q), n)})"


# --------------------------------------------------------------------------------------------------
# AST self-audit
# --------------------------------------------------------------------------------------------------
def ast_self_audit():
    try:
        path = os.path.abspath(__file__)
        with open(path, "r", encoding="utf-8") as fh:
            src = fh.read()
    except OSError as exc:
        return False, f"cannot read own source: {exc}"
    try:
        tree = ast.parse(src, filename=path)
    except SyntaxError as exc:
        return False, f"cannot parse own source: {exc}"
    n_assert = 0
    n_float = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float += 1
    ok = (n_assert == 0) and (n_float == 0)
    return ok, f"ast.Assert = {n_assert}, float/complex literals = {n_float}"


# --------------------------------------------------------------------------------------------------
# Exact polynomial helpers (ascending coefficient lists of Fractions)
# --------------------------------------------------------------------------------------------------
def p_add(p, q):
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, x in enumerate(p):
        out[i] += x
    for i, x in enumerate(q):
        out[i] += x
    return out


def p_sub(p, q):
    return p_add(p, [-x for x in q])


def p_scale(p, k):
    return [k * x for x in p]


def p_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def p_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [k * p[k] for k in range(1, len(p))]


def p_trim(p):
    out = list(p) if p else [Fraction(0)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_eval(p, x):
    acc = Fraction(0)
    for coef in reversed(p):
        acc = acc * x + coef
    return acc


def legendre_table(n):
    """Exact monomial coefficients of P_0..P_n via j P_j = (2j-1) y P_{j-1} - (j-1) P_{j-2}."""
    tab = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for j in range(2, n + 1):
        cur = [Fraction(0)] * (j + 1)
        for k, ck in enumerate(tab[j - 1]):
            cur[k + 1] += Fraction(2 * j - 1, j) * ck
        for k, ck in enumerate(tab[j - 2]):
            cur[k] -= Fraction(j - 1, j) * ck
        tab.append(cur)
    return tab


LEG = legendre_table(N_PHI + 2)


def basis_poly(j):
    """B_j(y) = P_j(y) - (1 if j even else 0)."""
    return p_sub(LEG[j], [Fraction(1 if j % 2 == 0 else 0)])


# --------------------------------------------------------------------------------------------------
# Arb polynomial helpers
# --------------------------------------------------------------------------------------------------
def horner(coefs, x):
    r = coefs[-1]
    for k in range(len(coefs) - 2, -1, -1):
        r = r * x + coefs[k]
    return r


def taylor_shift(coefs, m):
    c = list(coefs)
    n = len(c)
    for i in range(n):
        for k in range(n - 2, i - 1, -1):
            c[k] = c[k] + m * c[k + 1]
    return c


def poly_bounds(coefs, lo, hi):
    """Rigorous (lower, upper) bounds of the polynomial on [lo.lower(), hi.upper()] via a Taylor
    expansion at the exact midpoint: p(m + t) = sum c_k t^k, |t| <= r."""
    a0 = lo.lower()
    b0 = hi.upper()
    m = (a0 + b0) / 2
    r = ((b0 - a0) / 2).upper()
    t = taylor_shift(coefs, m)
    acc = arb(0)
    rp = arb(1)
    for k in range(1, len(t)):
        rp = rp * r
        acc = acc + abs(t[k]) * rp
    return (t[0] - acc).lower(), (t[0] + acc).upper()


def split_choice(wx, wy):
    if wx > 2 * wy:
        return "x"
    if wy > 2 * wx:
        return "y"
    return "both"


# --------------------------------------------------------------------------------------------------
# Witness parsing
# --------------------------------------------------------------------------------------------------
class WitnessError(ValueError):
    pass


def _get_int(d, key):
    if not isinstance(d, dict) or key not in d:
        raise WitnessError(f"missing key {key!r}")
    v = d[key]
    if isinstance(v, bool) or not isinstance(v, int):
        raise WitnessError(f"{key!r} must be an exact JSON integer (got {type(v).__name__})")
    return v


def _get_frac(d, kn, kd):
    num = _get_int(d, kn)
    den = _get_int(d, kd)
    if den <= 0:
        raise WitnessError(f"{kd!r} must be positive")
    return Fraction(num, den)


def _get_intlist(d, key, n=None):
    if not isinstance(d, dict) or key not in d:
        raise WitnessError(f"missing key {key!r}")
    v = d[key]
    if not isinstance(v, list) or any(isinstance(x, bool) or not isinstance(x, int) for x in v):
        raise WitnessError(f"{key!r} must be a list of exact JSON integers")
    if n is not None and len(v) != n:
        raise WitnessError(f"{key!r} must have exactly {n} entries (got {len(v)})")
    return list(v)


def parse_witness(w):
    if not isinstance(w, dict):
        raise WitnessError("witness must be a JSON object")
    P = {}
    P["c"] = _get_frac(w, "c_num", "c_den")
    P["s"] = _get_frac(w, "s_num", "s_den")
    P["a"] = _get_frac(w, "a_num", "a_den")
    P["B"] = _get_frac(w, "B_num", "B_den")
    P["R"] = Fraction(_get_int(w, "R_cut"))
    rd = _get_int(w, "rates_den")
    fd = _get_int(w, "fees_den")
    if rd <= 0 or fd <= 0:
        raise WitnessError("rates_den and fees_den must be positive")
    rates = _get_intlist(w, "rates_num")
    fees = _get_intlist(w, "fees_num")
    if not rates or len(rates) != len(fees):
        raise WitnessError("rates_num and fees_num must be non-empty and of equal length")
    P["rates"] = [Fraction(x, rd) for x in rates]
    P["fees"] = [Fraction(x, fd) for x in fees]
    pd = _get_int(w, "psi_leg_den")
    hd = _get_int(w, "phi_leg_den")
    if pd <= 0 or hd <= 0:
        raise WitnessError("psi_leg_den and phi_leg_den must be positive")
    P["d"] = [Fraction(x, pd) for x in _get_intlist(w, "psi_leg_num", N_PSI)]
    P["p"] = [Fraction(x, hd) for x in _get_intlist(w, "phi_leg_num", N_PHI)]
    ext = w.get("external_sdp2026c")
    if not isinstance(ext, dict):
        raise WitnessError("missing object 'external_sdp2026c'")
    P["log_rd"] = _get_frac(ext, "log_rd_num", "log_rd_den")
    P["mark_in"] = _get_frac(ext, "mark_in_num", "mark_in_den")
    P["mark_out"] = _get_frac(ext, "mark_out_num", "mark_out_den")
    P["rpl"] = _get_frac(ext, "real_places_loss_num", "real_places_loss_den")
    if "reserve_margin_num" in ext or "reserve_margin_den" in ext:
        P["reserve"] = _get_frac(ext, "reserve_margin_num", "reserve_margin_den")
    else:
        P["reserve"] = None
    desc = w.get("description", "")
    P["desc"] = desc if isinstance(desc, str) else ""
    return P


def fingerprint(P):
    return (P["c"], P["s"], tuple(P["d"]), tuple(P["p"]))


class Model:
    pass


_MODEL_CACHE = {}


def build_model(P):
    key = (tuple(P["d"]), tuple(P["p"]))
    md = _MODEL_CACHE.get(key)
    if md is not None:
        return md
    psi = [Fraction(0)]
    for j, dj in enumerate(P["d"], start=1):
        psi = p_add(psi, p_scale(basis_poly(j), dj))
    phi = [Fraction(0)]
    for j, pj in enumerate(P["p"], start=1):
        phi = p_add(phi, p_scale(basis_poly(j), pj))
    rem = p_sub(phi, psi)
    q = [Fraction(1)]
    for j, dj in enumerate(P["d"], start=1):
        q = p_sub(q, p_scale(LEG[j], j * (j + 1) * dj))
    md = Model()
    md.psi, md.phi, md.rem, md.Q = p_trim(psi), p_trim(phi), p_trim(rem), p_trim(q)
    md.phiy = p_trim(p_deriv(md.phi))
    md.psi_a = [A(x) for x in md.psi]
    md.phi_a = [A(x) for x in md.phi]
    md.rem_a = [A(x) for x in md.rem]
    md.Q_a = [A(x) for x in md.Q]
    md.phiy_a = [A(x) for x in md.phiy]
    md.psi_c = [acb(x) for x in md.psi_a]
    md.rem_c = [acb(x) for x in md.rem_a]
    _MODEL_CACHE[key] = md
    return md


def res(ok, stage, tag, msg, **extra):
    d = {"ok": ok, "stage": stage, "tag": tag, "msg": msg}
    d.update(extra)
    return d


# --------------------------------------------------------------------------------------------------
# Generic 2D adaptive cover (depth-first, fail-fast on certain counterexamples)
# --------------------------------------------------------------------------------------------------
def adaptive_cover(initial, evaluate, max_level, budget):
    stack = list(initial)
    st = {"boxes": 0, "certified": 0, "pruned": 0, "splits": 0}
    min_lb = None
    while stack:
        box = stack.pop()
        st["boxes"] += 1
        if st["boxes"] > budget:
            return dict(ok=False, reason=f"box budget ({budget}) exhausted", min_lb=min_lb, **st)
        x0, x1, y0, y1, lx, ly = box
        status, info = evaluate(x0, x1, y0, y1)
        if status == PRUNE:
            st["pruned"] += 1
            continue
        if status == OK:
            st["certified"] += 1
            if min_lb is None or info < min_lb:
                min_lb = info
            continue
        if status == CEX:
            return dict(ok=False, reason="certain counterexample: " + info, min_lb=min_lb, **st)
        sx = info in ("x", "both") and lx < max_level
        sy = info in ("y", "both") and ly < max_level
        if not sx and not sy:
            sx = lx < max_level
            sy = ly < max_level
        if not sx and not sy:
            return dict(ok=False, reason=f"max refinement level reached on box [{x0}, {x1}] x [{y0}, {y1}]",
                        min_lb=min_lb, **st)
        st["splits"] += 1
        xm = (x0 + x1) / 2
        ym = (y0 + y1) / 2
        xs = [(x0, xm), (xm, x1)] if sx else [(x0, x1)]
        ys = [(y0, ym), (ym, y1)] if sy else [(y0, y1)]
        for (a0, a1) in xs:
            for (b0, b1) in ys:
                stack.append((a0, a1, b0, b1, lx + (1 if sx else 0), ly + (1 if sy else 0)))
    return dict(ok=True, reason="complete cover", min_lb=min_lb, **st)


# --------------------------------------------------------------------------------------------------
# Stage 1 -- convexity
# --------------------------------------------------------------------------------------------------
def stage1(w):
    try:
        P = parse_witness(w)
    except WitnessError as exc:
        return res(False, 1, "shape", f"malformed witness: {exc}")
    md = build_model(P)
    for j in range(1, len(LEG)):
        if p_eval(LEG[j], Fraction(1)) != 1 or p_eval(LEG[j], Fraction(-1)) != (-1) ** j:
            return res(False, 1, "basis", f"Legendre table self-check failed at j = {j}")
    one_minus_y2 = [Fraction(1), Fraction(0), Fraction(-1)]
    lhs = p_sub(p_mul(one_minus_y2, p_deriv(p_deriv(md.psi))), p_mul([Fraction(0), Fraction(2)], p_deriv(md.psi)))
    if p_trim(lhs) != p_trim(p_sub(md.Q, [Fraction(1)])):
        return res(False, 1, "identity", "(1-y^2) psi'' - 2y psi' != Q - 1 (exact polynomial identity failed)")
    q_m1 = p_eval(md.Q, Fraction(-1))
    q_p1 = p_eval(md.Q, Fraction(1))
    stack = [(Fraction(-1) + Fraction(k, 32), Fraction(-1) + Fraction(k + 1, 32), 6) for k in range(64)]
    leaves = 0
    min_lb = None
    while stack:
        lo, hi, lev = stack.pop()
        lb = poly_bounds(md.Q_a, A(lo), A(hi))[0]
        if lb > 0:
            leaves += 1
            if min_lb is None or lb < min_lb:
                min_lb = lb
            continue
        mid = (lo + hi) / 2
        qm = p_eval(md.Q, mid)
        if qm <= 0:
            return res(False, 1, "positivity", f"exact counterexample: Q({mid}) = {fq(qm)} <= 0")
        if lev >= S1_MAX_LEVEL:
            return res(False, 1, "positivity", f"max bisection depth reached on [{lo}, {hi}]")
        stack.append((lo, mid, lev + 1))
        stack.append((mid, hi, lev + 1))
    msg = (f"Q(y) > 0 on [-1, 1] certified on {leaves} intervals; min certified lower bound {fmt(min_lb, 10)}; "
           f"Q(-1) = {fmt(A(q_m1), 10)}, Q(1) = {fmt(A(q_p1), 10)}; identity G'' = L(1-L)Q(2L-1) checked exactly")
    return res(True, 1, "ok", msg)


# --------------------------------------------------------------------------------------------------
# Stage 2 -- Gibbs partition function
# --------------------------------------------------------------------------------------------------
def integrate(f, lo, hi):
    a_, b_ = acb(lo), acb(hi)
    try:
        val = acb.integral(f, a_, b_, rel_tol=A(Fraction(1, 2 ** 110)), abs_tol=A(Fraction(1, 2 ** 130)))
    except (TypeError, ValueError):
        val = acb.integral(f, a_, b_)
    return val.real


def gibbs_integrals(P, md):
    c, s = P["c"], P["s"]
    e1 = A(c - 1)
    e2 = A(2 * c * s - c - 1)
    k2 = A(2 * c * s)
    e1c, e2c, k2c = acb(e1), acb(e2), acb(k2)
    psi_c, rem_c = md.psi_c, md.rem_c

    def weight(z, analytic):
        y = 2 * z - 1
        return (e1c * (1 - z).log(analytic) + e2c * z.log(analytic) - k2c * horner(psi_c, y)).exp(), y

    def f_z(z, analytic):
        return weight(z, analytic)[0]

    def f_n(z, analytic):
        wv, y = weight(z, analytic)
        return wv * horner(rem_c, y)

    def f_psi(z, analytic):
        wv, y = weight(z, analytic)
        return wv * horner(psi_c, y)

    def f_logL(z, analytic):
        return weight(z, analytic)[0] * z.log(analytic)

    def f_log1mL(z, analytic):
        return weight(z, analytic)[0] * (1 - z).log(analytic)

    d_lo, half, d_hi = A(DELTA), A(Fraction(1, 2)), A(1 - DELTA)
    z1, z2 = integrate(f_z, d_lo, half), integrate(f_z, half, d_hi)
    n1, n2 = integrate(f_n, d_lo, half), integrate(f_n, half, d_hi)
    p1_i, p2_i = integrate(f_psi, d_lo, half), integrate(f_psi, half, d_hi)
    l1_i, l2_i = integrate(f_logL, d_lo, half), integrate(f_logL, half, d_hi)
    m1_i, m2_i = integrate(f_log1mL, d_lo, half), integrate(f_log1mL, half, d_hi)

    # [0, delta]: int L^{e2} h(L) dL with h = (1-L)^{e1} exp(-2cs psi) [phi_rem] enclosed on the ball.
    lb0 = arb(0).union(d_lo)
    y0 = 2 * lb0 - 1
    h0 = (e1 * (1 - lb0).log() - k2 * horner(md.psi_a, y0)).exp()
    p0 = A(2 * c * s - c)
    ld_lo = d_lo.log()
    w0 = (p0 * ld_lo).exp() / p0
    w0_log = (p0 * ld_lo).exp() * (p0 * ld_lo - 1) / (p0 * p0)
    # [1 - delta, 1]: int (1-L)^{e1} k(L) dL with k = L^{e2} exp(-2cs psi) [phi_rem].
    lb1 = d_hi.union(arb(1))
    y1 = 2 * lb1 - 1
    h1 = (e2 * lb1.log() - k2 * horner(md.psi_a, y1)).exp()
    ac = A(c)
    w1 = (ac * ld_lo).exp() / ac
    w1_log = (ac * ld_lo).exp() * (ac * ld_lo - 1) / (ac * ac)
    r0 = horner(md.rem_a, y0)
    r1 = horner(md.rem_a, y1)
    psi0 = horner(md.psi_a, y0)
    psi1 = horner(md.psi_a, y1)
    Z = h0 * w0 + z1 + z2 + h1 * w1
    N = h0 * r0 * w0 + n1 + n2 + h1 * r1 * w1
    N_psi = h0 * psi0 * w0 + p1_i + p2_i + h1 * psi1 * w1
    N_logL = h0 * w0_log + l1_i + l2_i + h1 * lb1.log() * w1
    N_log1mL = h0 * (1 - lb0).log() * w0 + m1_i + m2_i + h1 * w1_log
    return Z, N, N_psi, N_logL, N_log1mL


def stage2(w):
    try:
        P = parse_witness(w)
    except WitnessError as exc:
        return res(False, 2, "shape", f"malformed witness: {exc}")
    c, s, a, B = P["c"], P["s"], P["a"], P["B"]
    if not (c < 1 and s > 1 and a > 0 and B > 0):
        return res(False, 2, "domain", "need c < 1, s > 1, a > 0, B > 0")
    e1 = c - 1
    e2 = 2 * c * s - c - 1
    if not (c > 0 and e1 > -1 and e2 > -1):
        return res(False, 2, "integrability",
                   f"Z(G) diverges: need c > 0, c-1 > -1, 2cs-c-1 > -1 (c = {c}, 2cs-c-1 = {e2})")
    if any(r <= 0 for r in P["rates"]) or any(f < 0 for f in P["fees"]):
        return res(False, 2, "C_tot", "C_tot undefined: need every rate r_j > 0 and every fee f_j >= 0")
    c_shell = B / (a * (s - 1))
    c_atoms = sum((f / r for r, f in zip(P["rates"], P["fees"])), Fraction(0))
    c_tot = c_shell + c_atoms
    if not c_tot > 0:
        return res(False, 2, "C_tot", "C_tot must be positive")
    md = build_model(P)
    try:
        Z, N, N_psi, N_logL, N_log1mL = gibbs_integrals(P, md)
    except Exception:
        return res(False, 2, "integral", "integration raised:\n" + traceback.format_exc())
    if not (Z.lower() > 0 and Z.upper() < A(10 ** 6)):
        return res(False, 2, "integral", f"Z(G) enclosure not finite/positive: {fmtb(Z)}")
    E = N / Z
    E_psi = N_psi / Z
    E_logL = N_logL / Z
    E_log1mL = N_log1mL / Z
    if not E.rad() < 1:
        return res(False, 2, "integral", f"E_G[phi_rem] enclosure too wide: {fmtb(E)}")
    r_lo, r_hi = poly_bounds(md.rem_a, arb(-1), arb(1))
    if E.lower() > r_hi or E.upper() < r_lo:
        return res(False, 2, "consistency",
                   f"E_G[phi_rem] = {fmtb(E)} lies outside the range of phi_rem [{fmt(r_lo)}, {fmt(r_hi)}]")
    toll = 2 * A(s) * E
    msg = (f"Z(G) = {fmtb(Z, 20)}\n"
           f"       N_rem = {fmtb(N, 20)}\n"
           f"       E_G[phi_rem] = {fmtb(E, 20)}, toll = 2 s E = {fmtb(toll, 20)}\n"
           f"       C_tot = {fq(c_tot, 15)} = B/(a(s-1)) {fmt(A(c_shell), 10)} + sum f/r {fmt(A(c_atoms), 10)}")
    return res(True, 2, "ok", msg, Z=Z, N=N, E=E, E_psi=E_psi, E_logL=E_logL, E_log1mL=E_log1mL,
               toll=toll, C_tot=c_tot, fp=fingerprint(P))


# --------------------------------------------------------------------------------------------------
# Stage 3 -- margin
# --------------------------------------------------------------------------------------------------
def stage3(w, s2, record=RECORD):
    try:
        P = parse_witness(w)
    except WitnessError as exc:
        return res(False, 3, "shape", f"malformed witness: {exc}")
    if s2 is None or not s2.get("ok"):
        return res(False, 3, "stale", "Stage 2 results unavailable")
    if s2.get("fp") != fingerprint(P):
        return res(False, 3, "stale", "Stage 2 results do not belong to this witness (c, s, psi, phi differ)")
    c, s = P["c"], P["s"]
    two_c = 2 - c
    if not two_c < record:
        return res(False, 3, "record", f"2 - c = {fq(two_c)} is not < live record {fq(record)}")
    m = re.search(r"C_84b\s*<=\s*(\d+)\s*/\s*(\d+)", P["desc"])
    claim_txt = "no claimed bound in description"
    if m:
        claimed = Fraction(int(m.group(1)), int(m.group(2)))
        if claimed != two_c:
            return res(False, 3, "claim", f"claimed bound {claimed} != 2 - c = {two_c}")
        claim_txt = f"claimed bound {claimed} == 2 - c (exact)"
    if any(r <= 0 for r in P["rates"]) or not (P["a"] > 0 and s > 1):
        return res(False, 3, "shape", "C_tot undefined")
    c_tot = P["B"] / (P["a"] * (s - 1)) + sum((f / r for r, f in zip(P["rates"], P["fees"])), Fraction(0))
    if not c_tot > 0:
        return res(False, 3, "shape", "C_tot must be positive")
    lpi = arb.pi().log()
    t_z = s2["Z"].log()
    t_rd = A(1 - c) * (A(P["log_rd"]) - lpi)
    t_ct = A(c) * (A(c_tot).log() + 2 * A(s) * s2["E"])
    t_in = A(two_c) * A(P["mark_in"])
    margin = t_z - t_rd - t_ct + t_in - A(P["mark_out"]) - A(P["rpl"])
    detail = (f"log Z = {fmt(t_z, 15)}, (1-c)(log_rd - log pi) = {fmt(t_rd, 15)}, "
              f"c(log C_tot + 2sE) = {fmt(t_ct, 15)},\n"
              f"       (2-c) mark_in = {fmt(t_in, 15)}, mark_out = {fmt(A(P['mark_out']), 15)}, "
              f"real_places_loss = {fmt(A(P['rpl']), 6)}\n"
              f"       margin = {fmtb(margin, 15)}")
    if not margin.lower() > A(MIN_MARGIN):
        return res(False, 3, "margin", f"margin.lo = {fmt(margin.lower(), 15)} is not > 1/10^6\n       " + detail)
    if P["reserve"] is not None and not margin.lower() > A(P["reserve"]):
        return res(False, 3, "reserve", f"margin.lo = {fmt(margin.lower(), 15)} is not > reserve {P['reserve']}")

    # Shell-moment & widening-lemma check (d_i' = d_i + max(0,-D)/n):
    mu = s2["E_log1mL"] - s2["E_logL"]
    E_F = 2 * A(s) * (s2["E_psi"] - s2["E_logL"]) - mu
    H_ent = t_z + A(c) * E_F
    J_log = A(c_tot).log() + 2 * A(s) * s2["E"]
    height = E_F - H_ent + J_log - arb(2).log()
    radius = height - mu
    ell_lim = 2 * A(Fraction(59749, 1000)).log() - A(Fraction(4, 5))
    room = radius - ell_lim - A(Fraction(4, 10 ** 8))
    m0 = P["B"] / s + sum(P["fees"], Fraction(0))
    credit = P["B"] * (Fraction(1, 1) / s - P["a"] * P["a"] / (s + 2))
    real_bd = arb(64).log() * A(Fraction(2, 10 ** 8))
    if not room.lower() > 0:
        return res(False, 3, "widening_room", f"widening-lemma shell-radius room not > 0: {fmtb(room, 12)}")
    if not (height - ell_lim - A(Fraction(1, 100))).lower() > 0:
        return res(False, 3, "shell_height", f"height <= ell + 0.01: {fmtb(height, 12)}")
    if not m0 < c_tot:
        return res(False, 3, "widening_mass", f"M(0) = {m0} not < C_tot = {c_tot}")
    if not credit >= Fraction(1, 4):
        return res(False, 3, "real_credit", f"real-place credit = {credit} < 1/4")
    if not real_bd.upper() < A(P["rpl"]).lower():
        return res(False, 3, "real_loss", f"2*log(64)/10^8 = {fmtb(real_bd, 12)} not < real_places_loss")

    shell_detail = (f"E[x] = {fmtb(mu, 12)}, E[2sG-x] = {fmtb(E_F, 12)}, height = {fmtb(height, 12)}, "
                    f"radius = {fmtb(radius, 12)}\n"
                    f"       widening room = {fmtb(room, 12)} > 0, M(0)/C_tot = {fmt(A(m0 / c_tot), 12)} < 1, "
                    f"real credit = {fq(credit, 10)} >= 1/4")
    msg = (f"margin.lo = {fmt(margin.lower(), 15)} > 1/10^6; 2 - c = {fq(two_c)} < record {fq(record)}; "
           f"{claim_txt}\n       " + detail + "\n       " + shell_detail)
    return res(True, 3, "ok", msg, margin=margin, room=room)


# --------------------------------------------------------------------------------------------------
# Stage 4 -- tail u + v >= R_cut
# --------------------------------------------------------------------------------------------------
def cover_tail(P, md, gam):
    """Cover {0 <= u <= v, u + v >= R} in t-coordinates: theta = (pi/2) t = arctan(w), t in [0, 1].
    L = cos^2 theta, y = cos(pi t), and log((1+u^2)(1+v^2)/(u+v)^2) = -2 log sin(pi (t_u + t_v) / 2)."""
    R = P["R"]
    Ra = A(R)
    pi = arb.pi()
    gam_lo = gam.lower()
    cos_c, tan_c, k_c, dk_c = {}, {}, {}, {}

    def cospi(t):
        v = cos_c.get(t)
        if v is None:
            v = (pi * A(t)).cos()
            cos_c[t] = v
        return v

    def tanhalf(t):
        v = tan_c.get(t)
        if v is None:
            v = (pi * A(t) / 2).tan()
            tan_c[t] = v
        return v

    def kmin(t0, t1):
        key = (t0, t1)
        v = k_c.get(key)
        if v is None:
            v = poly_bounds(md.phi_a, cospi(t1), cospi(t0))[0]
            k_c[key] = v
        return v

    def dk(t0, t1):
        key = (t0, t1)
        v = dk_c.get(key)
        if v is None:
            lo, hi = poly_bounds(md.phiy_a, cospi(t1), cospi(t0))
            tb = A(t0).union(A(t1))
            v = -pi * lo.union(hi) * (pi * tb).sin()
            dk_c[key] = v
        return v

    def log_lb(T0, T1):
        if T0 <= 1 <= T1:
            return arb(0)
        T = T1 if T1 < 1 else T0
        sv = (pi * A(T) / 2).sin().upper()
        if not sv > 0 or sv >= 1:
            return arb(0)
        return (-2 * sv.log()).lower()

    def evaluate(tu0, tu1, tv0, tv1):
        if tu0 > tv1:
            return PRUNE, None
        if tv1 < 1:
            tm = tu1 if tu1 < tv1 else tv1
            if (tanhalf(tm) + tanhalf(tv1)).upper() < Ra:
                return PRUNE, None
        lb = (gam_lo + kmin(tu0, tu1) + kmin(tv0, tv1) + log_lb(tu0 + tv0, tu1 + tv1)).lower()
        if lb > 0:
            return OK, lb
        tcu, tcv = (tu0 + tu1) / 2, (tv0 + tv1) / 2
        fc = (gam + horner(md.phi_a, cospi(tcu)) + horner(md.phi_a, cospi(tcv))
              - 2 * (pi * A(tcu + tcv) / 2).sin().log())
        cot = (pi * A(tu0 + tv0).union(A(tu1 + tv1)) / 2).cot()
        du = dk(tu0, tu1) - pi * cot
        dv = dk(tv0, tv1) - pi * cot
        wu = abs(du) * A((tu1 - tu0) / 2)
        wv = abs(dv) * A((tv1 - tv0) / 2)
        lb2 = (fc - wu - wv).lower()
        if lb2 > 0:
            return OK, lb2
        if tcu <= tcv and fc.upper() <= 0 and (tanhalf(tcu) + tanhalf(tcv)).lower() >= Ra:
            return CEX, (f"u = tan(pi*{tcu}/2) = {fmt(tanhalf(tcu), 8)}, v = tan(pi*{tcv}/2) = "
                         f"{fmt(tanhalf(tcv), 8)}: tail expression = {fmtb(fc, 8)} <= 0")
        return SPLIT, split_choice(wu.upper(), wv.upper())

    initial = []
    for i in range(16):
        for j in range(16):
            initial.append((Fraction(i, 16), Fraction(i + 1, 16), Fraction(j, 16), Fraction(j + 1, 16), 4, 4))
    return adaptive_cover(initial, evaluate, S4_MAX_LEVEL, S4_BUDGET)


def stage4(w):
    try:
        P = parse_witness(w)
    except WitnessError as exc:
        return res(False, 4, "shape", f"malformed witness: {exc}")
    a, s, B, R = P["a"], P["s"], P["B"], P["R"]
    if not (a > 0 and s > 1 and B > 0 and R > 0):
        return res(False, 4, "domain", "need a > 0, s > 1, B > 0, R_cut > 0")
    if any(r <= 0 for r in P["rates"]) or any(f < 0 for f in P["fees"]):
        return res(False, 4, "domain", "need all rates > 0 and all fees >= 0")
    denom = a * R * R - (s - 1)
    if not denom > 0:
        return res(False, 4, "4a", f"denom_tail = a R^2 - (s-1) = {denom} is not > 0")
    small = sum((f for r, f in zip(P["rates"], P["fees"]) if r <= a), Fraction(0))
    need = B / denom
    if not small >= need:
        return res(False, 4, "4a", f"sum_(r_j <= a) f_j = {fq(small)} < B/denom_tail = {fq(need)}")
    sA = A(s)
    tail = A(B) * sA.gamma() / (sA * A(a).log()).exp()
    if not tail > 1:
        return res(False, 4, "4b", f"tail_ratio = B Gamma(s)/a^s = {fmtb(tail)} is not > 1")
    gam = tail.log() / sA
    if not gam > 0:
        return res(False, 4, "4b", f"gamma_tail = {fmtb(gam)} is not > 0")
    md = build_model(P)
    cov = cover_tail(P, md, gam)
    head = (f"4a: denom_tail = {fq(denom)} > 0, sum_(r_j<=a) f_j = {fq(small)} >= B/denom = {fq(need)}\n"
            f"       4b: tail_ratio = {fmtb(tail, 15)} > 1, gamma_tail = {fmtb(gam, 15)} > 0\n"
            f"       4c: boxes = {cov['boxes']}, certified = {cov['certified']}, pruned = {cov['pruned']}, "
            f"min certified lower bound = {fmt(cov['min_lb'], 8) if cov['min_lb'] is not None else 'n/a'}")
    if not cov["ok"]:
        return res(False, 4, "4c", head + "\n       4c FAILED: " + cov["reason"])
    return res(True, 4, "ok", head + " (complete cover)", gamma_tail=gam)


# --------------------------------------------------------------------------------------------------
# Stage 5 -- compact region u + v <= R_cut
# --------------------------------------------------------------------------------------------------
def cover_compact(P, md):
    s, a, B, R = P["s"], P["a"], P["B"], P["R"]
    sA, s1A, aA, BA = A(s), A(s + 1), A(a), A(B)
    g0, g1 = sA.gamma(), s1A.gamma()
    atoms = [(A(r), A(f)) for r, f in zip(P["rates"], P["fees"])]
    m_c, hmin_c, hpt_c, hder_c = {}, {}, {}, {}

    def inc_pair(xf):
        """(int_0^1 tau^(s-1) e^(-x tau) dtau, int_0^1 tau^s e^(-x tau) dtau) as rigorous balls."""
        x = A(xf)
        if xf <= SERIES_SWITCH:
            acc0 = arb(0)
            acc1 = arb(0)
            term = arb(1)
            k = 0
            while True:
                acc0 = acc0 + term / (sA + k)
                acc1 = acc1 + term / (s1A + k)
                k += 1
                term = term * (-x) / k
                if k >= 2 * xf + 2 and abs(term).upper() < SERIES_EPS:
                    break
            # tail: ratios x/(j+1) <= 1/2 for j >= k, so tail <= 2 |t_k| / (sigma + k)
            e0 = (2 * abs(term) / (sA + k)).upper()
            e1 = (2 * abs(term) / (s1A + k)).upper()
            return acc0 + e0.union(-e0), acc1 + e1.union(-e1)
        # x > 25: Gamma(sig)/x^sig - e^-x/(x - (sig-1)) <= I <= Gamma(sig)/x^sig
        lx = x.log()
        ex = (-x).exp()
        up0 = g0 / (sA * lx).exp()
        up1 = g1 / (s1A * lx).exp()
        lo0 = up0 - ex / (x - (sA - 1))
        lo1 = up1 - ex / (x - sA)
        return lo0.lower().union(up0.upper()), lo1.lower().union(up1.upper())

    def Mz(zf):
        v = m_c.get(zf)
        if v is None:
            i0, i1 = inc_pair(a * zf)
            z = A(zf)
            M = BA * i0
            Mp = -(BA * aA * i1)
            for r_, f_ in atoms:
                e = f_ * (-(r_ * z)).exp()
                M = M + e
                Mp = Mp - r_ * e
            v = (M, Mp, M.log())
            m_c[zf] = v
        return v

    def yof(wf):
        return (1 - wf * wf) / (1 + wf * wf)

    def hmin(w0, w1):
        key = (w0, w1)
        v = hmin_c.get(key)
        if v is None:
            lo = poly_bounds(md.phi_a, A(yof(w1)), A(yof(w0)))[0]
            v = (A(1 + w0 * w0).log() + lo).lower()
            hmin_c[key] = v
        return v

    def hpt(wf):
        v = hpt_c.get(wf)
        if v is None:
            v = A(1 + wf * wf).log() + horner(md.phi_a, A(yof(wf)))
            hpt_c[wf] = v
        return v

    def hder(w0, w1):
        key = (w0, w1)
        v = hder_c.get(key)
        if v is None:
            W = A(w0).union(A(w1))
            lo, hi = poly_bounds(md.phiy_a, A(yof(w1)), A(yof(w0)))
            den = 1 + W * W
            v = 2 * W / den + lo.union(hi) * (-4 * W / (den * den))
            hder_c[key] = v
        return v

    def evaluate(u0, u1, v0, v1):
        if u0 > v1:
            return PRUNE, None
        if u0 + (v0 if v0 > u0 else u0) > R:
            return PRUNE, None
        _, _, lmh = Mz((u1 + v1) ** 2)       # M decreasing: M((u+v)^2) >= M((u1+v1)^2)
        lb = (lmh.lower() + sA * (hmin(u0, u1) + hmin(v0, v1))).lower()
        if lb > 0:
            return OK, lb
        mh, mph, _ = Mz((u1 + v1) ** 2)
        ml, mpl, _ = Mz((u0 + v0) ** 2)
        ratio = (mpl / mh).lower().union((mph / ml).upper())   # M'/M over the box (M' <= 0, M' increasing)
        uc, vc = (u0 + u1) / 2, (v0 + v1) / 2
        _, _, lmc = Mz((uc + vc) ** 2)
        fc = lmc + sA * (hpt(uc) + hpt(vc))
        S = A(u0 + v0).union(A(u1 + v1))
        du = 2 * S * ratio + sA * hder(u0, u1)
        dv = 2 * S * ratio + sA * hder(v0, v1)
        wu = abs(du) * A((u1 - u0) / 2)
        wv = abs(dv) * A((v1 - v0) / 2)
        lb2 = (fc - wu - wv).lower()
        if lb2 > 0:
            return OK, lb2
        if uc <= vc and uc + vc <= R and fc.upper() <= 0:
            return CEX, f"u = {uc}, v = {vc}: log M((u+v)^2) + s(h(u)+h(v)) = {fmtb(fc, 8)} <= 0"
        return SPLIT, split_choice(wu.upper(), wv.upper())

    step = R / 16
    initial = []
    for i in range(16):
        for j in range(16):
            initial.append((step * i, step * (i + 1), step * j, step * (j + 1), 4, 4))
    cov = adaptive_cover(initial, evaluate, S5_MAX_LEVEL, S5_BUDGET)
    cov["m_evals"] = len(m_c)
    m0 = Mz(Fraction(0))[0]
    cov["M0"] = m0
    cov["rhs0"] = (-2 * sA * horner(md.phi_a, arb(1))).exp()
    return cov


def stage5(w):
    try:
        P = parse_witness(w)
    except WitnessError as exc:
        return res(False, 5, "shape", f"malformed witness: {exc}")
    if not (P["s"] > 0 and P["a"] > 0 and P["B"] > 0 and P["R"] > 0):
        return res(False, 5, "domain", "need s > 0, a > 0, B > 0, R_cut > 0")
    if any(r <= 0 for r in P["rates"]) or any(f < 0 for f in P["fees"]):
        return res(False, 5, "domain", "need all rates > 0 and all fees >= 0")
    md = build_model(P)
    cov = cover_compact(P, md)
    head = (f"boxes = {cov['boxes']}, certified = {cov['certified']}, pruned = {cov['pruned']}, "
            f"distinct M(z) evaluations (cached) = {cov['m_evals']}, "
            f"min certified lower bound = {fmt(cov['min_lb'], 8) if cov['min_lb'] is not None else 'n/a'}\n"
            f"       M(0) = {fmtb(cov['M0'], 12)} vs RHS(0,0) = {fmtb(cov['rhs0'], 12)}")
    if not cov["ok"]:
        return res(False, 5, "cover", head + "\n       FAILED: " + cov["reason"])
    return res(True, 5, "ok", head + "\n       complete cover of {0 <= u <= v, u + v <= R_cut}")


# --------------------------------------------------------------------------------------------------
# Negative controls (planted errors)
# --------------------------------------------------------------------------------------------------
def _m_c01(w):
    w["psi_leg_num"][11] += w["psi_leg_den"]


def _m_c02(w):
    w["psi_leg_num"] = w["psi_leg_num"][:11]


def _m_c03(w):
    w["c_num"] = 0


def _m_c04(w):
    w["rates_num"][0] = 0


def _m_c05(w):
    ext = w["external_sdp2026c"]
    ext["mark_out_num"] += ext["mark_out_den"] // 10


def _m_c06(w):
    return {"record": 2 - Fraction(w["c_num"], w["c_den"])}


def _m_c07(w):
    for j, r in enumerate(w["rates_num"]):
        if r * w["a_den"] <= w["a_num"] * w["rates_den"]:
            w["fees_num"][j] = 0


def _m_c08(w):
    w["B_num"] = w["B_num"] // 2


def _m_c09(w):
    w["phi_leg_num"][1] += w["phi_leg_den"]


def _m_c10(w):
    w["fees_num"] = [f // 2 for f in w["fees_num"]]


CONTROLS = [
    ("C01", 1, "psi coefficient d_12 += 1 (convexity destroyed near y = 1)", _m_c01, "positivity"),
    ("C02", 1, "psi_leg_num truncated to 11 entries", _m_c02, "shape"),
    ("C03", 2, "c = 0 (Gibbs partition function diverges)", _m_c03, "integrability"),
    ("C04", 2, "first atom rate r_1 = 0 (C_tot undefined)", _m_c04, "C_tot"),
    ("C05", 3, "mark_out inflated by 1/10", _m_c05, "margin"),
    ("C06", 3, "record claim tied: record = 2 - c (strict improvement required)", _m_c06, "record"),
    ("C07", 4, "fees of all atoms with r_j <= a zeroed", _m_c07, "4a"),
    ("C08", 4, "B halved (tail_ratio < 1)", _m_c08, "4b"),
    ("C09", 4, "phi coefficient p_2 += 1 (tail inequality violated near u = 1)", _m_c09, "4c"),
    ("C10", 5, "all fees halved (compact inequality violated near origin)", _m_c10, "cover"),
]


def run_guarded(fn, *args, **kw):
    try:
        return fn(*args, **kw)
    except Exception:
        return res(False, 0, "crash", "unexpected exception:\n" + traceback.format_exc())


STAGES = {1: stage1, 2: stage2, 4: stage4, 5: stage5}


def run_controls(w, base, s2_base):
    rows = []
    for cid, stage, desc, mut, expected in CONTROLS:
        t0 = time.perf_counter()
        wm = copy.deepcopy(w)
        try:
            kw = mut(wm) or {}
        except (KeyError, IndexError, TypeError, ValueError, ZeroDivisionError) as exc:
            rows.append((cid, stage, desc, False, False, f"could not plant error: {exc}", 0))
            continue
        if stage == 3:
            r = run_guarded(stage3, wm, s2_base, **kw)
        else:
            r = run_guarded(STAGES[stage], wm, **kw)
        dt = time.perf_counter() - t0
        caught = (not r["ok"]) and r["tag"] == expected
        meaningful = bool(base.get(stage, {}).get("ok"))
        first = r["msg"].splitlines()[0] if r["msg"] else ""
        rows.append((cid, stage, desc, caught, meaningful,
                     f"stage {stage} -> {'PASS' if r['ok'] else 'FAIL'} [{r['tag']}] (expected [{expected}]): {first}",
                     dt))
    return rows


# --------------------------------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------------------------------
def main(argv):
    t_start = time.perf_counter()
    print("=" * 100)
    print("verify_c84b_v2_arb.py -- Wave 38 C_84b witness, independent Arb verifier")
    print("=" * 100)
    ok_a, msg_a = ast_self_audit()
    print(("[PASS] " if ok_a else "[FAIL] ") + "AST self-audit: " + msg_a)
    print(f"       python -O = {sys.flags.optimize}, isolated -I = {sys.flags.isolated}, "
          f"python-flint {getattr(flint, '__version__', '?')}, ctx.dps = {ctx.dps}")
    if not ok_a:
        return 2

    args = list(argv[1:])
    path = args[0] if args else DEFAULT_WITNESS
    if not args and not os.path.exists(path):
        alt = os.path.join(os.path.dirname(os.path.abspath(__file__)), DEFAULT_WITNESS)
        if os.path.exists(alt):
            path = alt
    try:
        with open(path, "r", encoding="utf-8") as fh:
            w = json.load(fh)
    except (OSError, ValueError) as exc:
        print(f"[FAIL] cannot load witness {path!r}: {exc}")
        return 2
    print(f"Witness: {path}")
    if isinstance(w, dict) and isinstance(w.get("description"), str):
        print(f"         {w['description']}")
    print("-" * 100)

    base = {}
    timings = {}

    def report(r, label, dt):
        print(f"[{'PASS' if r['ok'] else 'FAIL'}] Stage {label} ({dt:.2f} s) [{r['tag']}]: {r['msg']}")

    names = {1: "1 Convexity", 2: "2 Gibbs/Z(G)", 3: "3 Margin", 4: "4 Tail", 5: "5 Compact"}
    for st in (1, 2, 3, 4, 5):
        t0 = time.perf_counter()
        if st == 3:
            r = run_guarded(stage3, w, base.get(2))
        else:
            r = run_guarded(STAGES[st], w)
        timings[st] = time.perf_counter() - t0
        base[st] = r
        report(r, names[st], timings[st])

    print("-" * 100)
    print("Negative controls (each planted error must be rejected by the intended check):")
    rows = run_controls(w, base, base.get(2))
    n_caught = 0
    all_meaningful = True
    for cid, stage, desc, caught, meaningful, info, dt in rows:
        n_caught += 1 if caught else 0
        all_meaningful = all_meaningful and meaningful
        flag = "CAUGHT" if caught else "MISSED"
        note = "" if meaningful else "  (baseline stage failed: control not meaningful)"
        print(f"  [{flag}] {cid} S{stage} ({dt:.2f} s) {desc}\n           {info}{note}")
    controls_ok = (n_caught == len(CONTROLS)) and all_meaningful

    total = time.perf_counter() - t_start
    stages_ok = all(base[k]["ok"] for k in (1, 2, 3, 4, 5))
    print("-" * 100)
    print("Stage summary: " + ", ".join(f"S{k}={'PASS' if base[k]['ok'] else 'FAIL'}" for k in (1, 2, 3, 4, 5)))
    print(f"Controls: {n_caught}/{len(CONTROLS)} caught" + ("" if all_meaningful else " (some not meaningful)"))
    print(f"Total wall time: {total:.2f} s" + ("" if total < TIME_BUDGET_S else
                                                 f"  (NOTE: exceeds the {TIME_BUDGET_S} s budget)"))
    if stages_ok and controls_ok:
        print("VERDICT: VERIFIED -- all 5 stages certified and all 10 planted errors rejected.")
        return 0
    print("VERDICT: NOT VERIFIED -- see FAIL/MISSED lines above.")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
