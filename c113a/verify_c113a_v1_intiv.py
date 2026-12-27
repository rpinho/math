#!/usr/bin/env python3
"""
verify_c113a_v1_intiv.py -- Standalone Verifier 1 (pure Python 3 stdlib, zero-float,
zero-division, zero-assert, 96-bit outward-rounded integer intervals) for Wave 39 C_113a
(planar random Euclidean minimum matching constant lower bound).

Usage:
    python3 -B -O -I -S verify_c113a_v1_intiv.py [witness_c113a.json]

Computes pi (Machin), sqrt (exact integer isqrt), and acos (exact range-reduced
Taylor series for arcsin on [0, 1/sqrt(2)]) entirely in integer arithmetic.
Zero shared code with verify_c113a_v2_arb.py.
"""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path

P = 96
ONE = 1 << P


def fail(msg: str) -> None:
    raise RuntimeError(f"INTIV VERIFICATION FAILED: {msg}")


def parse_rat(d: dict, nk: str, dk: str) -> Fraction:
    ns, ds = d.get(nk), d.get(dk)
    if not isinstance(ns, str) or not isinstance(ds, str):
        fail(f"{nk}/{dk} must be strings")
    n, den = int(ns), int(ds)
    if den <= 0:
        fail(f"{dk} must be positive")
    return Fraction(n, den)


def cdiv(a: int, b: int) -> int:
    if b <= 0:
        fail("cdiv divisor <= 0")
    return -((-a) // b)


def q_iv(q: Fraction) -> tuple[int, int]:
    num = q.numerator * ONE
    den = q.denominator
    return (num // den, cdiv(num, den))


def isqrt_floor(n: int) -> int:
    if n < 0:
        fail("isqrt negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_iv(a_lo: int, a_hi: int) -> tuple[int, int]:
    if a_lo < 0:
        fail("sqrt_iv negative")
    lo = isqrt_floor(a_lo << P)
    hi_in = a_hi << P
    hi = isqrt_floor(hi_in)
    if hi * hi < hi_in:
        hi += 1
    return (lo, hi)


def mul_nn(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return ((a[0] * b[0]) >> P, cdiv(a[1] * b[1], ONE))


def div_pp(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0:
        fail("div_pp zero/neg denominator")
    return ((a[0] << P) // b[1], cdiv(a[1] << P, b[0]))


def atan_inv_iv(m: int, terms: int) -> tuple[int, int]:
    lo = 0
    hi = 0
    m2 = m * m
    pm = m
    for j in range(terms):
        den = (2 * j + 1) * pm
        t_lo = ONE // den
        t_hi = cdiv(ONE, den)
        if (j & 1) == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        pm *= m2
    rem = cdiv(ONE, (2 * terms + 1) * pm)
    return (lo - rem, hi + rem)


def pi_iv() -> tuple[int, int]:
    a5 = atan_inv_iv(5, 28)
    a239 = atan_inv_iv(239, 12)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


# Precompute exact rational coefficients c_k = (2k)! / (4^k * (k!)^2 * (2k+1)) for arcsin(x) = sum c_k x^{2k+1}.
# For |x| <= 3/4 (actually <= sqrt(0.51) < 0.715), 28 terms plus the rigorous geometric tail
# <= 3 * x^{57} / 57 encloses arcsin(x) to ~32 bits, well beyond the 1e-4 margin.
ASIN_TERMS = 28
ASIN_NUMS: list[int] = []
ASIN_DENS: list[int] = []
_c_num = 1
_c_den = 1
for _k in range(ASIN_TERMS):
    ASIN_NUMS.append(_c_num)
    ASIN_DENS.append(_c_den * (2 * _k + 1))
    _c_num *= (2 * _k + 1)
    _c_den *= (2 * _k + 2)


def asin_nonneg_small_iv(x_lo: int, x_hi: int) -> tuple[int, int]:
    """Rigorous enclosure of arcsin(x) for 0 <= x_lo <= x_hi <= 3/4."""
    if x_lo < 0:
        fail("asin_nonneg_small_iv negative")
    x2_lo = (x_lo * x_lo) >> P
    x2_hi = cdiv(x_hi * x_hi, ONE)
    s_lo = x_lo
    s_hi = x_hi
    xp_lo = x_lo
    xp_hi = x_hi
    for k in range(1, ASIN_TERMS):
        xp_lo = (xp_lo * x2_lo) >> P
        xp_hi = cdiv(xp_hi * x2_hi, ONE)
        num = ASIN_NUMS[k]
        den = ASIN_DENS[k]
        s_lo += (xp_lo * num) // den
        s_hi += cdiv(xp_hi * num, den)
    # Tail bound: sum_{k>=N} c_k x^{2k+1} <= c_N * x^{2N+1} / (1 - x^2)
    # For x <= 3/4, 1 - x^2 >= 7/16, so 1/(1-x^2) <= 16/7 <= 3.
    xp_hi = cdiv(xp_hi * x2_hi, ONE)
    tail_hi = cdiv(xp_hi * 3, 2 * ASIN_TERMS + 1)
    return (s_lo, s_hi + tail_hi)


def acos_pt_iv(pi: tuple[int, int], x: int) -> tuple[int, int]:
    """Rigorous enclosure of arccos(x) for x in [-1, 1] (scaled by ONE)."""
    if x >= ONE:
        return (0, 0)
    if x <= -ONE:
        return pi
    half_pi = (pi[0] >> 1, cdiv(pi[1], 2))
    thresh = (7 * ONE) // 10  # 0.7 < 1/sqrt(2) ~ 0.7071
    if x >= 0:
        if x <= thresh:
            a_lo, a_hi = asin_nonneg_small_iv(x, x)
            return (half_pi[0] - a_hi, half_pi[1] - a_lo)
        # acos(x) = asin(sqrt(1 - x^2))
        x2_lo = (x * x) >> P
        x2_hi = cdiv(x * x, ONE)
        omx2_lo = ONE - x2_hi
        omx2_hi = ONE - x2_lo
        if omx2_lo < 0:
            omx2_lo = 0
        s_lo, s_hi = sqrt_iv(omx2_lo, omx2_hi)
        return asin_nonneg_small_iv(s_lo, s_hi)
    else:
        ax = -x
        if ax <= thresh:
            a_lo, a_hi = asin_nonneg_small_iv(ax, ax)
            return (half_pi[0] + a_lo, half_pi[1] + a_hi)
        # acos(-ax) = pi - asin(sqrt(1 - ax^2))
        x2_lo = (ax * ax) >> P
        x2_hi = cdiv(ax * ax, ONE)
        omx2_lo = ONE - x2_hi
        omx2_hi = ONE - x2_lo
        if omx2_lo < 0:
            omx2_lo = 0
        s_lo, s_hi = sqrt_iv(omx2_lo, omx2_hi)
        a_lo, a_hi = asin_nonneg_small_iv(s_lo, s_hi)
        return (pi[0] - a_hi, pi[1] - a_lo)


def acos_iv(pi: tuple[int, int], x_lo: int, x_hi: int) -> tuple[int, int]:
    """arccos is strictly decreasing on [-1, 1]."""
    lo, _ = acos_pt_iv(pi, x_hi)
    _, hi = acos_pt_iv(pi, x_lo)
    return (lo, hi)


def lens2_iv(pi: tuple[int, int], R2: int, d: int) -> tuple[int, int]:
    """Rigorous enclosure of |B(0, 1) cap B(d*e1, R2)| in R^2 for 0 < R2 <= d, d >= 1, 1 + R2 > d."""
    if d >= ONE + R2:
        return (0, 0)
    if d <= abs(ONE - R2):
        rmin = R2 if R2 < ONE else ONE
        r2_lo = (rmin * rmin) >> P
        r2_hi = cdiv(rmin * rmin, ONE)
        return ((pi[0] * r2_lo) >> P, cdiv(pi[1] * r2_hi, ONE))

    d2_lo = (d * d) >> P
    d2_hi = cdiv(d * d, ONE)
    r2_lo = (R2 * R2) >> P
    r2_hi = cdiv(R2 * R2, ONE)

    # c1 = (d^2 + 1 - R2^2) / (2*d)
    c1_num_lo = d2_lo + ONE - r2_hi
    c1_num_hi = d2_hi + ONE - r2_lo
    c1_lo = (c1_num_lo << P) // (2 * d)
    c1_hi = cdiv(c1_num_hi << P, 2 * d)
    if c1_lo < -ONE:
        c1_lo = -ONE
    if c1_hi > ONE:
        c1_hi = ONE

    # c2 = (d^2 + R2^2 - 1) / (2*d*R2)
    c2_num_lo = d2_lo + r2_lo - ONE
    c2_num_hi = d2_hi + r2_hi - ONE
    den2_lo = (2 * d * R2) >> P
    den2_hi = cdiv(2 * d * R2, ONE)
    # Handle sign of c2_num carefully
    if c2_num_lo >= 0:
        c2_lo = (c2_num_lo << P) // den2_hi
    else:
        c2_lo = (c2_num_lo << P) // den2_lo
    if c2_num_hi >= 0:
        c2_hi = cdiv(c2_num_hi << P, den2_lo)
    else:
        c2_hi = cdiv(c2_num_hi << P, den2_hi)
    if c2_lo < -ONE:
        c2_lo = -ONE
    if c2_hi > ONE:
        c2_hi = ONE

    ac1 = acos_iv(pi, c1_lo, c1_hi)
    ac2 = acos_iv(pi, c2_lo, c2_hi)
    t2 = mul_nn((r2_lo, r2_hi), ac2)

    # Heron: (-d + 1 + R2) * (d + 1 - R2) * (d - 1 + R2) * (d + 1 + R2)
    f1 = ONE + R2 - d
    f2 = d + ONE - R2
    f3 = d - ONE + R2
    f4 = d + ONE + R2
    if f1 <= 0 or f2 <= 0 or f3 <= 0:
        h_lo, h_hi = 0, 0
    else:
        p12_lo = (f1 * f2) >> P
        p12_hi = cdiv(f1 * f2, ONE)
        p34_lo = (f3 * f4) >> P
        p34_hi = cdiv(f3 * f4, ONE)
        h_arg_lo = (p12_lo * p34_lo) >> P
        h_arg_hi = cdiv(p12_hi * p34_hi, ONE)
        h_lo, h_hi = sqrt_iv(h_arg_lo, h_arg_hi)

    lo = ac1[0] + t2[0] - cdiv(h_hi, 2)
    hi = ac1[1] + t2[1] - (h_lo >> 1)
    if lo < 0:
        lo = 0
    return (lo, hi)


def g1_2d_iv(pi: tuple[int, int], pi32: tuple[int, int], v: int) -> tuple[int, int]:
    """g_1(v) = pi^{3/2} / (2 * (pi + v)^{3/2})."""
    s = (pi[0] + v, pi[1] + v)
    sq = sqrt_iv(s[0], s[1])
    s32 = mul_nn(s, sq)
    return div_pp(pi32, (2 * s32[0], 2 * s32[1]))


def g3_2d_iv(pi: tuple[int, int], pi32: tuple[int, int], v: int) -> tuple[int, int]:
    """g_3(v) = 3 * pi^{3/2} / (4 * (pi + v)^{5/2})."""
    s = (pi[0] + v, pi[1] + v)
    s2 = mul_nn(s, s)
    sq = sqrt_iv(s[0], s[1])
    s52 = mul_nn(s2, sq)
    return div_pp((3 * pi32[0], 3 * pi32[1]), (4 * s52[0], 4 * s52[1]))


def compute_vertex_lb_2d_intiv(pi: tuple[int, int], a_q: Fraction, xcut_q: Fraction, nx: int, ns: int) -> int:
    if not (Fraction(0) < a_q < Fraction(1)):
        fail("a must be in (0, 1)")
    if not (Fraction(0) < xcut_q < a_q):
        fail("xcut must be in (0, a)")
    if nx < 20 or ns < 20:
        fail("grid too coarse")

    pi_sqrt = sqrt_iv(pi[0], pi[1])
    pi32 = mul_nn(pi, pi_sqrt)
    g1_0 = (ONE >> 1, ONE >> 1)  # exact 1/2!
    oma_q = Fraction(1) - a_q
    inv_a_q = Fraction(a_q.denominator, a_q.numerator)
    inv_oma_q = Fraction(oma_q.denominator, oma_q.numerator)

    # 1. Fine 1D main integral on [0, xcut] (6000 monotone right-endpoint cells)
    n_main = 6000
    dxm_q = xcut_q * Fraction(1, n_main)
    dxm_lo, _ = q_iv(dxm_q)
    main_lo = 0
    for i in range(n_main):
        x1_q = dxm_q * (i + 1)
        b_q = Fraction(1) - x1_q * inv_a_q
        b_lo, _ = q_iv(b_q)
        b2_lo = (b_lo * b_lo) >> P
        L = lens2_iv(pi, b_lo, ONE)
        B_lo = ((pi[0] * b2_lo) >> P) - L[1]
        if B_lo < 0:
            B_lo = 0
        g1_B = g1_2d_iv(pi, pi32, B_lo)
        diff_lo = g1_0[0] - g1_B[1]
        if diff_lo > 0:
            main_lo += (diff_lo * dxm_lo) >> P

    # 2. 2D inner integral upper bound on [0, xcut] x [1, m(x1)] using quadratic s-grid
    dx_q = xcut_q * Fraction(1, nx)
    _, dx_hi = q_iv(dx_q)
    inner_tot_ub = 0
    ns2 = ns * ns

    for ix in range(nx):
        x0_q = dx_q * ix
        x1_q = dx_q * (ix + 1)
        b_lo, _ = q_iv(Fraction(1) - x1_q * inv_a_q)
        _, b_hi = q_iv(Fraction(1) - x0_q * inv_a_q)

        b_hi_2 = cdiv(b_hi * b_hi, ONE)
        L_hi = lens2_iv(pi, b_hi, ONE)
        B_max = cdiv(pi[1] * b_hi_2, ONE) - L_hi[0]
        if B_max < 0:
            B_max = 0

        _, m_hi = q_iv(Fraction(1) + x1_q * inv_oma_q)
        span = m_hi - ONE

        inner_ub = 0
        for js in range(ns):
            s0 = ONE + (span * js * js) // ns2
            s1 = ONE + cdiv(span * (js + 1) * (js + 1), ns2)
            if s1 <= s0:
                continue

            c_min = b_lo + ((s0 - ONE) * a_q.denominator) // a_q.numerator
            if c_min < 0:
                c_min = 0

            c2_lo = (c_min * c_min) >> P
            L_A = lens2_iv(pi, c_min, s0)
            A_min = ((pi[0] * c2_lo) >> P) - L_A[1]
            if A_min < 0:
                A_min = 0

            # U_max on [s0, s1] with c = c_min: s1/2 + max((1-c_min^2)/(2*s0), (1-c_min^2)/(2*s1))
            omc2 = ONE - c2_lo
            if omc2 >= 0:
                t2_hi = cdiv(omc2 << P, 2 * s0)
            else:
                t2_hi = cdiv(omc2 << P, 2 * s1)
            U_hi = cdiv(s1, 2) + t2_hi
            if U_hi > ONE:
                U_hi = ONE
            if U_hi < -ONE:
                U_hi = -ONE
            ac_lo, _ = acos_pt_iv(pi, U_hi)
            # J_hi = 1 - ac_lo / pi_hi
            J_hi = ONE - ((ac_lo << P) // pi[1])
            if J_hi <= 0:
                continue

            g3_a = g3_2d_iv(pi, pi32, A_min)
            g3_ab = g3_2d_iv(pi, pi32, A_min + B_max)
            diff_hi = g3_a[1] - g3_ab[0]
            if diff_hi <= 0:
                continue

            # Exact integral of s over [s0, s1] is (s1^2 - s0^2) / 2
            s0_2 = (s0 * s0) >> P
            s1_2 = cdiv(s1 * s1, ONE)
            s_int_hi = cdiv(s1_2 - s0_2, 2)
            p1 = cdiv(s_int_hi * J_hi, ONE)
            inner_ub += cdiv(p1 * diff_hi, ONE)

        inner_tot_ub += cdiv(inner_ub * dx_hi, ONE)

    # E^0[p_0] >= 1/4 + (main_lo - 2*pi*inner_tot_ub) / 2
    sub_hi = cdiv(2 * pi[1] * inner_tot_ub, ONE)
    lam_lo = main_lo - sub_hi
    return (ONE >> 2) + (lam_lo >> 1)


def compute_blossom_lb_2d_intiv(pi: tuple[int, int], a_q: Fraction, nu: int, nv: int) -> int:
    if nu < 10 or nv < 10:
        fail("blossom grid too coarse")
    oma_q = Fraction(1) - a_q
    a_lo, _ = q_iv(a_q)
    oma_lo, _ = q_iv(oma_q)

    half = ONE >> 1
    du_lo = half // nu
    sqrt3_lo, _ = sqrt_iv(3 * ONE, 3 * ONE)
    v_top_lo = sqrt3_lo >> 1
    dv_lo = v_top_lo // nv
    area_lo = (du_lo * dv_lo) >> P
    jung_hi = cdiv(ONE << P, sqrt3_lo)

    int_lo = 0
    for iu in range(nu):
        u0 = half + (half * iu) // nu
        u1 = half + cdiv(half * (iu + 1), nu)
        u0_sq = (u0 * u0) >> P
        u1_sq = cdiv(u1 * u1, ONE)
        omu0 = ONE - u0
        omu1 = ONE - u1
        omu1_sq = (omu1 * omu1) >> P
        omu0_sq = cdiv(omu0 * omu0, ONE)

        for iv in range(nv):
            v0 = (v_top_lo * iv) // nv
            v1 = (v_top_lo * (iv + 1)) // nv
            if v0 <= 0 or v1 <= v0:
                continue
            v0_sq = (v0 * v0) >> P
            v1_sq = cdiv(v1 * v1, ONE)
            if u1_sq + v1_sq > ONE:
                continue

            d0z_lo, _ = sqrt_iv(u0_sq + v0_sq, u0_sq + v0_sq)
            _, d0z_hi = sqrt_iv(u1_sq + v1_sq, u1_sq + v1_sq)
            if d0z_hi > ONE:
                d0z_hi = ONE
            d1z_lo, _ = sqrt_iv(omu1_sq + v0_sq, omu1_sq + v0_sq)
            _, d1z_hi = sqrt_iv(omu0_sq + v1_sq, omu0_sq + v1_sq)

            rz_lo = d0z_lo if d0z_lo < d1z_lo else d1z_lo
            h0_a = ONE - ((a_lo * d1z_lo) >> P)
            h0_b = d0z_hi - ((a_lo * rz_lo) >> P)
            h0_hi = h0_a if h0_a < h0_b else h0_b

            h1_a = ONE - ((a_lo * d0z_lo) >> P)
            h1_b = d1z_hi - ((a_lo * rz_lo) >> P)
            h1_hi = h1_a if h1_a < h1_b else h1_b

            hz_a = d0z_hi - ((a_lo * d0z_lo) >> P)
            hz_b = d1z_hi - ((a_lo * d1z_lo) >> P)
            hz_hi = hz_a if hz_a < hz_b else hz_b

            H_hi = h0_hi
            if h1_hi > H_hi:
                H_hi = h1_hi
            if hz_hi > H_hi:
                H_hi = hz_hi

            t0_hi = cdiv(H_hi << P, oma_lo)
            if t0_hi < ONE:
                t0_hi = ONE

            if cdiv(d0z_hi * d0z_hi, ONE) + cdiv(d1z_hi * d1z_hi, ONE) <= ONE:
                rmeb_hi = half
            else:
                rcirc_hi = cdiv(cdiv(d0z_hi * d1z_hi, ONE) << P, 2 * v0)
                rmeb_hi = rcirc_hi if rcirc_hi > half else half
                if rmeb_hi > jung_hi:
                    rmeb_hi = jung_hi

            den = t0_hi + rmeb_hi
            den2 = cdiv(den * den, ONE)
            den4 = cdiv(den2 * den2, ONE)
            int_lo += (area_lo << P) // den4

    # Prefactor: 3 * (1 - a) / (32 * pi)
    pref_lo = ((3 * oma_lo) << P) // (32 * pi[1])
    return (pref_lo * int_lo) >> P


def verify_witness(data: dict) -> dict:
    if data.get("constant") != "C_113a":
        fail("wrong constant id")
    prev = parse_rat(data, "previous_record_num", "previous_record_den")
    target = parse_rat(data, "target_lb_num", "target_lb_den")
    a_q = parse_rat(data, "a_num", "a_den")
    xcut_q = parse_rat(data, "xcut_num", "xcut_den")
    if not (target > prev):
        fail("target does not strictly improve previous record")

    nx = int(data["vertex_grid"]["nx_intiv"])
    ns = int(data["vertex_grid"]["ns_intiv"])
    nu = int(data["blossom_grid"]["nu"])
    nv = int(data["blossom_grid"]["nv"])

    pi = pi_iv()
    v_lo = compute_vertex_lb_2d_intiv(pi, a_q, xcut_q, nx, ns)
    b_lo = compute_blossom_lb_2d_intiv(pi, a_q, nu, nv)
    tot_lo = v_lo + b_lo
    _, t_hi = q_iv(target)

    if not (tot_lo > t_hi):
        fail(f"certified tot_lo <= target_hi (diff={tot_lo - t_hi})")

    def fmt(val: int, digits: int = 10) -> str:
        sc = 10 ** digits
        s = (val * sc) // ONE
        return f"{s // sc}.{s % sc:0{digits}d}"

    return {
        "vertex_lb": fmt(v_lo, 10),
        "blossom_lb": fmt(b_lo, 10),
        "total_lb": fmt(tot_lo, 10),
        "target": str(target),
        "margin": fmt(tot_lo - t_hi, 10),
    }


def ast_audit() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail("AST audit: ast.Assert found")
        if isinstance(node, ast.Div):
            fail("AST audit: ast.Div found")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            fail(f"AST audit: float literal {node.value!r} found")


def run_negative_controls(base_data: dict) -> int:
    def cp():
        return json.loads(json.dumps(base_data))

    bad = [
        ("wrong_constant", {**cp(), "constant": "C_113b"}, "wrong constant"),
        ("target_too_high", {**cp(), "target_lb_num": "27395"}, "certified"),
        ("target_eq_prev", {**cp(), "target_lb_num": "68848456021124329303", "target_lb_den": "251658240000000000000"}, "strictly improve"),
        ("a_zero", {**cp(), "a_num": "0"}, "a must be"),
        ("a_one", {**cp(), "a_num": "20"}, "a must be"),
        ("a_neg", {**cp(), "a_num": "-1"}, "a must be"),
        ("xcut_ge_a", {**cp(), "xcut_num": "900"}, "xcut must be"),
        ("xcut_zero", {**cp(), "xcut_num": "0"}, "xcut must be"),
        ("neg_den", {**cp(), "a_den": "-20"}, "positive"),
        ("non_str", {**cp(), "a_num": 17}, "must be strings"),
        ("coarse_nx", {**cp(), "vertex_grid": {**base_data["vertex_grid"], "nx_intiv": 5}}, "coarse"),
        ("coarse_ns", {**cp(), "vertex_grid": {**base_data["vertex_grid"], "ns_intiv": 5}}, "coarse"),
    ]
    rejected = 0
    for label, item, expected_substr in bad:
        try:
            verify_witness(item)
        except (RuntimeError, ValueError) as exc:
            if expected_substr not in str(exc):
                fail(f"negative control {label} failed for wrong reason: {exc}")
            rejected += 1
        else:
            fail(f"negative control {label} was ACCEPTED")
    return rejected


def main() -> None:
    ast_audit()
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent.joinpath("witness_c113a.json")
    data = json.loads(p.read_text(encoding="utf-8"))
    res = verify_witness(data)
    rej = run_negative_controls(data)
    print("C_113a VERIFIER 1 (PURE-STDLIB 96-BIT INTIV) PASS")
    for k, v in res.items():
        print(f"  {k}: {v}")
    print("  AST audit: PASS (0 asserts, 0 float literals, 0 ast.Div)")
    print(f"  Negative controls rejected: {rej}/12")


if __name__ == "__main__":
    main()
