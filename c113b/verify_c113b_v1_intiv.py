#!/usr/bin/env python3
"""
verify_c113b_v1_intiv.py -- Standalone Verifier 1 (pure Python 3 stdlib, zero-float,
zero-division, zero-assert, 96-bit outward-rounded integer intervals) for Wave 40 C_113b
(3D random Euclidean minimum matching constant lower bound).

Usage:
    python3 -B -O -I -S verify_c113b_v1_intiv.py [witness_c113b.json]

Computes pi (Machin), ln(2) and ln(z) (atanh series), Gamma(4/3) (Stirling asymptotic
enclosure at z = 31/3 with rigorous Bernoulli remainder), and cbrt (exact integer cube root)
entirely from scratch in integer arithmetic. Zero shared code with verify_c113b_v2_arb.py.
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
        fail("isqrt of negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def icbrt_floor(n: int) -> int:
    if n < 0:
        fail("icbrt of negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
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


def cbrt_iv(a_lo: int, a_hi: int) -> tuple[int, int]:
    if a_lo < 0:
        fail("cbrt_iv negative")
    sh = 2 * P
    lo = icbrt_floor(a_lo << sh)
    hi_in = a_hi << sh
    hi = icbrt_floor(hi_in)
    if hi * hi * hi < hi_in:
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


def ln_pos_iv(x_iv: tuple[int, int]) -> tuple[int, int]:
    """Rigorous enclosure of ln(x) for x > 0 using range reduction by 2 and atanh series."""
    if x_iv[0] <= 0:
        fail("ln_pos_iv requires positive input")
    # Compute ln(2) = 2 * atanh(1/3) = 2 * sum_{j>=0} 1/((2j+1) * 3^{2j+1})
    ln2_lo = 0
    ln2_hi = 0
    p3 = 3
    for j in range(42):
        den = (2 * j + 1) * p3
        ln2_lo += (2 * ONE) // den
        ln2_hi += cdiv(2 * ONE, den)
        p3 *= 9
    # Geometric tail <= 2 / ((2*42+1) * 3^{85}) * (9/8)
    ln2_hi += cdiv(2 * 9 * ONE, 8 * 85 * p3)

    # Reduce x into [3/4, 3/2] by powers of 2
    k = 0
    lo, hi = x_iv
    three_halves = (3 * ONE) >> 1
    three_quarters = (3 * ONE) >> 2
    while hi > three_halves:
        lo = lo >> 1
        hi = cdiv(hi, 2)
        k += 1
    while lo < three_quarters:
        lo = lo << 1
        hi = hi << 1
        k -= 1

    # ln(u) = 2 * sum_{j>=0} y^{2j+1} / (2j+1), y = (u - 1)/(u + 1)
    # Since ln is increasing, evaluate at endpoints lo and hi!
    def ln_endpoint(u: int) -> tuple[int, int]:
        # y = (u - ONE) / (u + ONE)
        num = u - ONE
        den = u + ONE
        neg = num < 0
        anum = -num if neg else num
        y_lo = (anum << P) // den
        y_hi = cdiv(anum << P, den)
        y2_lo = (y_lo * y_lo) >> P
        y2_hi = cdiv(y_hi * y_hi, ONE)
        s_lo = 0
        s_hi = 0
        yp_lo = y_lo
        yp_hi = y_hi
        for j in range(36):
            d = 2 * j + 1
            s_lo += (2 * yp_lo) // d
            s_hi += cdiv(2 * yp_hi, d)
            yp_lo = (yp_lo * y2_lo) >> P
            yp_hi = cdiv(yp_hi * y2_hi, ONE)
        # Tail bound: |y| <= 1/3 -> sum <= 2 * yp_hi / (73 * (1 - 1/9)) = 9 * yp_hi / (4 * 73)
        s_hi += cdiv(9 * yp_hi, 4 * 73)
        if neg:
            return (-s_hi, -s_lo)
        return (s_lo, s_hi)

    l_lo, _ = ln_endpoint(lo)
    _, l_hi = ln_endpoint(hi)
    if k >= 0:
        return (l_lo + k * ln2_lo, l_hi + k * ln2_hi)
    return (l_lo + k * ln2_hi, l_hi + k * ln2_lo)


def exp_iv(x_iv: tuple[int, int]) -> tuple[int, int]:
    """Rigorous enclosure of exp(x) for real x via halving to |y| <= 1/4 and Taylor series."""
    def exp_pt(x: int) -> tuple[int, int]:
        neg = x < 0
        ax = -x if neg else x
        k = 0
        y_lo = ax
        y_hi = ax
        qtr = ONE >> 2
        while y_hi > qtr:
            y_lo = y_lo >> 1
            y_hi = cdiv(y_hi, 2)
            k += 1
        # exp(y) = sum_{j=0}^{27} y^j/j! + R, 0 <= R <= y^28/28! * (4/3)
        s_lo = ONE
        s_hi = ONE
        t_lo = ONE
        t_hi = ONE
        for j in range(1, 28):
            t_lo = (t_lo * y_lo) // (j * ONE)
            t_hi = cdiv(t_hi * y_hi, j * ONE)
            s_lo += t_lo
            s_hi += t_hi
        rem_hi = cdiv(t_hi * y_hi * 4, 28 * 3 * ONE)
        s_hi += rem_hi
        for _ in range(k):
            s_lo = (s_lo * s_lo) >> P
            s_hi = cdiv(s_hi * s_hi, ONE)
        if neg:
            return ((ONE << P) // s_hi, cdiv(ONE << P, s_lo))
        return (s_lo, s_hi)

    e_lo, _ = exp_pt(x_iv[0])
    _, e_hi = exp_pt(x_iv[1])
    return (e_lo, e_hi)


def gamma_4_3_iv(pi: tuple[int, int]) -> tuple[int, int]:
    """
    Rigorous enclosure of Gamma(4/3) using Stirling's asymptotic series at z = 31/3 = 10 + 1/3:
      ln Gamma(z) = (z - 1/2) ln z - z + (1/2) ln(2*pi) + 1/(12z) - 1/(360z^3) + 1/(1260z^5) - 1/(1680z^7) + R
    where 0 < R < 1/(1188 * z^9) (alternating Stirling remainder theorem for real z > 0).
    Then Gamma(4/3) = Gamma(31/3) / prod_{j=1}^9 (j + 1/3).
    """
    z_q = Fraction(31, 3)
    z_iv = q_iv(z_q)
    ln_z = ln_pos_iv(z_iv)
    two_pi = (2 * pi[0], 2 * pi[1])
    ln_2pi = ln_pos_iv(two_pi)

    # (z - 1/2) * ln(z) = (59/6) * ln(z)
    c_z = q_iv(Fraction(59, 6))
    t1 = mul_nn(c_z, ln_z)
    # (1/2) * ln(2*pi)
    t2 = (ln_2pi[0] >> 1, cdiv(ln_2pi[1], 2))

    # Stirling Bernoulli terms (exact rationals, z_q = 31/3 -> 1/z_q = 3/31)
    iz = Fraction(3, 31)
    iz2 = iz * iz
    iz3 = iz * iz2
    iz5 = iz3 * iz2
    iz7 = iz5 * iz2
    iz9 = iz7 * iz2
    st_lo_q = Fraction(1, 12) * iz - Fraction(1, 360) * iz3 + Fraction(1, 1260) * iz5 - Fraction(1, 1680) * iz7
    st_hi_q = st_lo_q + Fraction(1, 1188) * iz9
    st_lo, _ = q_iv(st_lo_q)
    _, st_hi = q_iv(st_hi_q)

    ln_g_lo = t1[0] - z_iv[1] + t2[0] + st_lo
    ln_g_hi = t1[1] - z_iv[0] + t2[1] + st_hi
    g_31_3 = exp_iv((ln_g_lo, ln_g_hi))

    # prod_{j=1}^9 (j + 1/3) = prod_{j=1}^9 (3j + 1) / 3^9
    prod_num = 1
    for j in range(1, 10):
        prod_num *= (3 * j + 1)
    prod_den = 3 ** 9
    # Gamma(4/3) = Gamma(31/3) * prod_den / prod_num
    return ((g_31_3[0] * prod_den) // prod_num, cdiv(g_31_3[1] * prod_den, prod_num))


def lens3_iv(pi: tuple[int, int], R2: tuple[int, int], d: tuple[int, int]) -> tuple[int, int]:
    """
    Rigorous enclosure of lens3(1, R2, d) = pi * (1 + R2 - d)^2 * (d^2 + 2d(1+R2) - 3(1-R2)^2) / (12*d)
    for 0 <= R2 <= d and d >= 1 (with 1 + R2 >= d).
    """
    # s1 = 1 + R2 - d >= 0
    s1_lo = ONE + R2[0] - d[1]
    s1_hi = ONE + R2[1] - d[0]
    if s1_lo < 0:
        s1_lo = 0
    if s1_hi <= 0:
        return (0, 0)
    s1_sq = ((s1_lo * s1_lo) >> P, cdiv(s1_hi * s1_hi, ONE))

    # s2 = d^2 + 2d(1+R2) - 3(1-R2)^2
    d2 = ((d[0] * d[0]) >> P, cdiv(d[1] * d[1], ONE))
    one_p_r = (ONE + R2[0], ONE + R2[1])
    two_d_r = (2 * ((d[0] * one_p_r[0]) >> P), 2 * cdiv(d[1] * one_p_r[1], ONE))

    # (1 - R2)^2: note 1 - R2 may change sign if R2 > 1
    omr_lo = ONE - R2[1]
    omr_hi = ONE - R2[0]
    if omr_lo <= 0 and omr_hi >= 0:
        omr_sq_lo = 0
        m_abs = -omr_lo if -omr_lo > omr_hi else omr_hi
        omr_sq_hi = cdiv(m_abs * m_abs, ONE)
    elif omr_lo > 0:
        omr_sq_lo = (omr_lo * omr_lo) >> P
        omr_sq_hi = cdiv(omr_hi * omr_hi, ONE)
    else:
        omr_sq_lo = (omr_hi * omr_hi) >> P
        omr_sq_hi = cdiv(omr_lo * omr_lo, ONE)

    s2_lo = d2[0] + two_d_r[0] - 3 * omr_sq_hi
    s2_hi = d2[1] + two_d_r[1] - 3 * omr_sq_lo
    if s2_lo < 0:
        s2_lo = 0
    if s2_hi < 0:
        s2_hi = 0

    num = mul_nn(pi, mul_nn(s1_sq, (s2_lo, s2_hi)))
    den = (12 * d[0], 12 * d[1])
    return div_pp(num, den)


def g1_3d_iv(K: tuple[int, int], G43: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    """g_1(v) = K * Gamma(4/3) / (K + v)^{4/3}."""
    s = (K[0] + v[0], K[1] + v[1])
    s_cbrt = cbrt_iv(s[0], s[1])
    s_43 = mul_nn(s, s_cbrt)
    return div_pp(mul_nn(K, G43), s_43)


def g4_3d_iv(K: tuple[int, int], G73: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    """g_4(v) = K * Gamma(7/3) / (K + v)^{7/3}."""
    s = (K[0] + v[0], K[1] + v[1])
    s2 = mul_nn(s, s)
    s_cbrt = cbrt_iv(s[0], s[1])
    s_73 = mul_nn(s2, s_cbrt)
    return div_pp(mul_nn(K, G73), s_73)


def compute_vertex_lb_3d_intiv(pi: tuple[int, int], K: tuple[int, int], G43: tuple[int, int],
                               a_q: Fraction, xcut_q: Fraction, nx: int, ns: int) -> int:
    if not (Fraction(0) < a_q < Fraction(1)):
        fail("a must be in (0, 1)")
    if not (Fraction(0) < xcut_q < a_q):
        fail("xcut must be in (0, a)")
    if nx < 20 or ns < 20:
        fail("grid too coarse")

    G73 = ((4 * G43[0]) // 3, cdiv(4 * G43[1], 3))
    g1_0 = g1_3d_iv(K, G43, (0, 0))
    oma_q = Fraction(1) - a_q
    inv_a_q = Fraction(a_q.denominator, a_q.numerator)
    inv_oma_q = Fraction(oma_q.denominator, oma_q.numerator)

    # 1. Fine 1D main integral on [0, xcut] (12000 monotone right-endpoint cells)
    n_main = 12000
    dxm_q = xcut_q * Fraction(1, n_main)
    dxm_lo, _ = q_iv(dxm_q)
    main_lo = 0
    for i in range(n_main):
        x1_q = dxm_q * (i + 1)
        b_q = Fraction(1) - x1_q * inv_a_q
        b_iv = q_iv(b_q)
        b3 = mul_nn(mul_nn(b_iv, b_iv), b_iv)
        Kb3 = mul_nn(K, b3)
        L = lens3_iv(pi, b_iv, (ONE, ONE))
        B_lo = Kb3[0] - L[1]
        if B_lo < 0:
            B_lo = 0
        g1_B = g1_3d_iv(K, G43, (B_lo, B_lo))
        diff_lo = g1_0[0] - g1_B[1]
        if diff_lo > 0:
            main_lo += (diff_lo * dxm_lo) >> P

    # 2. 2D inner integral upper bound on [0, xcut] x [1, m(x1)] using quadratic s-grid
    dx_q = xcut_q * Fraction(1, nx)
    _, dx_hi = q_iv(dx_q)
    inner_tot_ub = 0

    # Precompute quadratic grid weights t_j^2 = (j/ns)^2 in Fraction-free integer arithmetic
    ns2 = ns * ns
    for ix in range(nx):
        x0_q = dx_q * ix
        x1_q = dx_q * (ix + 1)
        b_lo_q = Fraction(1) - x1_q * inv_a_q
        b_hi_q = Fraction(1) - x0_q * inv_a_q
        b_lo_iv = q_iv(b_lo_q)
        b_hi_iv = q_iv(b_hi_q)

        b_hi_3 = mul_nn(mul_nn(b_hi_iv, b_hi_iv), b_hi_iv)
        Kb_hi_3 = mul_nn(K, b_hi_3)
        L_hi = lens3_iv(pi, b_hi_iv, (ONE, ONE))
        B_max = Kb_hi_3[1] - L_hi[0]
        if B_max < 0:
            B_max = 0

        m_hi_q = Fraction(1) + x1_q * inv_oma_q
        _, m_hi = q_iv(m_hi_q)
        span = m_hi - ONE

        inner_ub = 0
        for js in range(ns):
            # Quadratic spacing: s_j = 1 + span * j^2 / ns^2
            s0 = ONE + (span * js * js) // ns2
            s1 = ONE + cdiv(span * (js + 1) * (js + 1), ns2)
            ds_hi = s1 - s0
            if ds_hi <= 0:
                continue

            # c_min = b_lo + (s0 - 1)/a
            sm1_lo = s0 - ONE
            c_min = b_lo_iv[0] + (sm1_lo * a_q.denominator) // a_q.numerator
            if c_min < 0:
                c_min = 0

            # A(s, c) >= A(s0, c_min)
            c_iv = (c_min, c_min)
            c3 = mul_nn(mul_nn(c_iv, c_iv), c_iv)
            Kc3 = mul_nn(K, c3)
            L_A = lens3_iv(pi, c_iv, (s0, s0))
            A_min = Kc3[0] - L_A[1]
            if A_min < 0:
                A_min = 0

            # J(s, c) = (1 + (s^2 + 1 - c^2)/(2s)) / 2
            # For fixed c_min, U(s) = s/2 + (1 - c_min^2)/(2s).
            # Bound U_max on [s0, s1]: s1/2 + max((1-c_min^2)/(2*s0), (1-c_min^2)/(2*s1))
            cmin_sq_lo = (c_min * c_min) >> P
            omc2 = ONE - cmin_sq_lo
            if omc2 >= 0:
                term2_hi = cdiv(omc2 << P, 2 * s0)
            else:
                term2_hi = cdiv(omc2 << P, 2 * s1)
            U_hi = cdiv(s1, 2) + term2_hi
            if U_hi > ONE:
                U_hi = ONE
            J_hi = cdiv(ONE + U_hi, 2)
            if J_hi <= 0:
                continue

            # g4(A_min) - g4(A_min + B_max)
            g4_a = g4_3d_iv(K, G73, (A_min, A_min))
            g4_ab = g4_3d_iv(K, G73, (A_min + B_max, A_min + B_max))
            diff_hi = g4_a[1] - g4_ab[0]
            if diff_hi <= 0:
                continue

            # Exact integral of s^2 over [s0, s1] is (s1^3 - s0^3) / 3
            s0_3 = ((s0 * s0) >> P) * s0 >> P
            s1_3 = cdiv(cdiv(s1 * s1, ONE) * s1, ONE)
            s2_int_hi = cdiv(s1_3 - s0_3, 3)
            p1 = cdiv(s2_int_hi * J_hi, ONE)
            inner_ub += cdiv(p1 * diff_hi, ONE)

        inner_tot_ub += cdiv(inner_ub * dx_hi, ONE)

    # E^0[p_0] >= g1_0/2 + (main_lo - 4*pi*inner_tot_ub) / 2
    four_pi_hi = 4 * pi[1]
    sub_hi = cdiv(four_pi_hi * inner_tot_ub, ONE)
    lam_lo = main_lo - sub_hi
    return (g1_0[0] + lam_lo) >> 1


def compute_blossom_lb_3d_intiv(pi: tuple[int, int], K: tuple[int, int], G43: tuple[int, int],
                                a_q: Fraction, nu: int, nv: int) -> int:
    if nu < 10 or nv < 10:
        fail("blossom grid too coarse")
    oma_q = Fraction(1) - a_q
    a_lo, a_hi = q_iv(a_q)
    oma_lo, _ = q_iv(oma_q)

    half = ONE >> 1
    du_lo = half // nu
    # rho_top = sqrt(3)/2
    sqrt3_lo, sqrt3_hi = sqrt_iv(3 * ONE, 3 * ONE)
    rho_top_lo = sqrt3_lo >> 1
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
            r0 = (rho_top_lo * iv) // nv
            r1 = (rho_top_lo * (iv + 1)) // nv
            if r0 <= 0 or r1 <= r0:
                continue
            r0_sq = (r0 * r0) >> P
            r1_sq = cdiv(r1 * r1, ONE)
            if u1_sq + r1_sq > ONE:
                continue

            d0z_lo, _ = sqrt_iv(u0_sq + r0_sq, u0_sq + r0_sq)
            _, d0z_hi = sqrt_iv(u1_sq + r1_sq, u1_sq + r1_sq)
            if d0z_hi > ONE:
                d0z_hi = ONE
            d1z_lo, _ = sqrt_iv(omu1_sq + r0_sq, omu1_sq + r0_sq)
            _, d1z_hi = sqrt_iv(omu0_sq + r1_sq, omu0_sq + r1_sq)

            rz_lo = d0z_lo if d0z_lo < d1z_lo else d1z_lo
            # h0 <= min(1 - a*d1z_lo, d0z_hi - a*rz_lo)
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
                rcirc_hi = cdiv(cdiv(d0z_hi * d1z_hi, ONE) << P, 2 * r0)
                rmeb_hi = rcirc_hi if rcirc_hi > half else half
                if rmeb_hi > jung_hi:
                    rmeb_hi = jung_hi

            den = t0_hi + rmeb_hi
            den2 = cdiv(den * den, ONE)
            den6 = cdiv(cdiv(den2 * den2, ONE) * den2, ONE)
            # int_{r0}^{r1} rho drho = (r1^2 - r0^2) / 2
            r1_sq_lo = (r1 * r1) >> P
            r0_sq_hi = cdiv(r0 * r0, ONE)
            rho_int_lo = (r1_sq_lo - r0_sq_hi) >> 1
            if rho_int_lo > 0:
                num_lo = (du_lo * rho_int_lo) >> P
                int_lo += (num_lo << P) // den6

    # Prefactor: 4 * pi^2 * (1-a) * Gamma(4/3) / (27 * K^{7/3})
    pi2 = mul_nn(pi, pi)
    num_p = mul_nn(mul_nn((4 * pi2[0], 4 * pi2[1]), (oma_lo, oma_lo)), G43)
    K2 = mul_nn(K, K)
    Kc = cbrt_iv(K[0], K[1])
    K73 = mul_nn(K2, Kc)
    den_p = (27 * K73[0], 27 * K73[1])
    pref_lo = (num_p[0] << P) // den_p[1]
    return (pref_lo * int_lo) >> P


def verify_witness(data: dict) -> dict:
    if data.get("constant") != "C_113b":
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
    K = ((4 * pi[0]) // 3, cdiv(4 * pi[1], 3))
    G43 = gamma_4_3_iv(pi)

    v_lo = compute_vertex_lb_3d_intiv(pi, K, G43, a_q, xcut_q, nx, ns)
    b_lo = compute_blossom_lb_3d_intiv(pi, K, G43, a_q, nu, nv)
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
        ("wrong_constant", {**cp(), "constant": "C_113a"}, "wrong constant"),
        ("target_too_high", {**cp(), "target_lb_num": "293700"}, "certified"),
        ("target_eq_prev", {**cp(), "target_lb_num": "2934", "target_lb_den": "10000"}, "strictly improve"),
        ("a_zero", {**cp(), "a_num": "0"}, "a must be"),
        ("a_one", {**cp(), "a_num": "4"}, "a must be"),
        ("a_neg", {**cp(), "a_num": "-3"}, "a must be"),
        ("xcut_ge_a", {**cp(), "xcut_num": "800"}, "xcut must be"),
        ("xcut_zero", {**cp(), "xcut_num": "0"}, "xcut must be"),
        ("neg_den", {**cp(), "a_den": "-4"}, "positive"),
        ("non_str", {**cp(), "a_num": 3}, "must be strings"),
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
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent.joinpath("witness_c113b.json")
    data = json.loads(p.read_text(encoding="utf-8"))
    res = verify_witness(data)
    rej = run_negative_controls(data)
    print("C_113b VERIFIER 1 (PURE-STDLIB 96-BIT INTIV) PASS")
    for k, v in res.items():
        print(f"  {k}: {v}")
    print("  AST audit: PASS (0 asserts, 0 float literals, 0 ast.Div)")
    print(f"  Negative controls rejected: {rej}/12")


if __name__ == "__main__":
    main()
