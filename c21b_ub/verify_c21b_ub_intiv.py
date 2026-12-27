#!/usr/bin/env python3
"""verify_c21b_ub_intiv.py -- Pure Python 3 stdlib outward-rounded integer-interval verifier for C_21b 160d UB.

Runs under: python3 -B -O -I -S verify_c21b_ub_intiv.py
Zero floats, ast.Assert == 0, ast.Div == 0, zero external dependencies.
Uses 800-bit dyadic integer intervals [lo, hi] representing [lo * 2^-P, hi * 2^-P].
"""
import copy
import json
import math
import os
import sys
import time

P = 800
ONE = 1 << P


def fail_unless(cond: bool, tag: str, msg: str) -> None:
    if not cond:
        raise ValueError(f"{tag}: {msg}")


def load_json_strict(raw: str) -> dict:
    def ban_float(s: str):
        raise ValueError(f"FLOAT_BAN: {s}")

    def ban_const(s: str):
        raise ValueError(f"CONST_BAN: {s}")

    def ban_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"DUP_KEY: {k}")
            d[k] = v
        return d

    obj = json.loads(raw, parse_float=ban_float, parse_constant=ban_const, object_pairs_hook=ban_dups)
    fail_unless(isinstance(obj, dict), "ROOT", "Root must be dict")
    return obj


def audit_no_floats(x, path="$") -> None:
    if isinstance(x, float):
        raise ValueError(f"FLOAT_VAL: {path}")
    if isinstance(x, dict):
        for k, v in x.items():
            audit_no_floats(v, f"{path}.{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            audit_no_floats(v, f"{path}[{i}]")


def parse_pos_str(s, lbl: str) -> int:
    fail_unless(isinstance(s, str) and len(s) > 0 and s.isdigit(), "DIGITS", lbl)
    v = int(s)
    fail_unless(v > 0, "POS", lbl)
    return v


def fmt_dec(num: int, k: int) -> str:
    s = str(num)
    if len(s) <= k:
        s = "0" * (k - len(s) + 1) + s
    return s[:-k] + "." + s[-k:]


def fdiv_lo(a: int, b: int) -> int:
    """Floor(a / b) for b > 0."""
    return a // b


def fdiv_hi(a: int, b: int) -> int:
    """Ceil(a / b) for b > 0."""
    return -((-a) // b)


def iv_rat(p: int, q: int) -> tuple:
    fail_unless(q > 0, "RAT_DEN", "q <= 0")
    num = p << P
    return (fdiv_lo(num, q), fdiv_hi(num, q))


def iv_int(n: int) -> tuple:
    v = n << P
    return (v, v)


def iv_add(a: tuple, b: tuple) -> tuple:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple, b: tuple) -> tuple:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple) -> tuple:
    return (-a[1], -a[0])


def iv_mul(a: tuple, b: tuple) -> tuple:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (lo >> P, -((-hi) >> P))


def iv_div(a: tuple, b: tuple) -> tuple:
    fail_unless(b[0] > 0 or b[1] < 0, "DIV_ZERO", "Interval divisor contains 0")
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    # b[0] > 0
    cand_lo = [fdiv_lo(a[0] << P, b[0]), fdiv_lo(a[0] << P, b[1]),
               fdiv_lo(a[1] << P, b[0]), fdiv_lo(a[1] << P, b[1])]
    cand_hi = [fdiv_hi(a[0] << P, b[0]), fdiv_hi(a[0] << P, b[1]),
               fdiv_hi(a[1] << P, b[0]), fdiv_hi(a[1] << P, b[1])]
    return (min(cand_lo), max(cand_hi))


def iv_sqrt_pos(a: tuple) -> tuple:
    fail_unless(a[0] >= 0, "SQRT_NEG", "sqrt of negative")
    lo = math.isqrt(a[0] << P)
    hi_arg = a[1] << P
    hi = math.isqrt(hi_arg)
    if hi * hi < hi_arg:
        hi += 1
    return (lo, hi)


def iv_atan_inv(m: int) -> tuple:
    """Outward-rounded arctan(1/m) for integer m >= 2 via alternating Taylor series."""
    # sum_{k=0}^{K-1} (-1)^k / ((2k+1) m^{2k+1}), alternating decreasing => exact bracket!
    m2 = m * m
    term_lo, term_hi = iv_rat(1, m)
    acc = (0, 0)
    k = 0
    while True:
        denom = 2 * k + 1
        t_lo = fdiv_lo(term_lo, denom)
        t_hi = fdiv_hi(term_hi, denom)
        if k & 1:
            acc = (acc[0] - t_hi, acc[1] - t_lo)
        else:
            acc = (acc[0] + t_lo, acc[1] + t_hi)
        if term_hi <= 1:
            acc = (acc[0] - 1, acc[1] + 1)
            break
        term_lo = fdiv_lo(term_lo, m2)
        term_hi = fdiv_hi(term_hi, m2)
        k += 1
    return acc


def iv_pi() -> tuple:
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = iv_atan_inv(5)
    a239 = iv_atan_inv(239)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


def iv_exp_small_nonneg(x: tuple) -> tuple:
    """exp(x) for 0 <= x <= 1/2 via Taylor series with Lagrange remainder <= x^N / N! * 2."""
    fail_unless(0 <= x[0] and x[1] <= (ONE >> 1), "EXP_SMALL", "x out of [0, 1/2]")
    acc = (ONE, ONE)
    term = (ONE, ONE)
    k = 1
    while True:
        term = iv_mul(term, x)
        term = (fdiv_lo(term[0], k), fdiv_hi(term[1], k))
        acc = iv_add(acc, term)
        # Since x <= 1/2, tail <= term * sum_{j>=1} (1/2)^j / (k+1)^j <= term
        if term[1] <= 1:
            acc = (acc[0], acc[1] + 2)
            break
        k += 1
    return acc


def iv_exp_point(x_int: int) -> tuple:
    """exp(x_int * 2^-P) using halving x -> x / 2^s so |x/2^s| <= 1/2, then squaring s times."""
    if x_int == 0:
        return (ONE, ONE)
    if x_int < 0:
        e_pos = iv_exp_point(-x_int)
        return iv_div((ONE, ONE), e_pos)
    s = 0
    y = x_int
    while y > (ONE >> 1):
        s += 1
        y = x_int >> s
    # exact bracket for x_int / 2^s: [x_int >> s, (x_int + (1<<s) - 1) >> s]
    y_lo = x_int >> s
    y_hi = (x_int + (1 << s) - 1) >> s
    res = iv_exp_small_nonneg((y_lo, y_hi))
    for _ in range(s):
        res = iv_mul(res, res)
    return res


def iv_exp(x: tuple) -> tuple:
    """Monotone exp on [x_lo, x_hi]."""
    lo = iv_exp_point(x[0])[0]
    hi = iv_exp_point(x[1])[1]
    return (lo, hi)


def iv_cos_point(x_int: int, pi_iv: tuple) -> tuple:
    """cos(x_int * 2^-P) via range reduction by 2*pi and halving to |y| <= 1/2, then cos(2t) = 2*cos^2(t) - 1."""
    if x_int < 0:
        x_int = -x_int
    # Halve until x_int / 2^s <= 1/2 (no pi reduction needed! Just s <= 12 halvings!)
    s = 0
    while (x_int >> s) > (ONE >> 1):
        s += 1
    y_lo = x_int >> s
    y_hi = (x_int + (1 << s) - 1) >> s
    # Compute cos([y_lo, y_hi]) on [0, 1/2] where cos is decreasing:
    # cos(y_hi) <= cos(y) <= cos(y_lo)
    # For a single point t in [0, 1/2], alternating Taylor sum_{k>=0} (-1)^k t^{2k}/(2k)!
    def cos_small(t_iv: tuple) -> tuple:
        t2 = iv_mul(t_iv, t_iv)
        acc = (ONE, ONE)
        term = (ONE, ONE)
        k = 1
        while True:
            term = iv_mul(term, t2)
            d = (2 * k - 1) * (2 * k)
            term = (fdiv_lo(term[0], d), fdiv_hi(term[1], d))
            if k & 1:
                acc = iv_sub(acc, term)
            else:
                acc = iv_add(acc, term)
            if term[1] <= 1:
                acc = (acc[0] - 2, acc[1] + 2)
                break
            k += 1
        return acc

    c = cos_small((y_lo, y_hi))
    for _ in range(s):
        c2 = iv_mul(c, c)
        c = (2 * c2[0] - ONE, 2 * c2[1] - ONE)
        c = (max(c[0], -ONE), min(c[1], ONE))
    return c


def iv_cos(x: tuple, pi_iv: tuple) -> tuple:
    """Interval cos on [x_lo, x_hi] using |cos(b) - cos(a)| <= |b - a|."""
    mid = (x[0] + x[1]) >> 1
    rad = (x[1] - x[0] + 1) >> 1
    cm = iv_cos_point(mid, pi_iv)
    return (max(cm[0] - rad, -ONE), min(cm[1] + rad, ONE))


def q15_rep_counts(K: int) -> list:
    counts = [0] * (K + 1)
    n_lim = math.isqrt((4 * K) // 15) + 1
    for n in range(-n_lim, n_lim + 1):
        rem = 4 * K - 15 * n * n
        if rem < 0:
            continue
        r = math.isqrt(rem)
        for m in range((-n - r) // 2 - 1, (-n + r) // 2 + 2):
            v = m * m + m * n + 4 * n * n
            if 1 <= v <= K:
                counts[v] += 1
    return counts


def verify_bundle(cert: dict) -> dict:
    audit_no_floats(cert)
    fail_unless(cert.get("constant") == "C_21b", "CONST", "Expected C_21b")
    fail_unless(cert.get("bound_type") == "upper", "BTYPE", "Expected upper")

    t_num = parse_pos_str(cert.get("t_ub_num"), "t_ub_num")
    t_pow = cert.get("t_ub_den_pow10")
    fail_unless(isinstance(t_pow, int) and not isinstance(t_pow, bool) and t_pow >= 160, "TPOW", "t_pow < 160")
    fail_unless(cert.get("t_ub_decimal") == fmt_dec(t_num, t_pow), "TDEC", "t_ub_decimal mismatch")

    prev_num = parse_pos_str(cert.get("previous_ub_num"), "previous_ub_num")
    prev_pow = cert.get("previous_ub_den_pow10")
    fail_unless(isinstance(prev_pow, int) and not isinstance(prev_pow, bool) and 1 <= prev_pow <= t_pow, "PPOW", "bad prev_pow")
    fail_unless(t_num < prev_num * (10 ** (t_pow - prev_pow)), "IMPROVE", "Does not beat previous UB")

    xm_num = parse_pos_str(cert.get("x_mid_num"), "x_mid_num")
    xm_pow = cert.get("x_mid_den_pow10")
    dx_num = parse_pos_str(cert.get("dx_num"), "dx_num")
    dx_pow = cert.get("dx_den_pow10")
    for nm, pw in [("x_mid_den_pow10", xm_pow), ("dx_den_pow10", dx_pow)]:
        fail_unless(isinstance(pw, int) and not isinstance(pw, bool) and pw >= 1, "POW", nm)

    q = cert.get("quadrature")
    fail_unless(isinstance(q, dict), "Q", "Missing quadrature")
    U_num, U_den = q.get("U_num"), q.get("U_den")
    N, K = q.get("N"), q.get("K")
    v0_num, v0_den = q.get("v0_num"), q.get("v0_den")
    for nm, val in [("U_num", U_num), ("U_den", U_den), ("N", N), ("K", K), ("v0_num", v0_num), ("v0_den", v0_den)]:
        fail_unless(isinstance(val, int) and not isinstance(val, bool) and val > 0, "QINT", nm)
    fail_unless(U_num >= 2 * U_den and N >= 10 and K >= 10, "QRANGE", "Invalid quadrature params")

    pi = iv_pi()
    sqrt15 = iv_sqrt_pos(iv_int(15))
    c0 = iv_div((2 * pi[0], 2 * pi[1]), sqrt15)

    t_ub = iv_rat(t_num, 10 ** t_pow)
    x_mid = iv_rat(xm_num, 10 ** xm_pow)
    dx = iv_rat(dx_num, 10 ** dx_pow)
    x_L = iv_sub(x_mid, dx)
    x_R = iv_add(x_mid, dx)

    box_lo = iv_rat(30434670, 1000000)
    box_hi = iv_rat(30434671, 1000000)
    fail_unless(x_L[0] > box_lo[1] and x_R[1] < box_hi[0], "BOX", "[x_L, x_R] outside marked quartet box")

    U = iv_rat(U_num, U_den)
    h = iv_rat(U_num, U_den * N)
    v0 = iv_rat(v0_num, v0_den)
    pi_4 = (pi[0] >> 2, -((-pi[1]) >> 2))
    fail_unless(v0[0] > 0 and v0[1] < pi_4[0], "V0", "v0 out of range")
    sigma = iv_cos((2 * v0[0], 2 * v0[1]), pi)
    fail_unless(sigma[0] > 0, "SIGMA", "cos(2*v0) <= 0")
    fail_unless(2 * c0[0] * (K + 1) > (5 << P), "KMONO", "Theta monotonicity failed")

    # 1. Theta tail E_theta
    k1 = iv_int(K + 1)
    one_plus = iv_add(iv_int(1), iv_rat(1, K + 1))
    one_plus3 = iv_mul(iv_mul(one_plus, one_plus), one_plus)
    rho_K = iv_mul(one_plus3, iv_exp(iv_neg(c0)))
    fail_unless(rho_K[1] < ONE, "RHOK", "rho_K >= 1")
    c0_sq = iv_mul(c0, c0)
    k1_3 = iv_int((K + 1) ** 3)
    E_th_sup = iv_div(
        iv_mul(iv_mul((36 * c0_sq[0], 36 * c0_sq[1]), k1_3), iv_exp(iv_neg(iv_mul(c0, k1)))),
        iv_sub(iv_int(1), rho_K),
    )
    tU2 = iv_mul(t_ub, iv_mul(U, U))
    E_theta_hi = iv_mul(iv_mul(E_th_sup, U), iv_exp(tU2))[1]

    # 2. Discrete tail E_disc
    e2U = iv_exp((2 * U[0], 2 * U[1]))
    c0_e2U = iv_mul(c0, e2U)
    fail_unless(4 * c0_e2U[0] - 2 * t_ub[1] > 0, "CONC", "Concavity failed")
    exp_neg_c0e2U = iv_exp(iv_neg(c0_e2U))
    denom_tail = iv_sub(iv_int(1), (8 * exp_neg_c0e2U[0], 8 * exp_neg_c0e2U[1]))
    fail_unless(denom_tail[0] > 0, "TDEN", "denom_tail <= 0")
    C_tail = iv_div((36 * c0_sq[0], 36 * c0_sq[1]), denom_tail)
    lam_U = iv_sub((2 * c0_e2U[0], 2 * c0_e2U[1]), iv_add(iv_int(5), iv_mul((2 * t_ub[0], 2 * t_ub[1]), U)))
    fail_unless(lam_U[0] > 0, "LAMU", "lam_U <= 0")
    gU = iv_mul(C_tail, iv_exp(iv_sub(iv_add((5 * U[0], 5 * U[1]), tU2), c0_e2U)))
    e_lh = iv_exp(iv_neg(iv_mul(lam_U, h)))
    fail_unless(e_lh[1] < ONE, "ELH", "exp(-lam_U*h) >= 1")
    tail_fac = iv_add((ONE >> 1, ONE >> 1), iv_div(e_lh, iv_sub(iv_int(1), e_lh)))
    E_disc_hi = iv_mul(iv_mul(h, gU), tail_fac)[1]

    # 3. Strip-holomorphic Poisson error E_quad
    c0_sig = iv_mul(c0, sigma)
    r0 = iv_exp(iv_neg(c0_sig))
    fail_unless(r0[1] < ONE, "R0", "r0 >= 1")
    e4 = iv_exp(iv_int(4))
    c0_sig_e4 = iv_mul(c0_sig, e4)
    fail_unless(2 * c0_sig_e4[0] - t_ub[1] > 0, "SCONV", "Strip convexity failed")
    alpha2 = iv_sub((2 * c0_sig_e4[0], 2 * c0_sig_e4[1]), iv_add(iv_int(5), (4 * t_ub[0], 4 * t_ub[1])))
    fail_unless(alpha2[0] > 0, "ALPHA2", "alpha2 <= 0")
    omr = iv_sub(iv_int(1), r0)
    omr2 = iv_mul(omr, omr)
    omr4 = iv_mul(omr2, omr2)
    pref = iv_mul(iv_div((216 * c0_sq[0], 216 * c0_sq[1]), omr4), iv_exp(iv_mul((x_R[1], x_R[1]), v0)))
    denom_s = iv_sub(iv_exp(iv_div(iv_mul((2 * pi[0], 2 * pi[1]), v0), h)), iv_int(1))
    fail_unless(denom_s[0] > 0, "SDEN", "denom_strip <= 0")
    ten_4t = iv_add(iv_int(10), (4 * t_ub[0], 4 * t_ub[1]))
    I02_base = iv_exp(iv_sub(ten_4t, c0_sig))
    I02 = (2 * I02_base[0], 2 * I02_base[1])
    I2inf = iv_div(iv_exp(iv_sub(ten_4t, c0_sig_e4)), alpha2)
    E_quad_hi = iv_div(iv_mul((2 * pref[0], 2 * pref[1]), iv_add(I02, I2inf)), denom_s)[1]

    E_tot_hi = E_theta_hi + E_disc_hi + E_quad_hi

    # Evaluate trapezoidal sum T_N at x_L, x_mid, x_R using q^k recurrence for exp(-c0 * k * e^{2u})!
    counts = q15_rep_counts(K)
    T_L = (0, 0)
    T_M = (0, 0)
    T_R = (0, 0)
    for j in range(N + 1):
        u = iv_rat(U_num * j, U_den * N)
        eu = iv_exp(u)
        e2u = iv_mul(eu, eu)
        x1 = iv_mul(c0, e2u)
        q_step = iv_exp(iv_neg(x1))
        q_pow = (ONE, ONE)
        s_phi = (0, 0)
        for k in range(1, K + 1):
            q_pow = iv_mul(q_pow, q_step)
            if q_pow[1] == 0:
                break
            rk = counts[k]
            if rk == 0:
                continue
            xk = (k * x1[0], k * x1[1])
            xk_sq = iv_mul(xk, xk)
            poly = (4 * xk_sq[0] - 8 * xk[1], 4 * xk_sq[1] - 8 * xk[0])
            term = iv_mul(poly, q_pow)
            s_phi = (s_phi[0] + rk * term[0], s_phi[1] + rk * term[1])
        wj = (h[0] >> 1, -((-h[1]) >> 1)) if (j == 0 or j == N) else h
        w = iv_mul(iv_mul(iv_mul(wj, iv_exp(iv_mul(t_ub, iv_mul(u, u)))), s_phi), eu)
        T_L = iv_add(T_L, iv_mul(w, iv_cos(iv_mul(x_L, u), pi)))
        T_M = iv_add(T_M, iv_mul(w, iv_cos(iv_mul(x_mid, u), pi)))
        T_R = iv_add(T_R, iv_mul(w, iv_cos(iv_mul(x_R, u), pi)))

    H_L_lo = T_L[0] - E_tot_hi
    H_M_hi = T_M[1] + E_tot_hi
    H_R_lo = T_R[0] - E_tot_hi

    fail_unless(H_L_lo > 0, "SIGN_L", "H(x_L) not certified > 0")
    fail_unless(H_M_hi < 0, "SIGN_M", "H(x_M) not certified < 0")
    fail_unless(H_R_lo > 0, "SIGN_R", "H(x_R) not certified > 0")

    return {"H_L_bits": H_L_lo.bit_length(), "H_M_bits": (-H_M_hi).bit_length(), "E_bits": E_tot_hi.bit_length()}


def run_hostile_controls(raw: str, base: dict) -> int:
    def must_fail(tag: str, fn) -> None:
        try:
            fn()
        except ValueError:
            return
        raise RuntimeError(f"Control {tag} was NOT rejected!")

    must_fail("HC1_float_json", lambda: load_json_strict(raw.replace(": 160,", ": 160.0,", 1)))
    must_fail("HC2_dup_key", lambda: load_json_strict('{"constant":"C_21b","constant":"C_21b"}'))

    m3 = copy.deepcopy(base); m3["constant"] = "C_21a"
    must_fail("HC3_const", lambda: verify_bundle(m3))

    m4 = copy.deepcopy(base)
    tlb = int(base["t_ub_num"]) - 1
    m4["t_ub_num"] = str(tlb); m4["t_ub_decimal"] = fmt_dec(tlb, 160)
    must_fail("HC4_below_collision", lambda: verify_bundle(m4))

    m5 = copy.deepcopy(base); m5["dx_den_pow10"] = 85
    must_fail("HC5_tiny_dx", lambda: verify_bundle(m5))

    m6 = copy.deepcopy(base)
    m6["x_mid_num"] = str(int(base["x_mid_num"]) + 10 ** (175 - 79))
    must_fail("HC6_shift_xmid", lambda: verify_bundle(m6))

    m7 = copy.deepcopy(base); m7["quadrature"]["N"] = 20
    must_fail("HC7_small_N", lambda: verify_bundle(m7))

    m8 = copy.deepcopy(base); m8["quadrature"]["K"] = 15
    must_fail("HC8_small_K", lambda: verify_bundle(m8))

    m9 = copy.deepcopy(base); m9["previous_ub_num"] = "305270713024307340259337414216"
    must_fail("HC9_no_improve", lambda: verify_bundle(m9))

    m10 = copy.deepcopy(base); m10["bad"] = 0.0
    must_fail("HC10_float_obj", lambda: verify_bundle(m10))
    return 10


def main() -> None:
    t0 = time.time()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c21b_ub_160d.json")
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    cert = load_json_strict(raw)
    res = verify_bundle(cert)
    nc = run_hostile_controls(raw, cert)
    dt = time.time() - t0
    print(f"PASS verify_c21b_ub_intiv.py: H_L>0 (2^{res['H_L_bits']-P}), H_M<0 (-2^{res['H_M_bits']-P}), "
          f"E_tot<2^{res['E_bits']-P} [pure-stdlib zero-float zero-div, {nc}/{nc} controls rejected, {dt:.2f}s]")


if __name__ == "__main__":
    main()
