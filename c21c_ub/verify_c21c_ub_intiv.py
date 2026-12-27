#!/usr/bin/env python3
"""verify_c21c_ub_intiv.py -- Pure Python 3 stdlib outward-rounded integer-interval verifier for C_21c 240d UB.

Runs under: python3 -B -O -I -S verify_c21c_ub_intiv.py
No floats in certified arithmetic, ast.Assert == 0, ast.Div == 0, zero external dependencies.
Uses 1380-bit dyadic integer intervals [lo, hi] representing [lo * 2^-P, hi * 2^-P].
"""
import copy
import json
import math
import os
import sys
import time

P = 1380
ONE = 1 << P
REF_RAY2026F_NUM = 230607361896454609860659507486
REF_RAY2026F_POW10 = 30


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
    return a // b


def fdiv_hi(a: int, b: int) -> int:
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
    fail_unless(b[0] > 0 or b[1] < 0, "DIV_ZERO", "Divisor contains 0")
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    c_lo = [fdiv_lo(a[0] << P, b[0]), fdiv_lo(a[0] << P, b[1]),
            fdiv_lo(a[1] << P, b[0]), fdiv_lo(a[1] << P, b[1])]
    c_hi = [fdiv_hi(a[0] << P, b[0]), fdiv_hi(a[0] << P, b[1]),
            fdiv_hi(a[1] << P, b[0]), fdiv_hi(a[1] << P, b[1])]
    return (min(c_lo), max(c_hi))


def iv_sqrt_pos(a: tuple) -> tuple:
    fail_unless(a[0] >= 0, "SQRT_NEG", "sqrt of negative")
    lo = math.isqrt(a[0] << P)
    hi_arg = a[1] << P
    hi = math.isqrt(hi_arg)
    if hi * hi < hi_arg:
        hi += 1
    return (lo, hi)


def iv_atan_inv(m: int) -> tuple:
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
    a5 = iv_atan_inv(5)
    a239 = iv_atan_inv(239)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])


def iv_exp_small_nonneg(x: tuple) -> tuple:
    acc = (ONE, ONE)
    term = (ONE, ONE)
    k = 1
    while True:
        term = iv_mul(term, x)
        term = (fdiv_lo(term[0], k), fdiv_hi(term[1], k))
        acc = iv_add(acc, term)
        if term[1] <= 1:
            acc = (acc[0], acc[1] + 2)
            break
        k += 1
    return acc


def iv_exp_point(x_int: int) -> tuple:
    if x_int == 0:
        return (ONE, ONE)
    if x_int < 0:
        return iv_div((ONE, ONE), iv_exp_point(-x_int))
    s = 0
    while (x_int >> s) > (ONE >> 1):
        s += 1
    y_lo = x_int >> s
    y_hi = (x_int + (1 << s) - 1) >> s
    res = iv_exp_small_nonneg((y_lo, y_hi))
    for _ in range(s):
        res = iv_mul(res, res)
    return res


def iv_exp(x: tuple) -> tuple:
    return (iv_exp_point(x[0])[0], iv_exp_point(x[1])[1])


def iv_cos_point(x_int: int, two_pi: tuple) -> tuple:
    """Range-reduce x_int modulo 2*pi, then halve to <= 1/2."""
    if x_int < 0:
        x_int = -x_int
    # Reduce by nearest integer multiple of two_pi
    q = x_int // two_pi[0]
    if q > 0:
        r_lo = x_int - q * two_pi[1]
        r_hi = x_int - q * two_pi[0]
        if r_hi < 0:
            r_lo, r_hi = -r_hi, -r_lo
        elif r_lo < 0:
            # straddles 0: bracket on [0, max(-r_lo, r_hi)]
            m = max(-r_lo, r_hi)
            r_lo, r_hi = 0, m
    else:
        r_lo, r_hi = x_int, x_int

    s = 0
    while (r_hi >> s) > (ONE >> 1):
        s += 1
    y_lo = r_lo >> s
    y_hi = (r_hi + (1 << s) - 1) >> s

    t2 = iv_mul((y_lo, y_hi), (y_lo, y_hi))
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
    c = acc
    for _ in range(s):
        c2 = iv_mul(c, c)
        c = (max(2 * c2[0] - ONE, -ONE), min(2 * c2[1] - ONE, ONE))
    return c


def iv_cos(x: tuple, two_pi: tuple) -> tuple:
    mid = (x[0] + x[1]) >> 1
    rad = (x[1] - x[0] + 1) >> 1
    cm = iv_cos_point(mid, two_pi)
    return (max(cm[0] - rad, -ONE), min(cm[1] + rad, ONE))


def verify_bundle(cert: dict) -> dict:
    audit_no_floats(cert)
    fail_unless(cert.get("constant") == "C_21c", "CONST", "Expected C_21c")
    fail_unless(cert.get("bound_type") == "upper", "BTYPE", "Expected upper")

    t_num = parse_pos_str(cert.get("t_ub_num"), "t_ub_num")
    t_pow = cert.get("t_ub_den_pow10")
    fail_unless(isinstance(t_pow, int) and not isinstance(t_pow, bool) and t_pow >= 240, "TPOW", "t_pow < 240")
    fail_unless(cert.get("t_ub_decimal") == fmt_dec(t_num, t_pow), "TDEC", "t_ub_decimal mismatch")

    prev_num = parse_pos_str(cert.get("previous_ub_num"), "previous_ub_num")
    prev_pow = cert.get("previous_ub_den_pow10")
    fail_unless(isinstance(prev_pow, int) and not isinstance(prev_pow, bool)
                and prev_pow == REF_RAY2026F_POW10 and prev_num == REF_RAY2026F_NUM,
                "PREV_REF", "Mismatch with hard-coded [Ray2026f] UB")
    fail_unless(t_num < REF_RAY2026F_NUM * (10 ** (t_pow - REF_RAY2026F_POW10)), "IMPROVE", "Does not beat [Ray2026f] UB")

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
    two_pi = (2 * pi[0], 2 * pi[1])
    c0 = iv_div(pi, iv_int(5))
    s5 = iv_sqrt_pos(iv_int(5))
    kappa = iv_div(iv_sub(iv_sqrt_pos(iv_sub(iv_int(10), (2 * s5[0], 2 * s5[1]))), iv_int(2)), iv_sub(s5, iv_int(1)))
    a_mod = [(0, 0), (ONE, ONE), kappa, iv_neg(kappa), (-ONE, -ONE)]

    t_ub = iv_rat(t_num, 10 ** t_pow)
    x_mid = iv_rat(xm_num, 10 ** xm_pow)
    dx = iv_rat(dx_num, 10 ** dx_pow)
    x_L = iv_sub(x_mid, dx)
    x_R = iv_add(x_mid, dx)

    box_lo = iv_rat(48069023, 100000)
    box_hi = iv_rat(48069024, 100000)
    fail_unless(x_L[0] > box_lo[1] and x_R[1] < box_hi[0], "BOX", "[x_L, x_R] outside [Ray2026f] box")

    U = iv_rat(U_num, U_den)
    h = iv_rat(U_num, U_den * N)
    v0 = iv_rat(v0_num, v0_den)
    pi_2 = (pi[0] >> 1, -((-pi[1]) >> 1))
    fail_unless(v0[0] > 0 and 4 * v0[1] < pi_2[0], "V0", "4*v0 out of range")
    sigma = iv_cos((4 * v0[0], 4 * v0[1]), two_pi)
    fail_unless(sigma[0] > 0, "SIGMA", "cos(4*v0) <= 0")
    A0 = iv_mul(c0, sigma)

    # Lemma 1: E_theta
    rho_K = iv_mul(iv_rat(K + 2, K + 1), iv_exp(iv_neg(((2 * K + 3) * c0[0], (2 * K + 3) * c0[1]))))
    fail_unless(rho_K[1] < ONE, "RHOK", "rho_K >= 1")
    e3U = iv_exp((3 * U[0], 3 * U[1]))
    k1sq = (K + 1) * (K + 1)
    E_th_sup = iv_div(
        iv_mul(iv_mul((8 * (K + 1) * e3U[0], 8 * (K + 1) * e3U[1]),
                      iv_exp(iv_neg((k1sq * c0[0], k1sq * c0[1])))),
               (ONE, ONE)),
        iv_sub(iv_int(1), rho_K),
    )
    h_half = (h[0] >> 1, -((-h[1]) >> 1))
    tU2 = iv_mul(t_ub, iv_mul(U, U))
    E_theta_hi = iv_mul(iv_mul(E_th_sup, iv_add(U, h_half)), iv_exp(tU2))[1]

    # Lemma 2: E_disc
    c0_e4U = iv_mul(c0, iv_exp((4 * U[0], 4 * U[1])))
    exp3 = iv_exp(iv_neg((3 * c0_e4U[0], 3 * c0_e4U[1])))
    denom_c = iv_sub(iv_int(1), (2 * exp3[0], 2 * exp3[1]))
    fail_unless(denom_c[0] > 0, "CTAIL", "denom_c <= 0")
    C_tail = iv_div(iv_int(8), denom_c)
    alpha0 = iv_sub((4 * c0_e4U[0], 4 * c0_e4U[1]), iv_add(iv_mul((2 * t_ub[0], 2 * t_ub[1]), U), iv_int(3)))
    fail_unless(alpha0[0] > 0, "ALPHA0", "alpha0 <= 0")
    f0_U = iv_mul(C_tail, iv_exp(iv_sub(iv_add(tU2, (3 * U[0], 3 * U[1])), c0_e4U)))
    e_ah = iv_exp(iv_neg(iv_mul(alpha0, h)))
    fail_unless(e_ah[1] < ONE, "EAH", "exp(-alpha0*h) >= 1")
    E_disc_hi = iv_mul(iv_mul(h, f0_U), iv_div(e_ah, iv_sub(iv_int(1), e_ah)))[1]

    # Lemma 3: E_quad
    e_c = iv_exp(iv_int(1))
    S_strip = iv_add(iv_div(iv_int(2), iv_sqrt_pos(iv_mul(A0, e_c))), iv_div(iv_int(1), A0))
    u1 = iv_int(2)
    e8 = iv_exp(iv_int(8))
    A0_e8 = iv_mul(A0, e8)
    fail_unless(8 * A0_e8[0] - 2 * t_ub[1] > 0, "SCONV", "Strip concavity failed")
    denom_p = iv_sub(iv_exp(iv_div(iv_mul(two_pi, v0), h)), iv_int(1))
    fail_unless(denom_p[0] > 0, "PDEN", "Poisson denom <= 0")
    beta0 = iv_sub((2 * A0_e8[0], 2 * A0_e8[1]), iv_add((4 * t_ub[0], 4 * t_ub[1]), iv_int(3)))
    fail_unless(beta0[0] > 0, "BETA0", "beta0 <= 0")
    A0_half = (A0[0] >> 1, -((-A0[1]) >> 1))
    A0e8_half = (A0_e8[0] >> 1, -((-A0_e8[1]) >> 1))
    base_exp = iv_add((4 * t_ub[0], 4 * t_ub[1]), iv_int(6))
    I1 = iv_mul(u1, iv_exp(iv_sub(base_exp, A0_half)))
    I2 = iv_div(iv_exp(iv_sub(base_exp, A0e8_half)), beta0)
    pref = iv_div(iv_mul((16 * S_strip[0], 16 * S_strip[1]),
                         iv_exp(iv_sub(iv_mul((x_R[1], x_R[1]), v0), iv_mul(t_ub, iv_mul(v0, v0))))),
                  denom_p)
    E_quad_hi = iv_mul(pref, iv_add(I1, I2))[1]

    E_tot_hi = E_theta_hi + E_disc_hi + E_quad_hi

    # Evaluate T_N at x_L, x_mid, x_R using recurrence q_n = exp(-c_u * n^2):
    # q_{n+1} = q_n * (q_step^{2n+1}) with q_step = exp(-c_u)!
    T_L = (0, 0)
    T_M = (0, 0)
    T_R = (0, 0)
    for j in range(N + 1):
        u = iv_rat(U_num * j, U_den * N)
        e4u = iv_exp((4 * u[0], 4 * u[1]))
        c_u = iv_mul(c0, e4u)
        q1 = iv_exp(iv_neg(c_u))
        q2 = iv_mul(q1, q1)
        q_odd = q1
        q_n2 = (ONE, ONE)
        s_theta = (0, 0)
        for n in range(1, K + 1):
            q_n2 = iv_mul(q_n2, q_odd)
            if q_n2[1] == 0:
                break
            r = n % 5
            if r != 0:
                an = a_mod[r]
                term = iv_mul((n * an[0], n * an[1]), q_n2)
                s_theta = iv_add(s_theta, term)
            q_odd = iv_mul(q_odd, q2)
        wj = (h[0] >> 1, -((-h[1]) >> 1)) if j == 0 else h
        exp_fac = iv_exp(iv_add((3 * u[0], 3 * u[1]), iv_mul(t_ub, iv_mul(u, u))))
        w = iv_mul(iv_mul((8 * wj[0], 8 * wj[1]), exp_fac), s_theta)
        T_L = iv_add(T_L, iv_mul(w, iv_cos(iv_mul(x_L, u), two_pi)))
        T_M = iv_add(T_M, iv_mul(w, iv_cos(iv_mul(x_mid, u), two_pi)))
        T_R = iv_add(T_R, iv_mul(w, iv_cos(iv_mul(x_R, u), two_pi)))

    H_L_lo = T_L[0] - E_tot_hi
    H_M_hi = T_M[1] + E_tot_hi
    H_R_lo = T_R[0] - E_tot_hi

    fail_unless(H_L_lo > 0, "SIGN_L", "H(x_L) not certified > 0")
    fail_unless(H_M_hi < 0, "SIGN_M", "H(x_M) not certified < 0")
    fail_unless(H_R_lo > 0, "SIGN_R", "H(x_R) not certified > 0")

    return {"H_L_bits": H_L_lo.bit_length(), "H_M_bits": (-H_M_hi).bit_length(), "E_bits": E_tot_hi.bit_length()}


def run_hostile_controls(raw: str, base: dict) -> int:
    def must_fail(tag: str, code: str, fn) -> None:
        try:
            fn()
        except ValueError as exc:
            if not str(exc).startswith(code + ":"):
                raise RuntimeError(f"Control {tag} got wrong code: {exc} (expected {code}:)")
            return
        raise RuntimeError(f"Control {tag} was NOT rejected!")

    must_fail("HC1_float_json", "FLOAT_BAN", lambda: load_json_strict(raw.replace(": 240,", ": 240.0,", 1)))
    must_fail("HC2_dup_key", "DUP_KEY", lambda: load_json_strict('{"constant":"C_21c","constant":"C_21c"}'))

    m3 = copy.deepcopy(base); m3["constant"] = "C_21b"
    must_fail("HC3_const", "CONST", lambda: verify_bundle(m3))

    m4 = copy.deepcopy(base)
    tlb = int(base["t_ub_num"]) - 1
    m4["t_ub_num"] = str(tlb); m4["t_ub_decimal"] = fmt_dec(tlb, 240)
    must_fail("HC4_below_collision", "SIGN_M", lambda: verify_bundle(m4))

    m5 = copy.deepcopy(base); m5["dx_den_pow10"] = 125
    must_fail("HC5_tiny_dx", "SIGN_L", lambda: verify_bundle(m5))

    m6 = copy.deepcopy(base)
    m6["x_mid_num"] = str(int(base["x_mid_num"]) + 2 * (10 ** (135 - 119)))
    must_fail("HC6_shift_xmid", "SIGN_M", lambda: verify_bundle(m6))

    m7 = copy.deepcopy(base); m7["quadrature"]["N"] = 30
    must_fail("HC7_small_N", "SIGN_L", lambda: verify_bundle(m7))

    m8 = copy.deepcopy(base); m8["quadrature"]["K"] = 12
    must_fail("HC8_small_K", "SIGN_L", lambda: verify_bundle(m8))

    m9 = copy.deepcopy(base); m9["previous_ub_num"] = "230607361896454609860659507485"
    must_fail("HC9_tampered_prev", "PREV_REF", lambda: verify_bundle(m9))

    m10 = copy.deepcopy(base); m10["bad"] = float("0")
    must_fail("HC10_float_obj", "FLOAT_VAL", lambda: verify_bundle(m10))
    return 10


def main() -> None:
    t0 = time.monotonic_ns()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c21c_ub_240d.json")
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    cert = load_json_strict(raw)
    res = verify_bundle(cert)
    nc = run_hostile_controls(raw, cert)
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"PASS verify_c21c_ub_intiv.py: H_L>0 (2^{res['H_L_bits']-P}), H_M<0 (-2^{res['H_M_bits']-P}), "
          f"E_tot<2^{res['E_bits']-P} [pure-stdlib zero-div, {nc}/{nc} code-matched controls rejected, {dt_ms}ms]")


if __name__ == "__main__":
    main()
