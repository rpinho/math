#!/usr/bin/env python3
"""verify_c21b_ub_arb.py -- Independent python-flint Arb verifier for C_21b 160d upper bound.

Certifies three sign-alternating real evaluations H_{t_ub}(x_L) > 0, H_{t_ub}(x_M) < 0,
H_{t_ub}(x_R) > 0 inside [Ray2026e]'s marked-quartet box with rigorous analytic error E_tot^(0).
Zero assert statements, zero floats, strict JSON parsing, 10 negative controls.
"""
import copy
import json
import math
import os
import sys
import time
from fractions import Fraction

import flint
from flint import arb


def require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise ValueError(f"[{code}] {msg}")


def strict_json_loads(raw: str) -> dict:
    def reject_float(s: str):
        raise ValueError(f"[FLOAT_JSON] Float forbidden: {s}")

    def reject_const(s: str):
        raise ValueError(f"[CONST_JSON] Constant forbidden: {s}")

    def reject_dups(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"[DUP_KEY] Duplicate key: {k}")
            out[k] = v
        return out

    obj = json.loads(raw, parse_float=reject_float, parse_constant=reject_const, object_pairs_hook=reject_dups)
    require(isinstance(obj, dict), "ROOT_TYPE", "Root JSON must be object")
    return obj


def reject_floats(obj, path="root") -> None:
    if isinstance(obj, float):
        raise ValueError(f"[FLOAT_OBJ] Float at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_floats(v, f"{path}[{i}]")


def parse_pos_int_str(s, name: str) -> int:
    require(isinstance(s, str) and len(s) > 0 and s.isdigit(), "INT_STR", f"{name} must be digit string")
    v = int(s)
    require(v > 0, "POS_INT", f"{name} must be positive")
    return v


def format_decimal(num: int, pow10: int) -> str:
    s = str(num)
    if len(s) <= pow10:
        s = "0" * (pow10 - len(s) + 1) + s
    return s[:-pow10] + "." + s[-pow10:]


def q15_counts(K: int) -> list:
    counts = [0] * (K + 1)
    n_max = math.isqrt((4 * K) // 15) + 1
    for n in range(-n_max, n_max + 1):
        rem = 4 * K - 15 * n * n
        if rem < 0:
            continue
        r = math.isqrt(rem)
        m_lo = (-n - r) // 2 - 1
        m_hi = (-n + r) // 2 + 1
        for m in range(m_lo, m_hi + 1):
            val = m * m + m * n + 4 * n * n
            if 1 <= val <= K:
                counts[val] += 1
    return [(k, c) for k, c in enumerate(counts) if c > 0]


def up_arb(x: arb) -> arb:
    return arb(x.upper())


def lo_arb(x: arb) -> arb:
    return arb(x.lower())


def verify_cert(cert: dict, dps: int = 320) -> dict:
    reject_floats(cert)
    require(cert.get("constant") == "C_21b", "CONST_ID", "Expected C_21b")
    require(cert.get("bound_type") == "upper", "BOUND_TYPE", "Expected upper")

    t_num = parse_pos_int_str(cert.get("t_ub_num"), "t_ub_num")
    t_pow = cert.get("t_ub_den_pow10")
    require(isinstance(t_pow, int) and not isinstance(t_pow, bool) and t_pow >= 160, "T_POW", "t_ub_den_pow10 < 160")
    require(cert.get("t_ub_decimal") == format_decimal(t_num, t_pow), "T_DEC", "t_ub_decimal mismatch")

    prev_num = parse_pos_int_str(cert.get("previous_ub_num"), "previous_ub_num")
    prev_pow = cert.get("previous_ub_den_pow10")
    require(isinstance(prev_pow, int) and not isinstance(prev_pow, bool) and prev_pow >= 1, "PREV_POW", "Invalid prev pow")
    require(Fraction(t_num, 10 ** t_pow) < Fraction(prev_num, 10 ** prev_pow), "IMPROVE", "Does not strictly improve [Ray2026e] UB")

    xm_num = parse_pos_int_str(cert.get("x_mid_num"), "x_mid_num")
    xm_pow = cert.get("x_mid_den_pow10")
    dx_num = parse_pos_int_str(cert.get("dx_num"), "dx_num")
    dx_pow = cert.get("dx_den_pow10")
    for nm, pw in [("x_mid_den_pow10", xm_pow), ("dx_den_pow10", dx_pow)]:
        require(isinstance(pw, int) and not isinstance(pw, bool) and pw >= 1, "POW", nm)

    q = cert.get("quadrature")
    require(isinstance(q, dict), "QUAD_DICT", "Missing quadrature")
    U_num, U_den = q.get("U_num"), q.get("U_den")
    N, K = q.get("N"), q.get("K")
    v0_num, v0_den = q.get("v0_num"), q.get("v0_den")
    for nm, val in [("U_num", U_num), ("U_den", U_den), ("N", N), ("K", K), ("v0_num", v0_num), ("v0_den", v0_den)]:
        require(isinstance(val, int) and not isinstance(val, bool) and val > 0, "QUAD_INT", nm)
    require(Fraction(U_num, U_den) >= 2 and N >= 10 and K >= 10, "QUAD_RANGE", "Invalid quadrature params")

    flint.ctx.dps = dps
    pi = arb.pi()
    c0 = 2 * pi / arb(15).sqrt()
    t_ub = arb(t_num) / (arb(10) ** t_pow)
    x_mid = arb(xm_num) / (arb(10) ** xm_pow)
    dx = arb(dx_num) / (arb(10) ** dx_pow)
    x_L = x_mid - dx
    x_R = x_mid + dx

    # Confirm [x_L, x_R] lies well inside [Ray2026e] marked-quartet box around 30.43467086...
    require(bool(x_L > arb(30434670) / 1000000) and bool(x_R < arb(30434671) / 1000000),
            "BOX_LOC", "[x_L, x_R] outside marked-quartet box")

    U = arb(U_num) / arb(U_den)
    h = U / arb(N)
    v0 = arb(v0_num) / arb(v0_den)
    require(bool(v0 > 0) and bool(v0 < pi / 4), "V0_RANGE", "v0 out of (0, pi/4)")
    sigma = (2 * v0).cos()
    require(bool(sigma > 0), "SIGMA", "cos(2*v0) <= 0")
    require(bool(2 * c0 * arb(K + 1) > 5), "K_MONO", "Theta tail monotonicity failed")

    X_max = up_arb(x_R)

    # 1. Theta tail E_theta (Y_max = 0, m = 0)
    rho_K = (arb(1) + arb(1) / arb(K + 1)) ** 3 * (-c0).exp()
    require(bool(rho_K < 1), "RHO_K", "rho_K >= 1")
    E_theta_sup = 36 * c0 * c0 * (arb(K + 1) ** 3) * (-c0 * arb(K + 1)).exp() / (1 - rho_K)
    E_theta = up_arb(E_theta_sup * U * (t_ub * U * U).exp())

    # 2. Discrete tail E_disc (Y_max = 0, m = 0)
    c0_e2U = c0 * (2 * U).exp()
    require(bool(4 * c0_e2U - 2 * t_ub > 0), "CONCAVE", "Tail concavity failed")
    denom_tail = 1 - 8 * (-c0_e2U).exp()
    require(bool(denom_tail > 0), "TAIL_DEN", "denom_tail <= 0")
    C_tail = 36 * c0 * c0 / denom_tail
    lam_U = 2 * c0_e2U - (5 + 2 * t_ub * U)
    require(bool(lam_U > 0), "LAM_U", "lam_U <= 0")
    gU = C_tail * (5 * U + t_ub * U * U - c0_e2U).exp()
    e_lU_h = (-lam_U * h).exp()
    require(bool(e_lU_h < 1), "E_LU_H", "exp(-lam_U*h) >= 1")
    E_disc = up_arb(h * gU * (arb(1) / 2 + e_lU_h / (1 - e_lU_h)))

    # 3. Strip-holomorphic Poisson quadrature error E_quad (Y_max = 0, m = 0)
    r0 = (-c0 * sigma).exp()
    require(bool(r0 < 1), "R0", "r0 >= 1")
    e4 = arb(4).exp()
    c0_sig_e4 = c0 * sigma * e4
    require(bool(2 * c0_sig_e4 - t_ub > 0), "STRIP_CONV", "2*c0*sigma*e^4 - t <= 0")
    alpha_2 = 2 * c0_sig_e4 - (5 + 4 * t_ub)
    require(bool(alpha_2 > 0), "ALPHA_2", "alpha_2 <= 0")
    pref_strip = 216 * c0 * c0 / ((1 - r0) ** 4) * (X_max * v0).exp()
    denom_strip = (2 * pi * v0 / h).exp() - 1
    require(bool(denom_strip > 0), "STRIP_DEN", "denom_strip <= 0")
    I_02 = 2 * (10 + 4 * t_ub - c0 * sigma).exp()
    I_2inf = (10 + 4 * t_ub - c0_sig_e4).exp() / alpha_2
    E_quad = up_arb(2 * pref_strip * (I_02 + I_2inf) / denom_strip)

    E_tot = up_arb(E_theta + E_disc + E_quad)

    # Evaluate T_N(x_L), T_N(x_mid), T_N(x_R)
    ak = q15_counts(K)
    T_L = arb(0)
    T_M = arb(0)
    T_R = arb(0)
    for j in range(N + 1):
        u = arb(j) * h
        e2u = (2 * u).exp()
        eu = u.exp()
        s_phi = arb(0)
        for k, a in ak:
            xv = (c0 * arb(k)) * e2u
            s_phi += arb(a) * (4 * xv * xv - 8 * xv) * (-xv).exp()
        w = (h / 2 if (j == 0 or j == N) else h) * (t_ub * u * u).exp() * s_phi * eu
        T_L += w * (x_L * u).cos()
        T_M += w * (x_mid * u).cos()
        T_R += w * (x_R * u).cos()

    H_L_lo = lo_arb(T_L - E_tot)
    H_M_hi = up_arb(T_M + E_tot)
    H_R_lo = lo_arb(T_R - E_tot)

    require(bool(H_L_lo > 0), "SIGN_L", f"H(x_L) not certified > 0: {H_L_lo}")
    require(bool(H_M_hi < 0), "SIGN_M", f"H(x_M) not certified < 0: {H_M_hi}")
    require(bool(H_R_lo > 0), "SIGN_R", f"H(x_R) not certified > 0: {H_R_lo}")

    return {
        "H_L_lo": H_L_lo.str(6),
        "H_M_hi": H_M_hi.str(6),
        "H_R_lo": H_R_lo.str(6),
        "E_tot": E_tot.str(6),
    }


def run_negative_controls(raw_json: str, base_cert: dict) -> int:
    def expect_fail(name: str, fn) -> None:
        try:
            fn()
        except ValueError:
            return
        raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")

    expect_fail("NC1_float_json", lambda: strict_json_loads(raw_json.replace(": 160,", ": 160.0,", 1)))
    expect_fail("NC2_dup_key", lambda: strict_json_loads('{"constant":"C_21b","constant":"C_21b"}'))

    c3 = copy.deepcopy(base_cert); c3["constant"] = "C_21c"
    expect_fail("NC3_wrong_const", lambda: verify_cert(c3))

    # NC4: Use t_lb = t_ub - 10^(-160) (BELOW collision: H(x_mid) > 0, no real zeros!)
    c4 = copy.deepcopy(base_cert)
    t_lb = int(base_cert["t_ub_num"]) - 1
    c4["t_ub_num"] = str(t_lb)
    c4["t_ub_decimal"] = format_decimal(t_lb, 160)
    expect_fail("NC4_below_collision", lambda: verify_cert(c4))

    # NC5: Tiny dx = 10^(-85) (x_L and x_R both inside the negative well, fail SIGN_L/SIGN_R!)
    c5 = copy.deepcopy(base_cert); c5["dx_den_pow10"] = 85
    expect_fail("NC5_dx_too_small", lambda: verify_cert(c5))

    # NC6: Shift x_mid out of negative well by +10^(-79)
    c6 = copy.deepcopy(base_cert)
    c6["x_mid_num"] = str(int(base_cert["x_mid_num"]) + 10 ** (175 - 79))
    expect_fail("NC6_xmid_shifted", lambda: verify_cert(c6))

    # NC7: Insufficient quadrature N = 20 (E_quad blows up and swamps H_M)
    c7 = copy.deepcopy(base_cert); c7["quadrature"]["N"] = 20
    expect_fail("NC7_small_N", lambda: verify_cert(c7))

    # NC8: Insufficient theta cutoff K = 15 (E_theta swamps H_M)
    c8 = copy.deepcopy(base_cert); c8["quadrature"]["K"] = 15
    expect_fail("NC8_small_K", lambda: verify_cert(c8))

    # NC9: Previous record already tighter
    c9 = copy.deepcopy(base_cert); c9["previous_ub_num"] = "305270713024307340259337414216"
    expect_fail("NC9_no_improve", lambda: verify_cert(c9))

    # NC10: Float injected in dict
    c10 = copy.deepcopy(base_cert); c10["bad"] = 0.1
    expect_fail("NC10_float_dict", lambda: verify_cert(c10))
    return 10


def main() -> None:
    t0 = time.time()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c21b_ub_160d.json")
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    cert = strict_json_loads(raw)
    res = verify_cert(cert)
    nc = run_negative_controls(raw, cert)
    dt = time.time() - t0
    print(f"PASS verify_c21b_ub_arb.py: H(xL)>{res['H_L_lo']}, H(xM)<{res['H_M_hi']}, H(xR)>{res['H_R_lo']}, "
          f"E_tot<={res['E_tot']} [{nc}/{nc} negative controls rejected, {dt:.2f}s]")


if __name__ == "__main__":
    main()
