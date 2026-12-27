#!/usr/bin/env python3
"""verify_c21c_ub_arb.py -- Independent python-flint Arb verifier for C_21c 240d upper bound.

Certifies three sign-alternating real evaluations H_{t_ub}(x_L) > 0, H_{t_ub}(x_M) < 0,
H_{t_ub}(x_R) > 0 inside [Ray2026f]'s marked-quartet box with rigorous analytic error E_tot^(0).
Zero assert statements, no floats in certified arithmetic, hard-coded [Ray2026f] UB reference,
strict JSON parsing, and 10 error-code-matched negative controls.
"""
import copy
import json
import os
import sys
import time
from fractions import Fraction

import flint
from flint import arb

HARDCODED_RAY2026F_UB = Fraction(230607361896454609860659507486, 10 ** 30)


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


def up_arb(x: arb) -> arb:
    return arb(x.upper())


def lo_arb(x: arb) -> arb:
    return arb(x.lower())


def verify_cert(cert: dict, dps: int = 480) -> dict:
    reject_floats(cert)
    require(cert.get("constant") == "C_21c", "CONST_ID", "Expected C_21c")
    require(cert.get("bound_type") == "upper", "BOUND_TYPE", "Expected upper")

    t_num = parse_pos_int_str(cert.get("t_ub_num"), "t_ub_num")
    t_pow = cert.get("t_ub_den_pow10")
    require(isinstance(t_pow, int) and not isinstance(t_pow, bool) and t_pow >= 240, "T_POW", "t_ub_den_pow10 < 240")
    require(cert.get("t_ub_decimal") == format_decimal(t_num, t_pow), "T_DEC", "t_ub_decimal mismatch")

    prev_num = parse_pos_int_str(cert.get("previous_ub_num"), "previous_ub_num")
    prev_pow = cert.get("previous_ub_den_pow10")
    require(isinstance(prev_pow, int) and not isinstance(prev_pow, bool) and prev_pow >= 1, "PREV_POW", "Invalid prev pow")
    require(Fraction(prev_num, 10 ** prev_pow) == HARDCODED_RAY2026F_UB, "PREV_REF", "Mismatch with [Ray2026f] UB")
    require(Fraction(t_num, 10 ** t_pow) < HARDCODED_RAY2026F_UB, "IMPROVE", "Does not strictly improve [Ray2026f] UB")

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
    c0 = pi / 5
    s5 = arb(5).sqrt()
    kappa = ((10 - 2 * s5).sqrt() - 2) / (s5 - 1)
    a_mod = [arb(0), arb(1), kappa, -kappa, arb(-1)]

    t_ub = arb(t_num) / (arb(10) ** t_pow)
    x_mid = arb(xm_num) / (arb(10) ** xm_pow)
    dx = arb(dx_num) / (arb(10) ** dx_pow)
    x_L = x_mid - dx
    x_R = x_mid + dx

    require(bool(x_L > arb(48069023) / 100000) and bool(x_R < arb(48069024) / 100000),
            "BOX_LOC", "[x_L, x_R] outside [Ray2026f] marked-quartet box")

    U = arb(U_num) / arb(U_den)
    h = U / arb(N)
    v0 = arb(v0_num) / arb(v0_den)
    require(bool(v0 > 0) and bool(4 * v0 < pi / 2), "V0_RANGE", "4*v0 out of (0, pi/2)")
    sigma = (4 * v0).cos()
    require(bool(sigma > 0), "SIGMA", "cos(4*v0) <= 0")
    A0 = c0 * sigma
    X_max = up_arb(x_R)

    # Lemma 1: Theta tail E_theta (m=0, Y_max=0)
    rho_K = (arb(K + 2) / arb(K + 1)) * (-c0 * arb(2 * K + 3)).exp()
    require(bool(rho_K < 1), "RHO_K", "rho_K >= 1")
    E_theta_sup = 8 * (3 * U).exp() * arb(K + 1) * (-c0 * arb((K + 1) ** 2)).exp() / (1 - rho_K)
    E_theta = up_arb(E_theta_sup * (U + h / 2) * (t_ub * U * U).exp())

    # Lemma 2: Discrete tail E_disc (m=0, Y_max=0)
    c0_e4U = c0 * (4 * U).exp()
    denom_c = 1 - 2 * (-3 * c0_e4U).exp()
    require(bool(denom_c > 0), "CTAIL_DEN", "1 - 2*exp(-3*c0*e^{4U}) <= 0")
    C_tail = arb(8) / denom_c
    alpha_0 = lo_arb(4 * c0_e4U - 2 * t_ub * U - 3)
    require(bool(alpha_0 > 0), "ALPHA_0", "alpha_0 <= 0")
    f0_U = up_arb(C_tail * (t_ub * U * U + 3 * U - c0_e4U).exp())
    exp_neg_ah = (-alpha_0 * h).exp()
    require(bool(exp_neg_ah < 1), "DISC_STEP", "exp(-alpha_0*h) >= 1")
    E_disc = up_arb(h * f0_U * exp_neg_ah / (1 - exp_neg_ah))

    # Lemma 3: Strip-holomorphic Poisson quadrature error E_quad (m=0, Y_max=0)
    e_const = arb(1).exp()
    S_strip = up_arb(2 / (A0 * e_const).sqrt() + 1 / A0)
    u1 = arb(2)
    require(bool(8 * A0 * (4 * u1).exp() - 2 * t_ub > 0), "STRIP_CONV", "Strip concavity failed")
    denom_p = (2 * pi * v0 / h).exp() - 1
    require(bool(denom_p > 0), "STRIP_DEN", "Poisson denominator <= 0")
    beta_0 = lo_arb(2 * A0 * (4 * u1).exp() - 2 * t_ub * u1 - 3)
    require(bool(beta_0 > 0), "BETA_0", "beta_0 <= 0")
    I1 = up_arb(u1 * (t_ub * u1 * u1 + 3 * u1 - A0 / 2).exp())
    I2 = up_arb((t_ub * u1 * u1 + 3 * u1 - (A0 / 2) * (4 * u1).exp()).exp() / beta_0)
    E_quad = up_arb(16 * S_strip * (X_max * v0 - t_ub * v0 * v0).exp() / denom_p * (I1 + I2))

    E_tot = up_arb(E_theta + E_disc + E_quad)

    # Evaluate T_N(x_L), T_N(x_mid), T_N(x_R)
    T_L = arb(0)
    T_M = arb(0)
    T_R = arb(0)
    for j in range(N + 1):
        u = h * j
        c_u = c0 * (4 * u).exp()
        s_theta = arb(0)
        for n in range(1, K + 1):
            an = a_mod[n % 5]
            if an != 0:
                s_theta += (n * an) * (-c_u * (n * n)).exp()
        w = h * (arb(1) / 2 if j == 0 else arb(1)) * 8 * (3 * u + t_ub * u * u).exp() * s_theta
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
    def expect_code(name: str, code: str, fn) -> None:
        try:
            fn()
        except ValueError as exc:
            if f"[{code}]" not in str(exc):
                raise RuntimeError(f"Control {name} got wrong code: {exc} (expected [{code}])")
            return
        raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")

    expect_code("NC1_float_json", "FLOAT_JSON", lambda: strict_json_loads(raw_json.replace(": 240,", ": 240.0,", 1)))
    expect_code("NC2_dup_key", "DUP_KEY", lambda: strict_json_loads('{"constant":"C_21c","constant":"C_21c"}'))

    c3 = copy.deepcopy(base_cert); c3["constant"] = "C_21b"
    expect_code("NC3_wrong_const", "CONST_ID", lambda: verify_cert(c3))

    c4 = copy.deepcopy(base_cert)
    t_lb = int(base_cert["t_ub_num"]) - 1
    c4["t_ub_num"] = str(t_lb); c4["t_ub_decimal"] = format_decimal(t_lb, 240)
    expect_code("NC4_below_collision", "SIGN_M", lambda: verify_cert(c4))

    c5 = copy.deepcopy(base_cert); c5["dx_den_pow10"] = 125
    expect_code("NC5_dx_too_small", "SIGN_L", lambda: verify_cert(c5))

    c6 = copy.deepcopy(base_cert)
    c6["x_mid_num"] = str(int(base_cert["x_mid_num"]) + 2 * (10 ** (135 - 119)))
    expect_code("NC6_xmid_shifted", "SIGN_M", lambda: verify_cert(c6))

    c7 = copy.deepcopy(base_cert); c7["quadrature"]["N"] = 30
    expect_code("NC7_small_N", "SIGN_L", lambda: verify_cert(c7))

    c8 = copy.deepcopy(base_cert); c8["quadrature"]["K"] = 12
    expect_code("NC8_small_K", "SIGN_L", lambda: verify_cert(c8))

    c9 = copy.deepcopy(base_cert); c9["previous_ub_num"] = "230607361896454609860659507485"
    expect_code("NC9_tampered_prev", "PREV_REF", lambda: verify_cert(c9))

    c10 = copy.deepcopy(base_cert); c10["bad"] = float("1")
    expect_code("NC10_float_dict", "FLOAT_OBJ", lambda: verify_cert(c10))
    return 10


def main() -> None:
    t0 = time.monotonic_ns()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c21c_ub_240d.json")
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    cert = strict_json_loads(raw)
    res = verify_cert(cert)
    nc = run_negative_controls(raw, cert)
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"PASS verify_c21c_ub_arb.py: H(xL)>{res['H_L_lo']}, H(xM)<{res['H_M_hi']}, H(xR)>{res['H_R_lo']}, "
          f"E_tot<={res['E_tot']} [{nc}/{nc} code-matched controls rejected, {dt_ms}ms]")


if __name__ == "__main__":
    main()
