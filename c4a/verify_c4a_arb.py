#!/usr/bin/env python3
"""verify_c4a_arb.py -- Independent python-flint Arb verifier for C_4a 250-digit upper bound.

Directly verifies the Ellenberg-Gijswijt (2017) slice-rank constant
    Gamma = min_{0 < x < 1} x^(-2/3) * (1 + x + x^2)
at x* = (sqrt(33) - 1)/8 using 1200-bit Arb ball arithmetic.
Zero assert statements, no floats in certified arithmetic, hard-coded [Don2026-4a-EG] reference,
strict JSON parsing, and 12 error-code-matched negative controls.
"""
import copy
import json
import os
import sys
import time
from fractions import Fraction

import flint
from flint import arb

HARDCODED_DON2026_UB = Fraction(2755105, 10 ** 6)


def require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise ValueError(f"[{code}] {msg}")


def strict_json_loads(raw: str) -> dict:
    def reject_float(s: str):
        raise ValueError(f"[FLOAT_JSON] Float literal forbidden in certificate: {s}")

    def reject_const(s: str):
        raise ValueError(f"[CONST_JSON] Non-finite constant forbidden: {s}")

    def reject_dups(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"[DUP_KEY] Duplicate JSON key: {k}")
            out[k] = v
        return out

    obj = json.loads(
        raw,
        parse_float=reject_float,
        parse_constant=reject_const,
        object_pairs_hook=reject_dups,
    )
    require(isinstance(obj, dict), "ROOT_TYPE", "Root JSON must be an object")
    return obj


def reject_floats(obj, path="root") -> None:
    if isinstance(obj, float):
        raise ValueError(f"[FLOAT_OBJ] Float found at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_floats(v, f"{path}[{i}]")


def parse_pos_int_str(s, name: str) -> int:
    require(isinstance(s, str) and len(s) > 0 and s.isdigit(), "INT_STR", f"{name} must be a digit string")
    val = int(s)
    require(val > 0, "POS_INT", f"{name} must be positive")
    return val


def format_decimal(num: int, pow10: int) -> str:
    s = str(num)
    if len(s) <= pow10:
        s = "0" * (pow10 - len(s) + 1) + s
    return s[:-pow10] + "." + s[-pow10:]


def verify_cert(cert: dict, prec_bits: int = 1200) -> dict:
    reject_floats(cert)
    require(cert.get("constant") == "C_4a", "CONST_ID", "Expected constant == 'C_4a'")
    den_pow10 = cert.get("den_pow10")
    require(isinstance(den_pow10, int) and not isinstance(den_pow10, bool) and den_pow10 >= 250,
            "DEN_POW", "den_pow10 must be int >= 250")

    lb_num = parse_pos_int_str(cert.get("gamma_lb_num"), "gamma_lb_num")
    ub_num = parse_pos_int_str(cert.get("gamma_ub_num"), "gamma_ub_num")
    require(ub_num == lb_num + 1, "WIDTH", "Expected consecutive integers gamma_ub_num == gamma_lb_num + 1")

    require(cert.get("gamma_lb_decimal") == format_decimal(lb_num, den_pow10), "LB_DEC", "gamma_lb_decimal mismatch")
    require(cert.get("gamma_ub_decimal") == format_decimal(ub_num, den_pow10), "UB_DEC", "gamma_ub_decimal mismatch")

    prev_num = parse_pos_int_str(cert.get("previous_record_num"), "previous_record_num")
    prev_pow = cert.get("previous_record_den_pow10")
    require(isinstance(prev_pow, int) and not isinstance(prev_pow, bool) and prev_pow >= 1, "PREV_POW", "Invalid prev pow")
    require(Fraction(prev_num, 10 ** prev_pow) == HARDCODED_DON2026_UB,
            "PREV_REF", "previous_record does not match hard-coded [Don2026-4a-EG] 2755105/10^6")
    require(Fraction(ub_num, 10 ** den_pow10) < HARDCODED_DON2026_UB,
            "STRICT_IMPROVE", "gamma_ub does not strictly tighten hard-coded 2755105/10^6")

    flint.ctx.prec = prec_bits
    scale = arb(10) ** den_pow10
    lb_arb = arb(lb_num) / scale
    ub_arb = arb(ub_num) / scale

    # Directly evaluate Ellenberg-Gijswijt objective f(x) = x^(-2/3) * (1 + x + x^2)
    s33 = arb(33).sqrt()
    x_star = (s33 - 1) / 8
    require(bool(x_star > 0) and bool(x_star < 1), "X_RANGE", "x* must lie in (0, 1)")

    # Verify f'(x) = (4x^2 + x - 2)/(3 x^(5/3)) sign change on [1/2, 3/4] and strict convexity f''(x) > 0:
    # f''(x) = (2/9) x^(-8/3) (2x^2 - x + 5); discriminant of 2x^2 - x + 5 is (-1)^2 - 4*2*5 = -39 < 0
    q_left = 4 * (arb(1) / 2) ** 2 + arb(1) / 2 - 2
    q_right = 4 * (arb(3) / 4) ** 2 + arb(3) / 4 - 2
    require(bool(q_left < 0) and bool(q_right > 0), "SIGN_CHANGE", "Derivative sign change on [1/2, 3/4] failed")
    disc_fpp = (-1) ** 2 - 4 * 2 * 5
    require(disc_fpp < 0, "CONVEX", "Convexity numerator discriminant not negative")
    # Also verify f''(x_star) > 0 directly in Arb
    fpp_at_star = (arb(2) / 9) * (x_star ** (-arb(8) / 3)) * (2 * x_star * x_star - x_star + 5)
    require(bool(fpp_at_star > 0), "FPP_POS", "f''(x*) not certified > 0")

    # Evaluate Gamma = (1 + x* + x*^2) / x*^(2/3) directly
    gamma = (1 + x_star + x_star * x_star) / (x_star ** (arb(2) / 3))
    require(bool(gamma > lb_arb), "LB_FAIL", "Certified Gamma is not strictly above gamma_lb")
    require(bool(gamma < ub_arb), "UB_FAIL", "Certified Gamma is not strictly below gamma_ub")

    # Consistency check against algebraic_identity fields in certificate
    alg = cert.get("algebraic_identity")
    require(isinstance(alg, dict), "ALG_DICT", "Missing algebraic_identity")
    require(alg.get("x_star_poly") == [-2, 1, 4], "X_POLY", "Expected x_star_poly == [-2, 1, 4]")
    a_c = alg.get("gamma3_a")
    b_c = alg.get("gamma3_b")
    rad_c = alg.get("gamma3_radicand")
    den_c = alg.get("gamma3_den")
    for nm, val in [("gamma3_a", a_c), ("gamma3_b", b_c), ("gamma3_radicand", rad_c), ("gamma3_den", den_c)]:
        require(isinstance(val, int) and not isinstance(val, bool) and val > 0, "ALG_INT", f"Invalid {nm}")
    g3_alg = (arb(a_c) + arb(b_c) * arb(rad_c).sqrt()) / arb(den_c)
    require(bool((gamma ** 3 - g3_alg).contains(0)), "ALG_MATCH", "gamma^3 inconsistent with algebraic_identity")

    return {
        "gamma_prefix": format_decimal(lb_num, den_pow10)[:32],
        "ub_prefix": format_decimal(ub_num, den_pow10)[:32],
        "prec_bits": prec_bits,
    }


def run_negative_controls(raw_json: str, base_cert: dict) -> int:
    def expect_code(name: str, expected_code: str, fn) -> None:
        try:
            fn()
        except ValueError as exc:
            if f"[{expected_code}]" not in str(exc):
                raise RuntimeError(f"Control {name} failed with wrong code: {exc} (expected [{expected_code}])")
            return
        raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")

    expect_code("NC1_float_json", "FLOAT_JSON", lambda: strict_json_loads(raw_json.replace(": 250,", ": 250.0,", 1)))
    expect_code("NC2_dup_key", "DUP_KEY", lambda: strict_json_loads('{"constant":"C_4a","constant":"C_4a"}'))

    c3 = copy.deepcopy(base_cert); c3["constant"] = "C_4b"
    expect_code("NC3_wrong_const", "CONST_ID", lambda: verify_cert(c3))

    c4 = copy.deepcopy(base_cert)
    c4["gamma_ub_num"] = base_cert["gamma_lb_num"]
    c4["gamma_ub_decimal"] = base_cert["gamma_lb_decimal"]
    expect_code("NC4_width_zero", "WIDTH", lambda: verify_cert(c4))

    c5 = copy.deepcopy(base_cert)
    new_lb = int(base_cert["gamma_lb_num"]) + 1
    c5["gamma_lb_num"] = str(new_lb); c5["gamma_ub_num"] = str(new_lb + 1)
    c5["gamma_lb_decimal"] = format_decimal(new_lb, 250); c5["gamma_ub_decimal"] = format_decimal(new_lb + 1, 250)
    expect_code("NC5_lb_too_high", "LB_FAIL", lambda: verify_cert(c5))

    c6 = copy.deepcopy(base_cert)
    new_lb = int(base_cert["gamma_lb_num"]) - 1
    c6["gamma_lb_num"] = str(new_lb); c6["gamma_ub_num"] = str(new_lb + 1)
    c6["gamma_lb_decimal"] = format_decimal(new_lb, 250); c6["gamma_ub_decimal"] = format_decimal(new_lb + 1, 250)
    expect_code("NC6_ub_too_low", "UB_FAIL", lambda: verify_cert(c6))

    c7 = copy.deepcopy(base_cert); c7["gamma_ub_decimal"] = base_cert["gamma_lb_decimal"]
    expect_code("NC7_dec_mismatch", "UB_DEC", lambda: verify_cert(c7))

    c8 = copy.deepcopy(base_cert); c8["algebraic_identity"]["x_star_poly"] = [7, 7, 7]
    expect_code("NC8_bad_xpoly", "X_POLY", lambda: verify_cert(c8))

    c9 = copy.deepcopy(base_cert); c9["previous_record_num"] = "3000000"
    expect_code("NC9_tampered_prev", "PREV_REF", lambda: verify_cert(c9))

    c10 = copy.deepcopy(base_cert); c10["algebraic_identity"]["gamma3_a"] = 5590
    expect_code("NC10_bad_alg_a", "ALG_MATCH", lambda: verify_cert(c10))

    c11 = copy.deepcopy(base_cert); c11["algebraic_identity"]["gamma3_radicand"] = 34
    expect_code("NC11_bad_radicand", "ALG_MATCH", lambda: verify_cert(c11))

    c12 = copy.deepcopy(base_cert); c12["extra"] = float("1")
    expect_code("NC12_float_dict", "FLOAT_OBJ", lambda: verify_cert(c12))
    return 12


def main() -> None:
    t0 = time.monotonic_ns()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c4a_250d.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        raw = f.read()
    cert = strict_json_loads(raw)
    res = verify_cert(cert)
    n_nc = run_negative_controls(raw, cert)
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"PASS verify_c4a_arb.py: Gamma in ({res['gamma_prefix']}..., {res['ub_prefix']}...) "
          f"[prec={res['prec_bits']}b, {n_nc}/{n_nc} code-matched controls rejected, {dt_ms}ms]")


if __name__ == "__main__":
    main()
