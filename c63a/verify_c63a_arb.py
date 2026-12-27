#!/usr/bin/env python3
"""verify_c63a_arb.py -- Independent python-flint Arb verifier for C_63a 250-digit upper bound.

Directly verifies Li-Yang (2023) arXiv:2308.14859v2 Definition 1.1 on [-0.35, -0.3]:
    g(x) = -8/25*x - 1/200*(sqrt(2*(1-14*x)) - 5*sqrt(-1-8*x))^2 + 51/200 + x = 0
via 1200-bit Arb IVT sign change and global strict monotonicity on [-0.35, -0.3].
Zero assert statements, zero floats, strict JSON parsing, 12 negative controls.
"""
import copy
import json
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
        raise ValueError(f"[FLOAT_JSON] Float literal forbidden: {s}")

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
    require(isinstance(obj, dict), "ROOT_TYPE", "Root JSON must be a dict")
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
    val = int(s)
    require(val > 0, "POS_INT", f"{name} must be positive")
    return val


def format_decimal(num: int, pow10: int) -> str:
    s = str(num)
    if len(s) <= pow10:
        s = "0" * (pow10 - len(s) + 1) + s
    return s[:-pow10] + "." + s[-pow10:]


def eval_g(x: arb) -> arb:
    """Li-Yang Definition 1.1 residual g(x) = LHS(x) - (-x)."""
    a = (2 * (1 - 14 * x)).sqrt()
    b = 5 * (-1 - 8 * x).sqrt()
    return -arb(8) / 25 * x - (a - b) ** 2 / 200 + arb(51) / 200 + x


def eval_g_prime(x: arb) -> arb:
    """Exact derivative g'(x) on [-0.35, -0.3]."""
    # g(x) = (17/25)*x + 51/200 - (1/200)*(2 - 28x - 25 - 200x - 10*sqrt(2*(1-14x)*(-1-8x)))
    #      = (17/25)*x + 51/200 - (1/200)*(-23 - 228x) + (1/20)*sqrt(2*(1-14x)*(-1-8x))
    #      = (91/50)*x + 37/100 + (1/20)*sqrt(2*(1-14x)*(-1-8x))
    # Let u(x) = 2*(1-14x)*(-1-8x) = 2*(112*x^2 + 6*x - 1), u'(x) = 4*(112*x + 3)
    u = 2 * (1 - 14 * x) * (-1 - 8 * x)
    du = 4 * (112 * x + 3)
    return arb(91) / 50 + du / (40 * u.sqrt())


def verify_cert(cert: dict, prec_bits: int = 1200) -> dict:
    reject_floats(cert)
    require(cert.get("constant") == "C_63a", "CONST_ID", "Expected constant == 'C_63a'")
    den_pow10 = cert.get("den_pow10")
    require(isinstance(den_pow10, int) and not isinstance(den_pow10, bool) and den_pow10 >= 250,
            "DEN_POW", "den_pow10 must be int >= 250")

    lb_num = parse_pos_int_str(cert.get("theta_lb_num"), "theta_lb_num")
    ub_num = parse_pos_int_str(cert.get("theta_ub_num"), "theta_ub_num")
    require(ub_num == lb_num + 1, "WIDTH", "Expected theta_ub_num == theta_lb_num + 1")

    require(cert.get("theta_lb_decimal") == format_decimal(lb_num, den_pow10), "LB_DEC", "theta_lb_decimal mismatch")
    require(cert.get("theta_ub_decimal") == format_decimal(ub_num, den_pow10), "UB_DEC", "theta_ub_decimal mismatch")

    prev_num = parse_pos_int_str(cert.get("previous_record_num"), "previous_record_num")
    prev_pow = cert.get("previous_record_den_pow10")
    require(isinstance(prev_pow, int) and not isinstance(prev_pow, bool) and prev_pow >= 1, "PREV_POW", "Invalid prev pow")
    require(Fraction(ub_num, 10 ** den_pow10) < Fraction(prev_num, 10 ** prev_pow),
            "STRICT_IMPROVE", "theta_ub does not strictly improve previous record")

    flint.ctx.prec = prec_bits
    scale = arb(10) ** den_pow10
    x_left = -arb(ub_num) / scale
    x_right = -arb(lb_num) / scale

    # Verify [-theta_ub, -theta_lb] subset (-0.35, -0.3)
    lo_dom = -arb(35) / 100
    hi_dom = -arb(30) / 100
    require(bool(x_left > lo_dom) and bool(x_right < hi_dom), "DOMAIN", "Enclosure outside (-0.35, -0.3)")

    # Verify strict monotonicity g'(x) > 0 across entire [-0.35, -0.3] via 8 subintervals
    n_sub = 8
    step = (hi_dom - lo_dom) / n_sub
    for i in range(n_sub):
        mid = lo_dom + step * (arb(i) + arb(1) / 2)
        box = mid + arb(0, step / 2)
        gp = eval_g_prime(box)
        require(bool(gp > 0), "MONOTONE", f"g'(x) not certified > 0 on subinterval {i}")

    # Verify IVT sign change: g(-theta_ub) < 0 < g(-theta_lb)
    g_left = eval_g(x_left)
    g_right = eval_g(x_right)
    require(bool(g_left < 0), "IVT_LEFT", "g(-theta_ub) not certified < 0")
    require(bool(g_right > 0), "IVT_RIGHT", "g(-theta_lb) not certified > 0")

    # Cross-check against closed form in certificate
    cf = cert.get("closed_form")
    require(isinstance(cf, dict), "CF_DICT", "Missing closed_form")
    a_c, b_c, rad_c, den_c = cf.get("a"), cf.get("b"), cf.get("radicand"), cf.get("den")
    for nm, v in [("a", a_c), ("b", b_c), ("radicand", rad_c), ("den", den_c)]:
        require(isinstance(v, int) and not isinstance(v, bool) and v > 0, "CF_INT", f"Invalid {nm}")
    theta_cf = (arb(a_c) + arb(b_c) * arb(rad_c).sqrt()) / arb(den_c)
    require(bool(eval_g(-theta_cf).contains(0)), "CF_ROOT", "Closed form does not satisfy Definition 1.1")
    require(bool(theta_cf > arb(lb_num) / scale) and bool(theta_cf < arb(ub_num) / scale),
            "CF_ENCL", "Closed form outside [theta_lb, theta_ub]")

    return {
        "lb_prefix": format_decimal(lb_num, den_pow10)[:32],
        "ub_prefix": format_decimal(ub_num, den_pow10)[:32],
        "prec_bits": prec_bits,
    }


def run_negative_controls(raw_json: str, base_cert: dict) -> int:
    def expect_fail(name: str, fn) -> None:
        try:
            fn()
        except ValueError:
            return
        raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")

    expect_fail("NC1_float_json", lambda: strict_json_loads(raw_json.replace(": 250,", ": 250.0,", 1)))
    expect_fail("NC2_dup_key", lambda: strict_json_loads('{"constant":"C_63a","constant":"C_63a"}'))

    c3 = copy.deepcopy(base_cert); c3["constant"] = "C_64a"
    expect_fail("NC3_wrong_const", lambda: verify_cert(c3))

    c4 = copy.deepcopy(base_cert)
    c4["theta_ub_num"] = base_cert["theta_lb_num"]
    c4["theta_ub_decimal"] = base_cert["theta_lb_decimal"]
    expect_fail("NC4_ub_too_low", lambda: verify_cert(c4))

    c5 = copy.deepcopy(base_cert)
    n5 = int(base_cert["theta_lb_num"]) + 1
    c5["theta_lb_num"] = str(n5); c5["theta_ub_num"] = str(n5 + 1)
    c5["theta_lb_decimal"] = format_decimal(n5, 250); c5["theta_ub_decimal"] = format_decimal(n5 + 1, 250)
    expect_fail("NC5_shifted_up", lambda: verify_cert(c5))

    c6 = copy.deepcopy(base_cert)
    n6 = int(base_cert["theta_lb_num"]) - 1
    c6["theta_lb_num"] = str(n6); c6["theta_ub_num"] = str(n6 + 1)
    c6["theta_lb_decimal"] = format_decimal(n6, 250); c6["theta_ub_decimal"] = format_decimal(n6 + 1, 250)
    expect_fail("NC6_shifted_down", lambda: verify_cert(c6))

    c7 = copy.deepcopy(base_cert); c7["theta_ub_decimal"] = base_cert["theta_lb_decimal"]
    expect_fail("NC7_dec_mismatch", lambda: verify_cert(c7))

    c8 = copy.deepcopy(base_cert)
    c8["theta_ub_num"] = str(int(base_cert["theta_lb_num"]) + 2)
    c8["theta_ub_decimal"] = format_decimal(int(c8["theta_ub_num"]), 250)
    expect_fail("NC8_width_2", lambda: verify_cert(c8))

    c9 = copy.deepcopy(base_cert); c9["previous_record_num"] = "3144831759740"
    expect_fail("NC9_no_improve", lambda: verify_cert(c9))

    c10 = copy.deepcopy(base_cert); c10["closed_form"]["a"] = 3293
    expect_fail("NC10_bad_cf_a", lambda: verify_cert(c10))

    c11 = copy.deepcopy(base_cert); c11["closed_form"]["radicand"] = 1718
    expect_fail("NC11_bad_radicand", lambda: verify_cert(c11))

    c12 = copy.deepcopy(base_cert); c12["extra"] = 1.5
    expect_fail("NC12_float_dict", lambda: verify_cert(c12))
    return 12


def main() -> None:
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c63a_250d.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        raw = f.read()
    cert = strict_json_loads(raw)
    res = verify_cert(cert)
    n_nc = run_negative_controls(raw, cert)
    dt = time.time() - t0
    print(f"PASS verify_c63a_arb.py: theta* in ({res['lb_prefix']}..., {res['ub_prefix']}...) "
          f"[prec={res['prec_bits']}b, {n_nc}/{n_nc} negative controls rejected, {dt:.3f}s]")


if __name__ == "__main__":
    main()
