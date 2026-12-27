#!/usr/bin/env python3
"""verify_c63a_intiv.py -- Pure Python 3 stdlib exact-integer verifier for C_63a 250d upper bound.

Runs under: python3 -B -O -I -S verify_c63a_intiv.py
Zero floats, ast.Assert == 0, ast.Div == 0, zero external dependencies.
Proves in exact integer arithmetic that theta* = (3292 + 25*sqrt(1717)) / 13762
is the unique solution of Li-Yang Definition 1.1 on [0.3, 0.35], and verifies
theta_lb < theta* < theta_ub plus 12/12 hostile negative controls.
"""
import copy
import json
import os
import sys
import time


def halt_if_false(flag: bool, tag: str, detail: str) -> None:
    if not flag:
        raise ValueError(f"{tag}: {detail}")


def load_strict_json(text: str) -> dict:
    def no_float(tok: str):
        raise ValueError(f"FLOAT_FORBIDDEN: {tok}")

    def no_const(tok: str):
        raise ValueError(f"CONST_FORBIDDEN: {tok}")

    def no_dup_keys(items):
        tbl = {}
        for key, val in items:
            if key in tbl:
                raise ValueError(f"DUPLICATE_KEY: {key}")
            tbl[key] = val
        return tbl

    parsed = json.loads(
        text,
        parse_float=no_float,
        parse_constant=no_const,
        object_pairs_hook=no_dup_keys,
    )
    halt_if_false(isinstance(parsed, dict), "TYPE_ERR", "Top-level JSON must be a dict")
    return parsed


def scan_no_floats(node, where: str = "$") -> None:
    if isinstance(node, float):
        raise ValueError(f"FLOAT_NODE: {where}")
    if isinstance(node, dict):
        for k, v in node.items():
            scan_no_floats(v, f"{where}.{k}")
    elif isinstance(node, list):
        for idx, v in enumerate(node):
            scan_no_floats(v, f"{where}[{idx}]")


def read_pos_digits(val, label: str) -> int:
    halt_if_false(isinstance(val, str) and len(val) > 0 and val.isdigit(), "DIGIT_ERR", label)
    n = int(val)
    halt_if_false(n > 0, "NONPOS_ERR", label)
    return n


def decimal_repr(n: int, k: int) -> str:
    digits = str(n)
    if len(digits) <= k:
        digits = "0" * (k - len(digits) + 1) + digits
    return digits[:-k] + "." + digits[-k:]


def mul_q_sqrt1717(u: tuple, v: tuple) -> tuple:
    a, b = u
    c, d = v
    return (a * c + 1717 * b * d, a * d + b * c)


def verify_closed_form(cf: dict) -> tuple:
    """Verify exact equivalence with Li-Yang Definition 1.1 on [3/10, 7/20]:
    1) 182*theta - 37 > 0 on [3/10, 7/20] (so squaring is exact equivalence),
    2) theta = (a + b*sqrt(1717))/den satisfies 50*(1+14*theta)*(8*theta-1) == (182*theta-37)^2 in Z[sqrt(1717)],
    3) theta_+ in (3/10, 7/20) and conjugate root theta_- < 3/10 (uniqueness on [0.3, 0.35]).
    """
    a_c = cf.get("a")
    b_c = cf.get("b")
    rad_c = cf.get("radicand")
    den_c = cf.get("den")
    for nm, v in [("a", a_c), ("b", b_c), ("radicand", rad_c), ("den", den_c)]:
        halt_if_false(isinstance(v, int) and not isinstance(v, bool) and v > 0, "CF_TYPE", nm)
    halt_if_false(rad_c == 1717 and den_c == 13762, "CF_CONST", "Expected radicand=1717, den=13762")

    # 1) Positivity of 182*theta - 37 at left endpoint theta = 3/10: 182*3 > 37*10
    halt_if_false(182 * 3 > 37 * 10, "POS_RHS", "182*theta - 37 not positive on [0.3, 0.35]")
    # Positivity of 8*theta - 1 at theta = 3/10: 8*3 > 10
    halt_if_false(8 * 3 > 10, "POS_RAD", "8*theta - 1 not positive on [0.3, 0.35]")

    # 2) Cleared-denominator identity in Z[sqrt(1717)]:
    # Let T = den_c * theta = (a_c, b_c).
    # LHS = 50 * (den_c + 14*T) * (8*T - den_c)
    # RHS = (182*T - 37*den_c)^2
    T = (a_c, b_c)
    fac1 = (den_c + 14 * T[0], 14 * T[1])
    fac2 = (8 * T[0] - den_c, 8 * T[1])
    prod = mul_q_sqrt1717(fac1, fac2)
    lhs = (50 * prod[0], 50 * prod[1])
    lin = (182 * T[0] - 37 * den_c, 182 * T[1])
    rhs = mul_q_sqrt1717(lin, lin)
    halt_if_false(lhs == rhs, "QUAD_ID", "Closed form fails cleared Li-Yang quadratic identity")

    # 3) Verify 3/10 < theta_+ < 7/20 and theta_- < 3/10
    # 10*(a_c + b_c*sqrt(1717)) > 3*den_c <=> (10*a_c - 3*den_c) + 10*b_c*sqrt(1717) > 0
    halt_if_false(10 * a_c - 3 * den_c < 0, "SIGN_CHECK", "Unexpected sign")
    halt_if_false((3 * den_c - 10 * a_c) ** 2 < 1717 * ((10 * b_c) ** 2), "LO_DOM", "theta_+ <= 0.3")
    # 20*(a_c + b_c*sqrt(1717)) < 7*den_c <=> 20*b_c*sqrt(1717) < 7*den_c - 20*a_c
    halt_if_false(7 * den_c - 20 * a_c > 0, "HI_SIGN", "7*den - 20*a <= 0")
    halt_if_false(1717 * ((20 * b_c) ** 2) < (7 * den_c - 20 * a_c) ** 2, "HI_DOM", "theta_+ >= 0.35")
    # Conjugate root theta_- = (a_c - b_c*sqrt(1717))/den_c < 3/10 (since 10*a_c < 3*den_c already!)
    halt_if_false(10 * a_c < 3 * den_c, "CONJ_OUT", "Conjugate root not < 0.3")

    return (a_c, b_c, rad_c, den_c)


def check_certificate(cert: dict) -> dict:
    scan_no_floats(cert)
    halt_if_false(cert.get("constant") == "C_63a", "CONST", "Expected C_63a")
    k = cert.get("den_pow10")
    halt_if_false(isinstance(k, int) and not isinstance(k, bool) and k >= 250, "POW10", "den_pow10 < 250")

    lb = read_pos_digits(cert.get("theta_lb_num"), "theta_lb_num")
    ub = read_pos_digits(cert.get("theta_ub_num"), "theta_ub_num")
    halt_if_false(ub == lb + 1, "CONSEC", "theta_ub_num != theta_lb_num + 1")

    halt_if_false(cert.get("theta_lb_decimal") == decimal_repr(lb, k), "LB_STR", "lb decimal mismatch")
    halt_if_false(cert.get("theta_ub_decimal") == decimal_repr(ub, k), "UB_STR", "ub decimal mismatch")

    prev_num = read_pos_digits(cert.get("previous_record_num"), "previous_record_num")
    prev_k = cert.get("previous_record_den_pow10")
    halt_if_false(isinstance(prev_k, int) and not isinstance(prev_k, bool) and 1 <= prev_k <= k, "PREV_K", "bad prev_k")
    halt_if_false(ub < prev_num * (10 ** (k - prev_k)), "IMPROVE", "Does not strictly beat previous record")

    cf = cert.get("closed_form")
    halt_if_false(isinstance(cf, dict), "CF_MISSING", "Missing closed_form")
    a_c, b_c, rad_c, den_c = verify_closed_form(cf)

    powk = 10 ** k
    rhs_sq = rad_c * ((b_c * powk) ** 2)

    lhs_lb = den_c * lb - a_c * powk
    halt_if_false(lhs_lb > 0, "LB_SIGN", "Expected den*lb > a*10^k")
    halt_if_false(lhs_lb * lhs_lb < rhs_sq, "LB_BOUND", "theta_lb not strictly below theta*")

    lhs_ub = den_c * ub - a_c * powk
    halt_if_false(lhs_ub > 0, "UB_SIGN", "Expected den*ub > a*10^k")
    halt_if_false(lhs_ub * lhs_ub > rhs_sq, "UB_BOUND", "theta_ub not strictly above theta*")

    return {"lb_head": decimal_repr(lb, k)[:32], "ub_head": decimal_repr(ub, k)[:32]}


def run_hostile_controls(raw_text: str, base: dict) -> int:
    def must_reject(tag: str, thunk) -> None:
        try:
            thunk()
        except ValueError:
            return
        raise RuntimeError(f"Hostile control {tag} was NOT rejected!")

    must_reject("HC1_float_json", lambda: load_strict_json(raw_text.replace("13762", "13762.0", 1)))
    must_reject("HC2_dup_key", lambda: load_strict_json('{"constant":"C_63a","constant":"C_63a"}'))

    m3 = copy.deepcopy(base); m3["constant"] = "C_64a"
    must_reject("HC3_bad_const", lambda: check_certificate(m3))

    m4 = copy.deepcopy(base)
    m4["theta_ub_num"] = base["theta_lb_num"]
    m4["theta_ub_decimal"] = base["theta_lb_decimal"]
    must_reject("HC4_ub_eq_lb", lambda: check_certificate(m4))

    m5 = copy.deepcopy(base)
    n5 = int(base["theta_lb_num"]) + 1
    m5["theta_lb_num"] = str(n5); m5["theta_ub_num"] = str(n5 + 1)
    m5["theta_lb_decimal"] = decimal_repr(n5, 250); m5["theta_ub_decimal"] = decimal_repr(n5 + 1, 250)
    must_reject("HC5_shifted_up", lambda: check_certificate(m5))

    m6 = copy.deepcopy(base)
    n6 = int(base["theta_lb_num"]) - 1
    m6["theta_lb_num"] = str(n6); m6["theta_ub_num"] = str(n6 + 1)
    m6["theta_lb_decimal"] = decimal_repr(n6, 250); m6["theta_ub_decimal"] = decimal_repr(n6 + 1, 250)
    must_reject("HC6_shifted_down", lambda: check_certificate(m6))

    m7 = copy.deepcopy(base); m7["theta_lb_decimal"] = base["theta_ub_decimal"]
    must_reject("HC7_dec_mismatch", lambda: check_certificate(m7))

    m8 = copy.deepcopy(base); m8["previous_record_num"] = "3144831759740"
    must_reject("HC8_no_beat", lambda: check_certificate(m8))

    m9 = copy.deepcopy(base); m9["closed_form"]["a"] = 3291
    must_reject("HC9_bad_a", lambda: check_certificate(m9))

    m10 = copy.deepcopy(base); m10["closed_form"]["b"] = 26
    must_reject("HC10_bad_b", lambda: check_certificate(m10))

    m11 = copy.deepcopy(base); m11["den_pow10"] = 249
    must_reject("HC11_short_pow", lambda: check_certificate(m11))

    m12 = copy.deepcopy(base); m12["injected_float"] = 0.0
    must_reject("HC12_float_in_obj", lambda: check_certificate(m12))
    return 12


def main() -> None:
    t0 = time.time()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c63a_250d.json")
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    cert = load_strict_json(raw)
    out = check_certificate(cert)
    nc = run_hostile_controls(raw, cert)
    dt = time.time() - t0
    print(f"PASS verify_c63a_intiv.py: theta* in ({out['lb_head']}..., {out['ub_head']}...) "
          f"[pure-stdlib zero-float zero-div, {nc}/{nc} hostile controls rejected, {dt:.3f}s]")


if __name__ == "__main__":
    main()
