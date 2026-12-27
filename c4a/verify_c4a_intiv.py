#!/usr/bin/env python3
"""verify_c4a_intiv.py -- Pure Python 3 stdlib exact-integer verifier for C_4a 250d upper bound.

Runs under: python3 -B -O -I -S verify_c4a_intiv.py
No floats in certified arithmetic, ast.Assert == 0, ast.Div == 0, zero external dependencies.
Proves algebraically in Z[sqrt(33)] that Gamma^3 = (5589 + 891*sqrt(33)) / 512,
checks hard-coded [Don2026-4a-EG] 2755105/10^6, and verifies gamma_lb^3 < Gamma^3 < gamma_ub^3
plus 12/12 error-code-matched hostile negative controls.
"""
import copy
import json
import os
import sys
import time

REF_DON2026_NUM = 2755105
REF_DON2026_POW10 = 6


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


def mul_q_sqrt33(u: tuple, v: tuple) -> tuple:
    a, b = u
    c, d = v
    return (a * c + 33 * b * d, a * d + b * c)


def verify_exact_algebraic_identity(alg: dict) -> tuple:
    halt_if_false(alg.get("x_star_poly") == [-2, 1, 4], "XPOLY_ERR", "Expected x_star_poly == [-2, 1, 4]")
    x8 = (-1, 1)
    x8_sq = mul_q_sqrt33(x8, x8)
    poly_val = (4 * x8_sq[0] + 8 * x8[0] - 128, 4 * x8_sq[1] + 8 * x8[1])
    halt_if_false(poly_val == (0, 0), "ROOT_ID", "x* does not satisfy 4x^2 + x - 2 = 0")
    halt_if_false(1 < 33 < 81, "RANGE_ID", "x* not in (0,1)")

    S = (64 + 8 * x8[0] + x8_sq[0], 8 * x8[1] + x8_sq[1])
    S3 = mul_q_sqrt33(mul_q_sqrt33(S, S), S)
    lhs = (512 * S3[0], 512 * S3[1])

    a_c = alg.get("gamma3_a")
    b_c = alg.get("gamma3_b")
    rad_c = alg.get("gamma3_radicand")
    den_c = alg.get("gamma3_den")
    for nm, v in [("gamma3_a", a_c), ("gamma3_b", b_c), ("gamma3_radicand", rad_c), ("gamma3_den", den_c)]:
        halt_if_false(isinstance(v, int) and not isinstance(v, bool) and v > 0, "ALG_TYPE", nm)
    halt_if_false(rad_c == 33 and den_c == 512, "ALG_CONST", "Expected radicand=33, den=512")

    rhs_base = mul_q_sqrt33((a_c, b_c), x8_sq)
    rhs = (4096 * rhs_base[0], 4096 * rhs_base[1])
    halt_if_false(lhs == rhs, "GAMMA3_ID", "Exact Z[sqrt(33)] identity for Gamma^3 failed")
    return (a_c, b_c, rad_c, den_c)


def check_certificate(cert: dict) -> dict:
    scan_no_floats(cert)
    halt_if_false(cert.get("constant") == "C_4a", "CONST", "Expected C_4a")
    k = cert.get("den_pow10")
    halt_if_false(isinstance(k, int) and not isinstance(k, bool) and k >= 250, "POW10", "den_pow10 < 250")

    lb = read_pos_digits(cert.get("gamma_lb_num"), "gamma_lb_num")
    ub = read_pos_digits(cert.get("gamma_ub_num"), "gamma_ub_num")
    halt_if_false(ub == lb + 1, "CONSEC", "gamma_ub_num != gamma_lb_num + 1")

    halt_if_false(cert.get("gamma_lb_decimal") == decimal_repr(lb, k), "LB_STR", "lb decimal mismatch")
    halt_if_false(cert.get("gamma_ub_decimal") == decimal_repr(ub, k), "UB_STR", "ub decimal mismatch")

    prev_num = read_pos_digits(cert.get("previous_record_num"), "previous_record_num")
    prev_k = cert.get("previous_record_den_pow10")
    halt_if_false(isinstance(prev_k, int) and not isinstance(prev_k, bool) and prev_k == REF_DON2026_POW10
                  and prev_num == REF_DON2026_NUM, "PREV_REF", "Does not match hard-coded 2755105/10^6")
    halt_if_false(ub < REF_DON2026_NUM * (10 ** (k - REF_DON2026_POW10)), "IMPROVE", "Does not tighten 2755105/10^6")

    alg = cert.get("algebraic_identity")
    halt_if_false(isinstance(alg, dict), "ALG_MISSING", "Missing algebraic_identity")
    a_c, b_c, rad_c, den_c = verify_exact_algebraic_identity(alg)

    pow3k = 10 ** (3 * k)
    rhs_sq = rad_c * ((b_c * pow3k) ** 2)

    lhs_lb = den_c * (lb ** 3) - a_c * pow3k
    halt_if_false(lhs_lb > 0, "LB_SIGN", "Expected den_c * lb^3 > a_c * 10^(3k)")
    halt_if_false(lhs_lb * lhs_lb < rhs_sq, "LB_BOUND", "gamma_lb is not strictly below Gamma")

    lhs_ub = den_c * (ub ** 3) - a_c * pow3k
    halt_if_false(lhs_ub > 0, "UB_SIGN", "Expected den_c * ub^3 > a_c * 10^(3k)")
    halt_if_false(lhs_ub * lhs_ub > rhs_sq, "UB_BOUND", "gamma_ub is not strictly above Gamma")

    return {"lb_head": decimal_repr(lb, k)[:32], "ub_head": decimal_repr(ub, k)[:32]}


def run_hostile_controls(raw_text: str, base: dict) -> int:
    def must_reject(tag: str, code: str, thunk) -> None:
        try:
            thunk()
        except ValueError as exc:
            if not str(exc).startswith(code + ":"):
                raise RuntimeError(f"Control {tag} failed with wrong code: {exc} (expected {code}:)")
            return
        raise RuntimeError(f"Hostile control {tag} was NOT rejected!")

    must_reject("HC1_float_json", "FLOAT_FORBIDDEN", lambda: load_strict_json(raw_text.replace("512", "512.0", 1)))
    must_reject("HC2_dup_key", "DUPLICATE_KEY", lambda: load_strict_json('{"constant":"C_4a","constant":"C_4a"}'))

    m3 = copy.deepcopy(base); m3["constant"] = "C_4c"
    must_reject("HC3_bad_const", "CONST", lambda: check_certificate(m3))

    m4 = copy.deepcopy(base)
    m4["gamma_ub_num"] = base["gamma_lb_num"]; m4["gamma_ub_decimal"] = base["gamma_lb_decimal"]
    must_reject("HC4_ub_eq_lb", "CONSEC", lambda: check_certificate(m4))

    m5 = copy.deepcopy(base)
    n5 = int(base["gamma_lb_num"]) + 1
    m5["gamma_lb_num"] = str(n5); m5["gamma_ub_num"] = str(n5 + 1)
    m5["gamma_lb_decimal"] = decimal_repr(n5, 250); m5["gamma_ub_decimal"] = decimal_repr(n5 + 1, 250)
    must_reject("HC5_shifted_up", "LB_BOUND", lambda: check_certificate(m5))

    m6 = copy.deepcopy(base)
    n6 = int(base["gamma_lb_num"]) - 1
    m6["gamma_lb_num"] = str(n6); m6["gamma_ub_num"] = str(n6 + 1)
    m6["gamma_lb_decimal"] = decimal_repr(n6, 250); m6["gamma_ub_decimal"] = decimal_repr(n6 + 1, 250)
    must_reject("HC6_shifted_down", "UB_BOUND", lambda: check_certificate(m6))

    m7 = copy.deepcopy(base); m7["gamma_lb_decimal"] = base["gamma_ub_decimal"]
    must_reject("HC7_dec_mismatch", "LB_STR", lambda: check_certificate(m7))

    m8 = copy.deepcopy(base); m8["previous_record_num"] = "3000000"
    must_reject("HC8_tampered_prev", "PREV_REF", lambda: check_certificate(m8))

    m9 = copy.deepcopy(base); m9["algebraic_identity"]["gamma3_a"] = 5588
    must_reject("HC9_bad_a", "GAMMA3_ID", lambda: check_certificate(m9))

    m10 = copy.deepcopy(base); m10["algebraic_identity"]["x_star_poly"] = [7, 7, 7]
    must_reject("HC10_bad_xpoly", "XPOLY_ERR", lambda: check_certificate(m10))

    m11 = copy.deepcopy(base); m11["den_pow10"] = 249
    must_reject("HC11_short_pow", "POW10", lambda: check_certificate(m11))

    m12 = copy.deepcopy(base); m12["injected_float"] = float("0")
    must_reject("HC12_float_in_obj", "FLOAT_NODE", lambda: check_certificate(m12))
    return 12


def main() -> None:
    t0 = time.monotonic_ns()
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "cert_c4a_250d.json")
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    cert = load_strict_json(raw)
    out = check_certificate(cert)
    nc = run_hostile_controls(raw, cert)
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"PASS verify_c4a_intiv.py: Gamma in ({out['lb_head']}..., {out['ub_head']}...) "
          f"[pure-stdlib zero-div, {nc}/{nc} code-matched controls rejected, {dt_ms}ms]")


if __name__ == "__main__":
    main()
