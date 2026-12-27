#!/usr/bin/env python3
"""
verify_c109a_v2_arb.py -- Independent Verifier 2 (python-flint Arb ball arithmetic
using rigorous complex-strip acb.integral quadrature) for Wave 41 C_109a.

Usage:
    python3 -O verify_c109a_v2_arb.py [witness_c109a.json]

Zero shared code with verify_c109a_v1_intiv.py, zero assert statements (ast.Assert == 0),
zero float literals, and >= 10 adversarial negative controls.
"""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path
from flint import acb, arb, ctx


def abort(reason: str) -> None:
    raise RuntimeError(f"ARB VERIFICATION FAILED: {reason}")


def read_rat(d: dict, nk: str, dk: str) -> Fraction:
    ns, ds = d.get(nk), d.get(dk)
    if not isinstance(ns, str) or not isinstance(ds, str):
        abort(f"{nk}/{dk} must be strings")
    n, den = int(ns), int(ds)
    if den <= 0:
        abort(f"{dk} must be positive")
    return Fraction(n, den)


def q_to_acb(q: Fraction) -> acb:
    return acb(q.numerator) / acb(q.denominator)


def q_to_arb(q: Fraction) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def integrate_tail_arb(r_min: Fraction, r_max: Fraction, k_min: int, k_max: int) -> arb:
    """
    Rigorous Arb quadrature of the exact k_min..k_max isolated star-cluster integral:
      int_{r_min}^{r_max} int_0^r sum_{k=k_min}^{k_max} [2*pi*u*(pi*u^2)^{k-2}/(k*(k-2)!)] exp(-pi*(r+u)^2) du dr.
    Substitutes u = r * t (t in [0, 1]) so the domain is the fixed rectangle [r_min, r_max] x [0, 1],
    allowing direct nested acb.integral with rigorous complex-strip error bounds!
    """
    if not (Fraction(0) < r_min < r_max):
        abort("invalid r interval")
    if k_min < 5 or k_max < k_min or k_max > 40:
        abort("invalid k range")

    pi = acb.pi()
    two = acb(2)
    # Precompute 1 / (k * (k-2)!) as exact acb constants
    coeffs = []
    fact = 1
    for m in range(1, k_min - 2):
        fact *= m
    for k in range(k_min, k_max + 1):
        m = k - 2
        if m > 0:
            fact *= m
        coeffs.append(acb(1) / acb(k * fact))

    def outer_integrand(r: acb, analytic: bool) -> acb:
        def inner_integrand(t: acb, an2: bool) -> acb:
            u = r * t
            x = pi * u * u
            # Evaluate sum_{k=k_min}^{k_max} c_k * x^{k-2}
            xp = x ** (k_min - 2)
            poly = acb(0)
            for c in coeffs:
                poly += c * xp
                xp *= x
            rp = r + u
            return (two * pi * u * r) * poly * (-(pi * rp * rp)).exp()
        return acb.integral(inner_integrand, acb(0), acb(1), rel_tol=arb(1) / arb(1 << 40), abs_tol=arb(1) / arb(1 << 45))

    res = acb.integral(outer_integrand, q_to_acb(r_min), q_to_acb(r_max), rel_tol=arb(1) / arb(1 << 35), abs_tol=arb(1) / arb(1 << 40))
    return res.real


PINNED_UPSTREAM_BASE = Fraction(643383143353, 1000000000000)


def check_bundle(data: dict) -> dict:
    ctx.dps = 30
    if data.get("constant") != "C_109a":
        abort("wrong constant id")
    base = read_rat(data, "upstream_base_num", "upstream_base_den")
    if base != PINNED_UPSTREAM_BASE:
        abort(f"upstream_base {base} != pinned {PINNED_UPSTREAM_BASE}")
    prev = read_rat(data, "previous_record_num", "previous_record_den")
    target = read_rat(data, "target_lb_num", "target_lb_den")
    r_min = read_rat(data, "r_min_num", "r_min_den")
    r_max = read_rat(data, "r_max_num", "r_max_den")

    if not (target > prev):
        abort("target <= previous record")
    if r_min < Fraction(113, 100):
        abort("r_min below 113/100 cutoff")

    k_min = int(data["k_min"])
    k_max = int(data["k_max"])
    tail_ball = integrate_tail_arb(r_min, r_max, k_min, k_max)
    total_ball = q_to_arb(base) + tail_ball
    target_arb = q_to_arb(target)

    if not (total_ball.lower() > target_arb.upper()):
        abort(f"certified {total_ball} <= target {target_arb}")

    return {
        "upstream_base": str(q_to_arb(base)),
        "tail_k5_ball": str(tail_ball),
        "total_ball": str(total_ball),
        "target": str(target),
        "margin_lo": str((total_ball - target_arb).lower()),
    }


def ast_check() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            abort("ast.Assert detected")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            abort(f"float literal {node.value!r} detected")


def negative_suite(base_data: dict) -> int:
    def cp():
        return json.loads(json.dumps(base_data))

    bad = [
        ("wrong_constant", {**cp(), "constant": "C_113a"}),
        ("target_too_high", {**cp(), "target_lb_num": "643385"}),
        ("target_eq_prev", {**cp(), "target_lb_num": "643383241450", "target_lb_den": "1000000000000"}),
        ("target_over_exact", {**cp(), "target_lb_num": "6433841", "target_lb_den": "10000000"}),
        ("k_min_4_overlap", {**cp(), "k_min": 4}),
        ("k_max_lt_min", {**cp(), "k_max": 4}),
        ("r_min_below_113", {**cp(), "r_min_num": "112"}),
        ("r_max_le_min", {**cp(), "r_max_num": "113", "r_max_den": "100"}),
        ("neg_den", {**cp(), "r_min_den": "-100"}),
        ("non_str", {**cp(), "target_lb_num": 643384}),
        ("inflated_base", {**cp(), "upstream_base_num": "700000000000"}),
        ("low_base", {**cp(), "upstream_base_num": "643382500000"}),
        ("k_max_huge", {**cp(), "k_max": 99}),
    ]
    rejected = 0
    for label, item in bad:
        try:
            check_bundle(item)
        except (RuntimeError, ValueError):
            rejected += 1
        else:
            abort(f"negative control {label} was ACCEPTED")
    return rejected


def main() -> None:
    ast_check()
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "witness_c109a.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    out = check_bundle(data)
    rej = negative_suite(data)
    print("C_109a VERIFIER 2 (FLINT ARB acb.integral) PASS")
    for k, v in out.items():
        print(f"  {k}: {v}")
    print("  AST audit: PASS (0 asserts, 0 float literals)")
    print(f"  Negative controls rejected: {rej}/13")


if __name__ == "__main__":
    main()
