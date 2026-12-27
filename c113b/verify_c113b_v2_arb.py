#!/usr/bin/env python3
"""
verify_c113b_v2_arb.py -- Independent Verifier 2 (python-flint Arb ball arithmetic
with rigorous acb.integral quadrature) for Wave 40 C_113b (3D random Euclidean
minimum matching constant lower bound).

Usage:
    python3 -O verify_c113b_v2_arb.py [witness_c113b.json]

Zero assert statements (ast.Assert == 0), zero float literals, and >= 10 negative controls.
"""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path
from flint import acb, arb, ctx


def fail(msg: str) -> None:
    raise RuntimeError(f"ARB VERIFICATION FAILED: {msg}")


def parse_rat(d: dict, nk: str, dk: str) -> Fraction:
    ns, ds = d.get(nk), d.get(dk)
    if not isinstance(ns, str) or not isinstance(ds, str):
        fail(f"{nk}/{dk} must be strings")
    n, den = int(ns), int(ds)
    if den <= 0:
        fail(f"{dk} must be positive")
    return Fraction(n, den)


def q_to_acb(q: Fraction) -> acb:
    return acb(q.numerator) / acb(q.denominator)


def q_to_arb(q: Fraction) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def lens3_acb(R1: acb, R2: acb, dist: acb) -> acb:
    pi = acb.pi()
    s1 = R1 + R2 - dist
    s2 = dist * dist + acb(2) * dist * (R1 + R2) - acb(3) * (R1 - R2) * (R1 - R2)
    return pi * s1 * s1 * s2 / (acb(12) * dist)


def compute_vertex_lb_3d_arb(a_q: Fraction, xcut_q: Fraction, nx: int) -> arb:
    if not (Fraction(0) < a_q < Fraction(1)):
        fail("a must be in (0, 1)")
    if not (Fraction(0) < xcut_q < a_q):
        fail("xcut must be in (0, a)")
    if nx < 20:
        fail("nx too small")

    pi = acb.pi()
    K = acb(4) * pi / acb(3)
    a = q_to_acb(a_q)
    oma = acb(1) - a
    xcut = q_to_acb(xcut_q)

    G43 = (acb(4) / acb(3)).gamma()
    G73 = (acb(7) / acb(3)).gamma()
    exp43 = acb(4) / acb(3)
    exp73 = acb(7) / acb(3)

    def g1(v: acb, an: bool) -> acb:
        s = K + v
        if an and not (s.real.lower() > arb(0)):
            return acb("nan")
        return K * G43 / (s ** exp43)

    def g4(v: acb, an: bool) -> acb:
        s = K + v
        if an and not (s.real.lower() > arb(0)):
            return acb("nan")
        return K * G73 / (s ** exp73)

    g1_0 = g1(acb(0), False)
    tol35 = arb(1) / arb(1 << 35)
    tol25 = arb(1) / arb(1 << 25)
    tol20 = arb(1) / arb(1 << 20)

    # 1. Exact 1D main integral on [0, xcut]
    def main_f(x: acb, an: bool) -> acb:
        b = acb(1) - x / a
        B = K * b * b * b - lens3_acb(acb(1), b, acb(1))
        return g1_0 - g1(B, an)

    main_lo = acb.integral(main_f, acb(0), xcut, rel_tol=tol35, abs_tol=tol35).real.lower()

    # 2. Monotone x-cells + rigorous acb.integral in s on [1, m(x1)]
    dx_hi = (xcut / acb(nx)).real.upper()
    inner_ub = arb(0)
    for ix in range(nx):
        x0 = xcut * acb(ix) / acb(nx)
        x1 = xcut * acb(ix + 1) / acb(nx)
        b_lo = acb(1) - x1 / a
        b_hi = acb(1) - x0 / a
        B_max = acb((K * b_hi * b_hi * b_hi - lens3_acb(acb(1), b_hi, acb(1))).real.upper())
        m_hi = acb((acb(1) + x1 / oma).real.upper())

        def fs(s: acb, an: bool) -> acb:
            if an and not (s.real.lower() > arb(0)):
                return acb("nan")
            c = b_lo + (s - acb(1)) / a
            A = K * c * c * c - lens3_acb(acb(1), c, s)
            U = (s * s + acb(1) - c * c) / (acb(2) * s)
            J = (acb(1) + U) / acb(2)
            return s * s * J * (g4(A, an) - g4(A + B_max, an))

        I_ub = acb.integral(fs, acb(1), m_hi, rel_tol=tol20, abs_tol=tol25).real.upper()
        inner_ub = (inner_ub + I_ub * dx_hi).upper()

    ER = g1_0.real
    return (ER / arb(2) + (main_lo - arb(4) * arb.pi() * inner_ub).lower() / arb(2)).lower()


def compute_blossom_lb_3d_arb(a_q: Fraction, nu: int, nv: int) -> arb:
    """
    Rigorous lower bound on (1/3) * E^0[z_S * 1_{0 in S}] for disjoint strictly-isolated
    3-point Edmonds blossoms S in R^3:
      Delta_blos >= [4 * pi^2 * (1-a) * Gamma(4/3) / (27 * K^{7/3})]
                    * int_{1/2}^1 int_0^{sqrt(1-u^2)} rho * (t_0(u, rho) + r_meb(u, rho))^{-6} drho du.
    """
    if nu < 10 or nv < 10:
        fail("blossom grid too small")

    pi = arb.pi()
    K = arb(4) * pi / arb(3)
    one = arb(1)
    two = arb(2)
    half = one / two
    a = q_to_arb(a_q)
    oma = one - a

    du = half / arb(nu)
    rho_top = (arb(3).sqrt() / two).upper()
    drho = rho_top / arb(nv)
    jung = (one / arb(3).sqrt()).upper()

    int_lo = arb(0)
    for iu in range(nu):
        u0 = half + half * arb(iu) / arb(nu)
        u1 = half + half * arb(iu + 1) / arb(nu)
        for iv in range(nv):
            r0 = rho_top * arb(iv) / arb(nv)
            r1 = rho_top * arb(iv + 1) / arb(nv)
            if (u1 * u1 + r1 * r1).upper() > one:
                continue
            if r0 <= arb(0):
                continue

            d0z_lo = (u0 * u0 + r0 * r0).sqrt().lower()
            d0z_hi = min(one, (u1 * u1 + r1 * r1).sqrt().upper())
            d1z_lo = ((one - u1) * (one - u1) + r0 * r0).sqrt().lower()
            d1z_hi = ((one - u0) * (one - u0) + r1 * r1).sqrt().upper()

            r0_lo = d0z_lo
            r1_lo = d1z_lo
            rz_lo = min(d0z_lo, d1z_lo)

            h0_hi = min((one - a * r1_lo).upper(), (d0z_hi - a * rz_lo).upper())
            h1_hi = min((one - a * r0_lo).upper(), (d1z_hi - a * rz_lo).upper())
            hz_hi = min((d0z_hi - a * r0_lo).upper(), (d1z_hi - a * r1_lo).upper())
            H_hi = max(h0_hi, max(h1_hi, hz_hi))

            t0_hi = max(one, (H_hi / oma).upper())

            if (d0z_hi * d0z_hi + d1z_hi * d1z_hi).upper() <= one:
                rmeb_hi = half
            else:
                rcirc_hi = (d0z_hi * d1z_hi / (two * r0)).upper()
                rmeb_hi = min(jung, max(half, rcirc_hi))

            den = (t0_hi + rmeb_hi).upper()
            den2 = (den * den).upper()
            den6 = (den2 * den2 * den2).upper()
            # Lower bound on int_{r0}^{r1} rho drho = (r1^2 - r0^2)/2
            rho_int_lo = ((r1 * r1 - r0 * r0) / two).lower()
            cell_lo = (du * rho_int_lo / den6).lower()
            int_lo = (int_lo + cell_lo).lower()

    G43 = (arb(4) / arb(3)).gamma()
    pref = (arb(4) * pi * pi * oma * G43 / (arb(27) * (K ** (arb(7) / arb(3))))).lower()
    return (pref * int_lo).lower()


def verify_witness(data: dict) -> dict:
    ctx.dps = 25
    if data.get("constant") != "C_113b":
        fail("wrong constant id")
    prev = parse_rat(data, "previous_record_num", "previous_record_den")
    target = parse_rat(data, "target_lb_num", "target_lb_den")
    a_q = parse_rat(data, "a_num", "a_den")
    xcut_q = parse_rat(data, "xcut_num", "xcut_den")

    if not (target > prev):
        fail("target does not strictly improve previous record")

    nx = int(data["vertex_grid"]["nx_arb"])
    nu = int(data["blossom_grid"]["nu"])
    nv = int(data["blossom_grid"]["nv"])

    v_lb = compute_vertex_lb_3d_arb(a_q, xcut_q, nx)
    b_lb = compute_blossom_lb_3d_arb(a_q, nu, nv)
    tot_lb = (v_lb + b_lb).lower()
    t_arb = q_to_arb(target)

    if not (tot_lb > t_arb.upper()):
        fail(f"certified {tot_lb} <= target {t_arb}")

    return {
        "vertex_lb": str(v_lb),
        "blossom_lb": str(b_lb),
        "total_lb": str(tot_lb),
        "target": str(target),
        "margin_lo": str((tot_lb - t_arb).lower()),
    }


def ast_audit() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail("ast.Assert detected")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            fail(f"float literal {node.value!r} detected")


def run_negative_controls(base_data: dict) -> int:
    def cp():
        return json.loads(json.dumps(base_data))

    bad = [
        ("wrong_constant", {**cp(), "constant": "C_113a"}, "wrong constant"),
        ("target_too_high", {**cp(), "target_lb_num": "293700"}, "certified"),
        ("target_eq_prev", {**cp(), "target_lb_num": "2934", "target_lb_den": "10000"}, "strictly improve"),
        ("target_over_exact", {**cp(), "target_lb_num": "293630"}, "certified"),
        ("a_zero", {**cp(), "a_num": "0"}, "a must be"),
        ("a_one", {**cp(), "a_num": "4"}, "a must be"),
        ("a_neg", {**cp(), "a_num": "-3"}, "a must be"),
        ("xcut_ge_a", {**cp(), "xcut_num": "800"}, "xcut must be"),
        ("xcut_zero", {**cp(), "xcut_num": "0"}, "xcut must be"),
        ("neg_den", {**cp(), "a_den": "-4"}, "positive"),
        ("non_str", {**cp(), "a_num": 3}, "must be strings"),
        ("coarse_nx", {**cp(), "vertex_grid": {**base_data["vertex_grid"], "nx_arb": 5}}, "too small"),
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
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "witness_c113b.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    res = verify_witness(data)
    rej = run_negative_controls(data)
    print("C_113b VERIFIER 2 (FLINT ARB acb.integral) PASS")
    for k, v in res.items():
        print(f"  {k}: {v}")
    print("  AST audit: PASS (0 asserts, 0 float literals)")
    print(f"  Negative controls rejected: {rej}/12")


if __name__ == "__main__":
    main()
