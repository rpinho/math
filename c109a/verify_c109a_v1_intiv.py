#!/usr/bin/env python3
"""
verify_c109a_v1_intiv.py -- Standalone Verifier 1 (pure Python 3 stdlib, zero-float,
zero-division, zero-assert, 128-bit outward-rounded integer intervals) for Wave 41 C_109a.

Usage:
    python3 -B -O -I -S verify_c109a_v1_intiv.py [witness_c109a.json]

Verifies the all-k>=5 disjoint isolated star-cluster tail lower bound on [113/100, 2]
and combines it with the pinned conservative [Gup2026-109a-lower] base bound to certify
C_109a > 643384/1000000 = 0.643384.
"""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path

P = 128
ONE = 1 << P


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def parse_rat(num_s: str, den_s: str, label: str) -> Fraction:
    if not isinstance(num_s, str) or not isinstance(den_s, str):
        fail(f"{label}: expected string numerator/denominator")
    try:
        n = int(num_s)
        d = int(den_s)
    except ValueError:
        fail(f"{label}: invalid integer string")
    if d <= 0:
        fail(f"{label}: denominator must be positive")
    return Fraction(n, d)


def ceil_div(a: int, b: int) -> int:
    if b <= 0:
        fail("ceil_div requires positive divisor")
    return -((-a) // b)


def frac_to_iv(q: Fraction) -> tuple[int, int]:
    lo = (q.numerator * ONE) // q.denominator
    hi = ceil_div(q.numerator * ONE, q.denominator)
    return (lo, hi)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_mul_nonneg(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if a[0] < 0 or b[0] < 0:
        fail("iv_mul_nonneg received negative bound")
    return ((a[0] * b[0]) >> P, ceil_div(a[1] * b[1], ONE))


def iv_div_pos_int(a: tuple[int, int], m: int) -> tuple[int, int]:
    if m <= 0:
        fail("iv_div_pos_int requires positive int")
    return (a[0] // m, ceil_div(a[1], m))


def machin_atan_inv(m: int, terms: int) -> tuple[int, int]:
    """Outward-rounded 128-bit enclosure of arctan(1/m) for integer m >= 2."""
    if m < 2:
        fail("machin_atan_inv requires m >= 2")
    lo = 0
    hi = 0
    m2 = m * m
    # term_j = (-1)^j / ((2j+1) * m^(2j+1))
    pow_m = m
    for j in range(terms):
        denom = (2 * j + 1) * pow_m
        t_lo = ONE // denom
        t_hi = ceil_div(ONE, denom)
        if (j & 1) == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        pow_m *= m2
    # Alternating series remainder bound <= 1 / ((2*terms+1) * m^(2*terms+1))
    rem_hi = ceil_div(ONE, (2 * terms + 1) * pow_m)
    return (lo - rem_hi, hi + rem_hi)


def pi_iv() -> tuple[int, int]:
    """Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = machin_atan_inv(5, 36)
    a239 = machin_atan_inv(239, 14)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    return (lo, hi)


def exp_neg_iv(x_hi: int) -> int:
    """
    Rigorous LOWER bound on exp(-x) for x >= 0 given upper bound x_hi >= x (scaled by ONE).
    Uses argument halving: exp(-x) = (exp(-x / 2^k))^(2^k) so y = x / 2^k <= 1/2.
    For 0 <= y <= 1/2, alternating Taylor series truncated at odd index 2M-1 is a strict lower bound!
    """
    if x_hi < 0:
        fail("exp_neg_iv requires x_hi >= 0")
    if x_hi == 0:
        return ONE
    k = 0
    y_hi = x_hi
    half = ONE >> 1
    while y_hi > half:
        y_hi = ceil_div(y_hi, 2)
        k += 1
    # Alternating series: 1 - y + y^2/2! - y^3/3! + ... - y^{2M-1}/(2M-1)! <= exp(-y)
    # Since y >= 0 and terms decrease strictly in magnitude for y <= 1/2, truncating after a negative term
    # gives a strict lower bound; to make it outward-rounded, we compute each term's interval using y in [0, y_hi]?
    # Careful: exp(-y) is decreasing in y, so exp(-y) >= exp(-y_hi)! We evaluate exp(-y_hi) from below!
    s_lo = ONE
    # Maintain exact interval [t_lo, t_hi] for y_hi^j / j!
    t_lo = ONE
    t_hi = ONE
    M = 24  # 2*M - 1 = 47 terms -> error < (1/2)^48 / 48! << 2^-128
    for j in range(1, 2 * M):
        t_lo = (t_lo * y_hi) // (j * ONE)
        t_hi = ceil_div(t_hi * y_hi, j * ONE)
        if (j & 1) == 1:
            s_lo -= t_hi
        else:
            s_lo += t_lo
    if s_lo < 0:
        s_lo = 0
    # Square k times, rounding down at each step
    res = s_lo
    for _ in range(k):
        res = (res * res) >> P
    return res


def compute_tail_k5_lb(r_min: Fraction, r_max: Fraction, k_min: int, k_max: int, nr: int, nu: int) -> int:
    """
    Rigorous lower bound on:
      int_{r_min}^{r_max} int_0^r sum_{k=k_min}^{k_max} [2*pi*u * (pi*u^2)^{k-2} / (k*(k-2)!)] * exp(-pi*(r+u)^2) du dr
    using monotone cell lower bounds: on [r0, r1] x [u0, u1] with u1 <= r0,
      u >= u0, r + u <= r1 + u1, so the polynomial part is minimized at u0 and exp(-pi*(r+u)^2) at r1 + u1!
    """
    if not (Fraction(0) < r_min < r_max):
        fail("invalid [r_min, r_max] range")
    if k_min < 5 or k_max < k_min or k_max > 40:
        fail("invalid k range (must have 5 <= k_min <= k_max <= 40)")
    if nr < 10 or nu < 10:
        fail("grid too coarse")

    pi_lo, pi_hi = pi_iv()
    dr_q = (r_max - r_min) * Fraction(1, nr)
    dr_lo, _ = frac_to_iv(dr_q)

    # Precompute factorials up to k_max - 2
    fact = [1]
    for i in range(1, k_max + 1):
        fact.append(fact[-1] * i)

    total_lo = 0
    for ir in range(nr):
        r0_q = r_min + dr_q * ir
        r1_q = r_min + dr_q * (ir + 1)
        _, r1_hi = frac_to_iv(r1_q)

        # Integrate u over [0, r0_q] (strict subset of [0, r] for every r in [r0_q, r1_q])
        du_q = r0_q * Fraction(1, nu)
        du_lo, _ = frac_to_iv(du_q)
        area_lo = (dr_lo * du_lo) >> P

        for iu in range(nu):
            u0_q = du_q * iu
            u1_q = du_q * (iu + 1)
            if u0_q == 0:
                continue
            u0_lo, _ = frac_to_iv(u0_q)
            _, u1_hi = frac_to_iv(u1_q)

            # Lower bound on x = pi * u^2 >= pi_lo * u0_lo^2
            u0_sq_lo = (u0_lo * u0_lo) >> P
            x_lo = (pi_lo * u0_sq_lo) >> P

            # Lower bound on sum_{k=k_min}^{k_max} x^{k-2} / (k * (k-2)!)
            # Compute x_pow = x_lo^{k_min - 2}
            x_pow = ONE
            for _ in range(k_min - 2):
                x_pow = (x_pow * x_lo) >> P
            poly_lo = 0
            for k in range(k_min, k_max + 1):
                denom = k * fact[k - 2]
                poly_lo += x_pow // denom
                x_pow = (x_pow * x_lo) >> P

            # Lower bound on 2 * pi * u >= 2 * pi_lo * u0_lo
            pref_lo = (2 * pi_lo * u0_lo) >> P

            # Upper bound on pi * (r + u)^2 <= pi_hi * (r1_hi + u1_hi)^2
            ru_hi = r1_hi + u1_hi
            ru_sq_hi = ceil_div(ru_hi * ru_hi, ONE)
            arg_hi = ceil_div(pi_hi * ru_sq_hi, ONE)
            exp_lo = exp_neg_iv(arg_hi)

            # Combine all lower bounds
            val_lo = (pref_lo * poly_lo) >> P
            val_lo = (val_lo * exp_lo) >> P
            cell_lo = (val_lo * area_lo) >> P
            total_lo += cell_lo

    return total_lo


PINNED_UPSTREAM_BASE = Fraction(643383143353, 1000000000000)


def verify_witness(data: dict) -> dict:
    if data.get("constant") != "C_109a":
        fail("wrong constant id")
    base = parse_rat(data["upstream_base_num"], data["upstream_base_den"], "upstream_base")
    if base != PINNED_UPSTREAM_BASE:
        fail(f"upstream_base {base} does not match pinned {PINNED_UPSTREAM_BASE}")
    prev = parse_rat(data["previous_record_num"], data["previous_record_den"], "previous_record")
    target = parse_rat(data["target_lb_num"], data["target_lb_den"], "target_lb")
    r_min = parse_rat(data["r_min_num"], data["r_min_den"], "r_min")
    r_max = parse_rat(data["r_max_num"], data["r_max_den"], "r_max")

    if not (target > prev):
        fail("target does not strictly improve previous record")
    if r_min < Fraction(113, 100):
        fail("r_min below upstream cutoff 113/100")

    k_min = int(data["k_min"])
    k_max = int(data["k_max"])
    nr = int(data["grid"]["nr"])
    nu = int(data["grid"]["nu"])

    tail_lo = compute_tail_k5_lb(r_min, r_max, k_min, k_max, nr, nu)
    base_lo, _ = frac_to_iv(base)
    _, target_hi = frac_to_iv(target)
    total_lo = base_lo + tail_lo

    if not (total_lo > target_hi):
        fail(f"certified total_lo <= target_hi (diff={total_lo - target_hi})")

    # Format decimal strings using integer arithmetic only
    def fmt_fixed(val: int, digits: int = 12) -> str:
        scale = 10 ** digits
        scaled = (val * scale) // ONE
        ip = scaled // scale
        fp = scaled % scale
        return f"{ip}.{fp:0{digits}d}"

    return {
        "upstream_base": fmt_fixed(base_lo, 12),
        "tail_k5_lb": fmt_fixed(tail_lo, 12),
        "total_lb": fmt_fixed(total_lo, 12),
        "target": str(target),
        "margin": fmt_fixed(total_lo - target_hi, 12),
    }


def run_ast_audit() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail("AST audit: ast.Assert found")
        if isinstance(node, ast.Div):
            fail("AST audit: ast.Div (true division '/') found")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            fail(f"AST audit: float literal {node.value!r} found")


def run_negative_controls(base_data: dict) -> int:
    def clone():
        return json.loads(json.dumps(base_data))

    cases = []
    # 1. Wrong constant id
    d = clone(); d["constant"] = "C_109b"; cases.append(("wrong_constant", d))
    # 2. Target above certified value
    d = clone(); d["target_lb_num"] = "643385"; cases.append(("target_too_high", d))
    # 3. Target equal to previous record
    d = clone(); d["target_lb_num"] = "643383241450"; d["target_lb_den"] = "1000000000000"; cases.append(("target_not_improving", d))
    # 4. Target 1e-7 above certified value
    d = clone(); d["target_lb_num"] = "6433842"; d["target_lb_den"] = "10000000"; cases.append(("target_above_margin", d))
    # 5. k_min = 4 (would overlap upstream k<=4!)
    d = clone(); d["k_min"] = 4; cases.append(("k_min_overlap", d))
    # 6. k_max < k_min
    d = clone(); d["k_max"] = 3; cases.append(("k_max_lt_k_min", d))
    # 7. r_min below upstream cutoff 113/100
    d = clone(); d["r_min_num"] = "112"; cases.append(("r_min_below_cutoff", d))
    # 8. r_max <= r_min
    d = clone(); d["r_max_num"] = "1"; d["r_max_den"] = "1"; cases.append(("r_max_le_r_min", d))
    # 9. Negative denominator
    d = clone(); d["target_lb_den"] = "-1000000"; cases.append(("neg_den", d))
    # 10. Non-string rational
    d = clone(); d["r_min_num"] = 113; cases.append(("non_str_num", d))
    # 11. Coarse grid nr=2
    d = clone(); d["grid"]["nr"] = 2; cases.append(("coarse_nr", d))
    # 12. Inflated upstream base rejected
    d = clone(); d["upstream_base_num"] = "700000000000"; cases.append(("inflated_base", d))
    # 13. Shifted upstream base too low
    d = clone(); d["upstream_base_num"] = "643382000000"; cases.append(("low_base", d))

    rejected = 0
    for name, payload in cases:
        try:
            verify_witness(payload)
        except RuntimeError:
            rejected += 1
        else:
            fail(f"negative control '{name}' unexpectedly ACCEPTED")
    return rejected


def main() -> None:
    run_ast_audit()
    wpath = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent.joinpath("witness_c109a.json")
    data = json.loads(wpath.read_text(encoding="utf-8"))
    res = verify_witness(data)
    n_neg = run_negative_controls(data)
    print("C_109a VERIFIER 1 (PURE-STDLIB 128-BIT INTIV) PASS")
    for k, v in res.items():
        print(f"  {k}: {v}")
    print("  AST audit: PASS (0 asserts, 0 float literals, 0 ast.Div)")
    print(f"  Negative controls rejected: {n_neg}/13")


if __name__ == "__main__":
    main()
