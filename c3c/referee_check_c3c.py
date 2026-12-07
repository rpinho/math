#!/usr/bin/env python3
"""
Clean-room adversarial referee verifier for c3c_certificate.json.

Uses ONLY pure Python exact integer arithmetic (int and fractions.Fraction)
with fixed-point scaling S = 10**160 for outward-rounded interval enclosures
of natural logarithms. Zero reliance on float, math.log, or decimal.
"""

import hashlib
import json
import sys
from fractions import Fraction

SCALE_DIGITS = 160
S = 10 ** SCALE_DIGITS


def floor_div(num: int, den: int) -> int:
    assert den > 0
    return num // den


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return -((-num) // den)


def ln_reduced_interval(num: int, den: int) -> tuple[int, int]:
    """
    Outward-rounded integer-scaled enclosure [lo, hi] of ln(num / den) * S
    for exact integers 1 <= num/den <= 2 (i.e. den <= num <= 2*den).

    Uses ln(q) = 2 * sum_{m=0}^{inf} t^{2m+1} / (2m+1), where t = (q-1)/(q+1) = a/b,
    with 0 <= a/b <= 1/3.
    """
    assert den > 0 and den <= num <= 2 * den
    if num == den:
        return (0, 0)

    a = num - den
    b = num + den
    # t = a / b, with 0 < t <= 1/3
    # We compute terms with exact integer tracking:
    # term_m = 2 * a^{2m+1} / ((2m+1) * b^{2m+1})
    # For m = 0..M-1, accumulate floor and ceil of (term_m * S).
    # Tail bound: 2 * t^{2M+1} / ((2M+1) * (1 - t^2))
    #           = 2 * a^{2M+1} * b^2 / ((2M+1) * b^{2M+1} * (b^2 - a^2))
    a2 = a * a
    b2 = b * b
    b2_minus_a2 = b2 - a2
    assert b2_minus_a2 > 0

    lo_sum = 0
    hi_sum = 0
    a_pow = a
    b_pow = b
    m = 0
    while True:
        k = 2 * m + 1
        # term * S = (2 * S * a_pow) / (k * b_pow)
        t_num = 2 * S * a_pow
        t_den = k * b_pow
        t_lo = floor_div(t_num, t_den)
        t_hi = ceil_div(t_num, t_den)
        lo_sum += t_lo
        hi_sum += t_hi

        # Advance to m+1
        a_pow *= a2
        b_pow *= b2
        m += 1

        # Check tail bound at new m:
        # tail * S <= (2 * S * a_pow * b2) / ((2*m+1) * b_pow * (b2 - a2))
        tail_num = 2 * S * a_pow * b2
        tail_den = (2 * m + 1) * b_pow * b2_minus_a2
        if tail_num < tail_den:
            # tail * S < 1, so ceil(tail * S) == 1
            hi_sum += 1
            break

    return (lo_sum, hi_sum)


# Precompute ln(2) * S enclosure and cross-check it
LN2_LO, LN2_HI = ln_reduced_interval(2, 1)


def self_check_ln():
    # Cross-check ln(2) == ln(4/3) + ln(3/2)
    a_lo, a_hi = ln_reduced_interval(4, 3)
    b_lo, b_hi = ln_reduced_interval(3, 2)
    assert a_lo + b_lo <= LN2_HI and LN2_LO <= a_hi + b_hi, "ln(2) cross-check failed!"
    # Check width is tiny (< 10^-150)
    assert LN2_HI - LN2_LO < 10 ** 10, f"ln(2) interval too wide: {LN2_HI - LN2_LO}"
    # Check known digits of ln(2) = 0.6931471805599453094172321214581765680755...
    ln2_str = str(LN2_LO).zfill(SCALE_DIGITS)
    assert ln2_str.startswith("6931471805599453094172321214581765680755"), f"Bad ln(2): {ln2_str[:45]}"


def ln_ge1_interval(num: int, den: int) -> tuple[int, int]:
    """
    Outward-rounded integer-scaled enclosure [lo, hi] of ln(num / den) * S
    for integers num >= den > 0.
    """
    assert den > 0 and num >= den
    if num == den:
        return (0, 0)
    # Find k >= 0 such that 1 <= num / (den * 2^k) <= 2
    k = num.bit_length() - den.bit_length()
    if num < (den << k):
        k -= 1
    assert k >= 0
    scaled_den = den << k
    assert scaled_den <= num <= 2 * scaled_den
    r_lo, r_hi = ln_reduced_interval(num, scaled_den)
    return (k * LN2_LO + r_lo, k * LN2_HI + r_hi)


def entropy_interval(weights: list[int], denom: int) -> tuple[Fraction, Fraction]:
    """
    Exact rational outward-rounded enclosure [H_lo, H_hi] of
    H = sum_i (w_i / denom) * ln(denom / w_i),
    given positive integer weights summing to denom.
    """
    assert sum(weights) == denom
    num_lo = 0
    num_hi = 0
    for w in weights:
        assert w > 0
        l_lo, l_hi = ln_ge1_interval(denom, w)
        num_lo += w * l_lo
        num_hi += w * l_hi
    total_den = denom * S
    return (Fraction(num_lo, total_den), Fraction(num_hi, total_den))


def format_fraction_floor(f: Fraction, digits: int = 55) -> str:
    scaled = floor_div(f.numerator * (10 ** digits), f.denominator)
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{ip}.{str(fp).zfill(digits)}"


def format_fraction_ceil(f: Fraction, digits: int = 55) -> str:
    scaled = ceil_div(f.numerator * (10 ** digits), f.denominator)
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{ip}.{str(fp).zfill(digits)}"


def main():
    self_check_ln()
    cert_path = "c3c_certificate.json"
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    print(f"SHA-256: {sha256}")

    n_total = int(data["n_total"])
    n_A = int(data["n_A"])
    n_B = int(data["n_B"])
    D = int(data["prob_denominator"])
    max_abs_form = int(data["max_abs_form"])
    base = int(data["base"])
    claimed_str = data["claimed_lower_bound"]
    claimed_frac = Fraction(claimed_str)

    # 1. Parameter checks
    assert n_A > 0 and n_B > 0 and n_A + n_B == n_total, "n_A + n_B != n_total"
    assert D > 0, "Invalid denominator"
    assert base >= 2 * max_abs_form + 1, f"Carry collision risk: base={base} < 2*{max_abs_form}+1"

    forms = {
        "x-y": lambda x, y: x - y,
        "x": lambda x, y: x,
        "y": lambda x, y: y,
        "x+y": lambda x, y: x + y,
        "x+2y": lambda x, y: x + 2 * y,
    }

    ent = {}
    for name in ("law_A", "law_B"):
        pts = data[name]
        assert len(pts) == 71, f"{name} length {len(pts)} != 71"
        pt_map = {}
        diff_set = set()
        max_form_seen = 0
        total_w = 0
        for entry in pts:
            x, y, w_str = entry
            assert isinstance(x, int) and isinstance(y, int), "Non-integer coordinate"
            w = int(w_str)
            assert w > 0, f"Non-positive weight {w}"
            assert x % 2 == 0, f"x={x} not in 2Z"
            assert (x, y) not in pt_map, f"Duplicate point {(x, y)} in {name}"
            pt_map[(x, y)] = w
            total_w += w

            d = x - y
            assert d not in diff_set, f"x-y not injective in {name}: duplicate d={d}"
            diff_set.add(d)

            for fname, fn in forms.items():
                val = abs(fn(x, y))
                if val > max_form_seen:
                    max_form_seen = val

        assert total_w == D, f"{name} weight sum {total_w} != {D}"
        assert diff_set == set(range(-35, 36)), f"{name} x-y image != [-35, 35]"
        assert max_form_seen <= max_abs_form, f"{name} max|L| = {max_form_seen} > {max_abs_form}"

        # Check central symmetry
        for (x, y), w in pt_map.items():
            assert (-x, -y) in pt_map and pt_map[(-x, -y)] == w, f"Central symmetry violated at {(x, y)}"

        print(f"{name}: |supp|={len(pts)}, sum=D exact, x in 2Z, centrally symmetric, "
              f"x-y bijective onto [-35,35], max|L|={max_form_seen} <= {max_abs_form}")

        # Exact integer pushforwards for all 5 forms
        ent[name] = {}
        for fname, fn in forms.items():
            push = {}
            for (x, y), w in pt_map.items():
                v = fn(x, y)
                push[v] = push.get(v, 0) + w
            ent[name][fname] = entropy_interval(list(push.values()), D)

    # Combine per-digit entropies (exact rational combinations)
    comb = {}
    for fname in forms:
        a_lo, a_hi = ent["law_A"][fname]
        b_lo, b_hi = ent["law_B"][fname]
        c_lo = (n_A * a_lo + n_B * b_lo) / n_total
        c_hi = (n_A * a_hi + n_B * b_hi) / n_total
        comb[fname] = (c_lo, c_hi)
        print(f"H({fname:4s})/n in [{format_fraction_floor(c_lo, 50)}, {format_fraction_ceil(c_hi, 50)}]")

    num_lo, num_hi = comb["x-y"]
    den_forms = ["x", "y", "x+y", "x+2y"]
    den_hi = max(comb[f][1] for f in den_forms)
    den_lo = max(comb[f][0] for f in den_forms)

    # Identify which denominator form achieves the max
    max_den_name = max(den_forms, key=lambda f: comb[f][1])
    print(f"Max denominator form: {max_den_name}")

    ratio_lo = num_lo / den_hi
    ratio_hi = num_hi / den_lo

    print(f"\nCertified C_3c ratio enclosure:")
    print(f"  lower: {format_fraction_floor(ratio_lo, 60)}")
    print(f"  upper: {format_fraction_ceil(ratio_hi, 60)}")
    print(f"  width: {float(ratio_hi - ratio_lo):.3e}")
    print(f"  claim: {claimed_str}")

    assert ratio_lo > claimed_frac, "FAILED: certified lower bound <= claimed bound!"
    print(f"  margin over claim:      +{float(ratio_lo - claimed_frac):.6e} (EXACT: ratio_lo > claimed_frac)")

    j2026_pub = Fraction("1.674894211307116")
    t2026b_replay = Fraction("1.67489421130711622876434373706")
    # Also check conservative upper bound on T2026b replay (1.67489421130711622876434373707)
    t2026b_upper = Fraction("1.67489421130711622876434373707")
    assert ratio_lo > j2026_pub, "FAILED: does not beat [J2026] published!"
    assert ratio_lo > t2026b_upper, "FAILED: does not beat [T2026b] replay!"
    print(f"  margin over [J2026]:    +{float(ratio_lo - j2026_pub):.12e}")
    print(f"  margin over [T2026b]:   +{float(ratio_lo - t2026b_replay):.12e}")

    # Extra check: compare law_A and law_B individual ratios
    for name in ("law_A", "law_B"):
        n_lo, n_hi = ent[name]["x-y"]
        d_hi = max(ent[name][f][1] for f in den_forms)
        print(f"  {name} alone ratio >= {format_fraction_floor(n_lo / d_hi, 25)}")

    print("\nCLEAN-ROOM REFEREE VERIFICATION: PASS")


if __name__ == "__main__":
    main()
