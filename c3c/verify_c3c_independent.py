#!/usr/bin/env python3
"""
Standalone, zero-dependency, first-principles exact/interval verifier for C_3c.

Uses ONLY Python standard library (decimal, json, hashlib, sys, copy) with
120-digit outward-rounded Decimal interval arithmetic (ROUND_FLOOR / ROUND_CEILING)
and proved atanh Taylor-series bounds for natural logarithms (zero reliance on
Decimal.ln() rounding).

Verifies:
  1. Exact integer probability sums == prob_denominator for Law A and Law B,
     all probabilities strictly positive, all support points distinct.
  2. Exact base-B digit-packing injectivity:
       max(|x|, |y|, |x+y|, |x+2y|, |x-y|) <= max_abs_form
       and base >= 2 * max_abs_form + 1
     on both supports, guaranteeing zero carry collisions for all five linear
     forms (X, Y, X+Y, X+2Y, X-Y) over n = n_A + n_B independent base-B digits.
  3. Exact rational pushforwards (arbitrary-precision Python integers) for all
     five linear forms on Law A and Law B.
  4. Outward-rounded interval enclosures for H(X-Y) and
     max(H(X), H(Y), H(X+Y), H(X+2Y)), certifying:
       C_3c >= H(X-Y)_lo / max(H(X)_hi, H(Y)_hi, H(X+Y)_hi, H(X+2Y)_hi)
            > claimed_lower_bound.
  5. Six planted negative controls (--self-test), all of which must fail.
"""

from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
import copy
import hashlib
import json
import sys

PREC = 120
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING)
ZERO = Decimal(0)
ONE = Decimal(1)
TWO = Decimal(2)


class Iv:
    """Outward-rounded closed interval [lo, hi] with lo <= true_val <= hi."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        if lo > hi:
            raise ValueError(f"Invalid interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def exact_int(n: int) -> "Iv":
        d_lo = CTX_LO.create_decimal(n)
        d_hi = CTX_HI.create_decimal(n)
        return Iv(d_lo, d_hi)

    @staticmethod
    def exact_rat(num: int, den: int) -> "Iv":
        if den <= 0:
            raise ValueError("Denominator must be positive")
        n_lo = CTX_LO.create_decimal(num)
        n_hi = CTX_HI.create_decimal(num)
        d_lo = CTX_LO.create_decimal(den)
        d_hi = CTX_HI.create_decimal(den)
        if num >= 0:
            return Iv(CTX_LO.divide(n_lo, d_hi), CTX_HI.divide(n_hi, d_lo))
        return Iv(CTX_LO.divide(n_lo, d_lo), CTX_HI.divide(n_hi, d_hi))

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(CTX_LO.add(self.lo, other.lo), CTX_HI.add(self.hi, other.hi))

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(CTX_LO.subtract(self.lo, other.hi), CTX_HI.subtract(self.hi, other.lo))

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        prods_lo = (
            CTX_LO.multiply(self.lo, other.lo),
            CTX_LO.multiply(self.lo, other.hi),
            CTX_LO.multiply(self.hi, other.lo),
            CTX_LO.multiply(self.hi, other.hi),
        )
        prods_hi = (
            CTX_HI.multiply(self.lo, other.lo),
            CTX_HI.multiply(self.lo, other.hi),
            CTX_HI.multiply(self.hi, other.lo),
            CTX_HI.multiply(self.hi, other.hi),
        )
        return Iv(min(prods_lo), max(prods_hi))

    def __truediv__(self, other: "Iv") -> "Iv":
        if other.lo <= ZERO <= other.hi:
            raise ZeroDivisionError("Division by interval containing zero")
        quots_lo = (
            CTX_LO.divide(self.lo, other.lo),
            CTX_LO.divide(self.lo, other.hi),
            CTX_LO.divide(self.hi, other.lo),
            CTX_LO.divide(self.hi, other.hi),
        )
        quots_hi = (
            CTX_HI.divide(self.lo, other.lo),
            CTX_HI.divide(self.lo, other.hi),
            CTX_HI.divide(self.hi, other.lo),
            CTX_HI.divide(self.hi, other.hi),
        )
        return Iv(min(quots_lo), max(quots_hi))


def _ln_atanh_point(x: Decimal, terms: int = 85) -> Iv:
    """
    Proved interval enclosure of ln(x) for x in [0.5, 2.0] via:
      ln(x) = 2 * sum_{j=0}^{terms-1} t^(2j+1) / (2j+1) + R_terms,
      t = (x - 1) / (x + 1), |t| <= 1/3,
      |R_terms| <= 2 * |t|^(2*terms+1) / ((2*terms+1) * (1 - t^2)).
    """
    if x <= ZERO:
        raise ValueError("ln domain error")
    xi = Iv(x, x)
    one = Iv(ONE, ONE)
    t = (xi - one) / (xi + one)
    t2 = t * t
    # Sum terms
    acc = Iv(ZERO, ZERO)
    tp = t
    for j in range(terms):
        denom = Iv.exact_int(2 * j + 1)
        acc = acc + (tp / denom)
        tp = tp * t2
    # Proved remainder bound: |R| <= 2 * |t|^(2*terms+1) / ((2*terms+1) * (1 - t^2))
    abs_t_hi = max(abs(t.lo), abs(t.hi))
    # |t|^(2*terms+1) upper bound via repeated squaring in CTX_HI
    exp_n = 2 * terms + 1
    p_hi = ONE
    base = abs_t_hi
    e = exp_n
    while e > 0:
        if e & 1:
            p_hi = CTX_HI.multiply(p_hi, base)
        e >>= 1
        if e > 0:
            base = CTX_HI.multiply(base, base)
    # 1 - t^2 lower bound
    t2_hi = CTX_HI.multiply(abs_t_hi, abs_t_hi)
    one_m_t2_lo = CTX_LO.subtract(ONE, t2_hi)
    if one_m_t2_lo <= ZERO:
        raise ValueError("Argument out of atanh reduction range")
    rem_denom_lo = CTX_LO.multiply(CTX_LO.create_decimal(exp_n), one_m_t2_lo)
    rem_hi = CTX_HI.divide(CTX_HI.multiply(TWO, p_hi), rem_denom_lo)
    two_acc = Iv.exact_int(2) * acc
    return Iv(CTX_LO.subtract(two_acc.lo, rem_hi), CTX_HI.add(two_acc.hi, rem_hi))


LN2_IV = _ln_atanh_point(TWO, terms=110)  # t = 1/3, (1/3)^221 < 10^-105


def iv_ln_exact_rat(num: int, den: int) -> Iv:
    """
    Proved outward-rounded interval enclosure of ln(num / den) for integers num > 0, den > 0.
    Reduces num / den = m * 2^k with m in [0.7, 1.45] using exact integer shifts!
    """
    if num <= 0 or den <= 0:
        raise ValueError("Non-positive rational in iv_ln_exact_rat")
    # Choose integer k so that 2/3 <= (num / den) * 2^(-k) <= 4/3
    k = num.bit_length() - den.bit_length()
    if k >= 0:
        r_num, r_den = num, den << k
    else:
        r_num, r_den = num << (-k), den
    # Adjust k so r_num / r_den in [0.7, 1.45]
    while 10 * r_num < 7 * r_den:
        r_num <<= 1
        k -= 1
    while 10 * r_num > 14 * r_den:
        r_den <<= 1
        k += 1
    m_iv = Iv.exact_rat(r_num, r_den)
    # ln is strictly increasing: [ln(m_lo), ln(m_hi)]
    ln_lo = _ln_atanh_point(m_iv.lo, terms=85).lo
    ln_hi = _ln_atanh_point(m_iv.hi, terms=85).hi
    return Iv(ln_lo, ln_hi) + Iv.exact_int(k) * LN2_IV


def entropy_from_int_counts(counts: dict, den: int) -> Iv:
    """Outward-rounded interval enclosure of H = -sum (c/den) * ln(c/den)."""
    total = Iv(ZERO, ZERO)
    for c in counts.values():
        if c < 0:
            raise ValueError("Negative marginal count")
        if c == 0:
            continue
        p_iv = Iv.exact_rat(c, den)
        ln_p = iv_ln_exact_rat(c, den)
        # -p * ln(p) >= 0 since p in (0, 1]
        total = total - (p_iv * ln_p)
    return total


def verify_law(entries, den: int, max_abs_form: int, name: str):
    if not isinstance(entries, list) or len(entries) == 0:
        raise ValueError(f"{name}: empty or invalid support")
    seen_pts = set()
    mX, mY, mS, mT, mD = {}, {}, {}, {}, {}
    total_num = 0
    observed_max = 0
    for idx, item in enumerate(entries):
        if not isinstance(item, list) or len(item) != 3:
            raise ValueError(f"{name}[{idx}]: expected [x, y, num_str]")
        x, y, num_s = item
        if not (isinstance(x, int) and isinstance(y, int) and isinstance(num_s, str)):
            raise ValueError(f"{name}[{idx}]: bad types")
        num = int(num_s)
        if num <= 0:
            raise ValueError(f"{name}[{idx}]: non-positive probability numerator {num}")
        if (x, y) in seen_pts:
            raise ValueError(f"{name}: duplicate support point {(x, y)}")
        seen_pts.add((x, y))
        total_num += num

        forms = (x, y, x + y, x + 2 * y, x - y)
        local_max = max(abs(v) for v in forms)
        if local_max > observed_max:
            observed_max = local_max
        if local_max > max_abs_form:
            raise ValueError(
                f"{name}[{idx}] {(x, y)}: |form|={local_max} exceeds max_abs_form={max_abs_form}"
            )

        mX[x] = mX.get(x, 0) + num
        mY[y] = mY.get(y, 0) + num
        mS[x + y] = mS.get(x + y, 0) + num
        mT[x + 2 * y] = mT.get(x + 2 * y, 0) + num
        mD[x - y] = mD.get(x - y, 0) + num

    if total_num != den:
        raise ValueError(f"{name}: sum of numerators ({total_num}) != prob_denominator ({den})")

    injective_D = (len(mD) == len(entries))
    ent = {
        "X": entropy_from_int_counts(mX, den),
        "Y": entropy_from_int_counts(mY, den),
        "X+Y": entropy_from_int_counts(mS, den),
        "X+2Y": entropy_from_int_counts(mT, den),
        "X-Y": entropy_from_int_counts(mD, den),
    }
    return ent, injective_D, observed_max


def verify_certificate_dict(cert: dict) -> dict:
    if cert.get("constant") != "3c":
        raise ValueError(f"Expected constant '3c', got {cert.get('constant')}")
    den = int(cert["prob_denominator"])
    n_total = int(cert["n_total"])
    n_A = int(cert["n_A"])
    n_B = int(cert["n_B"])
    max_abs_form = int(cert["max_abs_form"])
    base = int(cert["base"])
    claim = Decimal(cert["claimed_lower_bound"])

    if den <= 0 or n_total <= 0 or n_A <= 0 or n_B <= 0:
        raise ValueError("Counts and denominator must be strictly positive")
    if n_A + n_B != n_total:
        raise ValueError(f"n_A + n_B ({n_A + n_B}) != n_total ({n_total})")
    if base < 2 * max_abs_form + 1:
        raise ValueError(
            f"Base {base} < 2 * max_abs_form + 1 ({2 * max_abs_form + 1}); digit carries could collide!"
        )

    entA, injA, obsA = verify_law(cert["law_A"], den, max_abs_form, "law_A")
    entB, injB, obsB = verify_law(cert["law_B"], den, max_abs_form, "law_B")

    lamA = Iv.exact_rat(n_A, n_total)
    lamB = Iv.exact_rat(n_B, n_total)

    # Exact per-digit entropies of the n_total-digit product distribution (no carries since base >= 2M+1)
    H_mix = {}
    for k in ("X", "Y", "X+Y", "X+2Y", "X-Y"):
        H_mix[k] = lamA * entA[k] + lamB * entB[k]

    denom_lo = max(H_mix[k].lo for k in ("X", "Y", "X+Y", "X+2Y"))
    denom_hi = max(H_mix[k].hi for k in ("X", "Y", "X+Y", "X+2Y"))
    denom_iv = Iv(denom_lo, denom_hi)
    ratio_iv = H_mix["X-Y"] / denom_iv

    if not (ratio_iv.lo > claim):
        raise ValueError(
            f"Certified lower bound {ratio_iv.lo} does NOT strictly exceed claim {claim}"
        )

    return {
        "ratio_lo": ratio_iv.lo,
        "ratio_hi": ratio_iv.hi,
        "claim": claim,
        "margin_over_claim": CTX_LO.subtract(ratio_iv.lo, claim),
        "H_mix": H_mix,
        "injA": injA,
        "injB": injB,
        "obs_max_form": max(obsA, obsB),
        "n_A": n_A,
        "n_B": n_B,
        "n_total": n_total,
        "base": base,
    }


def run_negative_controls(cert: dict) -> int:
    """Run 6 planted red controls; every single one MUST be rejected."""
    controls = []

    # 1. Tampered claim above certified upper bound (by just ~4e-42!)
    c1 = copy.deepcopy(cert)
    c1["claimed_lower_bound"] = "1.674894211307116230216890805426777323506"
    controls.append(("tampered_claim_too_high", c1))

    # 2. Non-unit probability sum
    c2 = copy.deepcopy(cert)
    c2["law_A"][0][2] = str(int(c2["law_A"][0][2]) + 1)
    controls.append(("non_unit_prob_sum", c2))

    # 3. Negative probability
    c3 = copy.deepcopy(cert)
    c3["law_B"][0][2] = "-" + c3["law_B"][0][2]
    controls.append(("negative_prob", c3))

    # 4. Base too small (carry collision risk)
    c4 = copy.deepcopy(cert)
    c4["base"] = 2 * c4["max_abs_form"]
    controls.append(("base_carry_collision", c4))

    # 5. Duplicate support point
    c5 = copy.deepcopy(cert)
    p0 = int(c5["law_A"][0][2])
    c5["law_A"][0][2] = str(p0 - 1)
    c5["law_A"].append([c5["law_A"][0][0], c5["law_A"][0][1], "1"])
    controls.append(("duplicate_point", c5))

    # 6. Corrupted core coordinate breaking entropy bound
    c6 = copy.deepcopy(cert)
    mid = len(c6["law_A"]) // 2
    c6["law_A"][mid][0] += 1
    controls.append(("corrupted_core_coordinate", c6))

    rejected = 0
    for label, bad_cert in controls:
        try:
            verify_certificate_dict(bad_cert)
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted bad cert): {label}")
        except ValueError as exc:
            rejected += 1
            print(f"  [RED CONTROL OK] {label}: rejected ({exc})")
    return rejected


def main():
    if len(sys.argv) < 2:
        print("Usage: python3 -B -O -I verify_c3c_independent.py <c3c_certificate.json> [--self-test]")
        sys.exit(2)
    path = sys.argv[1]
    do_self_test = ("--self-test" in sys.argv[2:])

    with open(path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    res = verify_certificate_dict(cert)
    print(f"Certificate:      {path}")
    print(f"SHA-256:          {sha}")
    print(f"Supports:         |A|={len(cert['law_A'])}, |B|={len(cert['law_B'])} (x-y injective: A={res['injA']}, B={res['injB']})")
    print(f"Base-B packing:   max_abs_form={res['obs_max_form']}, base={res['base']} (>= {2*res['obs_max_form']+1})")
    print(f"Digits:           n_A={res['n_A']}, n_B={res['n_B']}, n={res['n_total']}")
    print(f"H(X-Y)   encl:    [{str(res['H_mix']['X-Y'].lo)[:48]}, {str(res['H_mix']['X-Y'].hi)[:48]}]")
    for k in ("X", "Y", "X+Y", "X+2Y"):
        print(f"H({k:4s})  encl:    [{str(res['H_mix'][k].lo)[:48]}, {str(res['H_mix'][k].hi)[:48]}]")
    print(f"Certified C_3c:   [{str(res['ratio_lo'])[:58]}, {str(res['ratio_hi'])[:58]}]")
    print(f"Claimed bound:    {res['claim']}")
    print(f"Margin > claim:   +{res['margin_over_claim']:.6e}")
    j2026_exact = Decimal("1.67489421130711622876434373706")
    print(f"Margin > [J2026]: +{CTX_LO.subtract(res['ratio_lo'], j2026_exact):.12e} (vs exact T2026b replay)")
    print("VERDICT:          PASS (strictly certified)")

    if do_self_test:
        print("\nRunning 6 planted negative controls:")
        n_rej = run_negative_controls(cert)
        print(f"Negative controls rejected: {n_rej}/6")


if __name__ == "__main__":
    main()
