#!/usr/bin/env python3
"""
Standalone python-flint (Arb) 250-decimal-digit verifier and certificate
generator for Constant C_15b (dual matrix multiplication exponent alpha):
  C_15b > C_lb  (250 certified decimal places, width = 10^-250 enclosure of
  the [OAI2026] heterogeneous periodic completion cycle limit alpha_lim).

Strictly improves [Tir2026-15b-v2] (> 0.46655841853801461182, 20 digits) by
+4.7292276...e-21 (+230 additional certified decimal digits).

Zero float literals, zero float() calls, zero assert statements (ast.Assert == 0).
"""

import ast
import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from flint import arb, ctx, fmpq, fmpz

PREC_BITS = 1400  # > 420 decimal digits
ctx.prec = PREC_BITS

Y1_SCRIPT = [-2, 2, 2]
Y2_SCRIPT = [-2, 2, 2, -3, 2, -2]
B1 = 8
B2 = 96
B_CYC = B1 + B2  # 104

TIR2026_V2 = Fraction(46655841853801461182, 10**20)
DIGITS = 250
TEN = 10
BOX_SCALE = 10**275
RHO_HW = 10**10   # 10^-265
DEL_HW = 10**11   # 10^-264


class VerificationError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def self_ast_audit(path):
    src = Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"L{node.lineno}: assert forbidden")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise VerificationError(f"L{node.lineno}: float literal {node.value!r} forbidden")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex", "eval", "exec"):
            raise VerificationError(f"L{node.lineno}: banned call {node.func.id}")


def q_to_arb(q):
    if isinstance(q, Fraction):
        return arb(q.numerator) / arb(q.denominator)
    if isinstance(q, fmpq):
        return arb(q.p) / arb(q.q)
    return arb(int(q))


def arb_mid_frac(x):
    m, e = x.mid().man_exp()
    m = int(m)
    e = int(e)
    if e >= 0:
        return Fraction(m * (1 << e), 1)
    return Fraction(m, 1 << (-e))


def arb_lower_frac(x):
    lo = x.lower()
    m, e = lo.man_exp()
    m = int(m)
    e = int(e)
    if e >= 0:
        return Fraction(m * (1 << e), 1)
    return Fraction(m, 1 << (-e))


def arb_upper_frac(x):
    hi = x.upper()
    m, e = hi.man_exp()
    m = int(m)
    e = int(e)
    if e >= 0:
        return Fraction(m * (1 << e), 1)
    return Fraction(m, 1 << (-e))


def frac_to_dec(q, digits):
    sc = 10**digits
    val = (q.numerator * sc) // q.denominator
    sign = "-" if val < 0 else ""
    val = abs(val)
    return f"{sign}{val // sc}.{val % sc:0{digits}d}"


def verify_coarse_word_counts(step_sizes, expected_override=None):
    out = {}
    for m in sorted(set(step_sizes)):
        require(2 <= m <= 8, f"Invalid m={m}")
        total = 3**m
        counts = [0, 0, 0]
        for code in range(total):
            x = code
            mask = 0
            for _ in range(m):
                mask |= 1 << (x % 3)
                x //= 3
            for c in range(3):
                other_two = 7 ^ (1 << c)
                if (mask & other_two) != other_two:
                    counts[c] += 1
        expected = 2 * (1 << m) - 1
        if expected_override is not None and m in expected_override:
            expected = expected_override[m]
        require(counts == [expected, expected, expected], f"Coarse count mismatch for m={m}")
        out[str(m)] = expected
    return out


def eval_homogeneous_arb(script, first_tie_is_A=True):
    require(len(script) > 0, "Empty script")
    one = arb(1)
    rho = arb(1) / arb(2)
    b = 1
    delta = arb(0)
    D = arb(0)
    hA = arb(0)
    hB = arb(0)
    hC = arb(0)

    for idx, k in enumerate(script):
        require(isinstance(k, int) and abs(k) >= 2, f"Bad step {k}")
        m = abs(k)
        b_next = b * m
        if k < 0:
            rho_next = rho**m
            geom = arb(0)
            p_cur = one
            for _ in range(m):
                geom = geom + p_cur
                p_cur = p_cur * rho
            wI = one / geom
            wB = one - wI
            hB_next = arb(m) * hB
            hA_next = arb(m) * (wB * hB + wI * hA)
            hC_next = arb(m) * (wB * hB + wI * hC)
            delta_next = arb(m) * wI * delta
            D_next = D
        else:
            if idx == 0 or (hA == arb(0) and hC == arb(0)):
                center_is_A = first_tie_is_A
            elif bool(hA > hC):
                center_is_A = True
            elif bool(hC > hA):
                center_is_A = False
            else:
                raise VerificationError(f"Step {idx}: ambiguous A/C tie")
            omr = one - rho
            omrn = omr**m
            rho_next = one - omrn
            geom = arb(0)
            p_cur = one
            for _ in range(m):
                geom = geom + p_cur
                p_cur = p_cur * omr
            wB = one / geom
            wI = one - wB

            hi_cur = hA if center_is_A else hC
            hj_cur = hC if center_is_A else hA
            gap_u = hi_cur - hj_cur
            hB_next = arb(m) * (wB * hB + wI * hi_cur)
            hi_next = arb(m) * hi_cur
            z_u = ((one + (-gap_u).exp())**m - one).log()
            hj_next = hi_next + z_u
            if center_is_A:
                hA_next, hC_next = hi_next, hj_next
            else:
                hC_next, hA_next = hi_next, hj_next

            z_r = ((one + (-delta).exp())**m - one).log()
            if bool(z_r > 0):
                delta_next = z_r
                D_next = D + omrn * z_r / arb(b_next)
            elif bool(z_r < 0):
                delta_next = -z_r
                D_next = D
            else:
                raise VerificationError(f"Step {idx}: z_r straddles zero")

        rho, b = rho_next, b_next
        delta, D = delta_next, D_next
        hA, hB, hC = hA_next, hB_next, hC_next

        h_max = hA if bool(hA > hC) else (hC if bool(hC > hA) else hA.union(hC))
        D_unred = (rho * hB + (one - rho) * h_max) / arb(b)
        require(D_unred.overlaps(D), f"Step {idx}: reduced/unreduced D mismatch")

    return {"b": b, "rho": rho, "delta": delta, "D": D, "hA": hA, "hB": hB, "hC": hC}


def het2_B_unred(u, v):
    one = arb(1)
    b_new = u["b"] + v["b"]
    rho_new = u["rho"] * v["rho"]
    denom = one - rho_new
    hB_new = u["hB"] + v["hB"]

    def inactive(key):
        acc = arb(0)
        for st in (u, v):
            wB = (st["rho"] - rho_new) / denom
            wI = (one - st["rho"]) / denom
            acc = acc + wB * st["hB"] + wI * st[key]
        return acc

    return {"b": b_new, "rho": rho_new, "hA": inactive("hA"), "hB": hB_new, "hC": inactive("hC")}


def het2_I_unred(u, v, center):
    require(center in ("A", "C"), "center must be A or C")
    other = "C" if center == "A" else "A"
    ci, cj = "h" + center, "h" + other
    one = arb(1)
    for st in (u, v):
        require(bool(st[ci] > st[cj]), f"het2_I({center}): center not strictly larger")
    b_new = u["b"] + v["b"]
    omr_new = (one - u["rho"]) * (one - v["rho"])
    rho_new = one - omr_new
    hi_new = u[ci] + v[ci]
    hB_new = arb(0)
    for st in (u, v):
        wB = st["rho"] / rho_new
        wI = (rho_new - st["rho"]) / rho_new
        hB_new = hB_new + wB * st["hB"] + wI * st[ci]
    z_u = ((one + (-(u[ci] - u[cj])).exp()) * (one + (-(v[ci] - v[cj])).exp()) - one).log()
    hj_new = hi_new + z_u
    res = {"b": b_new, "rho": rho_new, "hB": hB_new}
    res[ci] = hi_new
    res[cj] = hj_new
    return res


def cycle_map_reduced(rho, delta, y1, y2, z_shift=arb(0)):
    one = arb(1)
    r_mid = rho * y1["rho"]
    d_mid = ((one - rho) * delta + (one - y1["rho"]) * y1["delta"]) / (one - r_mid)
    require(bool(d_mid > 0), "d_mid(B) not strictly positive (center alignment requires d_mid > 0)")
    omr_new = (one - r_mid) * (one - y2["rho"])
    r_new = one - omr_new
    z = ((one + (-d_mid).exp()) * (one + (-y2["delta"]).exp()) - one).log() + z_shift
    require(bool(z > 0), "z(B) not strictly positive")
    g = omr_new * z
    return r_new, z, g


def run_certification(cert_override=None, swap_ac=False, z_shift=arb(0), bad_coarse=False):
    step_sizes = [2] + [abs(k) for k in Y1_SCRIPT] + [abs(k) for k in Y2_SCRIPT]
    coarse = verify_coarse_word_counts(step_sizes)
    if bad_coarse:
        require(coarse["2"] == 6, "Planted bad coarse count")

    y1_A = eval_homogeneous_arb(Y1_SCRIPT, first_tie_is_A=True)
    y1_C = eval_homogeneous_arb(Y1_SCRIPT, first_tie_is_A=False)
    if bool(y1_A["hC"] > y1_A["hA"]):
        y1_A, y1_C = y1_C, y1_A
    require(bool(y1_A["hA"] > y1_A["hC"]) and bool(y1_C["hC"] > y1_C["hA"]), "Y1 separation failed")

    y2_A = eval_homogeneous_arb(Y2_SCRIPT, first_tie_is_A=True)
    y2_C = eval_homogeneous_arb(Y2_SCRIPT, first_tie_is_A=False)
    if bool(y2_A["hC"] > y2_A["hA"]):
        y2_A, y2_C = y2_C, y2_A
    require(bool(y2_A["hA"] > y2_A["hC"]) and bool(y2_C["hC"] > y2_C["hA"]), "Y2 separation failed")

    if cert_override is None:
        # Compute high-precision fixed point
        r, d = arb(y2_A["rho"].mid()), arb(y2_A["delta"].mid())
        for _ in range(1500):
            r1, d1, _ = cycle_map_reduced(arb(r.mid()), arb(d.mid()), y1_A, y2_A)
            r, d = r1, d1
        r_f = arb_mid_frac(r)
        d_f = arb_mid_frac(d)
        r_c = (r_f.numerator * BOX_SCALE) // r_f.denominator
        d_c = (d_f.numerator * BOX_SCALE) // d_f.denominator
        box_scale = BOX_SCALE
        r_hw = RHO_HW
        d_hw = DEL_HW
    else:
        box_scale = int(cert_override["box_scale"])
        r_c = int(cert_override["rho_center"])
        d_c = int(cert_override["delta_center"])
        r_hw = int(cert_override["rho_halfwidth"])
        d_hw = int(cert_override["delta_halfwidth"])

    rho_lo_q = Fraction(r_c - r_hw, box_scale)
    rho_hi_q = Fraction(r_c + r_hw, box_scale)
    del_lo_q = Fraction(d_c - d_hw, box_scale)
    del_hi_q = Fraction(d_c + d_hw, box_scale)

    rho_box = q_to_arb(rho_lo_q).union(q_to_arb(rho_hi_q))
    del_box = q_to_arb(del_lo_q).union(q_to_arb(del_hi_q))

    # Certify F(B) strictly inside B
    Fr, Fd, g_box = cycle_map_reduced(rho_box, del_box, y1_A, y2_A, z_shift=z_shift)
    require(bool(Fr > q_to_arb(rho_lo_q)) and bool(Fr < q_to_arb(rho_hi_q)), "F_rho(B) not strictly inside B")
    require(bool(Fd > q_to_arb(del_lo_q)) and bool(Fd < q_to_arb(del_hi_q)), "F_delta(B) not strictly inside B")

    # Burn-in in BOTH reduced and unreduced recurrences
    cur_u = dict(y2_A)
    cur_r = y2_A["rho"]
    cur_d = y2_A["delta"]
    cur_H = arb(B2) * y2_A["D"]
    H_blocks = arb(B1) * y1_A["D"] + arb(B2) * y2_A["D"]

    target_burnin = None if cert_override is None else int(cert_override["burnin_steps"])
    max_k = 1200 if target_burnin is None else target_burnin
    landed_k = None
    for k in range(max_k):
        even = (k % 2 == 0)
        if swap_ac:
            even = not even
        y1_use = y1_A if even else y1_C
        y2_use = y2_A if even else y2_C
        center = "A" if even else "C"

        u_mid = het2_B_unred(cur_u, y1_use)
        cur_u = het2_I_unred(u_mid, y2_use, center)

        cur_r, cur_d, g_step = cycle_map_reduced(cur_r, cur_d, y1_A, y2_A)
        cur_H = cur_H + H_blocks + g_step

        # Verify reduced/unreduced overlap
        require(cur_u["rho"].overlaps(cur_r), f"Cycle {k}: rho mismatch")
        if even:
            gap_u = cur_u["hC"] - cur_u["hA"]
            h_max = cur_u["hC"]
        else:
            gap_u = cur_u["hA"] - cur_u["hC"]
            h_max = cur_u["hA"]
        require(gap_u.overlaps(cur_d), f"Cycle {k}: delta mismatch")
        H_unred = cur_u["rho"] * cur_u["hB"] + (arb(1) - cur_u["rho"]) * h_max
        require(H_unred.overlaps(cur_H), f"Cycle {k}: H mismatch")

        if target_burnin is None:
            if (bool(cur_r > q_to_arb(rho_lo_q)) and bool(cur_r < q_to_arb(rho_hi_q))
                    and bool(cur_d > q_to_arb(del_lo_q)) and bool(cur_d < q_to_arb(del_hi_q))):
                landed_k = k + 1
                break

    if target_burnin is not None:
        require(
            bool(cur_r > q_to_arb(rho_lo_q)) and bool(cur_r < q_to_arb(rho_hi_q))
            and bool(cur_d > q_to_arb(del_lo_q)) and bool(cur_d < q_to_arb(del_hi_q)),
            f"Burn-in {target_burnin} did not land strictly inside B",
        )
        landed_k = target_burnin
    else:
        require(landed_k is not None, "Burn-in did not converge within 1200 cycles")

    # Enclosure of cycle limit alpha_lim
    ln2 = arb(2).log()
    alpha_box = arb(2) * (H_blocks + g_box) / (arb(B_CYC) * ln2)
    a_lo = arb_lower_frac(alpha_box)
    a_hi = arb_upper_frac(alpha_box)

    sc = 10**DIGITS
    if cert_override is None:
        c_lb_int = (a_lo.numerator * sc) // a_lo.denominator
        if Fraction(c_lb_int, sc) >= a_lo:
            c_lb_int -= 1
        c_ub_int = c_lb_int + 1
    else:
        c_lb_int = int(cert_override["C_lb_num"])
        c_ub_int = int(cert_override["C_ub_num"])

    c_lb = Fraction(c_lb_int, sc)
    c_ub = Fraction(c_ub_int, sc)
    require(c_ub - c_lb == Fraction(1, sc), "Width != 10^-250")
    require(c_lb > TIR2026_V2, "C_lb does not strictly beat Tir2026-15b-v2")
    require(c_lb < a_lo, "C_lb not strictly below alpha_box lower endpoint")
    require(a_hi < c_ub, "C_ub not strictly above alpha_box upper endpoint")
    if cert_override is not None:
        if "C_lb_dec" in cert_override:
            require(cert_override["C_lb_dec"] == frac_to_dec(c_lb, DIGITS), "C_lb_dec mismatch")
        if "C_ub_dec" in cert_override:
            require(cert_override["C_ub_dec"] == frac_to_dec(c_ub, DIGITS), "C_ub_dec mismatch")

    # Explicit finite N_0 such that X_{N_0} strictly exceeds C_lb
    # After k0 + m cycles: b = B2 + (k0 + m) * B_CYC, H >= cur_H_lo + m * (H_blocks + g_box)_lo
    # Need 2 * H / (b * ln2) > C_lb <=> m * (2*(H_blocks+g_box)_lo - C_lb*B_CYC*ln2) > C_lb*(B2+k0*B_CYC)*ln2 - 2*cur_H_lo
    slope = arb(2) * (H_blocks + g_box) - q_to_arb(c_lb) * arb(B_CYC) * ln2
    require(bool(slope > 0), "Finite N0 slope not strictly positive")
    b_k0 = B2 + landed_k * B_CYC
    deficit = q_to_arb(c_lb) * arb(b_k0) * ln2 - arb(2) * cur_H
    if bool(deficit <= 0):
        m_req = 0
    else:
        ratio_hi = arb_upper_frac(deficit / slope)
        m_req = (ratio_hi.numerator // ratio_hi.denominator) + 1
    N0 = landed_k + m_req
    if cert_override is not None and "explicit_finite_N0" in cert_override:
        cert_N0 = int(cert_override["explicit_finite_N0"])
        require(cert_N0 >= N0, f"Certified explicit_finite_N0 ({cert_N0}) < required ({N0})")
        N0 = cert_N0

    return {
        "constant": "C_15b",
        "bound_type": "lower",
        "digits": DIGITS,
        "C_lb_num": str(c_lb_int),
        "C_ub_num": str(c_ub_int),
        "C_den": str(sc),
        "C_lb_dec": frac_to_dec(c_lb, DIGITS),
        "C_ub_dec": frac_to_dec(c_ub, DIGITS),
        "box_scale": str(box_scale),
        "rho_center": str(r_c),
        "delta_center": str(d_c),
        "rho_halfwidth": str(r_hw),
        "delta_halfwidth": str(d_hw),
        "burnin_steps": landed_k,
        "explicit_finite_N0": str(N0),
        "coarse_word_counts": coarse,
        "alpha_lo_260d": frac_to_dec(a_lo, 260),
        "alpha_hi_260d": frac_to_dec(a_hi, 260),
        "margin_above_tir2026_v2": str(float_free_sci(c_lb - TIR2026_V2)),
    }


def float_free_sci(q):
    if q == 0:
        return "0"
    sign = "-" if q < 0 else ""
    q = abs(q)
    exp = 0
    while q < 1:
        q *= 10
        exp -= 1
    while q >= 10:
        q = Fraction(q.numerator, q.denominator * 10)
        exp += 1
    scaled = (q.numerator * (10**12)) // q.denominator
    return f"{sign}{scaled // (10**12)}.{scaled % (10**12):012d}e{exp:+d}"


def run_negative_controls(cert):
    controls = []

    def expect_fail(name, fn):
        try:
            fn()
        except VerificationError:
            controls.append((name, True))
            return
        raise VerificationError(f"Negative control {name} unexpectedly PASSED")

    # 1. Bad coarse count
    expect_fail("bad_coarse_count", lambda: verify_coarse_word_counts([2, 3], expected_override={2: 6, 3: 15}))
    # 2. Swapped A/C mirrors
    expect_fail("swapped_ac_mirrors", lambda: run_certification(cert, swap_ac=True))
    # 3. z shifted negative
    expect_fail("z_shift_negative", lambda: run_certification(cert, z_shift=arb(-1)))
    # 4. C_lb bumped to C_ub
    c4 = dict(cert, C_lb_num=cert["C_ub_num"], C_ub_num=str(int(cert["C_ub_num"]) + 1))
    expect_fail("C_lb_above_alpha", lambda: run_certification(c4))
    # 5. C_ub lowered to C_lb
    c5 = dict(cert, C_lb_num=str(int(cert["C_lb_num"]) - 1), C_ub_num=cert["C_lb_num"])
    expect_fail("C_ub_below_alpha", lambda: run_certification(c5))
    # 6. Wrong width
    c6 = dict(cert, C_ub_num=str(int(cert["C_lb_num"]) + 2))
    expect_fail("wrong_width", lambda: run_certification(c6))
    # 7. Too short burn-in
    c7 = dict(cert, burnin_steps=10)
    expect_fail("short_burnin_10", lambda: run_certification(c7))
    # 8. Burn-in just below convergence
    c8 = dict(cert, burnin_steps=max(1, int(cert["burnin_steps"]) - 20))
    expect_fail("short_burnin_minus20", lambda: run_certification(c8))
    # 9. Shifted rho box
    c9 = dict(cert, rho_center=str(int(cert["rho_center"]) + 10**20))
    expect_fail("shifted_rho_box", lambda: run_certification(c9))
    # 10. Shifted delta box
    c10 = dict(cert, delta_center=str(int(cert["delta_center"]) + 10**20))
    expect_fail("shifted_delta_box", lambda: run_certification(c10))
    # 11. Shrunk rho halfwidth to 1
    c11 = dict(cert, rho_halfwidth="1")
    expect_fail("tiny_rho_hw", lambda: run_certification(c11))
    # 12. C_lb below Tir2026-v2
    c12 = dict(cert, C_lb_num=str(46655841853801461181 * 10**230), C_ub_num=str(46655841853801461181 * 10**230 + 1))
    expect_fail("below_prior_record", lambda: run_certification(c12))

    return controls


def main():
    t0 = time.monotonic()
    self_ast_audit(__file__)
    cert_path = Path(__file__).resolve().parent / "cert_c15b_250d.json"
    require(cert_path.is_file(), f"Missing certificate file: {cert_path}")
    cert_in = json.loads(cert_path.read_text(encoding="utf-8"))
    cert = run_certification(cert_in)
    controls = run_negative_controls(cert_in)
    dt = time.monotonic() - t0
    sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    print(f"PASS: C_15b 250-digit Arb verification ({dt:.2f}s)")
    print(f"  C_lb = {cert['C_lb_dec']}")
    print(f"  C_ub = {cert['C_ub_dec']}")
    print(f"  burnin_steps = {cert['burnin_steps']}, explicit_finite_N0 = {cert['explicit_finite_N0']}")
    print(f"  margin_above_tir2026_v2 = +{cert['margin_above_tir2026_v2']}")
    print(f"  negative_controls = {sum(1 for _, ok in controls if ok)}/{len(controls)} rejected")
    print(f"  cert_sha256 = {sha}")


if __name__ == "__main__":
    main()
