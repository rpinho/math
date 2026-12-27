#!/usr/bin/env python3
"""verify_c15b_intiv.py: Standalone pure-stdlib zero-float 1100-bit verifier for C_15b."""
import ast
import hashlib
import json
import pathlib
import sys
import time

P = 1100
S = 1 << P
PRIOR_NUM = 46655841853801461182
PRIOR_DEN = 10 ** 20
ALLOWED = {"ast", "hashlib", "json", "pathlib", "sys", "time"}
BANNED_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}
FIELDS = ("C_lb_num", "C_ub_num", "C_den", "box_scale", "rho_center",
          "delta_center", "rho_halfwidth", "delta_halfwidth",
          "burnin_steps", "explicit_finite_N0")


class VerifyError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise VerifyError(msg)


def self_audit(src):
    for node in ast.walk(ast.parse(src)):
        need(not isinstance(node, ast.Assert), "audit: assert statement")
        need(not isinstance(node, ast.Div), "audit: true division")
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ not in ("float", "complex"),
                 "audit: inexact literal")
        if isinstance(node, ast.Name):
            need(node.id not in BANNED_NAMES, "audit: banned name " + node.id)
        if isinstance(node, ast.Import):
            for a in node.names:
                need(a.name in ALLOWED, "audit: banned import " + a.name)
        need(not isinstance(node, ast.ImportFrom), "audit: from-import")


# ---------- outward-rounded intervals: (lo, hi) means [lo, hi] * 2^-P ----------
def cdiv(a, b):
    return -((-a) // b)


def cshift(a, n):
    return -((-a) >> n)


def iv_ratio(num, den):
    need(den > 0, "iv_ratio: denominator")
    return (num * S // den, cdiv(num * S, den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    q = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(q) >> P, cshift(max(q), P))


def iv_div(a, b):
    need(b[0] > 0, "iv_div: divisor not strictly positive")
    lo = a[0] * S // (b[1] if a[0] >= 0 else b[0])
    hi = cdiv(a[1] * S, b[0] if a[1] >= 0 else b[1])
    return (lo, hi)


def iv_scale(a, n):
    return (a[0] * n, a[1] * n) if n >= 0 else (a[1] * n, a[0] * n)


def overlap(a, b):
    return a[0] <= b[1] and b[0] <= a[1]


def strictly_inside(a, b):
    return b[0] < a[0] and a[1] < b[1]


# ---------- logarithm ----------
def atanh_inv(n):
    """Enclose atanh(1 / n), integer n >= 2."""
    lo = hi = 0
    plo, phi = S // n, cdiv(S, n)
    n2, d = n * n, 1
    while plo > 0:
        lo += plo // d
        hi += cdiv(phi, d)
        plo //= n2
        phi = cdiv(phi, n2)
        d += 2
    return (lo, hi + 2 * phi)  # geometric tail, ratio <= 1 over 4


def make_ln2():
    # ln 2 = 18 atanh(1:26) - 2 atanh(1:4801) + 8 atanh(1:8749)
    r = iv_scale(atanh_inv(26), 18)
    r = iv_sub(r, iv_scale(atanh_inv(4801), 2))
    return iv_add(r, iv_scale(atanh_inv(8749), 8))


LN2 = make_ln2()
LNK = [None] + [iv_scale(atanh_inv((1 << (k + 1)) + 1), 2)
                for k in range(1, 17)]


def ln_lower(n):
    need(n > 0, "ln: nonpositive argument")
    e = n.bit_length() - 1 - P
    m = n >> e if e >= 0 else n << -e
    acc = e * (LN2[0] if e >= 0 else LN2[1])
    for k in range(1, 17):
        if m >= S + (S >> k):
            m = (m << k) // ((1 << k) + 1)
            acc += LNK[k][0]
    t = max(0, m - S) * S // (m + S)
    t2, p, d, total = (t * t) >> P, t, 1, 0
    while p > 0:
        total += p // d
        p = (p * t2) >> P
        d += 2
    return acc + 2 * total


def ln_upper(n):
    need(n > 0, "ln: nonpositive argument")
    e = n.bit_length() - 1 - P
    m = cshift(n, e) if e >= 0 else n << -e
    acc = e * (LN2[1] if e >= 0 else LN2[0])
    for k in range(1, 17):
        if m >= S + (S >> k):
            m = cdiv(m << k, (1 << k) + 1)
            acc += LNK[k][1]
    t = cdiv((m - S) * S, m + S)
    need(0 <= t < (S >> 4), "ln: range reduction")
    t2, p, d, total = cshift(t * t, P), t, 1, 0
    while p > 1:
        total += cdiv(p, d)
        p = cshift(p * t2, P)
        d += 2
    return acc + 2 * (total + 2 * p)


def iv_ln(a):
    return (ln_lower(a[0]), ln_upper(a[1]))


# ---------- exp(-x), x >= 0 ----------
def exp_neg_small(y):
    """Enclose exp(-y * 2^-P) for integer 0 <= y <= 2^(P-12)."""
    lo = hi = tlo = thi = S
    j = 1
    while True:
        tlo = (tlo * y) // (j << P)
        thi = cdiv(thi * y, j << P)
        if j & 1:
            lo, hi = lo - thi, hi - tlo
        else:
            lo, hi = lo + tlo, hi + thi
        if thi <= 1:
            return (lo - thi, hi + thi)  # alternating tail
        j += 1


def iv_exp_neg(a):
    need(a[0] >= 0, "exp_neg: negative argument")
    p = max(0, a[1].bit_length() - (P - 12))
    lo = max(0, exp_neg_small(cshift(a[1], p))[0])
    hi = exp_neg_small(a[0] >> p)[1]
    for _ in range(p):
        lo = (lo * lo) >> P
        hi = cshift(hi * hi, P)
    return (lo, hi)


def kernel_selftest():
    tiny = 1 << 100
    need(LN2[1] - LN2[0] < tiny, "ln2 enclosure too wide")
    need(overlap(LN2, iv_scale(atanh_inv(3), 2)), "ln2 identities disagree")
    half = iv_exp_neg(LN2)
    need(half[0] <= S >> 1 <= half[1], "exp(-ln 2) misses one half")
    need(half[1] - half[0] < tiny, "exp enclosure too wide")
    for num, den in ((3, 1), (96, 1), (8, 7), (1, 10), (12345, 678)):
        x = iv_ratio(num, den)
        lx = iv_ln(x)
        need(lx[1] - lx[0] < tiny, "ln enclosure too wide")
        inv = iv_ln(iv_ratio(den, num))
        need(overlap(iv_scale(inv, -1), lx), "ln reciprocal identity")
        if lx[0] >= 0:
            need(overlap(iv_exp_neg(lx), iv_ratio(den, num)),
                 "exp and ln round trip")
    need(overlap(iv_ln(iv_ratio(6, 1)),
                 iv_add(LN2, iv_ln(iv_ratio(3, 1)))), "ln product identity")


# ---------- certificate ----------
def reject_number(text):
    raise VerifyError("certificate: non-integer number " + text[:40])


def as_int(value, name):
    if type(value) is str:
        body = value[1:] if value[:1] == "-" else value
        need(body.isascii() and body.isdigit(), "bad integer: " + name)
        return int(value)
    need(type(value) is int, "bad integer: " + name)
    return value


def load_cert(raw):
    data = json.loads(raw.decode("utf-8"), parse_float=reject_number,
                      parse_constant=reject_number)
    need(type(data) is dict, "certificate: not an object")
    out = {}
    for name in FIELDS:
        need(name in data, "certificate: missing " + name)
        out[name] = as_int(data[name], name)
    return out


def check_arithmetic(c):
    need(c["C_den"] > 0 and c["box_scale"] > 0, "nonpositive scale")
    need(c["rho_halfwidth"] > 0 and c["delta_halfwidth"] > 0,
         "nonpositive halfwidth")
    need((c["C_ub_num"] - c["C_lb_num"]) * 10 ** 250 == c["C_den"],
         "width is not exactly 10^-250")
    need(c["C_lb_num"] * PRIOR_DEN > PRIOR_NUM * c["C_den"],
         "C_lb does not beat the prior record")
    need(c["burnin_steps"] >= 1, "burnin_steps must be positive")


Y1_SCRIPT = (-2, 2, 2)
Y2_SCRIPT = (-2, 2, 2, -3, 2, -2)
ONE = (S, S)
ZERO = (0, 0)


def iv_pow_nn(a, m):
    need(a[0] >= 0 and m >= 1, "iv_pow_nn: domain")
    res = ONE
    base = a
    e = m
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_mul(base, base)
    return res


def iv_div_int(a, n):
    need(n > 0, "iv_div_int: nonpositive divisor")
    return (a[0] // n, cdiv(a[1], n))


def verify_coarse_counts(ms, bad_coarse=False):
    out = {}
    for m in sorted(set(ms)):
        need(2 <= m <= 8, "coarse_counts: bad m")
        counts = [0, 0, 0]
        total = 3 ** m
        for code in range(total):
            x = code
            mask = 0
            for _ in range(m):
                mask |= 1 << (x % 3)
                x //= 3
            for c in range(3):
                other = 7 ^ (1 << c)
                if (mask & other) != other:
                    counts[c] += 1
        expected = 2 * (1 << m) - 1
        if bad_coarse and m == 2:
            expected += 1
        need(counts == [expected, expected, expected], "coarse count mismatch")
        out[m] = expected
    return out


def eval_hom_iv(script, first_tie_is_A=True):
    need(len(script) > 0, "empty script")
    rho = (S >> 1, S >> 1)
    b = 1
    delta = ZERO
    D = ZERO
    hA = ZERO
    hB = ZERO
    hC = ZERO

    for idx, k in enumerate(script):
        need(type(k) is int and abs(k) >= 2, "bad step")
        m = abs(k)
        b_next = b * m
        if k < 0:
            rho_next = iv_pow_nn(rho, m)
            geom = ONE
            p_cur = ONE
            for _ in range(1, m):
                p_cur = iv_mul(p_cur, rho)
                geom = iv_add(geom, p_cur)
            wI = iv_div(ONE, geom)
            wB = iv_sub(ONE, wI)
            if wB[0] < 0:
                wB = (0, wB[1])
            hB_next = iv_scale(hB, m)
            tB = iv_mul(wB, hB)
            hA_next = iv_scale(iv_add(tB, iv_mul(wI, hA)), m)
            hC_next = iv_scale(iv_add(tB, iv_mul(wI, hC)), m)
            delta_next = iv_scale(iv_mul(wI, delta), m)
            D_next = D
        else:
            if hA == ZERO and hC == ZERO:
                center_is_A = first_tie_is_A
            elif hA[0] > hC[1]:
                center_is_A = True
            elif hC[0] > hA[1]:
                center_is_A = False
            else:
                raise VerifyError("ambiguous A/C tie")
            omr = iv_sub(ONE, rho)
            omrn = iv_pow_nn(omr, m)
            rho_next = iv_sub(ONE, omrn)
            geom = ONE
            p_cur = ONE
            for _ in range(1, m):
                p_cur = iv_mul(p_cur, omr)
                geom = iv_add(geom, p_cur)
            wB = iv_div(ONE, geom)
            wI = iv_sub(ONE, wB)
            if wI[0] < 0:
                wI = (0, wI[1])
            hi_cur = hA if center_is_A else hC
            hj_cur = hC if center_is_A else hA
            gap_u = iv_sub(hi_cur, hj_cur)
            if gap_u[0] < 0:
                gap_u = (0, gap_u[1])
            hB_next = iv_scale(iv_add(iv_mul(wB, hB), iv_mul(wI, hi_cur)), m)
            hi_next = iv_scale(hi_cur, m)
            z_u = iv_ln(iv_sub(iv_pow_nn(iv_add(ONE, iv_exp_neg(gap_u)), m), ONE))
            hj_next = iv_add(hi_next, z_u)
            if center_is_A:
                hA_next, hC_next = hi_next, hj_next
            else:
                hC_next, hA_next = hi_next, hj_next

            z_r = iv_ln(iv_sub(iv_pow_nn(iv_add(ONE, iv_exp_neg(delta)), m), ONE))
            if z_r[0] > 0:
                delta_next = z_r
                D_next = iv_add(D, iv_div_int(iv_mul(omrn, z_r), b_next))
            elif z_r[1] < 0:
                delta_next = (-z_r[1], -z_r[0])
                D_next = D
            else:
                raise VerifyError("z_r straddles zero")

        rho, b = rho_next, b_next
        delta, D = delta_next, D_next
        hA, hB, hC = hA_next, hB_next, hC_next

        h_max = (max(hA[0], hC[0]), max(hA[1], hC[1]))
        D_unred = iv_div_int(iv_add(iv_mul(rho, hB), iv_mul(iv_sub(ONE, rho), h_max)), b)
        need(overlap(D_unred, D), "reduced/unreduced D mismatch")

    return {"b": b, "rho": rho, "delta": delta, "D": D, "hA": hA, "hB": hB, "hC": hC}


def het2_B_iv(u, v):
    b_new = u["b"] + v["b"]
    rho_new = iv_mul(u["rho"], v["rho"])
    denom = iv_sub(ONE, rho_new)
    hB_new = iv_add(u["hB"], v["hB"])

    def inact(key):
        acc = ZERO
        for st in (u, v):
            nb = iv_sub(st["rho"], rho_new)
            if nb[0] < 0:
                nb = (0, nb[1])
            wB = iv_div(nb, denom)
            wI = iv_div(iv_sub(ONE, st["rho"]), denom)
            acc = iv_add(acc, iv_add(iv_mul(wB, st["hB"]), iv_mul(wI, st[key])))
        return acc

    return {"b": b_new, "rho": rho_new, "hA": inact("hA"), "hB": hB_new, "hC": inact("hC")}


def het2_I_iv(u, v, center):
    need(center in ("A", "C"), "bad center")
    other = "C" if center == "A" else "A"
    ci, cj = "h" + center, "h" + other
    for st in (u, v):
        need(st[ci][0] > st[cj][1], "het2_I: center entropy not strictly larger")
    b_new = u["b"] + v["b"]
    omr_new = iv_mul(iv_sub(ONE, u["rho"]), iv_sub(ONE, v["rho"]))
    rho_new = iv_sub(ONE, omr_new)
    hi_new = iv_add(u[ci], v[ci])
    hB_new = ZERO
    for st in (u, v):
        wB = iv_div(st["rho"], rho_new)
        ni = iv_sub(rho_new, st["rho"])
        if ni[0] < 0:
            ni = (0, ni[1])
        wI = iv_div(ni, rho_new)
        hB_new = iv_add(hB_new, iv_add(iv_mul(wB, st["hB"]), iv_mul(wI, st[ci])))
    f_u = iv_add(ONE, iv_exp_neg(iv_sub(u[ci], u[cj])))
    f_v = iv_add(ONE, iv_exp_neg(iv_sub(v[ci], v[cj])))
    z_u = iv_ln(iv_sub(iv_mul(f_u, f_v), ONE))
    hj_new = iv_add(hi_new, z_u)
    res = {"b": b_new, "rho": rho_new, "hB": hB_new}
    res[ci] = hi_new
    res[cj] = hj_new
    return res


def cycle_map_iv(rho, delta, y1, y2, z_shift=ZERO):
    r_mid = iv_mul(rho, y1["rho"])
    num_d = iv_add(
        iv_mul(iv_sub(ONE, rho), delta),
        iv_mul(iv_sub(ONE, y1["rho"]), y1["delta"]),
    )
    d_mid = iv_div(num_d, iv_sub(ONE, r_mid))
    need(d_mid[0] > 0, "cycle_map: d_mid(B) not strictly positive")
    omr_new = iv_mul(iv_sub(ONE, r_mid), iv_sub(ONE, y2["rho"]))
    r_new = iv_sub(ONE, omr_new)
    f1 = iv_add(ONE, iv_exp_neg(d_mid))
    f2 = iv_add(ONE, iv_exp_neg(y2["delta"]))
    z = iv_add(iv_ln(iv_sub(iv_mul(f1, f2), ONE)), z_shift)
    need(z[0] > 0, "cycle_map: z(B) not strictly positive")
    g = iv_mul(omr_new, z)
    return r_new, z, g


def verify_full(c, swap_ac=False, z_shift=ZERO, bad_coarse=False):
    check_arithmetic(c)
    verify_coarse_counts([2, 3], bad_coarse=bad_coarse)

    y1_A = eval_hom_iv(Y1_SCRIPT, True)
    y1_C = eval_hom_iv(Y1_SCRIPT, False)
    if y1_A["hC"][0] > y1_A["hA"][1]:
        y1_A, y1_C = y1_C, y1_A
    need(y1_A["hA"][0] > y1_A["hC"][1] and y1_C["hC"][0] > y1_C["hA"][1], "Y1 sep")

    y2_A = eval_hom_iv(Y2_SCRIPT, True)
    y2_C = eval_hom_iv(Y2_SCRIPT, False)
    if y2_A["hC"][0] > y2_A["hA"][1]:
        y2_A, y2_C = y2_C, y2_A
    need(y2_A["hA"][0] > y2_A["hC"][1] and y2_C["hC"][0] > y2_C["hA"][1], "Y2 sep")

    bs = c["box_scale"]
    rho_lo_iv = iv_ratio(c["rho_center"] - c["rho_halfwidth"], bs)
    rho_hi_iv = iv_ratio(c["rho_center"] + c["rho_halfwidth"], bs)
    del_lo_iv = iv_ratio(c["delta_center"] - c["delta_halfwidth"], bs)
    del_hi_iv = iv_ratio(c["delta_center"] + c["delta_halfwidth"], bs)

    rho_box = (rho_lo_iv[0], rho_hi_iv[1])
    del_box = (del_lo_iv[0], del_hi_iv[1])

    Fr, Fd, g_box = cycle_map_iv(rho_box, del_box, y1_A, y2_A, z_shift=z_shift)
    need(Fr[0] > rho_lo_iv[1] and Fr[1] < rho_hi_iv[0], "F_rho(B) not strictly inside B")
    need(Fd[0] > del_lo_iv[1] and Fd[1] < del_hi_iv[0], "F_delta(B) not strictly inside B")

    cur_u = dict(y2_A)
    cur_r = y2_A["rho"]
    cur_d = y2_A["delta"]
    b1, b2 = y1_A["b"], y2_A["b"]
    b_cyc = b1 + b2
    cur_H = iv_scale(y2_A["D"], b2)
    H_blocks = iv_add(iv_scale(y1_A["D"], b1), iv_scale(y2_A["D"], b2))

    k0 = c["burnin_steps"]
    for k in range(k0):
        even = (k & 1) == 0
        if swap_ac:
            even = not even
        y1_use = y1_A if even else y1_C
        y2_use = y2_A if even else y2_C
        center = "A" if even else "C"
        u_mid = het2_B_iv(cur_u, y1_use)
        cur_u = het2_I_iv(u_mid, y2_use, center)
        cur_r, cur_d, g_step = cycle_map_iv(cur_r, cur_d, y1_A, y2_A)
        cur_H = iv_add(cur_H, iv_add(H_blocks, g_step))

        need(overlap(cur_u["rho"], cur_r), "burn-in rho mismatch")
        if even:
            gap_u = iv_sub(cur_u["hC"], cur_u["hA"])
            h_max = cur_u["hC"]
        else:
            gap_u = iv_sub(cur_u["hA"], cur_u["hC"])
            h_max = cur_u["hA"]
        need(overlap(gap_u, cur_d), "burn-in delta mismatch")
        H_unred = iv_add(iv_mul(cur_u["rho"], cur_u["hB"]), iv_mul(iv_sub(ONE, cur_u["rho"]), h_max))
        need(overlap(H_unred, cur_H), "burn-in H mismatch")

    need(cur_r[0] > rho_lo_iv[1] and cur_r[1] < rho_hi_iv[0], "burn-in rho not inside B")
    need(cur_d[0] > del_lo_iv[1] and cur_d[1] < del_hi_iv[0], "burn-in delta not inside B")

    alpha_box = iv_div(iv_scale(iv_add(H_blocks, g_box), 2), iv_scale(LN2, b_cyc))
    c_lb_iv = iv_ratio(c["C_lb_num"], c["C_den"])
    c_ub_iv = iv_ratio(c["C_ub_num"], c["C_den"])
    need(c_lb_iv[1] < alpha_box[0], "C_lb not strictly below alpha_lim")
    need(alpha_box[1] < c_ub_iv[0], "C_ub not strictly above alpha_lim")

    # Verify explicit_finite_N0
    N0 = c["explicit_finite_N0"]
    need(N0 >= k0, "N0 < burnin_steps")
    m_rem = N0 - k0
    b_N0 = b2 + N0 * b_cyc
    H_N0_lo = cur_H[0] + m_rem * (H_blocks[0] + g_box[0])
    # Check 2 * H_N0_lo / (b_N0 * LN2_hi) > C_lb
    # Equivalently: 2 * H_N0_lo * C_den > C_lb_num * b_N0 * LN2[1] (scaling by S cancels!)
    # Careful: H_N0_lo is scaled by S, LN2[1] is scaled by S -> 2*H_N0_lo*S*C_den > C_lb_num * b_N0 * LN2[1]
    need(2 * H_N0_lo * c["C_den"] > c["C_lb_num"] * b_N0 * LN2[1],
         "explicit_finite_N0 fails strict inequality")
    return alpha_box


def run_negative_controls(c):
    prior_floor = PRIOR_NUM * c["C_den"] // PRIOR_DEN
    width = c["C_ub_num"] - c["C_lb_num"]
    cases = (
        ("bad_coarse_count", lambda: verify_full(c, bad_coarse=True)),
        ("swapped_ac_mirrors", lambda: verify_full(c, swap_ac=True)),
        ("z_shift_negative", lambda: verify_full(c, z_shift=(-S, -S))),
        ("wrong_width", lambda: verify_full(dict(c, C_ub_num=c["C_ub_num"] + 1))),
        ("below_prior_record", lambda: verify_full(dict(c, C_lb_num=prior_floor, C_ub_num=prior_floor + width))),
        ("C_lb_above_alpha", lambda: verify_full(dict(c, C_lb_num=c["C_ub_num"], C_ub_num=c["C_ub_num"] + width))),
        ("C_ub_below_alpha", lambda: verify_full(dict(c, C_lb_num=c["C_lb_num"] - width, C_ub_num=c["C_lb_num"]))),
        ("short_burnin_10", lambda: verify_full(dict(c, burnin_steps=10))),
        ("shifted_rho_box", lambda: verify_full(dict(c, rho_center=c["rho_center"] + 10 ** 20))),
        ("shifted_delta_box", lambda: verify_full(dict(c, delta_center=c["delta_center"] + 10 ** 20))),
        ("tiny_rho_hw", lambda: verify_full(dict(c, rho_halfwidth=1))),
        ("too_small_N0", lambda: verify_full(dict(c, explicit_finite_N0=c["burnin_steps"]))),
    )
    for name, fn in cases:
        try:
            fn()
        except VerifyError:
            continue
        raise VerifyError("planted error accepted: " + name)
    return len(cases)


def main():
    start = time.perf_counter_ns()
    here = pathlib.Path(__file__).resolve()
    try:
        self_audit(here.read_text(encoding="utf-8"))
        kernel_selftest()
        raw = here.with_name("cert_c15b_250d.json").read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        cert = load_cert(raw)
        verify_full(cert)
        n_ctrl = run_negative_controls(cert)
    except (VerifyError, OSError, ValueError) as exc:
        print("FAIL:", exc)
        return 1
    ms = (time.perf_counter_ns() - start) // 1000000
    print("PASS: C_15b 250-digit pure-stdlib 1100-bit intiv verification")
    print("  cert_sha256:", sha)
    print("  negative_controls:", n_ctrl, "of", n_ctrl, "rejected")
    print("  elapsed_ms:", ms)
    return 0


if __name__ == "__main__":
    sys.exit(main())
