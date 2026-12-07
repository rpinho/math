#!/usr/bin/env python3
"""
Clean-room adversarial referee verifier for the claimed C_3a > 1.214181425095 bound.
Written entirely from scratch without reading verify_c3a_independent.py.

Uses 120-digit Python stdlib Decimal with explicit outward-rounded interval arithmetic
(ROUND_FLOOR / ROUND_CEILING) and proved Taylor-series remainder bounds for ln(x)
and alternating-series Machin bounds for pi (no reliance on Decimal.ln() rounding).
"""

import decimal
import hashlib
import json
import sys
import time
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING

PREC = 120


def iv_add(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a[0] + b[0]
        ctx.rounding = ROUND_CEILING
        hi = a[1] + b[1]
    return (lo, hi)


def iv_sub(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = a[0] - b[1]
        ctx.rounding = ROUND_CEILING
        hi = a[1] - b[0]
    return (lo, hi)


def iv_mul(a, b):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = min(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        ctx.rounding = ROUND_CEILING
        hi = max(a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (lo, hi)


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, "Division by interval containing zero"
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = min(a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
        ctx.rounding = ROUND_CEILING
        hi = max(a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    return (lo, hi)


def iv_from_int(n):
    d = Decimal(int(n))
    return (d, d)


def iv_pow_pos_int(base_iv, exp):
    """Outward-rounded base_iv ** exp for base_iv[0] > 0 and non-negative integer exp."""
    assert exp >= 0
    assert base_iv[0] > 0
    res = (Decimal(1), Decimal(1))
    cur = base_iv
    e = exp
    while e > 0:
        if e & 1:
            res = iv_mul(res, cur)
        e >>= 1
        if e > 0:
            cur = iv_mul(cur, cur)
    return res


def iv_arctan_recip(m, terms=100):
    """
    Rigorous interval for arctan(1/m) for integer m >= 5 using alternating series:
      arctan(1/m) = sum_{k=0}^{inf} (-1)^k / ((2k+1) * m^(2k+1)).
    If we stop at even K (so last included term is positive, k = 2j), the partial sum
    is an UPPER bound; stopping at odd K (last term negative) is a LOWER bound.
    We compute with outward rounding and add the alternating truncation bound.
    """
    m2 = Decimal(m * m)
    # Build sum of terms k=0..terms-1 where terms is even:
    # sum_{k=0}^{terms-1} is a LOWER bound on arctan(1/m) (last term k=terms-1 is negative),
    # and adding term k=terms gives an UPPER bound.
    assert terms % 2 == 0
    lo_sum = Decimal(0)
    hi_sum = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = PREC
        pow_m_lo = Decimal(m)
        pow_m_hi = Decimal(m)
        for k in range(terms):
            denom = Decimal(2 * k + 1)
            if k % 2 == 0:
                # positive term: +1 / (denom * m^(2k+1))
                ctx.rounding = ROUND_FLOOR
                t_lo = Decimal(1) / (denom * pow_m_hi)
                lo_sum += t_lo
                ctx.rounding = ROUND_CEILING
                t_hi = Decimal(1) / (denom * pow_m_lo)
                hi_sum += t_hi
            else:
                # negative term: -1 / (denom * m^(2k+1))
                ctx.rounding = ROUND_CEILING
                t_hi_mag = Decimal(1) / (denom * pow_m_lo)
                ctx.rounding = ROUND_FLOOR
                lo_sum -= t_hi_mag
                t_lo_mag = Decimal(1) / (denom * pow_m_hi)
                ctx.rounding = ROUND_CEILING
                hi_sum -= t_lo_mag
            ctx.rounding = ROUND_FLOOR
            pow_m_lo = pow_m_lo * m2
            ctx.rounding = ROUND_CEILING
            pow_m_hi = pow_m_hi * m2
        # Alternating series: true value is in (S_{terms-1}, S_{terms-1} + term_{terms})
        ctx.rounding = ROUND_CEILING
        rem_hi = Decimal(1) / (Decimal(2 * terms + 1) * pow_m_lo)
        hi_sum += rem_hi
    return (lo_sum, hi_sum)


def compute_pi_iv():
    # Machin: pi = 16 * arctan(1/5) - 4 * arctan(1/239)
    a5 = iv_arctan_recip(5, terms=100)
    a239 = iv_arctan_recip(239, terms=40)
    return iv_sub(iv_mul(iv_from_int(16), a5), iv_mul(iv_from_int(4), a239))


def iv_ln_near_one(m_iv, K=80):
    """
    Rigorous interval for ln(m) where m_iv subset [2/3, 3/2].
    Uses ln(m) = 2 * sum_{j=0}^{K-1} z^(2j+1)/(2j+1) + R_K,
    with z = (m-1)/(m+1), |z| <= 1/5, and |R_K| <= 2 * |z|^(2K+1) / ((2K+1)*(1 - z^2)).
    Since ln is strictly increasing, we evaluate at endpoints m_lo and m_hi.
    """
    def ln_point(m_dec):
        # z = (m - 1) / (m + 1) as an interval
        m_i = (m_dec, m_dec)
        z = iv_div(iv_sub(m_i, iv_from_int(1)), iv_add(m_i, iv_from_int(1)))
        # Ensure |z| <= 0.21
        z_abs_hi = max(abs(z[0]), abs(z[1]))
        assert z_abs_hi <= Decimal("0.21"), f"z out of range: {z_abs_hi}"
        z2 = iv_mul(z, z)
        acc = (Decimal(0), Decimal(0))
        z_pow = z
        for j in range(K):
            term = iv_div(z_pow, iv_from_int(2 * j + 1))
            acc = iv_add(acc, term)
            if j + 1 < K:
                z_pow = iv_mul(z_pow, z2)
        acc = iv_mul(iv_from_int(2), acc)
        # Remainder bound: 2 * z_abs_hi^(2K+1) / ((2K+1) * (1 - z_abs_hi^2))
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            z_pow_hi = z_abs_hi ** (2 * K + 1)
            ctx.rounding = ROUND_FLOOR
            one_minus_z2_lo = Decimal(1) - z_abs_hi * z_abs_hi
            ctx.rounding = ROUND_CEILING
            rem = (Decimal(2) * z_pow_hi) / (Decimal(2 * K + 1) * one_minus_z2_lo)
            ctx.rounding = ROUND_FLOOR
            lo = acc[0] - rem
            ctx.rounding = ROUND_CEILING
            hi = acc[1] + rem
        return (lo, hi)

    lo_pt = ln_point(m_iv[0])
    if m_iv[0] == m_iv[1]:
        return lo_pt
    hi_pt = ln_point(m_iv[1])
    return (lo_pt[0], hi_pt[1])


# Precompute ln(2) rigorously: 2 = (4/3) * (3/2)
LN2_IV = iv_add(
    iv_ln_near_one(iv_div(iv_from_int(4), iv_from_int(3)), K=80),
    iv_ln_near_one(iv_div(iv_from_int(3), iv_from_int(2)), K=80),
)


def iv_ln_pos_int(n):
    """Rigorous interval for ln(n) for positive integer n >= 1."""
    assert isinstance(n, int) and n >= 1
    if n == 1:
        return (Decimal(0), Decimal(0))
    # Find k such that n / 2^k in [2/3, 4/3] subset [2/3, 3/2]
    k = n.bit_length() - 1
    # Now 2^k <= n < 2^(k+1), so n / 2^k in [1, 2).
    # If n / 2^k > 4/3 (i.e. 3*n > 4 * 2^k = 2^(k+2)), increment k so n / 2^k in (2/3, 1].
    if 3 * n > (1 << (k + 2)):
        k += 1
    pow2 = 1 << k
    m_iv = iv_div(iv_from_int(n), iv_from_int(pow2))
    assert m_iv[0] >= Decimal("0.666") and m_iv[1] <= Decimal("1.334")
    ln_m = iv_ln_near_one(m_iv, K=80)
    return iv_add(iv_mul(iv_from_int(k), LN2_IV), ln_m)


def iv_ln_pos_iv(x_iv):
    """Rigorous interval for ln(x) for positive interval x_iv (x_iv[0] > 0)."""
    assert x_iv[0] > 0

    def ln_dec(val):
        # Find integer k such that val / 2^k in [2/3, 4/3]
        # Use float log2 for initial estimate, then adjust exactly
        approx_k = int(val.adjusted() * 3.321928)
        if approx_k >= 0:
            pow2 = Decimal(1 << approx_k)
            with localcontext() as ctx:
                ctx.prec = PREC
                m = val / pow2
        else:
            pow2 = Decimal(1 << (-approx_k))
            with localcontext() as ctx:
                ctx.prec = PREC
                m = val * pow2
        k = approx_k
        while m > Decimal("1.333333333333333"):
            k += 1
            m /= Decimal(2)
        while m < Decimal("0.666666666666667"):
            k -= 1
            m *= Decimal(2)
        # Now compute exact interval for val / 2^k
        if k >= 0:
            m_iv = iv_div((val, val), iv_from_int(1 << k))
        else:
            m_iv = iv_mul((val, val), iv_from_int(1 << (-k)))
        assert m_iv[0] >= Decimal("0.666") and m_iv[1] <= Decimal("1.334"), f"m_iv={m_iv}"
        ln_m = iv_ln_near_one(m_iv, K=80)
        return iv_add(iv_mul(iv_from_int(k), LN2_IV), ln_m)

    lo = ln_dec(x_iv[0])[0]
    hi = ln_dec(x_iv[1])[1]
    return (lo, hi)


def iv_ln_factorial(n, ln2pi_iv):
    """
    Robbins' exact Stirling bounds (valid for all integers n >= 1):
      n ln(n) - n + 0.5*ln(2*pi) + 0.5*ln(n) + 1/(12n+1)
        < ln(n!) <
      n ln(n) - n + 0.5*ln(2*pi) + 0.5*ln(n) + 1/(12n)
    """
    assert isinstance(n, int) and n >= 1
    ln_n = iv_ln_pos_int(n)
    # (n + 0.5) * ln(n) - n + 0.5 * ln(2*pi)
    n_plus_half = iv_div(iv_from_int(2 * n + 1), iv_from_int(2))
    main = iv_add(
        iv_sub(iv_mul(n_plus_half, ln_n), iv_from_int(n)),
        iv_div(ln2pi_iv, iv_from_int(2)),
    )
    rem_lo = iv_div(iv_from_int(1), iv_from_int(12 * n + 1))[0]
    rem_hi = iv_div(iv_from_int(1), iv_from_int(12 * n))[1]
    return iv_add(main, (rem_lo, rem_hi))


def main():
    t0 = time.time()
    cert_path = "c3a_certificate.json"
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    print(f"Certificate SHA-256: {sha256}")
    cert = json.loads(raw.decode("utf-8"))

    # 1. Verify pi and ln(2) sanity against Decimal reference
    pi_iv = compute_pi_iv()
    ln2pi_iv = iv_ln_pos_iv(iv_mul(iv_from_int(2), pi_iv))
    print(f"pi_iv width:    {pi_iv[1] - pi_iv[0]:.3e}")
    print(f"LN2_IV width:   {LN2_IV[1] - LN2_IV[0]:.3e}")
    print(f"ln2pi_iv width: {ln2pi_iv[1] - ln2pi_iv[0]:.3e}")
    assert str(pi_iv[0]).startswith("3.141592653589793238462643383279")
    assert str(LN2_IV[0]).startswith("0.693147180559945309417232121458")

    # 2. Extract parameters
    gens = cert["semigroup_generators"]
    assert gens == [4, 5], f"Unexpected generators: {gens}"
    a = cert["projection_coeffs"]["a"]
    b = cert["projection_coeffs"]["b"]
    B = cert["projection_coeffs"]["B"]
    ws = cert["weight_coeffs"]["ws"]
    wt = cert["weight_coeffs"]["wt"]
    assert (a, b, B, ws, wt) == (71, 72, 13104, 2215, 2216)

    N = int(cert["N"])
    n_0 = int(cert["n_0"])
    L = int(cert["L"])
    y_num = int(cert["y_tilt"]["num"])
    y_den = int(cert["y_tilt"]["den"])
    claimed = Decimal(cert["claimed_lower_bound"])
    assert 0 < y_num < y_den

    # 3. Independently build S = <4, 5> up to floor(2B / min(a, b))
    max_coord = (2 * B) // min(a, b) + 1
    S = set()
    for i in range(max_coord // 4 + 1):
        for j in range(max_coord // 5 + 1):
            v = 4 * i + 5 * j
            if v <= max_coord:
                S.add(v)
    S_sorted = sorted(S)
    # Cross-check S == N_0 \ {1,2,3,6,7,11}
    expected_S = set(range(max_coord + 1)) - {1, 2, 3, 6, 7, 11}
    assert S == expected_S, "Semigroup S mismatch!"

    # 4. Independently build M = {71s + 72t <= B : s, t in S} and w(m)
    w_M = {}
    for s in S_sorted:
        as_val = a * s
        if as_val > B:
            break
        for t in S_sorted:
            m = as_val + b * t
            if m > B:
                break
            cost = ws * s + wt * t
            if m not in w_M or cost < w_M[m]:
                w_M[m] = cost
    assert 0 in w_M and w_M[0] == 0
    M_set = set(w_M.keys())
    print(f"Rebuilt |M| = {len(M_set)} (cert claims {cert['counts_summary']['M_size']})")
    assert len(M_set) == cert["counts_summary"]["M_size"]

    # Check |M+M| and |M-M| directly
    M_list = sorted(M_set)
    M_plus_M = set()
    M_minus_M = set()
    for x in M_list:
        for y in M_list:
            M_plus_M.add(x + y)
            M_minus_M.add(x - y)
    print(f"Direct |M+M| = {len(M_plus_M)} (cert claims {cert['counts_summary']['M_plus_M_size']})")
    print(f"Direct |M-M| = {len(M_minus_M)} (cert claims {cert['counts_summary']['M_minus_M_size']})")
    assert len(M_plus_M) == cert["counts_summary"]["M_plus_M_size"]
    assert len(M_minus_M) == cert["counts_summary"]["M_minus_M_size"]

    # 5. Independently build (71S + 72S) cap [0, 2B] and c_+^lb(u)
    c_plus_lb = {}
    for s in S_sorted:
        as_val = a * s
        if as_val > 2 * B:
            break
        for t in S_sorted:
            u = as_val + b * t
            if u > 2 * B:
                break
            cost = ws * s + wt * t
            if u not in c_plus_lb or cost < c_plus_lb[u]:
                c_plus_lb[u] = cost
    print(f"Rebuilt |(71S+72S) cap [0, 2B]| = {len(c_plus_lb)}")
    assert M_plus_M.issubset(set(c_plus_lb.keys())), "M+M not subset of (71S+72S) cap [0, 2B]!"
    print(f"Is M+M == (71S+72S) cap [0, 2B]? {len(M_plus_M) == len(c_plus_lb)}")

    # Also verify directly on sample / all pairs that c_+^lb(x+y) <= w(x) + w(y)
    # (Already proved algebraically since S+S=S, but let's double-check on a stride!)
    for idx_x in range(0, len(M_list), 37):
        x = M_list[idx_x]
        wx = w_M[x]
        for idx_y in range(0, len(M_list), 37):
            y = M_list[idx_y]
            assert c_plus_lb[x + y] <= wx + w_M[y]

    # 6. Verify all 13104 positive difference witnesses in certificate
    witnesses = cert["positive_difference_witnesses"]
    print(f"Number of positive difference witnesses: {len(witnesses)}")
    seen_d = set()
    sum_nd = 0
    sum_nd_kappa = 0
    min_nd = None
    for row in witnesses:
        assert len(row) == 5, f"Bad row length: {row}"
        d, nd, kappa, wa, wb = row
        assert isinstance(d, int) and 1 <= d <= B
        assert d not in seen_d, f"Duplicate d={d}"
        seen_d.add(d)
        assert isinstance(nd, int) and nd >= 1
        assert isinstance(wa, int) and isinstance(wb, int)
        assert wa in w_M and wb in w_M, f"Witness ({wa}, {wb}) not in M for d={d}"
        assert wa - wb == d, f"Witness difference mismatch for d={d}"
        exact_kappa = w_M[wa] + w_M[wb]
        assert kappa == exact_kappa, f"kappa mismatch for d={d}: {kappa} != {exact_kappa}"
        sum_nd += nd
        sum_nd_kappa += nd * kappa
        if min_nd is None or nd < min_nd:
            min_nd = nd

    assert seen_d == set(range(1, B + 1)), f"Missing differences! Got {len(seen_d)} of {B}"
    assert n_0 >= 1
    assert n_0 + 2 * sum_nd == N, f"N mismatch: {n_0 + 2*sum_nd} != {N}"
    assert sum_nd_kappa == L, f"L mismatch: {sum_nd_kappa} != {L}"
    print(f"[PASS] All {B} witnesses exact; min(n_d) = {min_nd}; N and L identities EXACT.")

    # 7. Compute outward-rounded interval for log(D_N)
    #    log(D_N) = ln(N!) - ln(n_0!) - 2 * sum_{d=1}^B ln(n_d!)
    print("Computing rigorous interval for log(D_N) via Robbins' Stirling bounds...")
    ln_N_fact = iv_ln_factorial(N, ln2pi_iv)
    ln_n0_fact = iv_ln_factorial(n_0, ln2pi_iv)
    sum_ln_nd = (Decimal(0), Decimal(0))
    # Cache ln(nd!) for identical nd values (many pairs share the same count!)
    cache_fact = {}
    for row in witnesses:
        nd = row[1]
        if nd not in cache_fact:
            cache_fact[nd] = iv_ln_factorial(nd, ln2pi_iv)
        sum_ln_nd = iv_add(sum_ln_nd, cache_fact[nd])
    print(f"  Unique n_d counts: {len(cache_fact)} / {len(witnesses)}")
    log_D_iv = iv_sub(ln_N_fact, iv_add(ln_n0_fact, iv_mul(iv_from_int(2), sum_ln_nd)))
    print(f"  log(D_N) lo = {str(log_D_iv[0])[:45]}...")
    print(f"  log(D_N) hi = {str(log_D_iv[1])[:45]}...")
    print(f"  log(D_N) width = {log_D_iv[1] - log_D_iv[0]:.3e}")

    # 8. Compute outward-rounded interval for log(S_N(y))
    #    S_N(y) = y^(-2L) * (sum_{u in (71S+72S) cap [0,2B]} y^{c_+^lb(u)})^N
    #    log(S_N(y)) = N * ln(Z_+(y)) - 2*L * ln(y)
    print("Computing rigorous interval for log(S_N(y))...")
    y_iv = iv_div(iv_from_int(y_num), iv_from_int(y_den))
    # Group by cost to avoid redundant powers
    cost_counts = {}
    for u, c in c_plus_lb.items():
        cost_counts[c] = cost_counts.get(c, 0) + 1
    Z_plus_iv = (Decimal(0), Decimal(0))
    for c, cnt in sorted(cost_counts.items()):
        y_pow = iv_pow_pos_int(y_iv, c)
        Z_plus_iv = iv_add(Z_plus_iv, iv_mul(iv_from_int(cnt), y_pow))
    ln_Z_plus_iv = iv_ln_pos_iv(Z_plus_iv)
    ln_y_iv = iv_ln_pos_iv(y_iv)
    log_S_iv = iv_sub(
        iv_mul(iv_from_int(N), ln_Z_plus_iv),
        iv_mul(iv_from_int(2 * L), ln_y_iv),
    )
    print(f"  log(S_N) lo = {str(log_S_iv[0])[:45]}...")
    print(f"  log(S_N) hi = {str(log_S_iv[1])[:45]}...")
    print(f"  log(S_N) width = {log_S_iv[1] - log_S_iv[0]:.3e}")

    # 9. Compute outward-rounded lower bound on C_3a:
    #    C_3a >= 1 + (log D_N - log S_N - ln 4) / (log D_N + ln 8 + (2B + 1)/D_N)
    #    Note: log(D_N) > 6e25, so D_N > e^(6e25) >> (2B+1) * 10^100,
    #    hence (2B+1)/D_N < 10^(-100). Let's verify log_D_iv[0] > 1000 and use eps_hi = 10^(-100)
    #    (which is strictly > (2B+1)/e^1000 > (2B+1)/D_N).
    assert log_D_iv[0] > Decimal(1000)
    # Check e^1000 > (2B+1) * 10^100: ln((2B+1)*10^100) < 11 + 231 = 242 < 1000.
    eps_iv = (Decimal(0), Decimal("1e-100"))

    ln4_iv = iv_mul(iv_from_int(2), LN2_IV)
    ln8_iv = iv_mul(iv_from_int(3), LN2_IV)

    # Check monotonicity conditions: D_N > 4 * S_N > 1
    alpha_hi = iv_add(log_S_iv, ln4_iv)[1]
    beta_hi = iv_add(ln8_iv, eps_iv)[1]
    assert log_D_iv[0] > alpha_hi > 0, "Failed D_N > 4 S_N > 1 check!"
    assert alpha_hi + beta_hi > 0

    # Since u -> (u - alpha)/(u + beta) is strictly increasing in u (for alpha+beta>0),
    # decreasing in alpha (for u+beta>0), and decreasing in beta (for u-alpha>0):
    # lower bound is obtained at u = log_D_iv[0], alpha = alpha_hi, beta = beta_hi!
    num_iv = iv_sub((log_D_iv[0], log_D_iv[0]), (alpha_hi, alpha_hi))
    den_iv = iv_add((log_D_iv[0], log_D_iv[0]), (beta_hi, beta_hi))
    frac_iv = iv_div(num_iv, den_iv)
    c3a_lo = iv_add(iv_from_int(1), frac_iv)[0]

    # Also compute upper bound on this formula (using log_D_hi, alpha_lo, beta_lo) for comparison
    alpha_lo = iv_add(log_S_iv, ln4_iv)[0]
    beta_lo = ln8_iv[0]
    c3a_hi = iv_add(
        iv_from_int(1),
        iv_div(
            iv_sub((log_D_iv[1], log_D_iv[1]), (alpha_lo, alpha_lo)),
            iv_add((log_D_iv[1], log_D_iv[1]), (beta_lo, beta_lo)),
        ),
    )[1]

    # Also check C_3e = log(D_N) / log(S_N)
    c3e_lo = iv_div(log_D_iv, log_S_iv)[0]

    print()
    print(f"Certified C_3e >= {str(c3e_lo)[:35]}")
    print(f"Certified C_3a >= {str(c3a_lo)[:35]}")
    print(f"Formula   C_3a <= {str(c3a_hi)[:35]}")
    print(f"Formula width   = {c3a_hi - c3a_lo:.3e}")
    print(f"Claimed bound   = {claimed}")
    print(f"Margin vs claim = {c3a_lo - claimed:.6e}")
    print(f"Margin vs 1.21418 (main) = {c3a_lo - Decimal('1.21418'):.6e}")
    assert c3a_lo > claimed, "FAILED: certified lower bound does not exceed claimed bound!"
    assert c3a_lo > Decimal("1.21418"), "FAILED: does not beat main 1.21418!"
    print(f"\n[PASS] CLEAN-ROOM REFEREE CHECK PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
