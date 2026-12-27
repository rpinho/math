#!/usr/bin/env python3
"""
verify_c97a_intiv.py -- independent, zero-shared-code verifier for C_97a = 1 / C^+(4).

Run:   python3 -B -O -I -S verify_c97a_intiv.py [cert.json] [roots.json]

Pure stdlib (ast, fractions, hashlib, json, pathlib, sys, time). No floats, no true
division, no assert. A self-AST audit enforces this at startup.
All real arithmetic is exact (Fraction or int) or outward-rounded fixed point
at scale S = 2^1280.

ASSUMED CONVENTIONS. The JSON files do not contain these, so they are stated here.
If the certificate was built with other conventions, the run FAILS; it never
certifies a different claim silently.
  d_m      = D_int[m] / 10^Q_exp,   c = c_num / c_den > 0
  P(s)     = sum_{m=0..N} d_m L_m^{(-1/2)}(s)
  P~(s)    = sum_{m=0..N} (-1)^m d_m L_m^{(-1/2)}(s)
  G(x)     = P(2 c x^2) exp(-c x^2)
  G^(t)    = int G(x) e^{-2 pi i x t} dx = sqrt(pi/c) P~(2 pi^2 t^2 / c) exp(-pi^2 t^2 / c)
             (Hermite-function eigen-relation), so |t| = 1  <->  s_1 = 2 pi^2 / c
  g(u)     = P(u^2) e^{-u^2/2},  g~(v) = P~(v^2) e^{-v^2/2}
  ||G||_1  = sqrt(2/c) * int_0^oo |g(u)| du
  4 int_{|t|>1} (G^)_+ = (4 / sqrt(pi/2)) * int_{v_1}^oo (g~)_+ dv,   v_1 = pi sqrt(2/c)
  J(G)     = ( G(0) - 4 int_{|t|>1} (G^(t))_+ dt ) / ||G||_1,   G(0) = P(0)
  F(u)     = C_0 sqrt(pi/2) erf(u/sqrt2) + u e^{-u^2/2} sum_{k<N} e_k L_k^{(1/2)}(u^2)
           = e^{-u^2/2} [ C_0 sum_{k>=0} u^{2k+1}/(2k+1)!!  +  u sum_k e_k L_k^{(1/2)}(u^2) ]
  Here F' = g. The erf series has positive terms only, so there is no cancellation for any u.
  F(oo) = C_0 sqrt(pi/2).

Smith-Gershgorin centres are the JSON roots rounded to the dyadic grid 2^-1280.
Any distinct centres are valid for Smith's theorem. Monomial (integer) forms of the
Laguerre polynomials are built ONLY for the exact identity check. Every evaluation
uses the three-term recurrence.
"""
import ast
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

SB = 1280
S = 1 << SB
ALLOWED_IMPORTS = frozenset(("ast", "fractions", "hashlib", "json", "pathlib", "sys", "time"))
TARGET = Fraction(85105111965443898551851917317796632, 10 ** 35)
CERT_NAME = "cert_c97a_deg320.json"
ROOTS_NAME = "roots_c97a_deg320.json"


class VerifyFail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise VerifyFail(msg)


# ----------------------------------------------------------------- integer helpers
def cdiv(a, b):
    return -((-a) // b)


def cshr(a, n):
    return -((-a) >> n)


def round_div(a, b):
    return (2 * a + b) // (2 * b)


def isqrt(n):
    need(n >= 0, "isqrt of a negative number")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    r = isqrt(n)
    return r if r * r == n else r + 1


def igcd(a, b):
    a = abs(a)
    b = abs(b)
    if a == 0:
        return b
    if b == 0:
        return a
    return b // Fraction(a, b).denominator


def ilcm(a, b):
    return (a // igcd(a, b)) * b


def factorial(n):
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def dec(num, den, digits, up=False):
    if den < 0:
        num, den = -num, -den
    scale = 10 ** digits
    q = cdiv(num * scale, den) if up else (num * scale) // den
    sgn = "-" if q < 0 else ""
    ip, fp = divmod(abs(q), scale)
    return f"{sgn}{ip}.{str(fp).zfill(digits)}"


def decf(fr, digits, up=False):
    return dec(fr.numerator, fr.denominator, digits, up)


def decs(x, digits, up=False):
    return dec(x, S, digits, up)


# ----------------------------------------------------------------- self audit
def audit_source(src):
    bad = []
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bad.append(f"assert statement (line {node.lineno})")
        elif isinstance(node, ast.Div):
            bad.append("true-division operator")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append(f"float/complex literal (line {node.lineno})")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id in ("float", "complex"):
            bad.append(f"{node.func.id}() call (line {node.lineno})")
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] not in ALLOWED_IMPORTS:
                    bad.append(f"banned import {al.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if node.level or root not in ALLOWED_IMPORTS:
                bad.append(f"banned import from {node.module}")
    return bad


# ----------------------------------------------------------------- JSON parsing
def _nofloat(s):
    raise VerifyFail(f"non-integer number {s!r} in JSON input")


def to_int(x, what):
    if isinstance(x, bool):
        raise VerifyFail(f"{what}: boolean where integer expected")
    if isinstance(x, int):
        return x
    if isinstance(x, str):
        t = x.strip()
        need(len(t) > 0 and t.lstrip("+-").isdigit(), f"{what}: not an integer string")
        return int(t)
    raise VerifyFail(f"{what}: expected an integer")


def to_dyadic(pairs, mid, label):
    need(isinstance(pairs, list), f"{label}: root list expected")
    p10 = 10 ** mid
    out = []
    for idx, z in enumerate(pairs):
        need(isinstance(z, list) and len(z) == 2, f"{label}[{idx}]: [re, im] expected")
        re_ = to_int(z[0], f"{label}[{idx}].re")
        im_ = to_int(z[1], f"{label}[{idx}].im")
        out.append((round_div(re_ * S, p10), round_div(im_ * S, p10)))
    return out


# ----------------------------------------------------------------- Laguerre recurrences
# Doubled form:  2(m+1) L_{m+1} = (4m + A - 2s) L_m - (2m + A - 2) L_{m-1},  L_0 = 1, L_1 = A/2 - s
# A = 2 + 2*alpha :  A = 1  ->  alpha = -1/2 ,   A = 3  ->  alpha = +1/2
def lag_eval_real(A, coefs, sm, sr):
    """Ball for S * sum coefs[k] L_k^{alpha}(s), s in [(sm - sr), (sm + sr)] / S.
    Returns (mid, rad) with |true - mid| <= rad."""
    n = len(coefs) - 1
    acc_m = coefs[0] * S
    acc_r = 0
    if n == 0:
        return acc_m, acc_r
    pm, pr = S, 0
    cm = ((A * S) >> 1) - sm
    cr = sr
    acc_m += coefs[1] * cm
    acc_r += abs(coefs[1]) * cr
    sr2 = 2 * sr
    for m in range(1, n):
        c = (4 * m + A) * S - 2 * sm
        tm = (c * cm) >> SB
        if sr2:
            tr = ((abs(c) * cr + sr2 * (abs(cm) + cr)) >> SB) + 2
        else:
            tr = ((abs(c) * cr) >> SB) + 2
        k2 = 2 * m + A - 2
        tm -= k2 * pm
        tr += k2 * pr
        d = 2 * m + 2
        nm = tm // d
        nr = -((-tr) // d) + 1
        pm, pr, cm, cr = cm, cr, nm, nr
        co = coefs[m + 1]
        if co:
            acc_m += co * nm
            acc_r += abs(co) * nr
    return acc_m, acc_r


def lag_eval_complex(A, coefs, zr, zi):
    """Complex ball for S * sum coefs[k] L_k^{alpha}(z), z = (zr + i zi) / S exact.
    Returns (re, im, rad) with |true - (re + i im)| <= rad."""
    n = len(coefs) - 1
    acc_re = coefs[0] * S
    acc_im = 0
    acc_r = 0
    if n == 0:
        return acc_re, acc_im, acc_r
    pre, pim, pr = S, 0, 0
    cre, cim, cr = ((A * S) >> 1) - zr, -zi, 0
    acc_re += coefs[1] * cre
    acc_im += coefs[1] * cim
    ci = -2 * zi
    aci = abs(ci)
    for m in range(1, n):
        c = (4 * m + A) * S - 2 * zr
        tre = (c * cre - ci * cim) >> SB
        tim = (c * cim + ci * cre) >> SB
        ac = abs(c)
        cab = (ac + (aci >> 1) + 1) if ac >= aci else (aci + (ac >> 1) + 1)
        tr = ((cab * cr) >> SB) + 3
        k2 = 2 * m + A - 2
        tre -= k2 * pre
        tim -= k2 * pim
        tr += k2 * pr
        d = 2 * m + 2
        nre = tre // d
        nim = tim // d
        nr = -((-tr) // d) + 2
        pre, pim, pr, cre, cim, cr = cre, cim, cr, nre, nim, nr
        co = coefs[m + 1]
        if co:
            acc_re += co * nre
            acc_im += co * nim
            acc_r += abs(co) * nr
    return acc_re, acc_im, acc_r


def laguerre_at_zero(coefs):
    """Exact sum coefs[m] L_m^{(-1/2)}(0) via the recurrence in Fractions."""
    n = len(coefs) - 1
    L0 = Fraction(1)
    tot = coefs[0] * L0
    if n == 0:
        return tot
    L1 = Fraction(1, 2)
    tot += coefs[1] * L1
    for m in range(1, n):
        L2 = (Fraction(4 * m + 1, 2) * L1 - Fraction(2 * m - 1, 2) * L0) * Fraction(1, m + 1)
        tot += coefs[m + 1] * L2
        L0, L1 = L1, L2
    return tot


def check_positive_at_zero(coefs, p10, label):
    v = laguerre_at_zero(coefs)
    need(v > 0, f"{label}: value at s = 0 is not > 0")
    return v * Fraction(1, p10)


# ----------------------------------------------------------------- exact antiderivative
def antiderivative(a):
    N = len(a) - 1
    e = [Fraction(0)] * N
    e[N - 1] = Fraction(a[N], N)
    for m in range(N - 1, 0, -1):
        e[m - 1] = (a[m] - Fraction(2 * m + 1, 2) * e[m]) * Fraction(1, m)
    C0 = a[0] - Fraction(1, 2) * e[0]
    return C0, e


def check_ode(a, C0, e, label):
    """F' = g  <=>  these N+1 coefficient identities (together with the lemma)."""
    N = len(a) - 1
    need(len(e) == N, f"{label}: wrong number of antiderivative coefficients")
    need(C0 + Fraction(1, 2) * e[0] == a[0], f"{label}: ODE identity m=0 fails")
    for m in range(1, N):
        need(Fraction(2 * m + 1, 2) * e[m] + m * e[m - 1] == a[m],
             f"{label}: ODE identity m={m} fails")
    need(N * e[N - 1] == a[N], f"{label}: ODE identity m={N} fails")
    return N + 1


def poly_step(cur, prev, m, A):
    # B_{m+1} = (4m + A - 2s) B_m - 2m(2m + A - 2) B_{m-1},  B_k = 2^k k! L_k^{alpha}
    k2 = 2 * m * (2 * m + A - 2)
    c0 = 4 * m + A
    deg = len(cur)
    new = [0] * (deg + 1)
    lp = len(prev) if prev is not None else 0
    for i in range(deg + 1):
        v = c0 * cur[i] if i < deg else 0
        if i >= 1:
            v -= 2 * cur[i - 1]
        if k2 and i < lp:
            v -= k2 * prev[i]
        new[i] = v
    return new


def lemma_check(n, Aa=3, Ab=1):
    """Exact integer check, k = 0..n-1, of
       d/du[u L_k^{(1/2)}(u^2) e^{-u^2/2}] = [(k+1/2) L_k^{(-1/2)} + (k+1) L_{k+1}^{(-1/2)}](u^2) e^{-u^2/2}
       i.e. 2(a_{k,i} + 2i a_{k,i} - a_{k,i-1}) == (2k+1) b_{k,i} + b_{k+1,i}."""
    a_prev, a_cur = None, [1]
    b_prev, b_cur = [1], poly_step([1], None, 0, Ab)
    for k in range(n):
        for i in range(k + 2):
            aki = a_cur[i] if i <= k else 0
            akm = a_cur[i - 1] if i >= 1 else 0
            lhs = 2 * ((1 + 2 * i) * aki - akm)
            bki = b_prev[i] if i <= k else 0
            rhs = (2 * k + 1) * bki + b_cur[i]
            need(lhs == rhs, f"derivative lemma fails at k={k}, coefficient s^{i}")
        if k + 1 < n:
            a_prev, a_cur = a_cur, poly_step(a_cur, a_prev, k, Aa)
            b_prev, b_cur = b_cur, poly_step(b_cur, b_prev, k + 1, Ab)
    return n


def integerize(e):
    Ec = 1
    for x in e:
        Ec = ilcm(Ec, x.denominator)
    return [x.numerator * (Ec // x.denominator) for x in e], Ec


# ----------------------------------------------------------------- Smith-Gershgorin
def smith_certify(coefs, centers, N, NF, label):
    need(len(centers) == N, f"{label}: expected exactly N={N} root centres, got {len(centers)}")
    DN = coefs[N]
    need(DN != 0, f"{label}: leading coefficient is zero")
    xs = [z[0] for z in centers]
    ys = [z[1] for z in centers]
    num_const = N * N * NF * NF
    den_const = DN * DN
    two_sb_n = 2 * SB * (N - 1)
    rho = [0] * N
    for i in range(N):
        zr = xs[i]
        zi = ys[i]
        M = 1
        E = 0
        mind = -1
        for j in range(N):
            if j == i:
                continue
            dr = zr - xs[j]
            di = zi - ys[j]
            d2 = dr * dr + di * di
            if d2 == 0:
                raise VerifyFail(f"{label}: duplicate centres {i} and {j}")
            if mind < 0 or d2 < mind:
                mind = d2
            M *= d2
            bl = M.bit_length()
            if bl > 1600:
                sh = bl - 1400
                M >>= sh
                E += sh
        if zi == 0:
            am, ar = lag_eval_real(1, coefs, zr, 0)
            a = abs(am) + ar
        else:
            vr, vi, ar = lag_eval_complex(1, coefs, zr, zi)
            a = isqrt(vr * vr + vi * vi) + 1 + ar
        T = two_sb_n - E
        num = num_const * a * a
        den = den_const * M
        if T >= 0:
            num <<= T
        else:
            den <<= -T
        r = isqrt_ceil(cdiv(num, den))
        if N > 1:
            need(r * r < mind, f"{label}: disk {i} reaches its nearest neighbouring centre")
        if zi == 0:
            need(abs(zr) > r, f"{label}: real disk {i} is not bounded away from 0")
        else:
            need(abs(zi) > r, f"{label}: non-real disk {i} touches the real axis")
        rho[i] = r
    for i in range(N):
        xi = xs[i]
        yi = ys[i]
        ri = rho[i]
        for j in range(i + 1, N):
            dr = xi - xs[j]
            di = yi - ys[j]
            sr = ri + rho[j]
            if dr * dr + di * di <= sr * sr:
                raise VerifyFail(f"{label}: disks {i} and {j} are not strictly disjoint")
    return rho


def classify(centers, rho):
    pos, neg, up, down = [], 0, 0, 0
    for (zr, zi), r in zip(centers, rho):
        if zi == 0:
            if zr > r:
                pos.append((zr, r))
            else:
                neg += 1
        elif zi > 0:
            up += 1
        else:
            down += 1
    pos.sort()
    return pos, neg, up, down


# ----------------------------------------------------------------- constants
def arctan_inv(x, W):
    p = (1 << W) // x
    x2 = x * x
    s = 0
    k = 0
    while p:
        t = p // (2 * k + 1)
        if k & 1:
            s -= t
        else:
            s += t
        p //= x2
        k += 1
    e = 2 * k + 2
    return s - e, s + e


def pi_interval():
    G = 32
    W = SB + G
    a5l, a5h = arctan_inv(5, W)
    a2l, a2h = arctan_inv(239, W)
    lo = 16 * a5l - 4 * a2h
    hi = 16 * a5h - 4 * a2l
    return lo >> G, cshr(hi, G)


def exp_half(U2):
    """[lo, hi] for S * exp(U2 / (2 S^2)); positive Taylor + squaring, monotone rounding."""
    G = 64
    W = SB + G
    j = U2.bit_length() - 2 * SB
    if j < 0:
        j = 0
    sh = SB + 1 + j - G
    y_lo = U2 >> sh
    y_hi = cshr(U2, sh)
    one = 1 << W
    t_lo = t_hi = one
    s_lo = s_hi = one
    n = 0
    while True:
        n += 1
        t_lo = ((t_lo * y_lo) >> W) // n
        t_hi = cdiv(cshr(t_hi * y_hi, W), n)
        s_lo += t_lo
        s_hi += t_hi
        if t_hi <= 1:
            s_hi += 1
            break
    for _ in range(j):
        s_lo = (s_lo * s_lo) >> W
        s_hi = cshr(s_hi * s_hi, W)
    return s_lo >> G, cshr(s_hi, G)


def ser_eval(U, U2):
    """[lo, hi] for S * sum_{k>=0} u^{2k+1} / (2k+1)!!, u = U/S (all terms positive)."""
    u2_lo = U2 >> SB
    u2_hi = cshr(U2, SB)
    kmin = cdiv(cdiv(2 * u2_hi, S) - 3, 2)
    if kmin < 0:
        kmin = 0
    t_lo = t_hi = U
    s_lo = s_hi = U
    k = 0
    while True:
        d = 2 * k + 3
        t_lo = ((t_lo * u2_lo) >> SB) // d
        t_hi = cdiv(cshr(t_hi * u2_hi, SB), d)
        s_lo += t_lo
        s_hi += t_hi
        k += 1
        if k >= kmin and t_hi <= 1:
            s_hi += 1
            break
    return s_lo, s_hi


def frac_times(fr, lo, hi):
    n, d = fr.numerator, fr.denominator
    if n >= 0:
        return (n * lo) // d, cdiv(n * hi, d)
    return (n * hi) // d, cdiv(n * lo, d)


def F_eval(U, C0, Eint, Ecom_tot):
    """[lo, hi] for S * F(U/S)."""
    U2 = U * U
    sm = U2 >> SB
    pm, pr = lag_eval_real(3, Eint, sm, 1)
    Dd = Ecom_tot << SB
    p_lo = (U * (pm - pr)) // Dd
    p_hi = cdiv(U * (pm + pr), Dd)
    ser_lo, ser_hi = ser_eval(U, U2)
    c_lo, c_hi = frac_times(C0, ser_lo, ser_hi)
    num_lo = c_lo + p_lo
    num_hi = c_hi + p_hi
    E_lo, E_hi = exp_half(U2)
    f_lo = (num_lo << SB) // (E_hi if num_lo >= 0 else E_lo)
    f_hi = cdiv(num_hi << SB, E_lo if num_hi >= 0 else E_hi)
    return f_lo, f_hi


def gap_eps(coefs, p10, s_c, s_r, du, u_lo=0):
    """Upper bound (units 1/S) for du * exp(-u_lo^2/2) * sup_{|s - s_c| <= s_r} |P(s)|."""
    pm, pr = lag_eval_real(1, coefs, s_c, s_r)
    if u_lo > 0:
        E_lo, _ = exp_half(u_lo * u_lo)
        return cdiv(du * (abs(pm) + pr), p10 * E_lo)
    return cdiv(du * (abs(pm) + pr), p10 << SB)


def root_gap(coefs, p10, zr, r):
    U = isqrt(zr << SB)
    need(U > 0, "positive root too close to 0 for breakpoint")
    ds = cdiv((zr << SB) - U * U, S) + r
    du = cdiv(ds << SB, U)
    u_lo = U - du if U > du else 0
    return U, gap_eps(coefs, p10, zr, ds, du, u_lo)


def v1_gap(coefs, p10, v_lo, v_hi):
    s_lo = (v_lo * v_lo) >> SB
    s_hi = cshr(v_hi * v_hi, SB)
    c = (s_lo + s_hi) >> 1
    rad = s_hi - c + 1
    return gap_eps(coefs, p10, c, rad, v_hi - v_lo + 1, v_lo)


def iv_add(acc, f, coef):
    lo, hi = f
    if coef >= 0:
        acc[0] += coef * lo
        acc[1] += coef * hi
    else:
        acc[0] += coef * hi
        acc[1] += coef * lo


def certify_bound(UB, claimed, label):
    need(UB < claimed, f"{label}: certified 1/J upper bound is not below the claimed bound")


# ----------------------------------------------------------------- main verification
def verify(cert_path, roots_path):
    say = print
    raw_c = cert_path.read_bytes()
    raw_r = roots_path.read_bytes()
    say(f"  cert  : {cert_path.name}  sha256={hashlib.sha256(raw_c).hexdigest()}")
    say(f"  roots : {roots_path.name}  sha256={hashlib.sha256(raw_r).hexdigest()}")
    cert = json.loads(raw_c.decode("utf-8"), parse_float=_nofloat, parse_constant=_nofloat)
    rts = json.loads(raw_r.decode("utf-8"), parse_float=_nofloat, parse_constant=_nofloat)
    need(isinstance(cert, dict) and isinstance(rts, dict), "top-level JSON objects expected")
    for k in ("N", "c_num", "c_den", "Q_exp", "D_int"):
        need(k in cert, f"cert: missing key {k}")
    for k in ("mid_exp10", "P", "P_tilde"):
        need(k in rts, f"roots: missing key {k}")
    N = to_int(cert["N"], "N")
    need(N >= 2, "N must be >= 2")
    c_num = to_int(cert["c_num"], "c_num")
    c_den = to_int(cert["c_den"], "c_den")
    if c_den < 0:
        c_num, c_den = -c_num, -c_den
    need(c_num > 0 and c_den > 0, "c must be positive")
    Q = to_int(cert["Q_exp"], "Q_exp")
    need(Q >= 0, "Q_exp must be >= 0")
    need(isinstance(cert["D_int"], list) and len(cert["D_int"]) == N + 1, "D_int must have N+1 entries")
    D = [to_int(x, f"D_int[{m}]") for m, x in enumerate(cert["D_int"])]
    need(D[N] != 0, "d_N must be nonzero")
    mid = to_int(rts["mid_exp10"], "mid_exp10")
    need(mid >= 0, "mid_exp10 must be >= 0")
    P10 = 10 ** Q
    Dt = [x if (m & 1) == 0 else -x for m, x in enumerate(D)]
    say(f"  N={N}  c={c_num}/{c_den}  Q_exp={Q}  mid_exp10={mid}  scale=2^{SB}")

    # [1] exact antiderivatives, ODE identities, derivative lemma
    say("[1] exact Fraction antiderivatives and ODE identities")
    C0P, eP = antiderivative(D)
    nP = check_ode(D, C0P, eP, "F_g")
    C0T, eT = antiderivative(Dt)
    nT = check_ode(Dt, C0T, eT, "F_gtilde")
    nl = lemma_check(N)
    EintP, EcP = integerize(eP)
    EintT, EcT = integerize(eT)
    EcomP = EcP * P10
    EcomT = EcT * P10
    C0P_true = C0P * Fraction(1, P10)
    C0T_true = C0T * Fraction(1, P10)
    say(f"    F_g'      == g      : {nP}/{N + 1} coefficient identities exact")
    say(f"    F_gtilde' == gtilde : {nT}/{N + 1} coefficient identities exact")
    say(f"    derivative lemma (L^(1/2) -> L^(-1/2)) exact for k = 0..{nl - 1}")
    say(f"    C_0(P)  ~ {decf(C0P_true, 30)}")
    say(f"    C_0(P~) ~ {decf(C0T_true, 30)}")

    # [2] values at 0 and Smith-Gershgorin root certification
    say("[2] exact signs at 0 and Smith-Gershgorin certification of all roots")
    G0 = check_positive_at_zero(D, P10, "P")
    Gt0 = check_positive_at_zero(Dt, P10, "P_tilde")
    say(f"    P(0)  = G(0) > 0 exactly  (~ {decf(G0, 40)})")
    say(f"    P~(0) > 0 exactly         (~ {decf(Gt0, 40)})")
    sgnP = "-" if (N & 1) else "+"
    say(f"    lead coeff c_N(P) = {sgnP}d_N/N!,  c_N(P~) = +d_N/N!,  sign(d_N) = {'+' if D[N] > 0 else '-'}")
    NF = factorial(N)
    cP = to_dyadic(rts["P"], mid, "P")
    cT = to_dyadic(rts["P_tilde"], mid, "P_tilde")
    rhoP = smith_certify(D, cP, N, NF, "P")
    posP, negP, upP, downP = classify(cP, rhoP)
    need(upP == downP, "P: non-real disks do not pair up")
    say(f"    P : {N} strictly disjoint disks; real>0: {len(posP)}, real<0: {negP}, "
        f"non-real: {upP + downP}; max radius < 2^{max(rhoP).bit_length() - SB}")
    rhoT = smith_certify(Dt, cT, N, NF, "P_tilde")
    posT, negT, upT, downT = classify(cT, rhoT)
    need(upT == downT, "P_tilde: non-real disks do not pair up")
    say(f"    P~: {N} strictly disjoint disks; real>0: {len(posT)}, real<0: {negT}, "
        f"non-real: {upT + downT}; max radius < 2^{max(rhoT).bit_length() - SB}")

    # [3] constants
    say("[3] rigorous constants")
    pi_lo, pi_hi = pi_interval()
    need(pi_lo * 100000 > 314159 * S and pi_hi * 100000 < 314160 * S, "pi enclosure sanity")
    q_lo = isqrt((2 * c_den << (2 * SB)) // c_num)
    q_hi = isqrt_ceil(cdiv(2 * c_den << (2 * SB), c_num))
    sp_lo = isqrt((pi_lo << SB) >> 1)
    sp_hi = isqrt_ceil(cdiv(pi_hi << SB, 2))
    s1_lo = (2 * pi_lo * pi_lo * c_den) // (c_num << SB)
    s1_hi = cdiv(2 * pi_hi * pi_hi * c_den, c_num << SB)
    v1_lo = (pi_lo * q_lo) >> SB
    v1_hi = cshr(pi_hi * q_hi, SB)
    say(f"    pi          in [{decs(pi_lo, 40)}, {decs(pi_hi, 40, True)}]")
    say(f"    sqrt(2/c)   in [{decs(q_lo, 40)}, {decs(q_hi, 40, True)}]")
    say(f"    sqrt(pi/2)  in [{decs(sp_lo, 40)}, {decs(sp_hi, 40, True)}]")
    say(f"    s_1=2pi^2/c in [{decs(s1_lo, 40)}, {decs(s1_hi, 40, True)}]")
    below, above = 0, []
    for zr, r in posT:
        if zr + r < s1_lo:
            below += 1
        elif zr - r > s1_hi:
            above.append((zr, r))
        else:
            raise VerifyFail("P_tilde: a real root disk is not strictly separated from s_1")
    sigma0 = 1 if (below & 1) == 0 else -1
    sc = (s1_lo + s1_hi) >> 1
    pm, pr = lag_eval_real(1, Dt, sc, s1_hi - sc + 1)
    direct = "inconclusive"
    if abs(pm) > pr:
        dsg = 1 if pm > 0 else -1
        need(dsg == sigma0, "P_tilde(s_1): direct sign contradicts certified root count")
        direct = "agrees"
    say(f"    P~ roots in (0, s_1): {below}  =>  sign P~(s_1) = {'+' if sigma0 > 0 else '-'} "
        f"(direct ball evaluation {direct}); roots above s_1: {len(above)}")

    # [4] integrals and J
    say("[4] ||G||_1, 4*int_{|t|>1}(G^)_+, J(G), 1/J(G)")
    acc = [0, 0]
    eps = 0
    for k, (zr, r) in enumerate(posP, 1):
        U, e = root_gap(D, P10, zr, r)
        iv_add(acc, F_eval(U, C0P_true, EintP, EcomP), 2 if (k & 1) else -2)
        eps += e
    finfP = frac_times(C0P_true, sp_lo, sp_hi)
    iv_add(acc, finfP, 1 if (len(posP) & 1) == 0 else -1)
    A_lo = acc[0] - 2 * eps
    A_hi = acc[1] + 2 * eps
    need(A_lo > 0, "int |g| enclosure not positive")
    N1_lo = (q_lo * A_lo) >> SB
    N1_hi = cshr(q_hi * A_hi, SB)

    Fv = [F_eval(v1_lo, C0T_true, EintT, EcomT)]
    eps2 = v1_gap(Dt, P10, v1_lo, v1_hi)
    for zr, r in above:
        U, e = root_gap(Dt, P10, zr, r)
        need(U > v1_hi, "P_tilde breakpoint ordering")
        Fv.append(F_eval(U, C0T_true, EintT, EcomT))
        eps2 += e
    finfT = frac_times(C0T_true, sp_lo, sp_hi)
    K2 = len(above)
    acc2 = [0, 0]
    for k in range(K2 + 1):
        sig = sigma0 if (k & 1) == 0 else -sigma0
        if sig > 0:
            iv_add(acc2, Fv[k + 1] if k < K2 else finfT, 1)
            iv_add(acc2, Fv[k], -1)
    I_lo = acc2[0] - 2 * eps2
    if I_lo < 0:
        I_lo = 0
    I_hi = acc2[1] + 2 * eps2
    need(I_hi >= 0, "positive-part integral enclosure is negative")
    Pen_lo = (4 * I_lo << SB) // sp_hi
    Pen_hi = cdiv(4 * I_hi << SB, sp_lo)
    say(f"    ||G||_1               in [{decs(N1_lo, 40)}, {decs(N1_hi, 40, True)}]")
    say(f"    4 int_|t|>1 (G^)_+    in [{decs(Pen_lo, 40)}, {decs(Pen_hi, 40, True)}]")
    g0n, g0d = G0.numerator, G0.denominator
    den_hi = g0n * S - Pen_hi * g0d
    den_lo = g0n * S - Pen_lo * g0d
    need(den_hi > 0, "G(0) - 4 int_{|t|>1}(G^)_+ is not certified positive")
    UB = Fraction(N1_hi * g0d, den_hi)
    LB = Fraction(N1_lo * g0d, den_lo)
    J_lo = Fraction(UB.denominator, UB.numerator)
    J_hi = Fraction(LB.denominator, LB.numerator)
    say(f"    J(G)                  in [{decf(J_lo, 40)}, {decf(J_hi, 40, True)}]")
    say(f"    1/J(G)                in [{decf(LB, 40)}, {decf(UB, 40, True)}]")
    UB35 = cdiv(UB.numerator * 10 ** 35, UB.denominator)
    certify_bound(UB, TARGET, "main")
    say(f"    CERTIFIED: 1/J(G) < {decf(TARGET, 35)}  (claimed)")
    say(f"    tightest certified 35-digit upper bound: 1/J(G) <= {dec(UB35, 10 ** 35, 35)}")
    return {"N": N, "D": D, "Dt": Dt, "NF": NF, "cP": cP, "cT": cT, "P10": P10,
            "eP": eP, "C0P": C0P, "UB": UB, "UB35": UB35}


# ----------------------------------------------------------------- negative controls
def negative_controls(ctx):
    N, D, Dt, NF = ctx["N"], ctx["D"], ctx["Dt"], ctx["NF"]
    cP, cT = ctx["cP"], ctx["cT"]
    out = []

    def run(name, fn):
        try:
            fn()
            out.append((name, False, "NOT detected"))
        except VerifyFail as ex:
            out.append((name, True, str(ex)))

    def t1():
        D2 = list(D)
        D2[N] = 2 * D2[N]
        smith_certify(D2, cP, N, NF, "P[d_N doubled]")

    def t2():
        smith_certify(D, cP[:-1], N, NF, "P[root dropped]")

    def t3():
        c = list(cP)
        c[1] = (c[0][0] + 1, c[0][1])
        smith_certify(D, c, N, NF, "P[disks merged]")

    def t4():
        check_positive_at_zero([-x for x in D], ctx["P10"], "P[sign flipped]")

    def t5():
        e2 = list(ctx["eP"])
        k = 7 if N > 7 else N - 1
        e2[k] = e2[k] + 1
        check_ode(D, ctx["C0P"], e2, "F_g[wrong e_k]")

    def t6():
        certify_bound(ctx["UB"], Fraction(ctx["UB35"] - 1, 10 ** 35), "claimed bound too small")

    def t7():
        for cand, co, nm in ((cP, D, "P"), (cT, Dt, "P_tilde")):
            for idx, z in enumerate(cand):
                if z[1] == 0:
                    c = [(z[0], 1)] + [w for i, w in enumerate(cand) if i != idx]
                    smith_certify(co, c, N, NF, nm + "[real root faked non-real]")
                    return
        c = [(cP[0][0], 0)] + list(cP[1:])
        smith_certify(D, c, N, NF, "P[non-real root forced real]")

    def t8():
        lemma_check(N, 1, 3)

    def t9():
        snippet = ("import math\n" + "x = 3 " + chr(47) + " 2\n" + "y = 2" + chr(46) + "5\n"
                   + "assert x\n" + "z = float(1)\n")
        v = audit_source(snippet)
        need(not v, "audit rejects planted source: " + "; ".join(v))

    def t10():
        smith_certify(Dt, cP, N, NF, "P_tilde[given P's roots]")

    run("perturbed d_m (d_N doubled)", t1)
    run("dropped root", t2)
    run("merged disks", t3)
    run("flipped sign (P(0) < 0)", t4)
    run("wrong ODE coefficient", t5)
    run("claimed bound too small", t6)
    run("real root faked non-real", t7)
    run("corrupted Laguerre lemma", t8)
    run("banned source constructs", t9)
    run("swapped root sets", t10)
    return out


def main():
    t0 = time.perf_counter_ns()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    me = Path(__file__).resolve()
    print("verify_c97a_intiv.py : C_97a = 1 / C^+(4), J(G) = (G(0) - 4 int_{|t|>1}(G^)_+) / ||G||_1")
    print("  conventions: G(x) = P(2c x^2) e^{-c x^2}, G^(t) = int G e^{-2 pi i x t}; see module docstring")
    viol = audit_source(me.read_text(encoding="utf-8"))
    print("[0] self-AST audit: ast.Assert=0 ast.Div=0 float literals=0 float()=0 banned imports=0 : "
          + ("FAIL" if viol else "PASS"))
    if viol:
        for v in viol:
            print("    " + v)
        return 2
    args = sys.argv[1:]
    cert_path = Path(args[0]) if len(args) > 0 else me.parent.joinpath(CERT_NAME)
    roots_path = Path(args[1]) if len(args) > 1 else me.parent.joinpath(ROOTS_NAME)
    try:
        ctx = verify(cert_path, roots_path)
    except VerifyFail as ex:
        print(f"FAIL: {ex}")
        return 1
    except OSError as ex:
        print(f"FAIL: cannot read input: {ex}")
        return 1
    print("[5] planted-error negative controls (each must be rejected)")
    res = negative_controls(ctx)
    caught = 0
    for name, ok, msg in res:
        caught += 1 if ok else 0
        print(f"    [{'caught' if ok else 'MISSED'}] {name}: {msg}")
    print(f"    {caught}/{len(res)} negative controls rejected")
    ms = (time.perf_counter_ns() - t0) // 1000000
    verdict = "PASS" if caught == len(res) else "FAIL"
    print(json.dumps({"verdict": verdict, "claimed_upper_bound": decf(TARGET, 35),
                      "certified_upper_bound_35": dec(ctx["UB35"], 10 ** 35, 35),
                      "negative_controls": f"{caught}/{len(res)}", "elapsed_ms": ms}))
    print(f"VERDICT: {verdict}  (elapsed {ms} ms)")
    return 0 if verdict == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
