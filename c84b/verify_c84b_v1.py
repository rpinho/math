#!/usr/bin/env python3
"""verify_c84b_v1.py - standalone verifier for the Wave 38 C_84b witness
(SDP2026c + Legendre-perturbed convex product shell).

Pure Python 3 stdlib (sys, json, ast, fractions, collections). No floats, no true
division, no asserts, no math imports. Run:
    python3 -B -O -I -S verify_c84b_v1.py [witness_c84b.json]
Reals are enclosed in outward-rounded fixed-point intervals (ints scaled by 2^128).
Z(G) and N_rem are exact Beta-moment sums times B(alpha, beta), plus a rigorous
Taylor remainder for exp(-2cs psi). The 2-D stages use adaptive boxes with a
mean-value (interval gradient) lower bound.
"""
import sys
import json
import ast
from fractions import Fraction as F
from collections import deque

P = 128
ONE = 1 << P
IONE = (ONE, ONE)
ZERO = (0, 0)
BOX_CAP = 250000


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------- fixed-point interval arithmetic ----------------
def iv(q):
    q = F(q)
    n, d = q.numerator, q.denominator
    return ((n << P) // d, -((-n << P) // d))


def up(x):
    return -((-x) >> P)


def add(a, b): return (a[0] + b[0], a[1] + b[1])
def sub(a, b): return (a[0] - b[1], a[1] - b[0])
def neg(a): return (-a[1], -a[0])
def mul2(a): return (2 * a[0], 2 * a[1])
def mag(a): return max(-a[0], a[1])
def widen(a, e): return (a[0] - e, a[1] + e)
def divi(a, k): return (a[0] // k, -((-a[1]) // k))


def mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p) >> P, up(max(p)))


def sq(a):
    if a[0] >= 0:
        return mul(a, a)
    if a[1] <= 0:
        return mul(neg(a), neg(a))
    m = max(-a[0], a[1])
    return (0, up(m * m))


def inv(a):
    if a[0] > 0:
        return ((ONE * ONE) // a[1], -((-ONE * ONE) // a[0]))
    if a[1] < 0:
        return neg(inv(neg(a)))
    raise Reject('interval inverse of an interval containing 0')


def dv(a, b): return mul(a, inv(b))


def exp_pt(t):
    if t < -90 * ONE:                       # e^-90 < 2^-128
        return (0, 1)
    need(t < 3000 * ONE, 'exp argument too large')
    m = max(0, abs(t).bit_length() - P + 4)  # |r| <= 1/16
    r = (t >> m, -((-t) >> m))
    s = IONE
    for k in range(20, 0, -1):
        s = add(IONE, divi(mul(r, s), k))
    s = widen(s, 1)                          # Taylor tail < 2^-149
    for _ in range(m):
        s = mul(s, s)
    return s


def exp_iv(a):
    return (exp_pt(a[0])[0], exp_pt(a[1])[1])


def atanh_sum(z, K):
    z2, s, pw = sq(z), ZERO, z
    for k in range(K + 1):
        s = add(s, divi(pw, 2 * k + 1))
        pw = mul(pw, z2)
    e = mag(pw)                              # tail <= |z|^(2K+3) * 9/8
    return widen(s, e + (e >> 3) + 2)


LN2 = mul2(atanh_sum(iv(F(1, 3)), 90))


def log_pt(t):
    need(t > 0, 'log of a non-positive number')
    e = t.bit_length() - 1 - P
    if t.bit_length() >= 2 and (t >> (t.bit_length() - 2)) == 3:
        e += 1                               # w in [0.75, 1.5)
    w = (t >> e, -((-t) >> e)) if e >= 0 else (t << -e, t << -e)
    s = mul2(atanh_sum(dv(sub(w, IONE), add(w, IONE)), 30))
    k = (e * LN2[0], e * LN2[1]) if e >= 0 else (e * LN2[1], e * LN2[0])
    return add(s, k)


def log_iv(a):
    need(a[0] > 0, 'log of an interval not bounded away from 0')
    return (log_pt(a[0])[0], log_pt(a[1])[1])


def atan_inv(n, K):
    x2, pw, s = F(1, n * n), F(1, n), F(0)
    for k in range(K):
        s += pw * F((-1) ** k, 2 * k + 1)
        pw *= x2
    return s, pw * F(1, 2 * K + 1)


def make_pi():                               # Machin, alternating error bounds
    s5, e5 = atan_inv(5, 60)
    s2, e2 = atan_inv(239, 20)
    m, e = 16 * s5 - 4 * s2, 16 * e5 + 4 * e2
    return (iv(m - e)[0], iv(m + e)[1])


PI = make_pi()
HALF_LN_2PI = divi(log_iv(mul2(PI)), 2)
BERN = [F(1, 6), F(-1, 30), F(1, 42), F(-1, 30), F(5, 66), F(-691, 2730), F(7, 6),
        F(-3617, 510), F(43867, 798), F(-174611, 330), F(854513, 138),
        F(-236364091, 2730)]


def lgamma(x):
    """Enclosure of log Gamma(x), x > 0 rational: shift by 40 + Stirling (11 terms)."""
    x = F(x)
    need(x > 0, 'lgamma domain')
    z, prod, ser = x + 40, F(1), -(x + 40)
    for i in range(40):
        prod *= x + i
    for k in range(1, 12):
        ser += BERN[k - 1] * F(1, 2 * k * (2 * k - 1) * z ** (2 * k - 1))
    err = abs(BERN[11]) * F(1, 24 * 23 * z ** 23)
    r = add(add(mul(iv(z - F(1, 2)), log_iv(iv(z))), iv(ser)), HALF_LN_2PI)
    return sub(widen(r, iv(err)[1]), log_iv(iv(prod)))


def digamma(x):
    """Enclosure of digamma(x) = Gamma'(x)/Gamma(x), x > 0 rational: shift by 40 + Stirling (11 terms)."""
    x = F(x)
    need(x > 0, 'digamma domain')
    z, hsum, ser = x + 40, F(0), -F(1, 2 * (x + 40))
    for i in range(40):
        hsum += F(1, x + i)
    for k in range(1, 12):
        ser -= BERN[k - 1] * F(1, 2 * k * z ** (2 * k))
    err = abs(BERN[11]) * F(1, 24 * z ** 24)
    r = add(log_iv(iv(z)), iv(ser))
    return sub(widen(r, iv(err)[1]), iv(hsum))


# ---------------- exact rational polynomials (low -> high) ----------------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pscale(p, c): return [c * x for x in p]
def pder(p): return [k * p[k] for k in range(1, len(p))]


def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                r[i + j] += x * y
    return r


def peval(p, x):
    r = F(0)
    for cf in reversed(p):
        r = r * x + cf
    return r


def legendre(n):
    Ps = [[F(1)], [F(0), F(1)]]
    for j in range(2, n + 1):
        Ps.append(pscale(padd(pscale([F(0)] + Ps[j - 1], 2 * j - 1),
                              pscale(Ps[j - 2], 1 - j)), F(1, j)))
    return Ps


def to_L(py):                                # substitute y = 2L - 1
    r = [F(0)]
    for cf in reversed(py):
        r = padd(pmul(r, [F(-1), F(2)]), [cf])
    return r


def basis_combo(coefs, Ps):                  # sum_j c_j (P_j - [j even])
    r = [F(0)]
    for j, cj in enumerate(coefs, 1):
        r = padd(r, pscale(padd(Ps[j], [F(-1)] if j % 2 == 0 else []), cj))
    return r


def prem(a, b):
    a, b = trim(a), trim(b)
    while len(a) >= len(b):
        c, k = F(a[-1], b[-1]), len(a) - len(b)
        for i in range(len(b)):
            a[i + k] -= c * b[i]
        a = trim(a)
    return a


def sturm_count(p, lo, hi):                  # distinct real roots in (lo, hi]
    seq = [trim(p), trim(pder(p))]
    while seq[-1]:
        r = prem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])

    def var(x):
        sg = [v > 0 for v in (peval(q, x) for q in seq) if v != 0]
        return sum(1 for i in range(1, len(sg)) if sg[i] != sg[i - 1])
    return var(lo) - var(hi)


def prange(cf, X):
    """Range of sum cf[k] L^k over interval X: exact-centre Taylor shift."""
    m = (X[0] + X[1]) >> 1
    h, c, n, M = max(X[1] - m, m - X[0]), list(cf), len(cf), (m, m)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            c[j] = add(c[j], mul(M, c[j + 1]))
    e, hk = 0, h
    for k in range(1, n):
        e += up(mag(c[k]) * hk)
        hk = up(hk * h)
    return widen(c[0], e)


def memo(fn):
    tab = {}

    def g(k):
        if k not in tab:
            tab[k] = fn(k)
        return tab[k]
    return g


def dec(v, nd=12, ceil=False):
    scale = 10 ** nd
    q = -((-v * scale) >> P) if ceil else ((v * scale) >> P)
    t = str(abs(q)).rjust(nd + 1, '0')
    return ('-' if q < 0 else '') + t[:-nd] + '.' + t[-nd:]


def ivs(a): return '[%s, %s]' % (dec(a[0], 12, False), dec(a[1], 12, True))


def search(name, root, fev, outside, inside):
    """BFS bisection until every box has a positive mean-value lower bound."""
    q, n = deque([root]), 0
    while q:
        b = q.popleft()
        if outside(b):
            continue
        n += 1
        need(n <= BOX_CAP, name + ': box budget exhausted')
        Fc, lb, e0, e1 = fev(b)
        if lb > 0:
            continue
        if Fc[1] < 0 and inside(b):
            raise Reject('%s: violated at centre of box [%s,%s]x[%s,%s]'
                         % ((name,) + tuple(dec(x, 6) for x in b)))
        a0, a1, b0, b1 = b
        if (e0 >= e1 and a1 - a0 > 1) or b1 - b0 <= 1:
            need(a1 - a0 > 1, name + ': box too small to certify')
            m = (a0 + a1) >> 1
            q.append((a0, m, b0, b1))
            q.append((m, a1, b0, b1))
        else:
            m = (b0 + b1) >> 1
            q.append((a0, a1, b0, m))
            q.append((a0, a1, m, b1))
    return n


# ---------------- witness parsing ----------------
def geti(d, k, pos=False):
    need(k in d, 'missing field ' + k)
    need(type(d[k]) is int, 'field %s must be a JSON integer' % k)
    need(d[k] > 0 or not pos, 'field %s must be positive' % k)
    return d[k]


def getl(d, k, n=None):
    need(k in d and type(d[k]) is list, 'missing list ' + k)
    need(n is None or len(d[k]) == n, 'list %s has the wrong length' % k)
    need(all(type(x) is int for x in d[k]), 'list %s must hold integers' % k)
    return d[k]


def parse(W):
    need(isinstance(W, dict), 'witness must be a JSON object')
    X = W.get('external_sdp2026c')
    need(isinstance(X, dict), 'missing external_sdp2026c object')

    def fr(src, k):
        return F(geti(src, k + '_num'), geti(src, k + '_den', True))
    c, s, a, B = fr(W, 'c'), fr(W, 's'), fr(W, 'a'), fr(W, 'B')
    R = geti(W, 'R_cut', True)
    rn = getl(W, 'rates_num')
    fn = getl(W, 'fees_num', len(rn))
    rd, fd = geti(W, 'rates_den', True), geti(W, 'fees_den', True)
    d = [F(x, geti(W, 'psi_leg_den', True)) for x in getl(W, 'psi_leg_num', 12)]
    p = [F(x, geti(W, 'phi_leg_den', True)) for x in getl(W, 'phi_leg_num', 14)]
    ext = {k: fr(X, k) for k in ('log_rd', 'mark_in', 'mark_out',
                                 'real_places_loss', 'reserve_margin')}
    need(0 < c < 1 and 1 < s < 2 and a > 0 and B > 0,
         'ranges: need 0 < c < 1, 1 < s < 2, a > 0, B > 0')
    need(R >= 8, 'R_cut must be >= 8')
    need(len(rn) >= 1 and all(x > 0 for x in rn) and all(x >= 0 for x in fn),
         'rates must be > 0 and fees >= 0')
    need(ext['real_places_loss'] >= 0 and ext['reserve_margin'] >= 0,
         'real_places_loss and reserve_margin must be >= 0')
    return (c, s, a, B, R, [F(x, rd) for x in rn], [F(x, fd) for x in fn], d, p, ext)


# ---------------- the verifier ----------------
def verify(W, say):
    c, s, a, B, R, rates, fees, d, p, ext = parse(W)
    need(2 - c < F(949471, 500000), 'record: 2 - c = %s is not < 949471/500000' % (2 - c))
    say('[0] schema OK; 2 - c = %s < 949471/500000 (live record 1.898942)' % (2 - c))

    # Stage 1: Q(y) = 1 - sum j(j+1) d_j P_j(y) > 0 on [-1, 1]  (exact Sturm)
    Ps = legendre(14)
    Qy = [F(1)]
    for j, dj in enumerate(d, 1):
        Qy = padd(Qy, pscale(Ps[j], -j * (j + 1) * dj))
    qm, qp = peval(Qy, F(-1)), peval(Qy, F(1))
    nroot = sturm_count(Qy, F(-1), F(1)) if (qm > 0 and qp > 0) else -1
    need(nroot == 0, 'stage 1: Q(y) not certified positive on [-1, 1]')
    say('[1] convexity: Q(-1) > 0, Q(1) > 0, Sturm roots in (-1,1] = 0')

    # Stage 4a / 4b (exact + interval)
    den_t = a * R * R - (s - 1)
    need(den_t > 0, 'stage 4a: a*R_cut^2 - (s - 1) <= 0')
    small = sum((f for f, r in zip(fees, rates) if r <= a), F(0))
    need(small >= F(B, den_t), 'stage 4a: sum_{r_j<=a} f_j = %s < B/denom_tail = %s'
         % (small, F(B, den_t)))
    lg_s = lgamma(s)
    lt = add(log_iv(iv(B)), sub(lg_s, mul(iv(s), log_iv(iv(a)))))
    need(lt[0] > 0, 'stage 4b: tail_ratio = B*Gamma(s)/a^s is not > 1')
    gam = mul(lt, iv(F(1, s)))
    need(gam[0] > 0, 'stage 4b: gamma_tail not > 0')
    say('[4a] denom_tail = %s; small-rate mass %s >= %s' % (den_t, small, F(B, den_t)))
    say('[4b] log tail_ratio in %s; gamma_tail in %s' % (ivs(lt), ivs(gam)))

    # Stage 2: Z(G), N_rem via exact Beta moments; Taylor remainder for exp(w)
    psiL, phiL = to_L(basis_combo(d, Ps)), to_L(basis_combo(p, Ps))
    remL = padd(phiL, pscale(psiL, -1))
    tcs = 2 * c * s
    al, be = tcs - c, c
    need(al > 0, 'stage 2: 2cs - c must be > 0')
    Wb = tcs * sum(abs(x) * (2 if j % 2 == 0 else 1) for j, x in enumerate(d, 1))
    need(Wb < 1, 'stage 2: sup|2cs psi| bound not < 1')
    N, fk, pw = 0, 1, Wb
    while True:
        N += 1
        fk *= N + 1
        pw *= Wb
        eps = F(pw, fk * (1 - Wb))           # |e^w - T_N(w)| <= eps on [0,1]
        if eps <= F(1, 10 ** 30):
            break
        need(N < 200, 'stage 2: Taylor order search failed')
    wL = pscale(psiL, -tcs)
    T, term = [F(1)], [F(1)]
    for n in range(1, N + 1):
        term = pscale(pmul(term, wL), F(1, n))
        T = padd(T, term)
    TR = pmul(T, remL)
    TP = pmul(T, psiL)
    n_mom = max(len(TR), len(TP))
    rk = [F(1)]                              # B(al+k, be) = B(al, be) * rk[k]
    da_s, db_s = [F(0)], [F(0)]              # exact rational shifts for digamma derivatives
    for k in range(n_mom - 1):
        rk.append(rk[-1] * F(al + k, al + be + k))
        da_s.append(da_s[-1] + F(1, al + k) - F(1, al + be + k))
        db_s.append(db_s[-1] - F(1, al + be + k))
    SZ = sum((x * y for x, y in zip(T, rk)), F(0))
    SN = sum((x * y for x, y in zip(TR, rk)), F(0))
    SP = sum((x * y for x, y in zip(TP, rk)), F(0))
    Phi = sum(abs(p[j - 1] - (d[j - 1] if j <= 12 else 0)) * (2 if j % 2 == 0 else 1)
              for j in range(1, 15))
    Psi_b = sum(abs(d[j - 1]) * (2 if j % 2 == 0 else 1) for j in range(1, 13))
    need(SZ > eps, 'stage 2: Z(G) enclosure not positive')
    ZB = (iv(SZ - eps)[0], iv(SZ + eps)[1])
    NB = (iv(SN - eps * Phi)[0], iv(SN + eps * Phi)[1])
    PB = (iv(SP - eps * Psi_b)[0], iv(SP + eps * Psi_b)[1])
    E = dv(NB, ZB)
    Epsi = dv(PB, ZB)
    logZ = add(sub(add(lgamma(al), lgamma(be)), lgamma(al + be)), log_iv(ZB))
    Ctot = F(B, a * (s - 1)) + sum((F(f, r) for f, r in zip(fees, rates)), F(0))
    toll = mul(iv(2 * s), E)
    say('[2] Taylor order N = %d (eps <= 1e-30); log Z(G) in %s' % (N, ivs(logZ)))
    say('    E_G[phi_rem] in %s; toll in %s; C_tot = %s' % (ivs(E), ivs(toll), Ctot))

    # Stage 2b: Gibbs shell moments & widening-lemma width room (d_i' = d_i + max(0,-D)/n)
    base_a = sub(digamma(al), digamma(al + be))
    base_b = sub(digamma(be), digamma(al + be))
    SL_a = sum((t * r * da for t, r, da in zip(T, rk, da_s)), F(0))
    SL_b = sum((t * r * db for t, r, db in zip(T, rk, db_s)), F(0))
    # Under Beta(al, be), E|log L| = -E[log L] = -base_a and E|log(1-L)| = -base_b
    err_a = mul(iv(eps), neg(base_a))[1]
    err_b = mul(iv(eps), neg(base_b))[1]
    ElogL = dv(widen(add(iv(SL_a), mul(iv(SZ), base_a)), err_a), ZB)
    Elog1mL = dv(widen(add(iv(SL_b), mul(iv(SZ), base_b)), err_b), ZB)
    mu = sub(Elog1mL, ElogL)
    E_F = sub(mul(iv(2 * s), sub(Epsi, ElogL)), mu)
    H_ent = add(logZ, mul(iv(c), E_F))
    J_log = add(log_iv(iv(Ctot)), toll)
    height = sub(add(sub(E_F, H_ent), J_log), LN2)
    radius = sub(height, mu)
    ell_lim = sub(mul2(log_iv(iv(F(59749, 1000)))), iv(F(4, 5)))
    room = sub(sub(radius, ell_lim), iv(F(4, 10 ** 8)))
    M0 = F(B, s) + sum(fees, F(0))
    need(room[0] > 0, 'stage 2b: widening-lemma shell-radius room not > 0: %s' % ivs(room))
    need(sub(height, add(ell_lim, iv(F(1, 100))))[0] > 0, 'stage 2b: height <= ell + 0.01')
    need(M0 < Ctot, 'stage 2b: M(0) = %s not < C_tot = %s' % (M0, Ctot))
    credit = B * (F(1, s) - a * a * F(1, s + 2))
    need(credit >= F(1, 4), 'stage 2b: real-place credit %s < 1/4' % credit)
    real_bd = mul(iv(F(2, 10 ** 8)), log_iv(iv(64)))
    need(real_bd[1] < iv(ext['real_places_loss'])[0], 'stage 2b: 2*log(64)/10^8 >= real_places_loss')
    say('[2b] shell moments: E[x] in %s; E[2sG-x] in %s' % (ivs(mu), ivs(E_F)))
    say('     height in %s; radius in %s; widening room in %s > 0' % (ivs(height), ivs(radius), ivs(room)))
    say('     M(0)/C_tot in %s < 1; real credit = %s >= 1/4' % (ivs(iv(F(M0, Ctot))), credit))

    # Stage 3: margin
    t1 = mul(iv(1 - c), sub(iv(ext['log_rd']), log_iv(PI)))
    t2 = mul(iv(c), add(log_iv(iv(Ctot)), toll))
    cst = iv((2 - c) * ext['mark_in'] - ext['mark_out'] - ext['real_places_loss'])
    margin = add(sub(sub(logZ, t1), t2), cst)
    thr = max(F(1, 10 ** 6), ext['reserve_margin'])
    need(margin[0] > iv(thr)[1], 'stage 3: margin in %s, lower end not > %s'
         % (ivs(margin), thr))
    say('[3] margin in %s > %s' % (ivs(margin), thr))

    # shared memoised 1-D pieces
    PHI = [iv(x) for x in phiL]
    PHID = [iv(x) for x in pder(phiL)]

    @memo
    def hpt(x):                              # log(1+x^2) + phi(1/(1+x^2))
        A = add(IONE, sq((x, x)))
        return add(log_iv(A), prange(PHI, inv(A)))

    @memo
    def hd(X):                               # d/dx of hpt over interval X
        L = inv(add(IONE, sq(X)))
        return mul(mul2(mul(X, L)), sub(IONE, mul(L, prange(PHID, L))))

    @memo
    def gpt(t):                              # log(1+t^2) + phi(t^2/(1+t^2))
        A = add(IONE, sq((t, t)))
        return add(log_iv(A), prange(PHI, sub(IONE, inv(A))))

    @memo
    def gd(Tt):                              # d/dt of gpt over interval Tt
        Mt = inv(add(IONE, sq(Tt)))
        return mul(mul2(mul(Tt, Mt)), add(IONE, mul(Mt, prange(PHID, sub(IONE, Mt)))))

    # Stage 5: log M((u+v)^2) + s*(hpt(u) + hpt(v)) > 0 on u+v <= R_cut
    Siv, gs = iv(s), exp_iv(lg_s)
    gs1 = mul(Siv, gs)
    TS = [iv(F(1, s + k)) for k in range(400)]
    TS1 = [iv(F(1, s + 1 + k)) for k in range(400)]
    atoms = [(iv(f), iv(r), iv(f * r)) for f, r in zip(fees, rates)]
    Aiv, Biv, BAiv = iv(a), iv(B), iv(B * a)

    def iser(tab, x):                        # sum (-x)^k/(k!(sv+k)), x <= 25
        acc, pk, k = ZERO, IONE, 0
        while True:
            t = mul(pk, tab[k])
            acc = add(acc, t) if k % 2 == 0 else sub(acc, t)
            k += 1
            pk = divi(mul(pk, x), k)
            if k > 30 and pk[1] < 2:         # alternating, decreasing tail
                return widen(acc, 2)
            need(k < 399, 'stage 5: series did not converge')

    def iasym(sv, g, X):                     # Gamma(sv)x^-sv - tail, tail bracketed
        base = mul(g, exp_iv(neg(mul(iv(sv), log_iv(X)))))
        ex = exp_iv(neg(X))
        return (sub(base, dv(ex, sub(X, iv(sv - 1))))[0], sub(base, dv(ex, X))[1])

    @memo
    def mev(S):                              # (M, M') at z = (S/2^P)^2
        Z = sq((S, S))
        X = mul(Aiv, Z)
        if X[1] <= 25 * ONE:
            i0, i1 = iser(TS, X), iser(TS1, X)
        else:
            i0, i1 = iasym(s, gs, X), iasym(s + 1, gs1, X)
        M, Mp = mul(Biv, i0), neg(mul(BAiv, i1))
        for fj, rj, frj in atoms:
            e = exp_iv(neg(mul(rj, Z)))
            M, Mp = add(M, mul(fj, e)), sub(Mp, mul(frj, e))
        return M, Mp

    def f5(b):
        u0, u1, v0, v1 = b
        uc, vc = (u0 + u1) >> 1, (v0 + v1) >> 1
        Fc = add(log_iv(mev(uc + vc)[0]), mul(Siv, add(hpt(uc), hpt(vc))))
        M0, P0 = mev(u0 + v0)                # M decreasing, M' increasing in z
        M1, P1 = mev(u1 + v1)
        Rr = dv((P0[0], P1[1]), (M1[0], M0[1]))
        Wr = mul(Rr, (2 * (u0 + v0), 2 * (u1 + v1)))
        Du, Dv = add(Wr, mul(Siv, hd((u0, u1)))), add(Wr, mul(Siv, hd((v0, v1))))
        eu = up(mag(Du) * max(u1 - uc, uc - u0))
        ev = up(mag(Dv) * max(v1 - vc, vc - v0))
        return Fc, Fc[0] - eu - ev, eu, ev

    RONE = R * ONE
    n5 = search('stage 5', (0, RONE, 0, RONE), f5,
                lambda b: b[0] > b[3] or b[0] + b[2] > RONE,
                lambda b: ((b[0] + b[1]) >> 1) + ((b[2] + b[3]) >> 1) <= RONE)
    say('[5] compact region certified with %d boxes' % n5)

    # Stage 4c: region u >= R/2 (so v >= u >= R/2)
    phC = prange(PHI, (0, iv(F(4, 4 + R * R))[1]))
    valC = add(add(gam, mul2(phC)), mul2(log_iv(iv(F(R, 4)))))
    need(valC[0] > 0, 'stage 4c: u >= R_cut/2 bound fails: %s' % ivs(valC))

    # region u <= R/2, t = 1/v in [0, 1/(R-u)]
    def f4(b):
        u0, u1, t0, t1 = b
        uc, tc = (u0 + u1) >> 1, (t0 + t1) >> 1
        Fc = sub(add(add(gam, hpt(uc)), gpt(tc)),
                 mul2(log_iv(add(IONE, mul((uc, uc), (tc, tc))))))
        U, Tt = (u0, u1), (t0, t1)
        den = inv(add(IONE, mul(U, Tt)))
        Du, Dt = sub(hd(U), mul2(mul(Tt, den))), sub(gd(Tt), mul2(mul(U, den)))
        eu = up(mag(Du) * max(u1 - uc, uc - u0))
        et = up(mag(Dt) * max(t1 - tc, tc - t0))
        return Fc, Fc[0] - eu - et, eu, et

    n4 = search('stage 4c', (0, iv(F(R, 2))[1], 0, iv(F(2, R))[1]), f4,
                lambda b: b[2] * (RONE - b[1]) > ONE * ONE,
                lambda b: ((b[2] + b[3]) >> 1) * (RONE - ((b[0] + b[1]) >> 1)) <= ONE * ONE)
    say('[4c] tail certified: u >= R/2 bound in %s; %d boxes for u <= R/2' % (ivs(valC), n4))
    return margin


# ---------------- self-audit and negative controls ----------------
ALLOWED = {'sys', 'json', 'ast', 'fractions', 'collections'}
BANNED = {'float', 'complex', 'eval', 'exec', 'compile', '__import__'}


def self_audit():
    with open(__file__) as fh:
        tree = ast.parse(fh.read())
    bad = []
    for nd in ast.walk(tree):
        ln = getattr(nd, 'lineno', 0)
        if isinstance(nd, (ast.BinOp, ast.AugAssign)) and isinstance(nd.op, ast.Div):
            bad.append('true division at line %d' % ln)
        elif isinstance(nd, ast.Assert):
            bad.append('assert at line %d' % ln)
        elif isinstance(nd, ast.Constant) and type(nd.value).__name__ in ('float', 'complex'):
            bad.append('float literal at line %d' % ln)
        elif isinstance(nd, ast.Name) and nd.id in BANNED:
            bad.append('banned name %s at line %d' % (nd.id, ln))
        elif isinstance(nd, ast.Import):
            bad += ['banned import %s' % x.name for x in nd.names
                    if x.name.split('.')[0] not in ALLOWED]
        elif isinstance(nd, ast.ImportFrom) and (nd.module or '').split('.')[0] not in ALLOWED:
            bad.append('banned import %s' % nd.module)
        elif (isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Pow)
              and isinstance(nd.right, ast.UnaryOp) and isinstance(nd.right.op, ast.USub)):
            bad.append('negative power (float risk) at line %d' % ln)
    return bad


def controls(W0):
    def mut(fn):
        w = json.loads(json.dumps(W0))
        fn(w)
        return w

    def setk(k, f):
        return lambda w: w.__setitem__(k, f(w[k]))

    def setx(k, f):
        return lambda w: w['external_sdp2026c'].__setitem__(k, f(w['external_sdp2026c'][k]))

    def seti(k, i, v):
        return lambda w: w[k].__setitem__(i, v)

    def zero_small(w):
        w['fees_num'] = [0 if r * w['a_den'] <= w['a_num'] * w['rates_den'] else f
                         for f, r in zip(w['fees_num'], w['rates_num'])]
    cases = [
        ('record: c lowered so 2 - c exceeds 1.898942', setk('c_num', lambda v: v - 588)),
        ('type smuggle: c_num as a string', setk('c_num', str)),
        ('schema: psi_leg_num truncated to 11', lambda w: w['psi_leg_num'].pop()),
        ('convexity: d_12 = 1 breaks Q > 0', seti('psi_leg_num', 11, 10 ** 6)),
        ('tail ratio: B = 0.2 gives B*Gamma(s)/a^s < 1', setk('B_num', lambda v: 200000)),
        ('tail mass: fees with r_j <= a zeroed', zero_small),
        ('margin: log_rd raised by 10', setx('log_rd_num', lambda v: v + 10 ** 9)),
        ('schema: rates_den = 0', setk('rates_den', lambda v: 0)),
        ('compact: all fees halved', setk('fees_num', lambda v: [x // 2 for x in v])),
        ('shell: phi coefficient p_2 = 2', seti('phi_leg_num', 1, 2 * 10 ** 6)),
    ]
    nrej = 0
    for i, (name, fn) in enumerate(cases, 1):
        try:
            verify(mut(fn), lambda msg: None)
            print('[neg %2d] FAIL (accepted): %s' % (i, name))
        except Reject as e:
            nrej += 1
            print('[neg %2d] rejected: %s -> %s' % (i, name, e))
        except Exception as e:
            print('[neg %2d] ERROR (unexpected %s): %s' % (i, type(e).__name__, name))
    return nrej


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'witness_c84b.json'
    bad = self_audit()
    print('[audit] ' + ('OK: no true division, float literals, float(), asserts '
                        'or banned imports' if not bad else 'FAIL: ' + '; '.join(bad)))
    try:
        with open(path) as fh:
            W = json.load(fh)
    except (OSError, ValueError) as e:
        print('[main] ERROR reading %s: %s' % (path, e))
        return 1
    main_ok = False
    try:
        verify(W, print)
        main_ok = True
        print('[main] ACCEPT: C_84b witness certified (all stages)')
    except Reject as e:
        print('[main] REJECT: %s' % e)
    nrej = controls(W)
    print('[neg] %d/10 planted-error controls rejected' % nrej)
    ok = (not bad) and main_ok and nrej == 10
    print('VERDICT: %s' % ('PASS' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
