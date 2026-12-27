#!/usr/bin/env python3
"""verify_c111a_v2_arb.py : independent Verifier 2 for the lower bound on C_111a.

STATUS: written without being executed, and without sight of V1 or of the certificate
schema. Nothing is certified until a run of this file prints "VERDICT: PASS".

CLAIM   C_111a = limsup tr_max(v)^(1/v) > 908309658/10^8, and also > 9083096588/10^9.

TRUSTED INPUT ([RW2023], theo:polytwinasym). For a chain C with m edges let a_k (b_k) be the
number of partial upper (lower) triangulations with k visible edges. The poly-twin
construction over C has growth rate (lam * tau)^(1/m) per point, where
    lam = sum_k a_k 2^k        tau = sum_k b_k (k+1) 2^k.
Anchors: K_0 gives 8 (double chain), K_1 gives sqrt(72) (double zig-zag), K_2 gives 5616^(1/4).
Koch chain: K_0 = E, K_s = flip(K_{s-1}) v flip(K_{s-1}), m = 2^s, hence
    b_s = a_{s-1} * a_{s-1}     a_s = V(b_{s-1}, b_{s-1}).

1D TILTED IDENTITY. Tilt every index by 2^k. For left/right visible counts i, j the operator V
puts mass 1 at k = i+j, and for 0 <= k < i+j mass
    1/2 - (1/2) P(F_i < j-k) - (1/2) P(F_j < i-k),
F_i = number of failures before the i-th success of a fair coin (negative binomial), so that
P(F_i <= d) = P(Bin(i+d, 1/2) >= i). With c = beta*beta and lambda the law of (j - F_i) > 0:
    alpha_k = c_k + sum_{m>k} ( c_m/2 - lambda_m ).

RIGOROUS COARSENING. Let C be the cone of functions Phi on {-1,0,1,...} that are concave,
nondecreasing, with Phi(-1) = 0. With g(l,r) = Phi(l+r+1) + (g(l-1,r) + g(l,r-1))/2 and g = 0
off the quadrant, V acts on Phi as f(i,j) = Phi(i+j) + g(i-1,j-1)/2. The second difference h of
g in l obeys h(l,r) = Phi''(l+r+1) + (h(l-1,r) + h(l,r-1))/2 for l >= 1, and
h(0,r) = Phi(r+2) - 2 Phi(r+1) + g(0,r)/2 + h(0,r-1)/2 <= h(0,r-1)/2 <= 0, because
Phi(r+1) - g(0,r)/2 >= Phi(r+1) - Phi(r). So f(.,j) is again in C, as is Phi(. + k'), k' >= 0.
Both final functionals (Phi = 1 and Phi = k+1) are in C. Hence each of these only LOWERS lam*tau:
  (i)   splitting a mass linearly onto the two neighbouring grid points (mean preserving);
  (ii)  dropping mass, or moving a negative remainder to a higher cell;
  (iii) replacing F_i by a law Y with E(D-Y)^+ >= E(D-F_i)^+ for every D, since the loss is the
        expectation of a nondecreasing convex function of (j - 1 - F_i).
Laws in (iii) come from the exact recurrence for i <= 2^20 and from Hoeffding bounds above that.

All arithmetic is integer or 256-bit arb ball arithmetic.
"""

import ast
import json
import os
import sys
import time
from math import isqrt

from flint import arb, arb_poly, ctx, fmpz

ctx.prec = 256

S_FINAL = 40
CAP = 4096                 # largest cell index of the state beta that enters V
HALF_CAP = CAP // 2        # largest cell index of alpha, so alpha*alpha fits CAP
EXACT_LOG = 20             # exact negative-binomial recurrence for i <= 2^EXACT_LOG
TAIL_BITS = 36             # coarsen while the relative mass above HALF_CAP is >= 2^-36
TARGET = (908309658, 10 ** 8)
STRONG_TARGET = (9083096588, 10 ** 9)
RW_CONTROL = (9083095, 10 ** 6)

ZERO = arb(0)
ONE = arb(1)
HALF = ONE / 2
LOG2 = arb(2).log()


class VerificationError(Exception):
    pass


def require(cond, label):
    if not cond:
        raise VerificationError(label)
    print("  [ok] " + label)


# --------------------------------------------------------------------------- AST audit

def audit_source(text):
    bad = []
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Assert):
            bad.append("assert statement")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append("inexact literal")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "float":
                bad.append("float call")
    return bad


# --------------------------------------------------------------------------- helpers

def pad(vec, n):
    return vec + [ZERO] * (n - len(vec))


def total(vec):
    return sum(vec, ZERO)


def square(cells):
    p = arb_poly(cells)
    return pad((p * p).coeffs(), 2 * len(cells) - 1)


# --------------------------------------------------------------------------- tail bounds

def window(i):
    return 12 * isqrt(2 * i) + 12


def central(i):
    """binom(2i, i) / 4^i."""
    return ((arb(2 * i + 1)).lgamma() - 2 * arb(i + 1).lgamma() - 2 * i * LOG2).exp()


def hoeffding_low(i, delta, factor=2):
    """Upper bound for E(D-F_i)^+ at D = i - delta > 0.

    It equals sum_{d<D} P(Bin(i+d) >= i) <= D * P(Bin(n) >= i), n = 2i-delta-1, and
    P(Bin(n) >= n/2 + t) <= exp(-2 t^2 / n) with t = (delta+1)/2.
    """
    n = 2 * i - delta - 1
    return (i - delta) * (-(arb(factor * (delta + 1) ** 2) / (4 * n))).exp()


def hoeffding_high(i, delta):
    """Upper bound for E(D-F_i)^+ at D = i + delta: delta + sum_{e>=delta} P(F_i > i+e).

    Each term is at most exp(-(e+2)^2 / (2(2i+e))). The exponent is convex in e, so the
    series is dominated by a geometric one.
    """
    e0 = arb((delta + 2) ** 2) / (2 * (2 * i + delta))
    e1 = arb((delta + 3) ** 2) / (2 * (2 * i + delta + 1))
    return delta + (-e0).exp() / (1 - (e0 - e1).exp())


_TABLES = {}


def nb_table(n):
    """Enclosures of S(D) = E(D-F_i)^+, i = 2^n (n >= 1), for lo <= D <= hi."""
    if n in _TABLES:
        return _TABLES[n]
    i = 1 << n
    w = window(i)
    lo, hi = max(0, i - w), i + w
    c = central(i)
    mid = i * c                          # S(i) = i binom(2i,i) / 4^i
    pm_mid = c / 2                       # P(F_i = i)

    down = []
    s, q = mid, HALF                     # P(F_i <= i-1) = 1/2
    pm = pm_mid * (2 * i) / (2 * i - 1)  # P(F_i = i-1)
    d = i
    while d > lo:
        s = s - q
        q = q - pm
        d -= 1
        down.append(s)
        if d > lo:
            pm = pm * (2 * d) / (i + d - 1)
    down.reverse()
    if lo == 0:
        down[0] = ZERO

    up = []
    s, q, pm = mid, HALF + pm_mid, pm_mid
    d = i
    while d < hi:
        s = s + q
        pm = pm * (i + d) / (2 * (d + 1))
        q = q + pm
        d += 1
        up.append(s)

    _TABLES[n] = (lo, hi, down + [mid] + up)
    return _TABLES[n]


_LAWS = {}


def split_law(n, j):
    """Law Y on cells of width 2^j with E(D-Y)^+ >= E(D-F_i)^+ for all D, i = 2^n.

    S is convex with S(0) = 0 and slope at most 1, so the piecewise linear interpolation of
    upper bounds at any knots containing 0, continued with slope 1, dominates S.
    """
    key = (n, j)
    if key in _LAWS:
        return _LAWS[key]
    i, width, b = 1 << n, 1 << j, 1 << (n - j)
    if n <= EXACT_LOG:
        lo, hi, tab = nb_table(n)
        knots = set(range(-(-lo // width), hi // width + 1)) | {0, b - 1, b, b + 1}

        def upper(x):
            if x == 0:
                return ZERO
            if x < lo:
                return tab[0] * x / lo
            if x > hi:
                return tab[-1] + (x - hi)
            return tab[x - lo]
    else:
        w = -(-window(i) // width)
        knots = {0, max(0, b - w), b, b + w}

        def upper(x):
            if x == 0:
                return ZERO
            if x < i:
                return hoeffding_low(i, i - x)
            if x == i:
                return i * central(i)
            return hoeffding_high(i, x - i)

    ys = sorted(knots)
    vals = [upper(y * width) for y in ys]
    slopes = [(vals[k + 1] - vals[k]) / (width * (ys[k + 1] - ys[k]))
              for k in range(len(ys) - 1)]
    probs = [slopes[0]]
    probs += [slopes[k] - slopes[k - 1] for k in range(1, len(slopes))]
    probs.append(1 - slopes[-1])
    if n > EXACT_LOG and not all(p >= 0 for p in probs):
        raise VerificationError("Hoeffding law is not a probability law")
    coeffs = [ZERO] * (ys[-1] + 1)
    for y, p in zip(ys, probs):
        coeffs[y] = p
    _LAWS[key] = arb_poly(coeffs)
    return _LAWS[key]


# --------------------------------------------------------------------------- the operator V

FACT = [ONE]                             # n!
for _n in range(1, 2 * CAP + 2):
    FACT.append(FACT[-1] * _n)
LEFT_W = [ZERO, HALF]                    # 2^-i / (i-1)!
for _n in range(1, CAP + 1):
    LEFT_W.append(LEFT_W[-1] / (2 * _n))
RIGHT_W = [ONE]                          # 2^-f / f!
for _n in range(1, CAP + 1):
    RIGHT_W.append(RIGHT_W[-1] / (2 * _n))


def mixture_unit(beta):
    """g_f = sum_i beta_i P(F_i = f) for 0 <= f < P, unit cells, by one convolution.

    P(F_i = f) = (i-1+f)! / ((i-1)! f!) 2^-(i+f).
    """
    top = len(beta) - 1
    rev = [ZERO] * top
    for i in range(1, top + 1):
        rev[top - i] = beta[i] * LEFT_W[i]
    prod = pad((arb_poly(rev) * arb_poly(FACT[:2 * top])).coeffs(), 3 * top)
    out = [prod[top - 1 + f] * RIGHT_W[f] for f in range(top)]
    out[0] = out[0] + beta[0]            # F_0 = 0
    return out


def mixture_coarse(beta, j):
    """Same mixture on cells of width 2^j, one dominating law per binary digit of the cell."""
    top = len(beta) - 1
    layer = [arb_poly([x]) for x in beta]
    bit = 0
    while len(layer) > 1:
        law = split_law(bit + j, j)
        nxt = []
        for t in range(0, len(layer) - 1, 2):
            p = layer[t] + law * layer[t + 1]
            if len(p) > top:             # y >= P never meets y < q <= P
                p = arb_poly(p.coeffs()[:top])
            nxt.append(p)
        if len(layer) % 2:
            nxt.append(layer[-1])
        layer = nxt
        bit += 1
    return pad(layer[0].coeffs()[:top], top)


def koch_step(beta, j, tail_scale=ONE):
    """Tilted V(beta, beta) on cells of width 2^j (exact identity when j = 0)."""
    width = 1 << j
    top = len(beta) - 1
    gamma = square(beta)
    g = mixture_unit(beta) if j == 0 else mixture_coarse(beta, j)
    rev = [ZERO] * (top + 1)
    for y in range(top):
        rev[top - y] = g[y]
    corr = pad((arb_poly(beta) * arb_poly(rev)).coeffs(), 2 * top + 1)

    out = [ZERO] * (2 * top + 1)
    acc = ZERO
    edge = arb(width - 1) / 2
    for r in range(2 * top, 0, -1):
        eta = gamma[r] / 2
        if r <= top:
            eta = eta - corr[top + r] * tail_scale
        out[r] = gamma[r] + width * acc + edge * eta
        acc = acc + eta
    out[0] = gamma[0] + arb(width + 1) / 2 * acc
    return out


def settle(raw):
    """Make the measure nonnegative by moving negative remainders to higher cells."""
    out = []
    carry = ZERO
    for v in raw:
        v = v + carry
        low = v.lower()
        if low < 0:
            carry = low
            out.append(ZERO)
        else:
            carry = ZERO
            out.append(v)
    if carry < 0:
        raise VerificationError("negative remainder could not be absorbed")
    return out


def merge_pairs(a):
    """Double the cell width; odd cells are split evenly between their neighbours."""
    n = len(a)
    get = lambda r: a[r] if 0 <= r < n else ZERO
    return [get(2 * t) + (get(2 * t - 1) + get(2 * t + 1)) / 2 for t in range(n // 2 + 1)]


def fit(cells, j):
    while len(cells) > HALF_CAP + 1:
        if total(cells[HALF_CAP + 1:]) * (1 << TAIL_BITS) < total(cells):
            cells = cells[:HALF_CAP + 1]
        else:
            cells = merge_pairs(cells)
            j += 1
    return cells, j


def normalise(cells):
    t = total(cells)
    e = 0
    while not t < 2:
        t = t / 2
        e += 1
    if e:
        scale = ONE / (1 << e)
        cells = [x * scale for x in cells]
    return cells, e


def run_chain(s_max):
    """states[s] = (cells, j, E): alpha_s dominates 2^E * cells on cells of width 2^j."""
    states = {0: ([ZERO, arb(2)], 0, 0)}
    for s in range(1, s_max + 1):
        if s == 1:
            beta, j, e_beta = states[0]
        else:
            src, j, e_src = states[s - 2]
            beta, e_beta = square(src), 2 * e_src
        cells, j = fit(settle(koch_step(beta, j)), j)
        cells, e = normalise(cells)
        states[s] = (cells, j, 2 * e_beta + e)
    return states


def log_twin(states, s):
    """Enclosure of the log of the certified lower bound for lam * tau of K_s, s >= 1."""
    a, _, ea = states[s]
    b, jb, eb = states[s - 1]
    lam = total(a)
    mass = total(b)
    first = total([r * x for r, x in enumerate(b)]) * (1 << jb)
    tau = mass * mass + 2 * mass * first     # sum over pairs of (k + k' + 1)
    return (lam * tau).log() + (ea + 2 * eb) * LOG2


def certify(log_z, target, s):
    """True only if lam*tau > target^(2^s) is proven, in log form and in exp form."""
    num, den = target
    margin = log_z - (1 << s) * (arb(num) / den).log()
    return bool(margin > 0) and bool(margin.exp() > 1)


# --------------------------------------------------------------------------- exact 2D DP

def literal_step(b):
    """Integer DP over (left, right) visible edges, adding one bridge triangle at a time."""
    top = len(b) - 1
    out = [fmpz(0)] * (2 * top + 1)
    grid = [[fmpz(0)] * top for _ in range(top)]
    for i in range(1, top + 1):
        for k in range(1, top + 1):
            w = b[i] * b[k]
            out[i + k] += w
            grid[i - 1][k - 1] += w
    for t in range(2 * top - 2, -1, -1):
        for left in range(max(0, t - top + 1), min(top - 1, t) + 1):
            right = t - left
            c = grid[left][right]
            out[t + 1] += c
            if left:
                grid[left - 1][right] += c
            if right:
                grid[left][right - 1] += c
    return out


def literal_square(a):
    out = [fmpz(0)] * (2 * len(a) - 1)
    for i, x in enumerate(a):
        for k, y in enumerate(a):
            out[i + k] += x * y
    return out


def literal_twin(chain, s, outer_shift=1):
    lam = sum((x * (1 << k) for k, x in enumerate(chain[s])), fmpz(0))
    b = chain[0] if s == 0 else literal_square(chain[s - 1])
    tau = sum((x * (k + outer_shift) * (1 << k) for k, x in enumerate(b)), fmpz(0))
    return int(lam * tau)


def matches_exact(raw, exact):
    """Every ball contains the tilted integer, and positive cells are tight to 180 bits."""
    if len(raw) != len(exact):
        return False
    for k, x in enumerate(raw):
        want = arb(int(exact[k]) << k)
        if not (x - want).contains(ZERO):
            return False
        if k and not x.rad() * (1 << 180) < x:
            return False
    return True


# --------------------------------------------------------------------------- cone order tests

def cone_profile(vec):
    """Pairings with the generators min(k+1, a), a = 1, 2, ..., of the cone C."""
    tails = []
    acc = ZERO
    for x in reversed(vec):
        acc = acc + x
        tails.append(acc)
    tails.reverse()
    out = []
    acc = ZERO
    for t in tails:
        acc = acc + t
        out.append(acc)
    return out


def cone_dominated(cells, j, fine):
    n = max(len(fine), ((len(cells) - 1) << j) + 1)
    spread = [ZERO] * n
    for r, x in enumerate(cells):
        spread[r << j] = x
    low, high = cone_profile(spread), cone_profile(pad(list(fine), n))
    return all(not (x > y) for x, y in zip(low, high))


def hoeffding_covers(factor):
    i = 64
    lo, _, tab = nb_table(6)
    return all(tab[d - lo] <= hoeffding_low(i, i - d, factor) for d in range(max(1, lo), i))


# --------------------------------------------------------------------------- certificate file

def find_key(obj, names):
    if isinstance(obj, dict):
        for name in names:
            if name in obj:
                return obj[name]
        obj = list(obj.values())
    if isinstance(obj, list):
        for item in obj:
            hit = find_key(item, names)
            if hit is not None:
                return hit
    return None


def cross_check_certificate(here):
    path = os.path.join(here, "cert_c111a_k40.json")
    if not os.path.exists(path):
        print("  [skip] cert_c111a_k40.json not found (optional)")
        return
    with open(path, encoding="utf-8") as fh:
        cert = json.load(fh, parse_float=str)
    s_val = find_key(cert, ("s", "S", "s_max", "level"))
    num = find_key(cert, ("target_num",))
    den = find_key(cert, ("target_den",))
    if s_val is None:
        print("  [skip] certificate has no recognised level key")
    else:
        require(str(s_val) == str(S_FINAL), "certificate level is s = 40")
    if num is None or den is None:
        print("  [skip] certificate has no target_num/target_den keys")
    else:
        num, den = int(num), int(den)
        known = any(num * d == n * den for n, d in (TARGET, STRONG_TARGET))
        require(known, "certificate target is one of the two targets checked here")


# --------------------------------------------------------------------------- main

def main():
    start = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))

    print("[0] AST audit and certificate")
    with open(os.path.abspath(__file__), encoding="utf-8") as fh:
        require(audit_source(fh.read()) == [], "no assert, no inexact literal, no float call")
    planted = "assert x\ny = 1" + ".5\nz = flo" + "at(3)\n"
    require(len(audit_source(planted)) == 3, "audit detects all three planted violations")
    cross_check_certificate(here)

    print("[1] Exact K_0..K_8: literal 2D DP against the 1D tilted identity")
    chain = [[fmpz(0), fmpz(1)]]
    balls = [[ZERO, arb(2)]]
    good = matches_exact(balls[0], chain[0])
    for s in range(1, 9):
        chain.append(literal_step(chain[0] if s == 1 else literal_square(chain[s - 2])))
        raw = koch_step(balls[0] if s == 1 else square(balls[s - 2]), 0)
        good = good and matches_exact(raw, chain[s])
        raw[0] = ZERO                    # structural zero, just checked to lie in the ball
        balls.append(raw)
    require(good, "all coefficients of K_0..K_8 agree")
    anchors = [literal_twin(chain, s) for s in range(3)]
    require(anchors == [8, 72, 5616], "anchors: K_0 = 8, K_1 = 72, K_2 = 5616")

    print("[2] Coarsening and tail-bound sanity")
    tilt6 = [arb(int(x) << k) for k, x in enumerate(chain[6])]
    tilt8 = [arb(int(x) << k) for k, x in enumerate(chain[8])]
    require(cone_dominated(merge_pairs(tilt6), 1, tilt6), "split-merge of K_6 is dominated")
    coarse8 = settle(koch_step(merge_pairs(square(tilt6)), 1))
    require(cone_dominated(coarse8, 1, tilt8) and total(coarse8) < total(tilt8),
            "coarse step K_6 -> K_8 on width-2 cells is dominated by exact K_8")
    lo6, hi6, tab6 = nb_table(6)
    require(hoeffding_covers(2) and all(
        tab6[64 + d - lo6] <= hoeffding_high(64, d) for d in range(1, hi6 - 63)),
        "Hoeffding bounds cover the exact law for i = 64")

    print("[3] Chain K_0 .. K_40 (CAP = %d cells)" % CAP)
    states = run_chain(S_FINAL)
    print("  final cell width 2^%d, elapsed %d ms"
          % (states[S_FINAL][1], (time.monotonic_ns() - start) // 10 ** 6))
    log21 = log_twin(states, 21)
    log40 = log_twin(states, S_FINAL)
    require(certify(log21, RW_CONTROL, 21), "positive control: twin-K_21 > 9.083095")

    rate = (log40 / (1 << S_FINAL)).exp()
    digits = (rate.lower() * 10 ** 12).floor().unique_fmpz()
    if digits is None:
        raise VerificationError("enclosure too wide for a 12-digit statement")
    digits = int(digits)
    print("  certified lower bound: C_111a > %d.%012d"
          % (digits // 10 ** 12, digits % 10 ** 12))

    print("[4] Main theorem")
    require(certify(log40, TARGET, S_FINAL), "twin-K_40 > 908309658/100000000")
    require(certify(log40, STRONG_TARGET, S_FINAL), "twin-K_40 > 9083096588/1000000000")
    require(certify(log40, (digits, 10 ** 12), S_FINAL), "twin-K_40 > the 12-digit bound above")

    print("[5] Planted-error negative controls")
    n6 = len(tilt6)
    at6 = lambda r: tilt6[r] if 0 <= r < n6 else ZERO
    pushed_up = [at6(2 * t) + at6(2 * t - 1) for t in range(n6 // 2 + 1)]
    doubled = [at6(2 * t) + at6(2 * t - 1) + at6(2 * t + 1) for t in range(n6 // 2 + 1)]
    beta8 = square(balls[6])
    corrupted = list(chain[4])
    corrupted[5] += 1
    controls = [
        ("target 9.0832", certify(log40, (90832, 10 ** 4), S_FINAL)),
        ("12-digit bound plus one unit", certify(log40, (digits + 1, 10 ** 12), S_FINAL)),
        ("wrong exponent 2^41", certify(log40, TARGET, S_FINAL + 1)),
        ("inverted coarsening (mass pushed up)", cone_dominated(pushed_up, 1, tilt6)),
        ("double-counted odd cells", cone_dominated(doubled, 1, tilt6)),
        ("dropped tail term", matches_exact(koch_step(beta8, 0, ZERO), chain[8])),
        ("halved tail term", matches_exact(koch_step(beta8, 0, HALF), chain[8])),
        ("one unit added to a K_4 coefficient", matches_exact(balls[4], corrupted)),
        ("outer weight k instead of k+1", literal_twin(chain, 2, 0) == anchors[2]),
        ("Hoeffding exponent doubled", hoeffding_covers(4)),
    ]
    refused = 0
    for name, accepted in controls:
        print("  [%s] %s" % ("ACCEPTED" if accepted else "refused", name))
        refused += 0 if accepted else 1
    require(refused == len(controls) == 10, "%d/10 planted errors refused" % refused)

    print("elapsed %d ms" % ((time.monotonic_ns() - start) // 10 ** 6))
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as err:
        print("  [FAIL] %s" % err)
        print("VERDICT: FAIL")
        sys.exit(1)
