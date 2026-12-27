#!/usr/bin/env python3
"""Independent Arb verifier for the Wave 37 C_22a certificate (cert_c22a.json).

STATUS: written without access to an interpreter or to cert_c22a.json. Run it,
and read the verdict it prints, before citing it as a verification.

Usage:  python3 -O verify_c22a_v2_arb.py [path/to/cert_c22a.json]
Exit status 0 only if the certificate is accepted AND all 10 controls reject.

Two places deliberately depart from a literal "monomial Arb arrays" reading:

1. H_lo.  The integrand has degree about (511, 228).  In the monomial basis its
   coefficients can be hundreds of digits long and cancel, so an 80-digit Arb
   product could return a uselessly wide ball.  The product and the moment sum
   are therefore exact (FLINT integers, Kronecker substitution); only the final
   rational is rounded into an 80-digit Arb ball.

2. Subdivision.  Horner evaluation of high-degree monomial forms on a wide ball
   overestimates badly for the same reason.  Boxes use the required enclosure
       f(mid) + f_r(box)*[-hr, hr] + f_w(box)*[-hw, hw],
   but F, Q and their derivatives are enclosed from local Taylor coefficients
   of the Chebyshev series, and E is evaluated in the division-free form
       E = 2 F G - (1-r) G^2 - 4 r^2 w A^2,      X = -F + (1-r) G.
   That form is proved identical to the exact quotient K/(1-r) before use.

No Bernstein basis, no floating point, no assert statements.
"""

import ast
import copy
import json
import math
import re
import sys
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpz, fmpz_poly

ctx.dps = 80

UNIT = arb(0, 1)            # the ball [-1, 1]
STRIDE = 256                # Kronecker packing: r^a w^b -> x^(a*STRIDE + b)
MAX_LEVEL = 40
MAX_BOXES = 200000
FACT = (1, 1, 2)
ORDERS = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))

EXPECTED = {
    "problem": "C_22a_upper_bound",
    "model": "ModelA_pure_rw_segment_on_axis",
    "target_den": 100000000,
    "deg_F": 28,
    "deg_Qr": 28,
    "deg_Qw": 16,
    "D": 100000000,
    "P_mr": 42,
    "P_mw": 24,
    "Z": 1000000,
}
PREVIOUS_NUM = 856883943
PREVIOUS_DEN = 100000000


class Reject(Exception):
    """The certificate failed a check."""


# ---------------------------------------------------------------------------
# Self-check and schema
# ---------------------------------------------------------------------------

def ast_self_check():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    asserts = 0
    floats = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            floats += 1
    if asserts or floats:
        raise Reject("AST: %d assert statements, %d float literals" % (asserts, floats))
    return asserts, floats


def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise Reject("SCHEMA: duplicate key %r" % key)
        out[key] = value
    return out


def check_row(row, length, name):
    if type(row) is not list or len(row) != length:
        raise Reject("SCHEMA: %s must be a list of length %d" % (name, length))
    for value in row:
        if type(value) is not int:
            raise Reject("SCHEMA: %s has a non-integer entry" % name)


def check_table(table, rows, cols, name):
    if type(table) is not list or len(table) != rows:
        raise Reject("SCHEMA: %s must have %d rows" % (name, rows))
    for i, row in enumerate(table):
        check_row(row, cols, "%s[%d]" % (name, i))


def check_schema(cert):
    if type(cert) is not dict:
        raise Reject("SCHEMA: top level is not an object")
    for key, want in EXPECTED.items():
        got = cert.get(key)
        if type(got) is not type(want) or got != want:
            raise Reject("SCHEMA: %s is %r, expected %r" % (key, got, want))
    if type(cert.get("target_num")) is not int or cert["target_num"] <= 0:
        raise Reject("SCHEMA: target_num must be a positive integer")
    check_row(cert.get("f_int"), cert["deg_F"] + 1, "f_int")
    check_table(cert.get("Q_int"), cert["deg_Qr"] + 1, cert["deg_Qw"] + 1, "Q_int")
    check_table(cert.get("P_int"), cert["P_mr"] + 1, cert["P_mw"] + 1, "P_int")
    if cert["target_num"] * PREVIOUS_DEN >= PREVIOUS_NUM * cert["target_den"]:
        raise Reject("CLAIM: target is not below %d/%d" % (PREVIOUS_NUM, PREVIOUS_DEN))


# ---------------------------------------------------------------------------
# Exact bivariate polynomials: integer numerator over one positive denominator
# ---------------------------------------------------------------------------

class Bi:
    __slots__ = ("num", "den", "wdeg")

    def __init__(self, num, den, wdeg):
        if wdeg >= STRIDE:
            raise RuntimeError("w-degree exceeds the Kronecker stride")
        self.num = num
        self.den = den
        self.wdeg = wdeg            # upper bound for the degree in w

    @staticmethod
    def lift(value):
        if isinstance(value, Bi):
            return value
        return Bi(fmpz_poly([value]), 1, 0)

    def __neg__(self):
        return Bi(-self.num, self.den, self.wdeg)

    def __add__(self, other):
        other = Bi.lift(other)
        wdeg = max(self.wdeg, other.wdeg)
        if self.den == other.den:
            return Bi(self.num + other.num, self.den, wdeg)
        den = math.lcm(self.den, other.den)
        left = self.num * (den // self.den)
        right = other.num * (den // other.den)
        return Bi(left + right, den, wdeg)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-Bi.lift(other))

    def __rsub__(self, other):
        return Bi.lift(other) + (-self)

    def __mul__(self, other):
        other = Bi.lift(other)
        return Bi(self.num * other.num, self.den * other.den, self.wdeg + other.wdeg)

    __rmul__ = __mul__

    def same(self, other):
        return self.num * other.den == other.num * self.den

    def rows(self):
        """Coefficient rows: rows()[a][b] is the numerator of r^a w^b."""
        c = self.num.coeffs()
        count = (len(c) + STRIDE - 1) // STRIDE
        c = c + [fmpz(0)] * (count * STRIDE - len(c))
        return [c[a * STRIDE:(a + 1) * STRIDE] for a in range(count)]

    def d_r(self):
        c = self.num.coeffs()
        out = [c[i] * (i // STRIDE) for i in range(STRIDE, len(c))]
        return Bi(fmpz_poly(out), self.den, self.wdeg)

    def d_w(self):
        c = self.num.coeffs()
        out = [fmpz(0)] * len(c)
        for i in range(len(c)):
            b = i % STRIDE
            if b:
                out[i - 1] = c[i] * b
        return Bi(fmpz_poly(out), self.den, self.wdeg)


R = Bi(fmpz_poly([0] * STRIDE + [1]), 1, 0)
W = Bi(fmpz_poly([0, 1]), 1, 1)


def shifted_chebyshev(n):
    """Integer monomial coefficients of T_k(2x - 1), k = 0..n."""
    table = [[1], [-1, 2]]
    for k in range(1, n):
        nxt = [0] * (k + 2)
        for i, c in enumerate(table[k]):
            nxt[i] -= 2 * c
            nxt[i + 1] += 4 * c
        for i, c in enumerate(table[k - 1]):
            nxt[i] -= c
        table.append(nxt)
    return table[:n + 1]


def from_chebyshev(table, den):
    nr = len(table) - 1
    nw = len(table[0]) - 1
    tr = shifted_chebyshev(nr)
    tw = shifted_chebyshev(nw)
    flat = [0] * ((nr + 1) * STRIDE)
    for i in range(nr + 1):
        half = [0] * (nw + 1)
        for j in range(nw + 1):
            q = table[i][j]
            if q:
                for b, c in enumerate(tw[j]):
                    half[b] += q * c
        for a, c in enumerate(tr[i]):
            base = a * STRIDE
            for b in range(nw + 1):
                flat[base + b] += c * half[b]
    return Bi(fmpz_poly(flat), den, nw)


# ---------------------------------------------------------------------------
# Model A
# ---------------------------------------------------------------------------

def definitions(F, Q):
    """Phi, A, U, K exactly as stated in the certificate specification."""
    Phi = 1 + (1 - R) * Q
    A = Phi - (1 - W) * Phi.d_w()
    U = (2 - 3 * R) * Phi + R * (1 - R) * Phi.d_r()
    X = F * ((1 - W) * U - R * W * A) + 2 * R * (1 - R) * W * A * F.d_r()
    K = F * F - X * X - 4 * R * R * (1 - R) * W * A * A
    return Phi, A, U, K


def factored_model(r, w, F, Fp, Q, Qr, Qw):
    """Phi, A, U, E without division by 1 - r.

    Generic: used on exact polynomials, on Arb points, and on Arb duals.
    """
    t = 1 - r
    s = 1 - w
    B = Q - s * Qw
    C = 3 + (2 - 4 * r) * Q + r * t * Qr
    Phi = 1 + t * Q
    A = 1 + t * B
    U = t * C - 1
    G = F * (w + s * C - r * w * B) + 2 * r * w * A * Fp
    E = 2 * F * G - t * G * G - 4 * r * r * w * A * A
    return Phi, A, U, E


def quotient_by_one_minus_r(K):
    acc = [fmpz(0)] * STRIDE
    out = []
    for row in K.rows():
        acc = [x + y for x, y in zip(acc, row)]
        out.extend(acc)
    if any(x != 0 for x in acc):
        raise Reject("DIVISION: K is not divisible by 1 - r")
    return Bi(fmpz_poly(out[:-STRIDE]), K.den, K.wdeg)


def check_quotient(K, E):
    if not ((1 - R) * E).same(K):
        raise Reject("IDENTITY: (1 - r) * E != K")


@lru_cache(maxsize=None)
def exact_stage(f, q, d):
    F = from_chebyshev([[c] for c in f], d)
    Q = from_chebyshev(q, d)
    Phi, A, U, K = definitions(F, Q)
    E = quotient_by_one_minus_r(K)
    check_quotient(K, E)
    alt = factored_model(R, W, F, F.d_r(), Q, Q.d_r(), Q.d_w())
    for name, left, right in zip(("Phi", "A", "U", "E"), alt, (Phi, A, U, E)):
        if not left.same(right):
            raise Reject("IDENTITY: factored form of %s differs" % name)
    return F, Phi, U, K, E


# ---------------------------------------------------------------------------
# Arb enclosures on boxes
# ---------------------------------------------------------------------------

class Dual:
    """Value and first partials (d/dr, d/dw), each an Arb ball over a box."""
    __slots__ = ("v", "r", "w")

    def __init__(self, v, r, w):
        self.v = v
        self.r = r
        self.w = w

    def __add__(self, o):
        if isinstance(o, Dual):
            return Dual(self.v + o.v, self.r + o.r, self.w + o.w)
        return Dual(self.v + o, self.r, self.w)

    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, Dual):
            return Dual(self.v - o.v, self.r - o.r, self.w - o.w)
        return Dual(self.v - o, self.r, self.w)

    def __rsub__(self, o):
        return Dual(o - self.v, -self.r, -self.w)

    def __mul__(self, o):
        if isinstance(o, Dual):
            return Dual(self.v * o.v,
                        self.r * o.v + self.v * o.r,
                        self.w * o.v + self.v * o.w)
        return Dual(self.v * o, self.r * o, self.w * o)

    __rmul__ = __mul__


def falling(n, k):
    out = 1
    for i in range(k):
        out *= n - i
    return out


def cheb_local(n, x0, rho):
    """rows[k][m] = coefficient of u^m in T_k(x0 + rho*u)."""
    zero = arb(0)
    rows = [[arb(1)] + [zero] * n, [x0, rho] + [zero] * (n - 1)]
    two_x = 2 * x0
    two_rho = 2 * rho
    for k in range(1, n):
        p = rows[k]
        q = rows[k - 1]
        nxt = [two_x * p[0] - q[0]]
        for m in range(1, k + 2):
            nxt.append(two_x * p[m] + two_rho * p[m - 1] - q[m])
        nxt.extend([zero] * (n - k - 1))
        rows.append(nxt)
    return rows


def dyadic(num, level):
    """Midpoint and half-width of [num, num+1] / 2^level."""
    den = 2 ** (level + 1)
    return arb(2 * num + 1) / den, arb(1) / den


def nonzero(x):
    return x > 0 or x < 0


class LocalModel:
    def __init__(self, f, q, d):
        self.nr = len(q) - 1            # equals deg F (enforced by the schema)
        self.nw = len(q[0]) - 1
        nr, nw = self.nr, self.nw
        self.fc = [arb(c) / d for c in f]
        self.qm = arb_mat(nr + 1, nw + 1, [arb(c) / d for row in q for c in row])
        self.left = arb_mat(3, nr + 1, [arb(falling(m, a))
                                        for a in range(3) for m in range(nr + 1)])
        self.right_box = arb_mat(nw + 1, 3, [arb(falling(n, b))
                                             for n in range(nw + 1) for b in range(3)])
        self.right_axis = arb_mat(nw + 1, 3, [arb(falling(n, b) if n == b else 0)
                                              for n in range(nw + 1) for b in range(3)])
        # Expansion about w = 0: y = 2w - 1 = -1 + v, so w = v/2.
        self.w_axis = self.w_matrix(arb(-1), arb(1))
        self.r_cache = {}
        self.w_cache = {}

    def w_matrix(self, y0, sigma):
        rows = cheb_local(self.nw, y0, sigma)
        return arb_mat(self.nw + 1, self.nw + 1, [x for row in rows for x in row])

    def r_slab(self, num, level):
        key = (num, level)
        hit = self.r_cache.get(key)
        if hit is not None:
            return hit
        n = self.nr
        mid, h = dyadic(num, level)
        rows = cheb_local(n, 2 * mid - 1, 2 * h)
        trans = arb_mat(n + 1, n + 1, [rows[k][m]
                                       for m in range(n + 1) for k in range(n + 1)])
        floc = []
        for m in range(n + 1):
            acc = arb(0)
            for k in range(m, n + 1):
                acc += self.fc[k] * rows[k][m]
            floc.append(acc)
        f_mid = []
        f_box = []
        for a in range(3):
            scale = h ** a
            rad = arb(0)
            for m in range(a + 1, n + 1):
                rad += falling(m, a) * abs(floc[m])
            centre = FACT[a] * floc[a] / scale
            f_mid.append(centre)
            f_box.append(centre + rad / scale * UNIT)
        hit = (mid, h, trans * self.qm, f_mid, f_box)
        self.r_cache[key] = hit
        return hit

    def w_slab(self, num, level):
        key = (num, level)
        hit = self.w_cache.get(key)
        if hit is None:
            mid, h = dyadic(num, level)
            hit = (mid, h, self.w_matrix(2 * mid - 1, 2 * h))
            self.w_cache[key] = hit
        return hit

    def jets(self, qloc, hr, hw, right):
        """Midpoint values and box enclosures of the partials of Q to order 2."""
        ents = qloc.entries()
        width = self.nw + 1
        mags = arb_mat(self.nr + 1, width, [abs(x) for x in ents])
        total = self.left * mags * right
        mid = {}
        box = {}
        for a, b in ORDERS:
            scale = hr ** a * hw ** b
            lead = ents[a * width + b] * (FACT[a] * FACT[b])
            rad = total[a, b] - abs(lead)
            centre = lead / scale
            mid[a, b] = centre
            box[a, b] = centre + rad / scale * UNIT
        return mid, box

    def evaluate(self, r_key, w_key):
        """Return (point values, duals over the box, hr, hw).

        w_key None means the axis w = 0; w-partials are then set to zero.
        """
        rm, hr, rq, f_mid, f_box = self.r_slab(*r_key)
        zero = arb(0)
        one = arb(1)
        if w_key is None:
            hw = arb(1) / 2
            mid, box = self.jets(rq * self.w_axis, hr, hw, self.right_axis)
            wm = zero
            w_dual = Dual(zero, zero, zero)
            q_dual = Dual(box[0, 0], box[1, 0], zero)
            qr_dual = Dual(box[1, 0], box[2, 0], zero)
            qw_dual = Dual(box[0, 1], box[1, 1], zero)
        else:
            wm, hw, wmat = self.w_slab(*w_key)
            mid, box = self.jets(rq * wmat, hr, hw, self.right_box)
            w_dual = Dual(wm + hw * UNIT, zero, one)
            q_dual = Dual(box[0, 0], box[1, 0], box[0, 1])
            qr_dual = Dual(box[1, 0], box[2, 0], box[1, 1])
            qw_dual = Dual(box[0, 1], box[1, 1], box[0, 2])
        point = factored_model(rm, wm, f_mid[0], f_mid[1],
                               mid[0, 0], mid[1, 0], mid[0, 1])
        duals = factored_model(Dual(rm + hr * UNIT, one, zero), w_dual,
                               Dual(f_box[0], f_box[1], zero),
                               Dual(f_box[1], f_box[2], zero),
                               q_dual, qr_dual, qw_dual)
        return point, duals, hr, hw


def centred(point, dual, hr, hw):
    """Mean-value enclosure over the box."""
    return point + dual.r * hr * UNIT + dual.w * hw * UNIT


# ---------------------------------------------------------------------------
# Adaptive certification
# ---------------------------------------------------------------------------

def certify_F(local):
    stack = [(i, 3) for i in reversed(range(8))]
    count = 0
    while stack:
        num, level = stack.pop()
        count += 1
        _, h, _, f_mid, f_box = local.r_slab(num, level)
        if f_mid[0] <= 0:
            raise Reject("F_POSITIVE: F <= 0 at r = %s"
                         % Fraction(2 * num + 1, 2 ** (level + 1)))
        if f_box[0] > 0 or f_mid[0] + f_box[1] * h * UNIT > 0:
            continue
        if level >= MAX_LEVEL or count > MAX_BOXES:
            raise Reject("F_POSITIVE: subdivision limit reached")
        stack.append((2 * num + 1, level + 1))
        stack.append((2 * num, level + 1))
    return count


def certify_axis_root(local, U):
    """U(r,0) has exactly one zero on (0,1); it is simple and A > 0 there."""
    axis = [row[0] for row in U.rows()]
    if not axis or not axis[0] > 0:
        raise Reject("AXIS: U(0,0) is not positive")
    if not sum(axis, fmpz(0)) < 0:
        raise Reject("AXIS: U(1,0) is not negative")
    stack = [(i, 3) for i in reversed(range(8))]
    tags = []
    crossing = []
    count = 0
    while stack:
        num, level = stack.pop()             # visited strictly left to right
        count += 1
        point, duals, hr, hw = local.evaluate((num, level), None)
        u_enc = centred(point[2], duals[2], hr, hw)
        if u_enc > 0:
            tags.append("+")
            continue
        if u_enc < 0:
            tags.append("-")
            continue
        a_enc = centred(point[1], duals[1], hr, hw)
        if duals[2].r < 0 and a_enc > 0:
            tags.append("x")
            crossing.append((num, level))
            continue
        if level >= MAX_LEVEL or count > MAX_BOXES:
            raise Reject("AXIS: subdivision limit reached")
        stack.append((2 * num + 1, level + 1))
        stack.append((2 * num, level + 1))
    if re.fullmatch(r"\+*x+-*", "".join(tags)) is None:
        raise Reject("AXIS: sign pattern of U(r,0) is not a single simple crossing")
    lo = Fraction(crossing[0][0], 2 ** crossing[0][1])
    hi = Fraction(crossing[-1][0] + 1, 2 ** crossing[-1][1])
    return count, lo, hi


def certify_square(local):
    """Phi > 0, E > 0 and (A, U) != (0, 0) on the closed unit square."""
    stack = [(i, 3, j, 3) for i in reversed(range(8)) for j in reversed(range(8))]
    count = 0
    while stack:
        ri, rl, wi, wl = stack.pop()
        count += 1
        point, duals, hr, hw = local.evaluate((ri, rl), (wi, wl))
        for name, k in (("PHI", 0), ("E", 3)):
            if point[k] <= 0:
                raise Reject("%s_POSITIVE: nonpositive at (r, w) = (%s, %s)"
                             % (name, Fraction(2 * ri + 1, 2 ** (rl + 1)),
                                Fraction(2 * wi + 1, 2 ** (wl + 1))))
        pending = []
        for k in (0, 3):
            if not (duals[k].v > 0 or centred(point[k], duals[k], hr, hw) > 0):
                pending.append(k)
        if not (nonzero(centred(point[1], duals[1], hr, hw))
                or nonzero(centred(point[2], duals[2], hr, hw))):
            pending.extend((1, 2))
        if not pending:
            continue
        if count > MAX_BOXES or max(rl, wl) >= MAX_LEVEL:
            raise Reject("SQUARE: subdivision limit reached")
        push_r = arb(0)
        push_w = arb(0)
        for k in pending:
            push_r += abs(duals[k].r) * hr
            push_w += abs(duals[k].w) * hw
        if push_r.upper() >= push_w.upper():
            stack.append((2 * ri + 1, rl + 1, wi, wl))
            stack.append((2 * ri, rl + 1, wi, wl))
        else:
            stack.append((ri, rl, 2 * wi + 1, wl + 1))
            stack.append((ri, rl, 2 * wi, wl + 1))
    return count


@lru_cache(maxsize=None)
def positivity_stage(f, q, d):
    U = exact_stage(f, q, d)[2]
    local = LocalModel(f, q, d)
    f_count = certify_F(local)
    axis = certify_axis_root(local, U)
    boxes = certify_square(local)
    return f_count, axis, boxes


# ---------------------------------------------------------------------------
# Integrals
# ---------------------------------------------------------------------------

def ratio(num, den):
    return arb(fmpz(num)) / arb(fmpz(den))


def volume_over_pi(F):
    """V/pi = 4 int_0^1 r sqrt(1-r) F(r) dr by exact Beta moments."""
    coeffs = [int(row[0]) for row in F.rows()]
    moment = Fraction(2, 3)
    total = Fraction(0)
    for m, c in enumerate(coeffs, start=1):
        moment *= Fraction(2 * m, 2 * m + 3)       # now I_m
        total += c * moment
    total = 4 * total / F.den
    return ratio(total.numerator, total.denominator)


def helicity_over_pi(Phi, E, P):
    """Lower bound H_lo/pi, evaluated exactly and rounded once into Arb."""
    P2 = P * P
    integrand = (Phi * (E * P2)) * (3 - E * (P2 * P2))
    rows = integrand.rows()
    if not rows:
        return arb(0)
    w_dens = [(2 * b + 1) * (2 * b + 3) for b in range(STRIDE)]
    r_dens = [(a + 3) * (a + 4) * (a + 5) for a in range(len(rows))]
    w_lcm = math.lcm(*w_dens)
    r_lcm = math.lcm(*r_dens)
    w_wts = [fmpz(2 * (w_lcm // x)) for x in w_dens]
    r_wts = [fmpz(2 * (r_lcm // x)) for x in r_dens]
    total = fmpz(0)
    for row, r_wt in zip(rows, r_wts):
        acc = fmpz(0)
        for c, w_wt in zip(row, w_wts):
            if c:
                acc += c * w_wt
        total += acc * r_wt
    # Prefactor 8 from the definition times 1/2 from the sqrt lower bound.
    return ratio(4 * total, w_lcm * r_lcm * integrand.den)


@lru_cache(maxsize=None)
def integral_stage(f, q, p, d, z):
    F, Phi, _, _, E = exact_stage(f, q, d)
    return volume_over_pi(F), helicity_over_pi(Phi, E, from_chebyshev(p, z))


def check_bound(V, H, target_num, target_den):
    if not V.lower() > 0:
        raise Reject("BOUND: V/pi is not certified positive")
    if not H.lower() > 0:
        raise Reject("BOUND: H_lo/pi is not certified positive")
    lhs = 12 * arb.pi() * V ** 4
    rhs = (arb(target_num) / arb(target_den)) ** 4 * H ** 3
    if not lhs.upper() < rhs.lower():
        raise Reject("BOUND: 12 pi (V/pi)^4 < target^4 (H_lo/pi)^3 is not certified")
    return (12 * arb.pi() * V ** 4 / H ** 3).sqrt().sqrt()


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def freeze(table):
    return tuple(tuple(row) for row in table)


def verify(cert):
    check_schema(cert)
    f = tuple(cert["f_int"])
    q = freeze(cert["Q_int"])
    p = freeze(cert["P_int"])
    d = cert["D"]
    exact_stage(f, q, d)
    f_count, axis, boxes = positivity_stage(f, q, d)
    V, H = integral_stage(f, q, p, d, cert["Z"])
    bound = check_bound(V, H, cert["target_num"], cert["target_den"])
    return {"f_count": f_count, "axis": axis, "boxes": boxes,
            "V": V, "H": H, "bound": bound}


def negative_controls(cert):
    """Ten distinct planted errors; each must raise Reject."""
    K, E = exact_stage(tuple(cert["f_int"]), freeze(cert["Q_int"]), cert["D"])[3:5]
    one = fmpz_poly([1])

    def mutated(change):
        def run():
            bad = copy.deepcopy(cert)
            change(bad)
            verify(bad)
        return run

    def tighten(c):
        c["target_num"] -= 1000

    def loosen(c):
        c["target_num"] = PREVIOUS_NUM

    def negate_f(c):
        c["f_int"] = [-x for x in c["f_int"]]

    def lower_q(c):
        c["Q_int"][0][0] -= 3 * c["D"]

    def raise_q(c):
        c["Q_int"][0][0] += 3 * c["D"]

    def zero_p(c):
        c["P_int"] = [[0] * len(row) for row in c["P_int"]]

    def nudge_p(c):
        c["P_int"][0][0] += c["Z"] // 100

    def truncate_q(c):
        c["Q_int"][-1].pop()

    def bad_quotient():
        check_quotient(K, Bi(E.num + one, E.den, E.wdeg))

    def bad_dividend():
        quotient_by_one_minus_r(Bi(K.num + one, K.den, K.wdeg))

    controls = [
        ("target tightened by 1000 units", mutated(tighten)),
        ("target set to the previous bound", mutated(loosen)),
        ("F negated", mutated(negate_f)),
        ("Q shifted by -3 (Phi < 0)", mutated(lower_q)),
        ("Q shifted by +3 (E < 0)", mutated(raise_q)),
        ("P set to zero", mutated(zero_p)),
        ("P constant term nudged by 1/100", mutated(nudge_p)),
        ("Q_int row truncated", mutated(truncate_q)),
        ("one coefficient of E altered", bad_quotient),
        ("one coefficient of K altered", bad_dividend),
    ]
    rejected = 0
    for index, (name, run) in enumerate(controls, start=1):
        try:
            run()
        except Reject as reason:
            rejected += 1
            print("  [%2d] rejected  %-34s %s" % (index, name, reason))
        else:
            print("  [%2d] ACCEPTED  %-34s CONTROL FAILED" % (index, name))
    return rejected, len(controls)


def main(argv):
    if len(argv) > 2:
        print("usage: verify_c22a_v2_arb.py [cert_c22a.json]")
        return 2
    if len(argv) == 2:
        path = Path(argv[1])
    else:
        path = Path(__file__).resolve().parent / "cert_c22a.json"

    start = time.perf_counter_ns()
    try:
        asserts, floats = ast_self_check()
        print("AST self-check: ast.Assert = %d, float literals = %d" % (asserts, floats))
        print("Python optimize flag: %d, Arb digits: %d" % (sys.flags.optimize, ctx.dps))
        cert = json.loads(path.read_text(encoding="utf-8"),
                          object_pairs_hook=no_duplicates)
        result = verify(cert)
    except Reject as reason:
        print("VERDICT: REJECTED - %s" % reason)
        return 1

    count, lo, hi = result["axis"]
    print("Exact: (1 - r) * E == K, and the factored forms match")
    print("F > 0 on [0,1]: %d intervals" % result["f_count"])
    print("U(r,0): one simple root in [%s, %s], A > 0 there: %d intervals"
          % (lo, hi, count))
    print("Phi > 0, E > 0, (A,U) != (0,0) on [0,1]^2: %d boxes" % result["boxes"])
    print("V/pi      = %s" % result["V"].str(40))
    print("H_lo/pi   = %s" % result["H"].str(40))
    print("C_22a    <= %s" % result["bound"].str(40))
    print("Certified: C_22a < %d/%d < %d/%d"
          % (cert["target_num"], cert["target_den"], PREVIOUS_NUM, PREVIOUS_DEN))
    print("Certificate checks took %d ms"
          % ((time.perf_counter_ns() - start) // 1000000))

    print("Negative controls:")
    rejected, total = negative_controls(cert)
    print("Controls rejected: %d/%d" % (rejected, total))
    print("Total %d ms" % ((time.perf_counter_ns() - start) // 1000000))
    if rejected != total:
        print("VERDICT: FAILED - a planted error was accepted")
        return 1
    print("VERDICT: ACCEPTED")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
