#!/usr/bin/env python3
"""Verifier 2 for the C_116a (Lieb-Oxford) certificate. python-flint: exact fmpq and Arb balls.

    python3 -B -O verify_v2_arb.py cert.json
    python3 -B -O verify_v2_arb.py --self-test

Independent of verify_v1.py: no shared code, tables or helper names. All seven stages are done here.

  1  Rogers constant from Arb's pi, sqrt and atan
  2  variance lemma by exact Sturm sequences over the rationals (fmpq_poly), no root sampling
  3  pair budget in exact rationals, every inclusive radius prefix
  4  coverage and packing. The deficit H(T) uses the inner integral in closed form and the exact
     level T = r_cut/r_p, and B_c >= (m_in - m_out) T^3 is tested on every active row
  5  bounded densities. Azimuth shares come from Arb's arccos, with no cosine table
  6  spikes. Squared distances and activation tests are exact rationals, contractions are arb_mat
  7  final cube root in Arb

Arb is ball arithmetic: midpoints are floating-point numbers of 80 bits, and every ball carries a
rigorous error radius. Each ball below encloses one real number that is itself a bound proved in
PROOF.md. Comparisons are accepted only when certain. In an undecided case the code takes a bound
that is valid either way, or rejects.
"""

import copy
import hashlib
import json
import multiprocessing
import os
import sys
import time
from bisect import bisect_left, bisect_right

import flint
from flint import arb, arb_mat, fmpq, fmpq_poly, fmpz

PREC = 80
CLAIM = (fmpq(3320, 10 ** 9), fmpq(1450787406802, 10 ** 12))
RADIAL_BINS = 200
COLUMN_QUOTA = 1500000
ZERO, UNIT, MINUS = arb(0), arb(1), arb(-1)
flint.ctx.prec = PREC


class Rejected(ValueError):
    """The certificate failed a check. The first argument names the stage."""


def ensure(ok, stage, note=""):
    if not ok:
        raise Rejected(stage + " | " + str(note))


# ------------------------------------------------------------------ reading the certificate

def unique_object(members):
    seen = set()
    for key, _ in members:
        ensure(key not in seen, "input", "repeated key " + key)
        seen.add(key)
    return dict(members)


def refuse_token(token):
    raise Rejected("input | number " + token + " is not an integer")


def decode(blob):
    return json.loads(blob, object_pairs_hook=unique_object, parse_float=refuse_token,
                      parse_constant=refuse_token)


def get_int(x, least, most):
    ensure(type(x) is int and least <= x <= most, "input", "bad integer " + repr(x)[:40])
    return x


def get_q(x):
    ensure(type(x) is str and x.count("/") == 1 and len(x) <= 160, "input", "bad rational")
    num, den = x.split("/")
    digits = num[1:] if num[:1] == "-" else num
    ensure(all(p and p.isascii() and p.isdigit() for p in (digits, den)), "input", "bad rational " + x[:40])
    ensure(den[0] != "0" and (digits == "0" or digits[0] != "0"), "input", "bad rational " + x[:40])
    return fmpq(int(num), int(den))


def get_list(x, size=None):
    ensure(type(x) is list and (size is None or len(x) == size), "input", "list of the wrong length")
    return x


def get_fields(x, names):
    ensure(type(x) is dict and sorted(x) == sorted(names.split()), "input", "unexpected fields")
    return x


class Certificate:
    """Validated certificate. All entries are checked, including those no later stage reads."""

    def __init__(self, doc):
        get_fields(doc, "schema name delta upper_bound mu kappa rs z0 dball r_cut tau rho vc share "
                        "variance row_tiers spike_tiers rows")
        ensure(doc["schema"] == "c116a_lieb_oxford_exact_cert_v1" and type(doc["name"]) is str,
               "input", "schema tag")
        for key in "delta upper_bound mu kappa rs dball r_cut tau".split():
            setattr(self, key, get_q(doc[key]))
        self.z0 = get_int(doc["z0"], 5, 5)
        self.rho = [get_q(x) for x in get_list(doc["rho"])]
        self.vc = [get_q(x) for x in get_list(doc["vc"])]
        ensure(self.rho and self.vc, "input", "empty pair table")
        self.share = [[get_int(x, 0, 10000) for x in get_list(line, len(self.vc))]
                      for line in get_list(doc["share"], len(self.rho))]
        weights = get_fields(doc["variance"], "N scale table")
        self.bins = get_int(weights["N"], 1, 400)
        scale = get_int(weights["scale"], 1, 10 ** 15)
        self.eps_lam = {}
        for i, line in enumerate(get_list(weights["table"], self.bins)):
            for k, cell in enumerate(get_list(line, self.bins - i)):
                e, l = get_list(cell, 2)
                self.eps_lam[i, i + k] = (fmpq(get_int(e, 0, scale), scale),
                                          fmpq(get_int(l, 0, 10 ** 18), scale))
        self.meshes = [tuple(get_int(x, 1, 4000) for x in get_list(t, 5))
                       for t in get_list(doc["row_tiers"])]
        self.spike_meshes = [tuple(get_int(x, 1, 4000) for x in get_list(t, 5))
                             for t in get_list(doc["spike_tiers"])]
        ensure(self.meshes and self.spike_meshes, "input", "missing meshes")
        self.rows = [self.read_row(row) for row in get_list(doc["rows"])]
        ensure(len(self.rows) > 1, "input", "too few rows")

    def read_row(self, row):
        get_fields(row, "rp bp rmax lam y0 y1 m_in m_out tier spikes")
        out = {k: get_q(row[k]) for k in "rp bp rmax lam y0 y1 m_in m_out".split()}
        out["mesh"] = self.meshes[get_int(row["tier"], 0, len(self.meshes) - 1)]
        out["witnesses"] = [self.read_witness(w) for w in get_list(row["spikes"])]
        return out

    def read_witness(self, w):
        ensure(type(w) is dict and type(w.get("m")) is str, "input", "witness")
        extra = {"c": "c", "r1": "qt qa", "f": "q"}.get(w["m"])
        ensure(extra is not None, "input", "witness mode")
        get_fields(w, "i j st m s " + extra)
        first = get_int(w["i"], 0, RADIAL_BINS - 1)
        last = get_int(w["j"], first + 1, RADIAL_BINS)
        kind = get_int(w["st"], 0, len(self.spike_meshes) - 1)
        nt, na = self.spike_meshes[kind][:2]
        big = 10 ** 9
        if w["m"] == "c":
            q = fmpq(get_int(w["c"], 0, big), 10 ** 4)
            table = [[q] * na for _ in range(nt)]
        elif w["m"] == "r1":
            u = [get_int(x, 0, big) for x in get_list(w["qt"], nt)]
            v = [get_int(x, 0, big) for x in get_list(w["qa"], na)]
            table = [[fmpq(x * y, 10 ** 8) for y in v] for x in u]
        else:
            table = [[fmpq(get_int(x, 0, big), 10 ** 4) for x in get_list(line, na)]
                     for line in get_list(w["q"], nt)]
        return first, last, kind, fmpq(get_int(w["s"], 1, big), 1000), table


# ------------------------------------------------------------------ stages 1 and 7

def audit_constants(cert):
    root2 = arb(2).sqrt()
    varkappa = 6 * root2 * (arb.pi() / 3 - root2.atan())
    ensure(varkappa < arb(cert.kappa) and cert.kappa < 1, "constant-rogers", varkappa.str(25))
    ensure(cert.mu == fmpq(1, 25000) and cert.dball == fmpq(7, 2) and cert.r_cut == fmpq(27, 25),
           "constant-parameters", "mu, D_0 or r_cut")
    ensure(cert.rs > 0 and cert.rs ** 2 > fmpq(3, 2), "constant-parameters", "r_s")
    ensure(fmpq(1, 5) < cert.tau < 1, "constant-parameters", "tau")
    ensure(0 < cert.delta < fmpq(9, 10), "constant-parameters", "delta")
    return varkappa


def audit_endpoint(cert):
    value = arb(fmpq(9, 10) - cert.delta) * (4 * arb.pi() / 3).root(3)
    ensure(value < arb(cert.upper_bound), "endpoint", value.str(25))
    return value


# ------------------------------------------------------------------ stage 2

def sturm_positive(poly, a, b, note):
    """Proves poly > 0 on [a,b]: positive end values and no root by Sturm's theorem."""
    ensure(a < b and poly(a) > 0 and poly(b) > 0, "variance", note + ": sign at an endpoint")
    chain = [poly, poly.derivative()]
    while chain[-1].degree() > 0:
        rest = chain[-2] % chain[-1]
        if rest == 0:
            break
        chain.append(-rest)

    def changes(x):
        signs = [value > 0 for value in (p(x) for p in chain) if value != 0]
        return sum(s != t for s, t in zip(signs, signs[1:]))

    ensure(changes(a) == changes(b), "variance", note + ": root inside")


def audit_pointwise(e, l):
    """b*eta - e*eta^2 <= (1-e)d + l*e' for all b, eta in [0,1]: PROOF, inequality (4.3)."""
    ensure(0 < e <= fmpq(1, 2) and l >= 0, "variance", "weight domain")
    if e == fmpq(1, 2):
        return  # middle coefficient (1-x)^2 (1-e+2l+lx) is nonnegative
    x = fmpq_poly([0, 1])
    outer = (1 - x) ** 2 * (1 - e + 2 * l + l * x) + e * x ** 2
    middle = outer - x ** 2 * fmpq(1, 2)
    discriminant = outer * l * x ** 3 - middle ** 2
    left, right = fmpq(0), fmpq(1)
    ensure(middle(left) > 0 and middle(right) < 0, "variance", "pointwise bracket")
    for _ in range(48):
        half = (left + right) / 2
        if middle(half) > 0:
            left = half
        else:
            right = half
    sturm_positive(middle, fmpq(0), left, "pointwise, middle coefficient")
    sturm_positive(discriminant, left, fmpq(1), "pointwise, discriminant")


def supply_polynomials(tau):
    x = fmpq_poly([0, 1])
    w = (1 - x ** 4).integral()
    w6 = (x ** 6 * (1 - x ** 4)).integral()

    def beyond(start):
        # (1/4) int_start^1 (1-a^4) z^6 (3 - 2 z^3/a^3) da as a polynomial in z = x
        inverse_cubes = (start ** (-2) + start ** 2) / 2 - 1
        return (3 * (w(fmpq(1)) - w(start)) * x ** 6 - 2 * inverse_cubes * x ** 9) / 4

    below = beyond(tau)
    # start = z: x^9 * ((x^-2 + x^2)/2 - 1) = (x^7 + x^11)/2 - x^9
    above = (w6 - w6(tau) + 3 * x ** 6 * (w(fmpq(1)) - w)
             - 2 * ((x ** 7 + x ** 11) * fmpq(1, 2) - x ** 9)) / 4
    ensure(below(tau) == above(tau), "variance", "supply jump")
    return below, above


def audit_variance(cert):
    x = fmpq_poly([0, 1])
    for e, l in set(cert.eps_lam.values()):
        audit_pointwise(e, l)
    count, tau = cert.bins, cert.tau
    below, above = supply_polynomials(tau)
    cdf = (3 * x - x ** 3) / 2
    tail = 1 - cdf
    lower_mass = (3 * x ** 2 * cdf).integral()
    upper_mass = (3 * x ** 2 * tail).integral()
    node = [fmpq(i, count) for i in range(count + 1)]
    spent, pieces = fmpq(0), 0
    for i in range(count):
        a, b = node[i], node[i + 1]
        up_e = up_l = fmpq_poly([0])
        down = fmpq_poly([0])
        for j in range(count):
            if j >= i:
                e, l = cert.eps_lam[i, j]
                part = upper_mass(node[j + 1]) - (upper_mass if j == i else fmpq_poly([upper_mass(node[j])]))
                up_e, up_l = up_e + (1 - e) * part, up_l + l * part
            if j <= i:
                e = cert.eps_lam[j, i][0]
                part = (lower_mass if j == i else fmpq_poly([lower_mass(node[j + 1])])) - lower_mass(node[j])
                down += e * part
        flux = (3 * x ** 4 * (2 * cdf * up_e + 2 * tail * down)).integral()
        flux += spent - flux(a)
        spent = flux(b)
        demand = flux + fmpq(3, 4) * x ** 5 * (2 * cdf * up_l)
        for lo, hi, supply in ((a, min(b, tau), below), (max(a, tau), b, above)):
            if lo < hi:
                gap = supply - demand
                if lo == 0:
                    gap, rest = divmod(gap, x ** 6)
                    ensure(rest == 0, "variance", "factor z^6")
                sturm_positive(gap, lo, hi, "bin " + str(i))
                pieces += 1
    return len(set(cert.eps_lam.values())), pieces


# ------------------------------------------------------------------ stage 3

def audit_pairs(cert):
    """Each inclusive prefix of radii <= r must fit below a = min(tau, r/2)."""

    def measure(a):
        return fmpq(3, 10) * (a ** 3 / 3 - a ** 7 / 7)

    ensure(all(r >= cert.r_cut for r in cert.rho) and all(t >= 0 for t in cert.vc), "pair-prefix", "domain")
    ensure(len(set(map(str, cert.rho))) == len(cert.rho), "pair-prefix", "repeated radius")
    ensure(sum(map(sum, cert.share)) == 10000, "pair-prefix", "total is not 10000")
    whole_budget = measure(cert.tau)
    table = []
    for r in sorted(cert.rho):
        units = sum(sum(line) for q, line in zip(cert.rho, cert.share) if q <= r)
        room = measure(min(cert.tau, r / 2)) / whole_budget * 10000
        ensure(units <= room, "pair-prefix", "radius " + str(r) + " needs " + str(units))
        table.append((r, units, int(room.floor())))
    terms = [(r, t, fmpq(2 * s, 30000) * whole_budget / r ** 4)
             for r, line in zip(cert.rho, cert.share) for t, s in zip(cert.vc, line) if s]
    return sorted(terms, key=lambda q: q[0]), table


# ------------------------------------------------------------------ stage 4

def rogers_deficit(level, steps=1200):
    """H(T) = 2 int_0^1 h(t) dt with h(t) = int_0^t (1 - T^3 (A + w^2/6)^(-3/2))_+ dw, A = 1 + t^2/3.

    The inner primitive is w - T^3 w/(A sqrt(A + w^2/6)). h is nondecreasing, so right endpoints
    give an upper bound.
    """
    cube = arb(level) ** 3
    total = ZERO
    for k in range(1, steps + 1):
        t = fmpq(k, steps)
        base = 1 + t * t / 3
        if base + t * t / 6 <= level * level:
            continue
        gap = 6 * (level * level - base)
        start = arb(gap).sqrt() if gap > 0 else ZERO
        ball_a, ball_t = arb(base), arb(t)

        def primitive(w):
            return w - cube * w / (ball_a * (ball_a + w * w / 6).sqrt())

        total += primitive(ball_t) - primitive(start)
    value = 2 * total / steps
    ensure(value > 0 and value < 1, "packing", "deficit")
    return value


def packing_floor(cert, row):
    """Lower bound (ball) for mu (C_i - 1) without its density integrals, and the slack in (6.3)."""
    ball_radius = row["rp"]
    if ball_radius == 0:
        return -arb(cert.mu), None
    fall = row["m_in"] - row["m_out"]
    slack = None
    promise = arb(row["m_in"])
    if fall > 0 and cert.rs * ball_radius > cert.r_cut:
        level = cert.r_cut / ball_radius
        ensure(level >= 1, "packing", "cutoff inside the ball")
        promise -= arb(fall) * rogers_deficit(level)
    promise /= arb(cert.kappa)
    if fall > 0 and cert.rs * ball_radius > cert.r_cut:
        slack = promise - arb(fall * level ** 3)
        ensure(slack >= 0, "weighted-monotonicity", slack.str(8))
    cube = arb(ball_radius ** 3)
    return arb(cert.mu) * (cube - 1 + cube * (promise - arb(row["m_in"]))), slack


def audit_row_shape(cert, index, row):
    label = "row " + str(index)
    ensure(0 <= row["rp"] < 1 and cert.rs * row["rp"] <= 2, "row-shape", label)
    ensure(0 <= row["m_out"] <= row["m_in"] <= 1, "row-shape", label)
    if index == 0:
        ensure(row["rp"] > 0 and all(row[k] == 0 for k in "bp rmax lam y0 y1".split()), "row-shape", label)
        return 0
    ensure(row["rp"] < row["bp"] < row["rmax"] < 1 and 0 < row["lam"] <= 1, "row-shape", label)
    rings = row["mesh"][4]
    # 1 - y0 - y1 k/nr is affine in k, so its two ends decide
    ensure(all(0 < 1 - row["y0"] - row["y1"] * fmpq(k, rings) < 1 for k in (1, rings)), "row-shape",
           label + " excess")
    return rings


def audit_cover(cert):
    edge, rings = fmpq(0), 0
    for index, row in enumerate(cert.rows):
        ensure(row["bp"] == edge, "cover", "row " + str(index))
        rings += audit_row_shape(cert, index, row)
        edge = row["rp"]
    ensure(edge == 0, "cover", "zero is not reached")
    return rings


# ------------------------------------------------------------------ stage 5

def angle_ceiling(y):
    """Upper bound of arccos(clip(y)) when the ball y is not certainly inside (-1,1)."""
    if y >= UNIT:
        return ZERO
    low = y.lower()
    return low.acos() if low > MINUS and low < UNIT else arb.pi()


def angle_floor(y):
    if y <= MINUS:
        return arb.pi()
    high = y.upper()
    return high.acos() if high < UNIT and high > MINUS else ZERO


class Direction:
    """cos and sin of a polar angle whose cosine is an exact rational."""
    __slots__ = ("q", "cos", "sin", "csc", "polar")

    def __init__(self, q):
        self.q, self.cos = q, arb(q)
        rest = 1 - q * q
        ensure(rest >= 0, "geometry", "cosine")
        self.polar = rest == 0
        self.sin = arb(rest).sqrt()
        self.csc = None if self.polar else 1 / self.sin


def widest_at(balls, ring, cell):
    product = ring.cos * cell.cos
    if ring.polar or cell.polar:
        return [ZERO if h > product else arb.pi() for h in balls]
    scale = ring.csc * cell.csc
    values = [(h - product) * scale for h in balls]
    # The values increase. Only a run that is certain at both ends uses arccos directly, and a ball
    # that still crosses +-1 would give NaN, which fails every later comparison.
    a = bisect_right(values, MINUS)
    b = max(a, bisect_left(values, UNIT))
    while a < b and not values[a] > MINUS:
        a += 1
    while b > a and not values[b - 1] < UNIT:
        b -= 1
    return ([angle_ceiling(y) for y in values[:a]] + [y.acos() for y in values[a:b]]
            + [angle_ceiling(y) for y in values[b:]])


def cotangent_values(balls, ring, cell):
    """(cos G - cos A cos B)/(sin A sin B), with +2 or -2 standing for the infinite value at a pole."""
    product = ring.cos * cell.cos
    if ring.polar or cell.polar:
        return [arb(-2) if h < product else arb(2) for h in balls]
    scale = ring.csc * cell.csc
    return [(h - product) * scale for h in balls]


def larger(x, y):
    return x if x >= y else y if y >= x else x.max(y)


def side_peak(knots, balls, unit, ring0, ring1, cell):
    """Largest cotangent value over the ring at a fixed cell angle. It falls, then rises, in cos A."""
    if cell.q <= 0:
        return cotangent_values(balls, ring1, cell)
    a = bisect_right(knots, cell.q / (ring1.q * unit))
    b = max(a, bisect_left(knots, cell.q / (ring0.q * unit)))
    middle = [larger(x, y) for x, y in zip(cotangent_values(balls[a:b], ring0, cell),
                                           cotangent_values(balls[a:b], ring1, cell))] if b > a else []
    return cotangent_values(balls[:a], ring0, cell) + middle + cotangent_values(balls[b:], ring1, cell)


def widest_angles(knots, balls, unit, ring0, ring1, cell0, cell1):
    """Upper bounds of the half-azimuth over a ring x cell, for cos G = knot*unit in [0,1).

    Regime changes are located by exact rational comparisons with the knots.
    """
    if ring1.q <= cell1.q:
        pivot, one, two, other = ring1, cell1, cell0, (ring1, cell0)
    else:
        pivot, one, two, other = cell1, ring1, ring0, (ring0, cell1)
    size = len(knots)
    first = bisect_right(knots, pivot.q / (one.q * unit)) if one.q > 0 else size
    second = bisect_left(knots, pivot.q / (two.q * unit)) if two.q > 0 else size
    second = max(first, second)
    out = widest_at(balls[:first], ring1, cell1)
    if second > first:
        square, scale = pivot.cos * pivot.cos, pivot.csc
        for h in balls[first:second]:
            y = (h * h - square).sqrt() * scale
            out.append(y.acos() if y < UNIT else angle_ceiling(y) if y.is_finite() else arb.pi())
    if second < size:
        out += widest_at(balls[second:], other[0], other[1])
    return out


def narrowest_angles(knots, balls, unit, ring0, ring1, cell0, cell1):
    """Lower bounds of the half-azimuth. The largest cotangent value sits at a corner."""
    best = side_peak(knots, balls, unit, ring0, ring1, cell0)
    split = bisect_right(knots, ring0.q / (cell1.q * unit)) if cell1.q > 0 else len(knots)
    if split < len(knots):
        extra = side_peak(knots[split:], balls[split:], unit, ring0, ring1, cell1)
        best[split:] = [larger(x, y) for x, y in zip(best[split:], extra)]
    return [y.acos() if y > MINUS and y < UNIT else angle_floor(y) for y in best]


def first_certain(balls, level):
    """Least index found such that balls[index] >= level is certain (the list increases)."""
    k = bisect_left(balls, level)
    while k < len(balls) and not balls[k] >= level:
        k += 1
    return k


def last_certain(balls, level):
    """Number of leading entries that are certainly <= level."""
    k = bisect_right(balls, level)
    while k > 0 and not balls[k - 1] <= level:
        k -= 1
    return k


def radial_partition(cert, row):
    n0, n1, n2 = row["mesh"][:3]
    points = {}
    for lo, hi, n in ((fmpq(0), fmpq(3, 4), n0), (fmpq(3, 4), fmpq(39, 20), n1), (fmpq(39, 20), fmpq(2), n2)):
        for k in range(n + 1):
            q = lo + (hi - lo) * fmpq(k, n)
            points[int(q.p), int(q.q)] = q
    for q in [row["rp"], cert.rs * row["rp"], 2 * row["rmax"], cert.r_cut] + cert.rho + cert.vc:
        if 0 <= q <= 2:
            points[int(q.p), int(q.q)] = q
    return sorted(points.values())


def polar_partition(count):
    out = []
    for j in range(count + 1):
        u = fmpq(2 * j, count) - 1
        out.append(u * (3 - u * u) / 2)
    return out


def ring_terms(row):
    """For each ring: r, cos range, the three coefficients of (7.4)."""
    out = []
    count, plane, reach = row["mesh"][4], row["bp"], row["rmax"]
    previous = fmpq(1)
    for k in range(1, count + 1):
        r = plane + (reach - plane) * fmpq(k, count)
        cosine = plane / r
        inner = r ** 3
        excess = (1 - inner) * (1 - row["y0"] - row["y1"] * fmpq(k, count))
        filled = inner + excess
        ensure(0 < excess and filled < 1 and 0 < cosine < previous, "row-shape", "ring")
        root = arb(filled).root(3)
        phi = (1 - root) ** 2 * (2 + root) / (2 * arb(r))
        steep = (1 / (root * root) - 1) / (2 * arb(r))
        alpha = arb((previous - cosine) / 2 * row["lam"] * r / (1 - r)) * phi
        thin = arb((1 - r) * (2 + r) / (2 * (1 + r + r * r)))
        out.append((r, cosine, previous, alpha * (phi / 2 + steep * arb(excess)), alpha * steep, alpha * thin))
        previous = cosine
    return out


def kernel_columns(row, knots, cells, matters):
    """Cell bounds of pi*K and pi*W for the given polar cells, as [cell][radial].

    matters[i] is a threshold: W is needed at radial cell i only if the sum of all ring weights,
    which bounds W because shares are at most one, is not certainly below it.
    """
    count = len(knots) - 1
    near, far = knots[:-1], knots[1:]
    k_table = [[ZERO] * count for _ in cells]
    w_table = [[ZERO] * count for _ in cells]
    if row["bp"] == 0:
        return k_table, w_table
    steps = [[ZERO] * (count + 1) for _ in cells]
    near_ball, far_ball = [arb(v) for v in near], [arb(v) for v in far]
    half = [v / 2 for v in near_ball]
    lows, highs = [Direction(a) for a, _ in cells], [Direction(b) for _, b in cells]
    ring1 = Direction(fmpq(1))
    one_half, circle = fmpq(1, 2), arb.pi()
    rings = ring_terms(row)
    ceiling = sum((ring[5] for ring in rings), ZERO)
    wanted = [i for i, limit in enumerate(matters) if limit is None or not ceiling <= limit]
    runs = []
    for i in wanted:
        if runs and runs[-1][1] == i:
            runs[-1][1] = i + 1
        else:
            runs.append([i, i + 1])
    for r, cosine, _, _, k_coef, w_coef in rings:
        ring0 = Direction(cosine)
        unit = 1 / (2 * r)
        ball = arb(unit)
        inner = [v * ball for v in near_ball]
        outer = [v * ball for v in far_ball]
        inner_cap, outer_cap = bisect_left(near, 2 * r), bisect_left(far, 2 * r)
        for j, (cell0, cell1) in enumerate(zip(lows, highs)):
            if cell1.q < ring0.q:
                void = ring0.cos * cell1.cos + ring0.sin * cell1.sin
            elif cell0.q > ring1.q:
                void = ring1.cos * cell0.cos + ring1.sin * cell0.sin
            else:
                void = None
            full = ring1.cos * cell1.cos - ring1.sin * cell1.sin
            end = inner_cap if void is None else min(inner_cap, first_certain(inner, void))
            begin = min(last_certain(inner, full), end)
            if begin:
                steps[j][begin] += k_coef
            if end > begin:
                got = widest_angles(near[begin:end], inner[begin:end], unit, ring0, ring1, cell0, cell1)
                line = k_table[j]
                line[begin:end] = [y + k_coef * g for y, g in zip(line[begin:end], got)]
            # annulus: upper share for v/2 minus lower share for v/(2r)
            opening = 0
            if ring0.q + cell0.q >= 0:
                opening = last_certain(outer, ring0.cos * cell0.cos - ring0.sin * cell0.sin)
            closing = count if void is None else first_certain(half, void)
            solid = last_certain(half, full)
            for run_start, run_end in runs:
                begin, end = max(opening, run_start), min(closing, run_end)
                if end <= begin:
                    continue
                mid = min(max(solid, begin), end)
                wide = [circle] * (mid - begin) + widest_angles(near[mid:end], half[mid:end], one_half,
                                                                ring0, ring1, cell0, cell1)
                stop = min(max(outer_cap, begin), end)
                slim = narrowest_angles(far[begin:stop], outer[begin:stop], unit, ring0, ring1, cell0, cell1)
                line = w_table[j]
                for i, g in enumerate(wide):
                    if i < len(slim):
                        g = g - slim[i]
                        if g <= ZERO:
                            continue
                    line[begin + i] += w_coef * g
        ring1 = ring0
    for line, step in zip(k_table, steps):
        running = ZERO
        for i in range(count - 1, -1, -1):
            running += step[i + 1]
            line[i] = line[i] + running * circle
    return k_table, w_table


def rare_loss(q, slope):
    """sup over 0 <= y <= 1 of slope*y - q*y^2, or an upper bound of it."""
    if 2 * q <= slope:
        return slope - q
    ensure(q > 0, "geometry", "undecided curvature")
    return slope * slope / (4 * q)


def dense_pieces(cert, terms, v1, v2, inside):
    """Affine-quadratic minorants of T(v,z) + mu (z^(4/3)-1) 1_inside on intervals of x = z - 1."""
    ceiling = fmpq(cert.z0)
    marks = [fmpq(1), fmpq(3, 2), fmpq(2), fmpq(5, 2), fmpq(3), fmpq(4), ceiling]
    alive = []
    for r, t, weight in terms:
        if r < v2:
            continue
        cap = min((r / v2) ** 3, ceiling)
        w = min(r, t)
        on = fmpq(1) if w <= v1 else ceiling if v1 == 0 else min((w / v1) ** 3, ceiling)
        marks += [cap, on]
        alive.append((arb(weight / v2), cap, on, arb((cap - 1) ** 2)))
    marks.sort()
    mu = arb(cert.mu)
    out = []
    for a, b in zip(marks, marks[1:]):
        if a == b:
            continue
        quad, flat, slope = ZERO, ZERO, ZERO
        some = False
        for weight, cap, on, height in alive:
            if on <= a:
                if cap > a:
                    quad += weight
                    some = True
                else:
                    flat += weight * height
        if inside:
            u = arb(a).root(3)
            slope = mu * 4 * u / 3
            flat += slope - mu * (1 + u ** 4 / 3)
        xa, xb = arb(a - 1), arb(b - 1)
        out.append((quad if some else None, flat, slope, xa, xb, 2 * quad * xa, 2 * quad * xb,
                    quad * xa * xa + flat, quad * xb * xb + flat))
    return out


def crowd_loss(kernel, pieces):
    best = ZERO
    for quad, flat, slope, xa, xb, turn_a, turn_b, cost_a, cost_b in pieces:
        rate = kernel - slope
        if quad is None:
            value = rate * xb - flat
            if not rate >= ZERO:
                value = value.max(rate * xa - flat)
        elif rate <= turn_a:
            value = rate * xa - cost_a
        elif rate >= turn_b:
            value = rate * xb - cost_b
        else:
            value = rate * rate / (4 * quad) - flat
        if not value <= best:
            best = value if value >= best else best.max(value)
    return best


def freeze(x):
    """An exact upper end as integers, to pass between processes."""
    man, exp = x.upper().man_exp()
    return int(man), int(exp)


def thaw(pair):
    return arb(pair)


def row_columns(cert, terms, index, lo, hi):
    """Loss integral over the polar cells lo..hi-1 and the radial maxima of K there."""
    row = cert.rows[index]
    knots = radial_partition(cert, row)
    polar = polar_partition(row["mesh"][3])
    ensure(polar[0] == -1 and polar[-1] == 1 and all(a < b for a, b in zip(polar, polar[1:])), "geometry", "polar")
    cells = list(zip(polar[lo:hi], polar[lo + 1:hi + 1]))
    widths = [arb((b - a) / 2) for a, b in cells]
    mu = arb(cert.mu)
    slope, curve, over_pi = 4 * mu / 3, 2 * mu / 9, 1 / arb.pi()
    shell_end = cert.rs * row["rp"]
    zones, matters = [], []
    for v1, v2 in zip(knots, knots[1:]):
        zone = 0 if v2 <= row["rp"] else 1 if v1 >= row["rp"] and v2 <= shell_end else 2
        ensure(zone < 2 or v1 >= shell_end, "geometry", "cell straddles a radius")
        offset = mu * arb((row["m_in"] if v2 <= cert.r_cut else row["m_out"]) - 1)
        minus = arb(sum((q for r, t, q in terms if r >= v2 and t >= v2), fmpq(0)) / v2)
        zones.append((zone, offset, minus))
        # For W <= limit the loss at z < 1 vanishes. In the shell this needs offset + G_0 <= 0,
        # that is c_- - W + 2 mu/9 >= slope^2/(-4 offset) and 2(c_- - W + 2 mu/9) >= slope.
        limit = None
        if zone == 2:
            limit = minus
        elif zone == 1 and offset < 0:
            limit = minus - (slope * slope / (-4 * offset)).max(slope / 2)
        matters.append(limit)
    k_table, w_table = kernel_columns(row, knots, cells, matters)
    loss, loss_zero, peaks = ZERO, ZERO, []
    for i, (v1, v2) in enumerate(zip(knots, knots[1:])):
        zone, offset, minus = zones[i]
        pieces = dense_pieces(cert, terms, v1, v2, zone == 0)
        volume = arb(v2 ** 3 - v1 ** 3)
        if lo == 0 and zone < 2:
            bare = rare_loss(minus + curve, slope)
            loss_zero += volume * (bare if zone == 0 else (offset + bare).max(ZERO))
        peak, line, known = ZERO, ZERO, None
        for j, width in enumerate(widths):
            kernel = k_table[j][i]
            if kernel is ZERO or kernel.is_zero():
                high, kernel = ZERO, ZERO
            elif known is not None and known[0] is kernel:
                high = known[1]
            else:
                kernel = kernel * over_pi
                high = crowd_loss(kernel, pieces)
                if not kernel <= peak:
                    peak = peak.max(kernel)
            w = w_table[j][i] * over_pi - minus
            if zone == 2:
                low = w
            else:
                low = rare_loss(curve - w, slope)
                if zone == 1:
                    low = (offset + low).max(w)
            line += width * (high if high >= low else low if low >= high else high.max(low))
        loss += volume * line
        peaks.append(freeze(peak))
    return freeze(loss), freeze(loss_zero), peaks


def assemble_row(cert, index, parts):
    """Phi - delta (lower end), n (upper end) and the bin maxima of K and K^s."""
    row = cert.rows[index]
    knots = radial_partition(cert, row)
    loss = sum((thaw(p[0]) for p in parts), ZERO)
    loss_zero = sum((thaw(p[1]) for p in parts), ZERO)
    energy = sum((t[3] for t in ring_terms(row)), ZERO) if row["bp"] > 0 else ZERO
    pack = packing_floor(cert, row)[0]
    margin = energy + pack - loss - arb(cert.delta)
    ensure(margin >= 0, "row", "Phi < delta on row " + str(index) + ": " + margin.str(8))
    need = arb(cert.delta) - pack + loss_zero
    shift = 4 * arb(cert.mu) / 3 * arb(cert.z0).root(3)
    kernel_bins, spike_bins = [ZERO] * RADIAL_BINS, [ZERO] * RADIAL_BINS
    for i, (v1, v2) in enumerate(zip(knots, knots[1:])):
        peak = ZERO
        for part in parts:
            peak = peak.max(thaw(part[2][i])).upper()
        spike = (peak - shift).upper() if v2 <= row["rp"] else peak
        for b in range(int((100 * v1).floor()), min(int((100 * v2).ceil()), RADIAL_BINS)):
            kernel_bins[b] = kernel_bins[b].max(peak).upper()
            spike_bins[b] = spike_bins[b].max(spike).upper()
    return margin.lower(), need.upper(), kernel_bins, spike_bins


# ------------------------------------------------------------------ stage 6

class SpikeMesh:
    """Witness-independent tables for one spike mesh."""

    def __init__(self, cert, mesh):
        nt, na, nd, nx, nz = self.mesh = mesh
        low, high = fmpq(584804, 10 ** 6), fmpq(19, 20)
        ensure(low ** 3 * cert.z0 >= 1, "constant-parameters", "theta range")
        self.theta = [low + (high - low) * fmpq(k, nt) for k in range(nt + 1)]
        self.radius = [fmpq(1, 5) + (cert.tau - fmpq(1, 5)) * fmpq(k, na) for k in range(na + 1)]
        ball = cert.dball ** (-3)

        def moment(x, y, n):
            return (y ** n - x ** n) / n

        a_pairs = list(zip(self.radius, self.radius[1:]))
        gain = [(moment(a, b, 4) - moment(a, b, 8)) / 2 for a, b in a_pairs]
        toll = [(moment(a, b, 1) - moment(a, b, 5)) / 2 for a, b in a_pairs]
        self.gain, self.toll = [], []
        for x, y in zip(self.theta, self.theta[1:]):
            self.gain.append([arb(ball * moment(x, y, -4) * g) for g in gain])
            self.toll.append([arb(2 * ball * moment(x, y, -7) * g) for g in toll])
        self.step = 2 * high * cert.tau / nd
        self.overlap = []
        for y in self.theta[1:]:
            lines = []
            for b in self.radius[1:]:
                for k in range(nd + 1):
                    x = self.step * k / (b * y)
                    lines.append(arb(1 - 3 * x / 4 + x ** 3 / 16) if x < 2 else ZERO)
            self.overlap.append(arb_mat(na, nd + 1, lines))
        z = [1 + (cert.z0 - 1) * fmpq(k * (k + nz), 2 * nz * nz) for k in range(nz + 1)]
        self.density = arb_mat(nt, nz, [arb(min(fmpq(1), y ** 3 * q)) for y in self.theta[1:] for q in z[1:]])
        self.left, self.right = [arb(q - 1) for q in z[:-1]], [arb(q - 1) for q in z[1:]]
        self.cubes = [arb(b ** 3) for b in self.radius[1:]]
        self.chords = []
        for k in range(nd):
            a, b = self.step * k, self.step * (k + 1)
            # exact integrals of 3 d^2 against the two hat functions on [a,b], times dx/2
            rising = (3 * (b ** 4 - a ** 4) / 4 - a * (b ** 3 - a ** 3)) / (b - a)
            self.chords.append((arb((b ** 3 - a ** 3 - rising) / nx), arb(rising / nx)))


def squared_range(r1, r2, d1, d2, x1, x2):
    """Exact extremes of r^2 + d^2 + 2 r d x over the box."""

    def form(r, d, x):
        return r * r + d * d + 2 * r * d * x

    high = max(form(r, d, x2) for r in (r1, r2) for d in (d1, d2))
    if x1 >= 0:
        return form(r1, d1, x1), high
    on_r = form(r1, max(d1, min(d2, -r1 * x1)), x1)
    on_d = form(max(r1, min(r2, -d1 * x1)), d1, x1)
    return min(on_r, on_d), high


def audit_witness(cert, terms, witness, model, need, reserve, kernel_bins, spike_bins):
    """(required, slack) for the payment inequality (9.6).

    If K^s is zero on the whole interval no payment is required. The inequality is still evaluated,
    with multipliers up to one, and the caller records whether it holds.
    """
    first, last, _, s, table = witness
    top = ZERO
    for b in range(first, last):
        top = top.max(spike_bins[b]).upper()
    required = not top <= 0
    nt, na, nd, nx, nz = model.mesh
    mass = ((need + reserve) / top).lower() if required else 100 * UNIT
    r1, r2 = fmpq(first, 100), fmpq(last, 100)
    limits = [(mass / q).min(UNIT).lower() for q in model.cubes]
    paid, sheets = ZERO, []
    for it in range(nt):
        weights = []
        for ia in range(na):
            k = ZERO
            if r2 / model.theta[it] + model.radius[ia + 1] <= cert.dball:
                k = arb(table[it][ia])
                if not k <= limits[ia]:
                    k = limits[ia]
                paid += model.gain[it][ia] * k * (2 - k)
            weights.append(k * model.toll[it][ia])
        sheets += (arb_mat(1, na, weights) * model.overlap[it]).entries()
    lifted = (arb_mat(nt, nd + 1, sheets).transpose() * model.density).tolist()
    factor = arb(s)
    rings = [(r * r, arb(r), [(t * t, q) for p, t, q in terms if p == r])
             for r in sorted(cert.rho) if any(p == r for p, _, _ in terms)]
    loss = ZERO
    for d in range(nd):
        f1, f2 = lifted[d], lifted[d + 1]
        sum1 = sum2 = ZERO
        for x in range(nx):
            near2, far2 = squared_range(r1, r2, model.step * d, model.step * (d + 1),
                                        fmpq(2 * x, nx) - 1, fmpq(2 * x + 2, nx) - 1)
            far = arb(far2).sqrt()
            live = []
            for square, radius, members in rings:
                if square >= far2:
                    weight = sum((q for t2, q in members if t2 <= near2), fmpq(0))
                    if weight > 0:
                        live.append((arb(weight) / far, (radius / far) ** 3 - 1))
            tails = [ZERO] * (len(live) + 1)
            for k in range(len(live) - 1, -1, -1):
                tails[k] = tails[k + 1] + live[k][0]
            b0 = int(fmpz(int((10000 * near2).floor())).isqrt())
            b1 = int(fmpz(int((10000 * far2).floor())).isqrt())
            kernel = ZERO
            for value in kernel_bins[b0:b1 + 1]:
                if not value <= kernel:
                    kernel = value
            # F grows with z, and so does the credit. No interval after iz can beat F(last) - s*credit.
            last1, last2 = f1[nz - 1], f2[nz - 1]
            if not live:
                sum1 += last1
                sum2 += last2
                continue
            at, flat = 0, ZERO
            best1 = best2 = ZERO
            for iz, y in enumerate(model.left):
                while at < len(live) and not live[at][1] >= y:
                    q, cap = live[at]
                    cap = cap.min(y)
                    flat += q * cap * cap
                    at += 1
                credit = tails[at] * y * y + flat
                debit = factor * credit
                rest = credit - kernel * model.right[iz]
                if rest >= ZERO:
                    debit += rest
                g1, g2 = f1[iz] - debit, f2[iz] - debit
                if not g1 <= best1:
                    best1 = g1 if g1 >= best1 else best1.max(g1)
                if not g2 <= best2:
                    best2 = g2 if g2 >= best2 else best2.max(g2)
                paidback = factor * credit
                if last1 - paidback <= best1 and last2 - paidback <= best2:
                    break
            sum1 += best1
            sum2 += best2
        loss += model.chords[d][0] * sum1 + model.chords[d][1] * sum2
    slack = paid - loss - (1 + factor) * need
    ensure(slack >= 0 or not required, "spike", "bins " + str(first) + " to " + str(last) + ": " + slack.str(8))
    return required, slack


def audit_spikes(cert, terms, models, index, parts):
    margin, need, kernel_bins, spike_bins = assemble_row(cert, index, parts)
    row = cert.rows[index]
    active = vacuous = surplus = 0
    least, reached = None, set()
    if need <= 0:
        return index, freeze(margin), 0, len(row["witnesses"]), None, 0, 0
    for witness in row["witnesses"]:
        required, slack = audit_witness(cert, terms, witness, models[witness[2]], need, margin, kernel_bins, spike_bins)
        reached.update(range(witness[0], witness[1]))
        if not required:
            vacuous += 1
            surplus += bool(slack >= 0)
        else:
            active += 1
            least = slack if least is None else least.min(slack)
    wanted = [b for b in range(RADIAL_BINS) if not spike_bins[b] <= 0]
    for b in wanted:
        ensure(b in reached, "spike-coverage", "bin " + str(b) + " on row " + str(index))
    return index, freeze(margin), active, vacuous, None if least is None else freeze(least.lower()), len(wanted), surplus


# ------------------------------------------------------------------ running

SHARED = {}


def install(doc, with_spikes):
    flint.ctx.prec = PREC
    cert = Certificate(doc)
    SHARED["cert"] = cert
    SHARED["terms"] = audit_pairs(cert)[0]
    SHARED["models"] = [SpikeMesh(cert, m) for m in cert.spike_meshes] if with_spikes else None


def block_job(job):
    index, lo, hi = job
    return index, lo, row_columns(SHARED["cert"], SHARED["terms"], index, lo, hi)


def spike_job(job):
    index, parts = job
    return audit_spikes(SHARED["cert"], SHARED["terms"], SHARED["models"], index, parts)


def cap_job(index):
    slack = packing_floor(SHARED["cert"], SHARED["cert"].rows[index])[1]
    return index, None if slack is None else slack.lower().str(10), slack is not None and freeze(-slack)


def plan_blocks(cert):
    """Column blocks of similar cost, largest first."""
    jobs = []
    for index, row in enumerate(cert.rows):
        n0, n1, n2, columns, rings = row["mesh"]
        cost = (n0 + n1 + n2) * columns * rings
        count = min(columns, 1 + cost // COLUMN_QUOTA)
        marks = [columns * k // count for k in range(count + 1)]
        jobs += [(-(cost // count), index, a, b) for a, b in zip(marks, marks[1:])]
    return [job[1:] for job in sorted(jobs)]


def run_everything(path):
    begin = time.monotonic_ns()

    def report(text):
        print("[V2 " + str((time.monotonic_ns() - begin) // 10 ** 9).rjust(4) + "s] " + text, flush=True)

    with open(path, "rb") as stream:
        blob = stream.read()
    doc = decode(blob)
    cert = Certificate(doc)
    ensure((cert.delta, cert.upper_bound) == CLAIM, "statement", "delta or endpoint differs from the theorem")
    report("sha256 " + hashlib.sha256(blob).hexdigest() + ", python-flint " + flint.__version__)
    report("stage 1 PASS  Rogers constant " + audit_constants(cert).str(20) + " < " + str(cert.kappa))
    table = audit_pairs(cert)[1]
    pool = multiprocessing.get_context("spawn").Pool(max(1, min(16, (os.cpu_count() or 1) - 2)), install, (doc, True))
    with pool:
        caps = pool.map_async(cap_job, range(len(cert.rows)))
        jobs = plan_blocks(cert)
        blocks = pool.map_async(block_job, jobs, chunksize=1)
        distinct, pieces = audit_variance(cert)
        report("stage 2 PASS  variance N=" + str(cert.bins) + " tau=" + str(cert.tau) + ", exact Sturm: "
               + str(distinct) + " distinct weight pairs, " + str(pieces) + " integrated pieces")
        report("stage 3 PASS  " + str(len(table)) + " inclusive prefixes, tightest radii "
               + ", ".join(str(r) + ": " + str(u) + "<=" + str(m) for r, u, m in table[:3]))
        rings = audit_cover(cert)
        live = [(c[2], c[1], c[0]) for c in caps.get() if c[1] is not None]
        worst = live[0]
        for item in live:
            if thaw(item[0]) > thaw(worst[0]):
                worst = item
        report("stage 4 PASS  " + str(len(cert.rows)) + " rows, " + str(rings) + " rings, " + str(len(live))
               + " active packing rows, least B_c-(m_in-m_out)T^3 = " + worst[1] + " (row " + str(worst[2]) + ")")
        parts = {}
        for index, lo, result in blocks.get():
            parts.setdefault(index, []).append((lo, result))
        ensure(sorted(parts) == list(range(len(cert.rows))) and sum(map(len, parts.values())) == len(jobs),
               "geometry", "lost block")
        work = [(index, [r for _, r in sorted(got, key=lambda g: g[0])]) for index, got in parts.items()]
        results = pool.map(spike_job, work, chunksize=1)

    def least(items):
        best = None
        for pair, index in items:
            if pair is not None and (best is None or thaw(pair) < thaw(best[0])):
                best = (pair, index)
        return thaw(best[0]).str(10) + " (row " + str(best[1]) + ")"

    report("stage 5 PASS  " + str(len(results)) + " rows, least Phi - delta = " + least((r[1], r[0]) for r in results))
    supplied = sum(len(r["witnesses"]) for r in cert.rows)
    active, vacuous = sum(r[2] for r in results), sum(r[3] for r in results)
    ensure(active + vacuous == supplied, "geometry", "lost witness")
    report("stage 6 PASS  boxes supplied " + str(supplied) + ", active " + str(active) + ", vacuous " + str(vacuous)
           + " (payment also holds on " + str(sum(r[6] for r in results)) + " of these), positive bins covered " + str(sum(r[5] for r in results)) + ", least slack "
           + least((r[4], r[0]) for r in results))
    report("stage 7 PASS  " + audit_endpoint(cert).str(22) + " < " + str(cert.upper_bound))
    print("V2 VERIFIED: all 7 stages pass", flush=True)


# ------------------------------------------------------------------ hostile suite

def tampered(doc, name):
    """The certificate with the named attack applied."""
    doc = copy.deepcopy(doc)
    rows = doc["rows"]

    def box(row, start):
        return [b for b in rows[row]["spikes"] if b["i"] == start][0]

    def silence(b):
        for key in ("q", "qt", "qa"):
            b.pop(key, None)
        b["m"], b["c"] = "c", 0

    if name == "integer replaced by true":
        doc["share"][0][5] = True
    elif name == "missing field":
        del doc["mu"]
    elif name == "variance table not triangular":
        doc["variance"]["table"][7].append([1, 1])
    elif name == "witness table with a short line":
        [b for b in rows[114]["spikes"] if b["m"] == "f"][0]["q"][3].pop()
    elif name == "rational with a zero denominator":
        rows[40]["rmax"] = "1/0"
    elif name == "negative ring count":
        doc["row_tiers"][1][4] = -50
    elif name == "kappa = 0.7796355":
        doc["kappa"] = "7796355/10000000"
    elif name == "r_s with the sign flipped":
        doc["rs"] = "-" + doc["rs"]
    elif name == "tau = 0.6040":
        doc["tau"] = "6040/10000"
    elif name == "weights of bin pair (20,20) set to (1/2, 1/2)":
        doc["variance"]["table"][20][0] = [doc["variance"]["scale"] // 2] * 2
    elif name == "10000 shares at radius 1.20001":
        doc["share"] = [[10000 if (m, k) == (2, 0) else 0 for k in range(len(doc["vc"]))]
                        for m in range(len(doc["rho"]))]
    elif name == "8600 shares through radius 1.143":
        doc["share"] = [[0] * len(doc["vc"]) for _ in doc["rho"]]
        doc["share"][0][8], doc["share"][1][8], doc["share"][25][8] = 7000, 1600, 1400
    elif name == "outer shell weight set to zero":
        rows[15]["m_in"], rows[15]["m_out"] = "1/1", "0/1"
    elif name == "gap in beta":
        rows[60]["bp"] = rows[60]["rp"].replace("/", "1/")
    elif name == "row deleted":
        del rows[200]
    elif name == "ring radius beyond one":
        rows[55]["rmax"] = "101/100"
    elif name == "endpoint 1.450787406801":
        doc["upper_bound"] = "1450787406801/1000000000000"
    elif name == "delta = 3330/10^9":
        doc["delta"] = "3330/1000000000"
    elif name == "lambda factor 9/10":
        rows[114]["lam"] = "9/10"
    elif name == "covering box deleted":
        rows[114]["spikes"].remove(box(114, 192))
    elif name == "covering multiplier silenced":
        silence(box(114, 192))
    elif name == "s tripled":
        box(114, 192)["s"] *= 3
    elif name == "control: vacuous box silenced on row 184":
        silence(box(184, 170))
    else:
        ensure(name.startswith("control: row"), "hostile", "unknown attack " + name)
    return doc


ATTACKS = [
    ("integer replaced by true", "input", None), ("missing field", "input", None),
    ("variance table not triangular", "input", None), ("witness table with a short line", "input", None),
    ("rational with a zero denominator", "input", None), ("negative ring count", "input", None),
    ("kappa = 0.7796355", "constant-rogers", None), ("r_s with the sign flipped", "constant-parameters", None),
    ("tau = 0.6040", "variance", None), ("weights of bin pair (20,20) set to (1/2, 1/2)", "variance", None),
    ("10000 shares at radius 1.20001", "pair-prefix", None),
    ("8600 shares through radius 1.143", "pair-prefix", None),
    ("outer shell weight set to zero", "weighted-monotonicity", None), ("gap in beta", "cover", None),
    ("row deleted", "cover", None), ("ring radius beyond one", "row-shape", None),
    ("endpoint 1.450787406801", "endpoint", None),
    ("delta = 3330/10^9", "row", 114), ("lambda factor 9/10", "row", 114),
    ("covering box deleted", "spike-coverage", 114), ("covering multiplier silenced", "spike", 114),
    ("s tripled", "spike", 114),
    ("control: row 114 unchanged", None, 114), ("control: vacuous box silenced on row 184", None, 184)]


def attack_job(job):
    doc, name, index = job
    flint.ctx.prec = PREC
    try:
        cert = Certificate(tampered(doc, name))
        if index is None:
            audit_constants(cert)
            audit_variance(cert)
            audit_pairs(cert)
            audit_cover(cert)
            for row in cert.rows[:20]:
                packing_floor(cert, row)
            audit_endpoint(cert)
        else:
            terms = audit_pairs(cert)[0]
            models = [SpikeMesh(cert, m) for m in cert.spike_meshes]
            part = row_columns(cert, terms, index, 0, cert.rows[index]["mesh"][3])
            audit_spikes(cert, terms, models, index, [part])
    except Rejected as verdict:
        return str(verdict)
    return "ACCEPTED"


def hostile_suite(path):
    with open(path, "rb") as stream:
        blob = stream.read()
    doc = decode(blob)
    failures = refused = 0

    def judge(name, stage, verdict):
        good = verdict == "ACCEPTED" if stage is None else verdict.startswith(stage + " | ")
        word = "accepted" if stage is None else "rejected"
        print("  " + (word if good else "PROBLEM ") + "  " + name + "  [" + verdict[:90] + "]", flush=True)
        return good

    raw_attacks = [("repeated key", b'{"tau": "1/2", ' + blob.lstrip()[1:]),
                   ("decimal number", blob.replace(b'"z0"', b'"z1": 0.5, "z0"', 1)),
                   ("infinite number", blob.replace(b'"z0"', b'"z1": Infinity, "z0"', 1))]
    for name, attack in raw_attacks:
        try:
            Certificate(decode(attack))
            verdict = "ACCEPTED"
        except Rejected as why:
            verdict = str(why)
        good = judge(name, "input", verdict)
        refused, failures = refused + good, failures + (not good)
    try:
        audit_pointwise(fmpq(1, 4), fmpq(253392683210784964914840214887157429320842, 10 ** 42))
        verdict = "ACCEPTED"
    except Rejected as why:
        verdict = str(why)
    good = judge("kernel pair that passes sampling but fails by 2e-43", "variance", verdict)
    refused, failures = refused + good, failures + (not good)
    with multiprocessing.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        verdicts = pool.map(attack_job, [(doc, name, index) for name, _, index in ATTACKS], chunksize=1)
    for (name, stage, _), verdict in zip(ATTACKS, verdicts):
        good = judge(name, stage, verdict)
        failures += not good
        refused += good and stage is not None
    total = len(raw_attacks) + 1 + sum(1 for a in ATTACKS if a[1] is not None)
    print("V2 self-test: " + str(refused) + " of " + str(total) + " hostile controls rejected for the intended reason",
          flush=True)
    ensure(failures == 0 and refused == total and refused >= 12, "hostile", str(failures) + " problems")
    print("V2 SELF-TEST PASS", flush=True)


def entry(arguments):
    options = [a for a in arguments if a.startswith("--")]
    files = [a for a in arguments if not a.startswith("--")]
    ensure(options in ([], ["--self-test"]) and len(files) <= 1, "usage", "verify_v2_arb.py [cert.json] [--self-test]")
    path = files[0] if files else os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert.json")
    (hostile_suite if options else run_everything)(path)


if __name__ == "__main__":
    try:
        entry(sys.argv[1:])
    except (Rejected, OSError, ValueError) as why:
        print("V2 REJECTED: " + str(why), file=sys.stderr, flush=True)
        sys.exit(1)
