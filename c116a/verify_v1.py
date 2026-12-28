#!/usr/bin/env python3
"""Verifier 1 for the C_116a (Lieb-Oxford) certificate. Pure Python 3 stdlib, integers only.

    python3 -B -O -I -S verify_v1.py cert.json
    python3 -B -O -I -S verify_v1.py --self-test

Checks every finite inequality used in PROOF.md for
    C_LO <= (9/10 - 3320/10^9) * (4*pi/3)^(1/3) < 1450787406802/10^12.

Stages
  1  Rogers constant and the fixed parameters
  2  two-scale variance lemma, N = 48, tau = 3017/5000 (exact integer Bernstein subdivision)
  3  pair budget, every inclusive radius prefix
  4  beta coverage, packing terms, weighted packing monotonicity on every active row
  5  bounded densities, one lower bound Phi per row
  6  density spikes, one dual witness per box, full coverage of the positive bins
  7  final cube-root enclosure

Arithmetic. Reals are bracketed by integers in units of 2^-60. Each cell is first enlarged so that
its corners lie on that grid. Branch decisions are then exact integer comparisons, and only
quotients and square roots are rounded, always in the safe direction. No binary floating point is
used and every failed check raises ValueError.
"""

import copy
import hashlib
import json
import os
import re
import sys
import time
from bisect import bisect_left, bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from operator import mul

SH = 60
ONE = 1 << SH
SQ = ONE * ONE
HUGE = 1 << 400
WIDE = 192
MESH = 1 << 15
BINS = 200
BLOCK_COST = 3000000
THEOREM_DELTA = Fraction(3320, 10 ** 9)
THEOREM_UPPER = Fraction(1450787406802, 10 ** 12)
THETA_LOW = Fraction(584804, 10 ** 6)
THETA_HIGH = Fraction(19, 20)
A_LOW = Fraction(1, 5)
CBRT5_LOW = Fraction(170997, 100000)
RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)/[1-9][0-9]*")

TOP_KEYS = ("schema", "name", "delta", "upper_bound", "mu", "kappa", "rs", "z0", "dball", "r_cut",
            "tau", "rho", "vc", "share", "variance", "row_tiers", "spike_tiers", "rows")
ROW_KEYS = ("rp", "bp", "rmax", "lam", "y0", "y1", "m_in", "m_out", "tier", "spikes")
BOX_KEYS = {"c": ("i", "j", "st", "m", "s", "c"),
            "r1": ("i", "j", "st", "m", "s", "qt", "qa"),
            "f": ("i", "j", "st", "m", "s", "q")}


def require(condition, tag, detail=""):
    if not condition:
        raise ValueError(tag + (": " + str(detail) if detail != "" else ""))


# ---------------------------------------------------------------- integer helpers

def up_div(a, b):
    return -((-a) // b)


def fx_down(q):
    return (q.numerator << SH) // q.denominator


def fx_up(q):
    return -((-q.numerator << SH) // q.denominator)


def mul_up(a, b):
    return -((-a * b) >> SH)


def root_down(n):
    """floor(sqrt(n)) by Newton iteration from above."""
    require(n >= 0, "arithmetic", "square root of a negative integer")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def root_up(n):
    r = root_down(n)
    return r if r * r == n else r + 1


def cube_root_down(n):
    """floor(n^(1/3)) by Newton iteration from above."""
    require(n >= 0, "arithmetic", "cube root of a negative integer")
    if n == 0:
        return 0
    x = 1 << up_div(n.bit_length(), 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    require(x ** 3 <= n < (x + 1) ** 3, "arithmetic", "cube root")
    return x


def show(fixed, digits=16):
    """Decimal text of fixed/2^60, truncated."""
    sign = "-" if fixed < 0 else ""
    scaled = (abs(fixed) * 10 ** digits) >> SH
    body = str(scaled).rjust(digits + 1, "0")
    return sign + body[:-digits] + "." + body[-digits:]


# ---------------------------------------------------------------- strict input

def _pairs(items):
    out = {}
    for key, value in items:
        require(key not in out, "schema", "duplicate key " + key)
        out[key] = value
    return out


def _no_real(token):
    raise ValueError("schema: non-integer number " + token)


def load_text(raw):
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs, parse_float=_no_real,
                      parse_constant=_no_real)
    require(type(data) is dict, "schema", "top level must be an object")
    return data


def whole(value, low, high, what):
    require(type(value) is int, "schema", what + " must be an integer")
    require(low <= value <= high, "schema", what + " out of range")
    return value


def rational(value, what):
    require(type(value) is str and len(value) < 200 and RATIONAL.fullmatch(value) is not None,
            "schema", what + " must be a rational string")
    top, bottom = value.split("/")
    return Fraction(int(top), int(bottom))


def keyed(obj, keys, what):
    require(type(obj) is dict and set(obj) == set(keys), "schema", what + " has wrong keys")


def listed(obj, length, what):
    require(type(obj) is list and (length is None or len(obj) == length), "schema",
            what + " has wrong shape")
    return obj


def parse_box(box, tiers, where):
    require(type(box) is dict and type(box.get("m")) is str and box["m"] in BOX_KEYS, "schema",
            where + " has an unknown mode")
    mode = box["m"]
    keyed(box, BOX_KEYS[mode], where)
    lo = whole(box["i"], 0, BINS - 1, where + " i")
    hi = whole(box["j"], lo + 1, BINS, where + " j")
    st = whole(box["st"], 0, len(tiers) - 1, where + " st")
    nt, na = tiers[st][0], tiers[st][1]
    s = whole(box["s"], 1, 10 ** 9, where + " s")
    top = 10 ** 12
    if mode == "c":
        wit = (whole(box["c"], 0, top, where + " c"),)
    elif mode == "r1":
        wit = tuple(tuple(whole(e, 0, top, where + " " + k) for e in listed(box[k], n, where + " " + k))
                    for k, n in (("qt", nt), ("qa", na)))
    else:
        wit = tuple(tuple(whole(e, 0, top, where + " q") for e in listed(r, na, where + " q"))
                    for r in listed(box["q"], nt, where + " q"))
    return {"lo": lo, "hi": hi, "st": st, "s": s, "mode": mode, "wit": wit}


def parse_row(row, n_tiers, spike_tiers, where):
    keyed(row, ROW_KEYS, where)
    out = {k: rational(row[k], where + " " + k) for k in ROW_KEYS[:8]}
    out["tier"] = whole(row["tier"], 0, n_tiers - 1, where + " tier")
    out["boxes"] = [parse_box(b, spike_tiers, where + " box " + str(n))
                    for n, b in enumerate(listed(row["spikes"], None, where + " spikes"))]
    return out


def parse(data):
    """Typed copy of the certificate. Every entry is validated, used or not."""
    keyed(data, TOP_KEYS, "certificate")
    require(data["schema"] == "c116a_lieb_oxford_exact_cert_v1", "schema", "unknown schema")
    require(type(data["name"]) is str, "schema", "name")
    out = {k: rational(data[k], k) for k in
           ("delta", "upper_bound", "mu", "kappa", "rs", "dball", "r_cut", "tau")}
    out["z0"] = whole(data["z0"], 5, 5, "z0")
    out["rho"] = [rational(x, "rho") for x in listed(data["rho"], None, "rho")]
    out["vc"] = [rational(x, "vc") for x in listed(data["vc"], None, "vc")]
    require(len(out["rho"]) > 0 and len(out["vc"]) > 0, "schema", "empty pair table")
    out["share"] = [[whole(e, 0, 10000, "share") for e in listed(r, len(out["vc"]), "share")]
                    for r in listed(data["share"], len(out["rho"]), "share")]
    var = data["variance"]
    keyed(var, ("N", "scale", "table"), "variance")
    n = whole(var["N"], 1, 1000, "variance N")
    scale = whole(var["scale"], 1, 10 ** 12, "variance scale")
    table = []
    for i, r in enumerate(listed(var["table"], n, "variance table")):
        table.append([])
        for e in listed(r, n - i, "variance table row"):
            listed(e, 2, "variance entry")
            table[i].append((whole(e[0], 0, scale, "epsilon"), whole(e[1], 0, 1000 * scale, "lambda")))
    out["variance"] = (n, scale, table)
    for name in ("row_tiers", "spike_tiers"):
        out[name] = [tuple(whole(e, 1, 5000, name) for e in listed(t, 5, name))
                     for t in listed(data[name], None, name)]
        require(len(out[name]) > 0, "schema", name)
    require(all(t[3] % 2 == 0 for t in out["row_tiers"]), "schema", "odd angular mesh")
    out["rows"] = [parse_row(r, len(out["row_tiers"]), out["spike_tiers"], "row " + str(k))
                   for k, r in enumerate(listed(data["rows"], None, "rows"))]
    require(len(out["rows"]) >= 2, "schema", "too few rows")
    return out


# ---------------------------------------------------------------- stage 1 and stage 7

def arctan_inverse(k, terms):
    """Bracket of atan(1/k)*2^WIDE from `terms` terms of the alternating series."""
    lo = hi = 0
    power = k
    for n in range(terms):
        d = power * (2 * n + 1)
        a, b = (1 << WIDE) // d, up_div(1 << WIDE, d)
        if n % 2 == 0:
            lo, hi = lo + a, hi + b
        else:
            lo, hi = lo - b, hi - a
        power *= k * k
    tail = up_div(1 << WIDE, power * (2 * terms + 1))
    return lo - tail, hi + tail


def pi_bracket():
    """Machin: pi = 16 atan(1/5) - 4 atan(1/239)."""
    a, b = arctan_inverse(5, 90), arctan_inverse(239, 30)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


def stage_constants(cert, pi):
    """kappa_cert > 6 sqrt2 (pi/3 - atan sqrt2) = 6 sqrt2 (pi/12 - atan(3 - 2 sqrt2)), and domains."""
    unit = 1 << WIDE
    s2 = root_up(2 * unit * unit)
    t = 3 * unit - 2 * s2
    require(0 < t < unit, "constants", "3 - 2 sqrt2")
    acc = 0
    p_lo = p_hi = t
    for n in range(60):
        acc += p_lo // (2 * n + 1) if n % 2 == 0 else -up_div(p_hi, 2 * n + 1)
        p_lo = (p_lo * t * t) >> (2 * WIDE)
        p_hi = up_div(p_hi * t * t, unit * unit)
    rogers = up_div(6 * s2 * (up_div(pi[1], 12) - acc), unit)
    kap = cert["kappa"]
    require(rogers * kap.denominator < kap.numerator * unit and kap < 1, "rogers",
            "kappa does not exceed the Rogers constant")
    require(cert["mu"] == Fraction(1, 25000), "constants", "mu")
    require(cert["dball"] == Fraction(7, 2), "constants", "D_0")
    require(cert["r_cut"] == Fraction(27, 25), "constants", "r_cut")
    require(cert["rs"] > 0 and 2 * cert["rs"] ** 2 > 3, "constants", "r_s must exceed sqrt(3/2)")
    require(A_LOW < cert["tau"] < 1, "constants", "tau")
    require(CBRT5_LOW ** 3 < cert["z0"], "constants", "cube root of Z_0")
    require(THETA_LOW ** 3 * cert["z0"] >= 1, "constants", "theta_0")
    require(0 < cert["delta"] < Fraction(9, 10), "constants", "delta")
    return rogers


def stage_endpoint(delta, upper, pi):
    left = (Fraction(9, 10) - delta) ** 3 * Fraction(4 * pi[1], 3 << WIDE)
    require(upper > 0 and left < upper ** 3, "endpoint", "decimal endpoint is too small")


# ---------------------------------------------------------------- stage 2, polynomials low degree first

def padd(*polys):
    out = [Fraction(0)] * max(map(len, polys))
    for p in polys:
        for i, c in enumerate(p):
            out[i] += c
    return out


def pscale(c, p):
    return [c * x for x in p]


def pmul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def pmono(c, n):
    return [Fraction(0)] * n + [Fraction(c)]


def pval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def choose_table(n):
    line = [1]
    for k in range(n):
        line.append(line[-1] * (n - k) // (k + 1))
    return line


def bernstein(p, a, b, n):
    """Bernstein coefficients of p on [a,b] in degree n >= deg p, as Fractions."""
    shifted = [Fraction(0)]
    for c in reversed(p):
        shifted = padd(pmul(shifted, [a, b - a]), [c])
    require(all(c == 0 for c in shifted[n + 1:]), "arithmetic", "degree")
    shifted = (shifted + [Fraction(0)] * (n + 1))[:n + 1]
    whole_line = choose_table(n)
    out = []
    for j in range(n + 1):
        line = choose_table(j)
        out.append(sum((Fraction(line[k], whole_line[k]) * shifted[k] for k in range(j + 1)),
                       Fraction(0)))
    return out


def clear_denominators(lists):
    common = 1
    for coeffs in lists:
        for c in coeffs:
            a, b = common, c.denominator
            while b:
                a, b = b, a % b
            common = common // a * c.denominator
    return [[int(c * common) for c in coeffs] for coeffs in lists]


def halve(coeffs):
    """de Casteljau at 1/2, both halves multiplied by 2^n."""
    n = len(coeffs) - 1
    left, right, level = [coeffs[0] << n], [coeffs[-1] << n], coeffs
    for k in range(1, n + 1):
        level = [x + y for x, y in zip(level, level[1:])]
        left.append(level[0] << (n - k))
        right.append(level[-1] << (n - k))
    return left, right[::-1]


def subdivide(lists, accept, depth):
    """True once every leaf interval satisfies the sufficient test `accept`."""
    stack = [(lists, depth)]
    while stack:
        item, left = stack.pop()
        if accept(item):
            continue
        if left == 0:
            return False
        halves = [halve(c) for c in item]
        stack.append(([h[0] for h in halves], left - 1))
        stack.append(([h[1] for h in halves], left - 1))
    return True


def kernel_leaf(item):
    return all(u >= 0 and w >= 0 and (v >= 0 or v * v <= u * w) for u, v, w in zip(*item))


def positive_leaf(item):
    return min(item[0]) > 0


def check_kernel_pair(eps, lam):
    """Section 4, inequality (4.3): quadratic in b with coefficients p, p - x^2/2, lam x^3."""
    require(0 < eps <= Fraction(1, 2) and lam >= 0, "variance", "weight outside its domain")
    p = padd(pmul([1 - eps + 2 * lam, lam], [Fraction(1), Fraction(-2), Fraction(1)]), pmono(eps, 2))
    triple = [p, padd(p, pmono(Fraction(-1, 2), 2)), pmono(lam, 3)]
    zero, one = Fraction(0), Fraction(1)
    lists = clear_denominators([bernstein(q, zero, one, 3) for q in triple])
    require(subdivide(lists, kernel_leaf, 40), "variance", "pointwise kernel inequality")


def budget_side(tau):
    """The two polynomial pieces of (1/4) int_tau^1 (1-a^4) m^6 (3 - 2m^3/a^3) da, m = min(a,z)."""
    c1 = 1 - tau - (1 - tau ** 5) * Fraction(1, 5)
    c2 = (Fraction(tau.denominator ** 2, tau.numerator ** 2) + tau ** 2) * Fraction(1, 2) - 1
    low = padd(pmono(Fraction(3, 4) * c1, 6), pmono(-c2 * Fraction(1, 2), 9))
    quarter = Fraction(1, 4)
    inner = [pmono(Fraction(1, 7), 7), pmono(Fraction(-1, 11), 11),
             [tau ** 11 * Fraction(1, 11) - tau ** 7 * Fraction(1, 7)]]
    outer = [pmono(Fraction(12, 5), 6), pmono(-3, 7), pmono(Fraction(3, 5), 11),
             pmono(2, 9), pmono(-1, 7), pmono(-1, 11)]
    high = pscale(quarter, padd(*inner, *outer))
    require(pval(low, tau) == pval(high, tau), "variance", "pieces disagree at tau")
    return low, high


def stage_variance(cert):
    n, scale, table = cert["variance"]
    tau = cert["tau"]
    pairs = set(e for r in table for e in r)
    for e, l in sorted(pairs):
        check_kernel_pair(Fraction(e, scale), Fraction(l, scale))
    low, high = budget_side(tau)
    big_f = [Fraction(0), Fraction(3, 2), Fraction(0), Fraction(-1, 2)]
    big_g = padd([Fraction(1)], pscale(Fraction(-1), big_f))
    m_poly = padd(pmono(Fraction(9, 8), 4), pmono(Fraction(-1, 4), 6))
    n_poly = padd(pmono(1, 3), pscale(Fraction(-1), m_poly))
    knots = [Fraction(i, n) for i in range(n + 1)]
    m_at = [pval(m_poly, x) for x in knots]
    n_at = [pval(n_poly, x) for x in knots]
    carried, pieces = Fraction(0), 0
    for i in range(n):
        a, b = knots[i], knots[i + 1]
        above_k = pscale(1 - Fraction(table[i][0][0], scale),
                         padd([n_at[i + 1]], pscale(Fraction(-1), n_poly)))
        above_l = pscale(Fraction(table[i][0][1], scale),
                         padd([n_at[i + 1]], pscale(Fraction(-1), n_poly)))
        for j in range(i + 1, n):
            e, l = table[i][j - i]
            mass = n_at[j + 1] - n_at[j]
            above_k[0] += (1 - Fraction(e, scale)) * mass
            above_l[0] += Fraction(l, scale) * mass
        below = pscale(Fraction(table[i][0][0], scale), padd(m_poly, [-m_at[i]]))
        for j in range(i):
            below[0] += Fraction(table[j][i - j][0], scale) * (m_at[j + 1] - m_at[j])
        k_poly = pscale(Fraction(2), padd(pmul(big_f, above_k), pmul(big_g, below)))
        l_poly = pscale(Fraction(2), pmul(big_f, above_l))
        prim = [Fraction(0)] * 5 + [c * Fraction(3, d + 5) for d, c in enumerate(k_poly)]
        prim[0] = carried - pval(prim, a)
        carried = pval(prim, b)
        cost = padd(prim, pmul(pmono(Fraction(3, 4), 5), l_poly))
        for lo, hi, side in ((a, min(b, tau), low), (max(a, tau), b, high)):
            if lo >= hi:
                continue
            gap = padd(side, pscale(Fraction(-1), cost))
            if lo == 0:
                require(all(c == 0 for c in gap[:6]), "variance", "missing factor z^6")
                gap = gap[6:]
            lists = clear_denominators([bernstein(gap, lo, hi, len(gap) - 1)])
            require(subdivide(lists, positive_leaf, 40), "variance",
                    "integrated inequality in bin " + str(i))
            pieces += 1
    return len(pairs), pieces


# ---------------------------------------------------------------- stage 3

def budget_primitive(t):
    return t ** 3 * Fraction(1, 10) - t ** 7 * Fraction(3, 70)


def stage_pairs(cert):
    """All inclusive prefixes. Returns 2 c/(3 rho^2) for every pair and the prefix table."""
    tau, rho, vc, share = cert["tau"], cert["rho"], cert["vc"], cert["share"]
    require(min(rho) >= cert["r_cut"] and all(x < y for x, y in zip(rho, rho[1:])), "budget",
            "radii must increase from at least 27/25")
    require(min(vc) >= 0 and all(x < y for x, y in zip(vc, vc[1:])), "budget", "thresholds")
    total = budget_primitive(tau)
    require(total > 0, "budget", "empty budget")
    used, prefixes = 0, []
    for r, line in zip(rho, share):
        used += sum(line)
        room = budget_primitive(min(tau, r * Fraction(1, 2)))
        require(Fraction(used, 10000) * total <= room, "budget",
                "prefix through radius " + str(r) + " uses " + str(used) + " units")
        room = room * 10000 * Fraction(total.denominator, total.numerator)
        prefixes.append((r, used, room.numerator // room.denominator))
    require(used == 10000, "budget", "shares must sum to 10000")
    coef = [[Fraction(2 * s, 30000) * total * Fraction(r.denominator ** 4, r.numerator ** 4)
             for s in line] for r, line in zip(rho, share)]
    return coef, prefixes


# ---------------------------------------------------------------- stage 4

def shell_deficit(thousandths, mesh=256):
    """Upper bound for H(T) = 2 int_0^1 int_0^t (1 - T^3/F^3)_+ dw dt, F^2 = 1 + t^2/3 + w^2/6."""
    unit = 10 ** 12
    total = 0
    top = 6 * mesh * mesh * thousandths * thousandths
    for a in range(1, mesh + 1):
        for b in range(1, a + 1):
            bottom = (6 * mesh * mesh + 2 * a * a + b * b) * 10 ** 6
            if bottom <= top:
                continue
            ratio = root_down(unit * unit * top ** 3 // bottom ** 3)
            total += (unit - ratio) * (1 if a == b else 2)
    out = Fraction(total, mesh * mesh * unit)
    require(0 <= out <= 1, "packing", "deficit outside [0,1]")
    return out


def packing_term(cert, row, cache):
    """Exact lower bound mu[rp^3 - 1 + rp^3 (B_c - m_in)] and the monotonicity slack (or None)."""
    rp, m_in, m_out, mu = row["rp"], row["m_in"], row["m_out"], cert["mu"]
    if rp == 0:
        return -mu, None
    drop, cut = m_in - m_out, cert["r_cut"]
    inverse = Fraction(cert["kappa"].denominator, cert["kappa"].numerator)
    if cert["rs"] * rp <= cut or drop == 0:
        slack, guarantee = None, m_in * inverse
    else:
        ratio = 1000 * cut * Fraction(rp.denominator, rp.numerator)
        level = ratio.numerator // ratio.denominator
        require(level >= 1000, "packing", "cutoff inside the inner ball")
        if level not in cache:
            cache[level] = shell_deficit(level)
        guarantee = (m_in - drop * cache[level]) * inverse
        slack = guarantee - drop * Fraction(level, 1000) ** 3
        require(slack >= 0, "monotonicity", "B_c < (m_in - m_out) T_0^3")
    return mu * (rp ** 3 - 1 + rp ** 3 * (guarantee - m_in)), slack


def check_row_domain(cert, row, index):
    rp, bp, rmax, lam = row["rp"], row["bp"], row["rmax"], row["lam"]
    where = "row " + str(index)
    require(0 <= rp < 1 and cert["rs"] * rp <= 2, "row-domain", where + " packing radius")
    require(0 <= row["m_out"] <= row["m_in"] <= 1, "row-domain", where + " shell weights")
    if index == 0:
        require(rp > 0 and bp == rmax == lam == row["y0"] == row["y1"] == 0, "row-domain", where)
        return 0
    require(rp < bp < rmax < 1 and 0 < lam <= 1, "row-domain", where + " ring range")
    nr = cert["row_tiers"][row["tier"]][4]
    for k in range(1, nr + 1):
        frac = 1 - row["y0"] - row["y1"] * Fraction(k, nr)
        require(0 < frac < 1, "row-domain", where + " trial excess")
    return nr


def stage_coverage(cert, cache):
    """Rows cover [0, infinity) without gaps. Row 0 is the half line."""
    previous, rings, slacks = Fraction(0), 0, []
    for k, row in enumerate(cert["rows"]):
        require(row["bp"] == previous, "coverage", "gap or overlap at row " + str(k))
        rings += check_row_domain(cert, row, k)
        previous = row["rp"]
        slack = packing_term(cert, row, cache)[1]
        if slack is not None:
            slacks.append((slack, k))
    require(previous == 0, "coverage", "last row must reach zero")
    return rings, slacks


# ---------------------------------------------------------------- stage 5, angular shares

def cosine_tables(pi):
    """Search tables for arccos. Shares are counted in units of 1/MESH of pi."""
    half = MESH >> 1
    lo, hi = [0] * (MESH + 1), [0] * (MESH + 1)
    lo[0] = hi[0] = ONE
    unit = 1 << 100
    p_lo, p_hi = pi[0] >> (WIDE - 100), (pi[1] >> (WIDE - 100)) + 1
    for j in range(1, half):
        a, b = p_lo * j // MESH, up_div(p_hi * j, MESH)
        a2, b2 = a * a >> 100, up_div(b * b, unit)
        t_lo = t_hi = s_lo = s_hi = unit
        for k in range(1, 15):
            d = (2 * k - 1) * (2 * k)
            t_lo, t_hi = (t_lo * a2 >> 100) // d, up_div(t_hi * b2, unit * d)
            if k % 2:
                s_lo, s_hi = s_lo - t_hi, s_hi - t_lo
            else:
                s_lo, s_hi = s_lo + t_lo, s_hi + t_hi
        s_lo -= up_div(t_hi * b2, unit * 29 * 30)
        lo[j], hi[j] = s_lo >> (100 - SH), up_div(s_hi, 1 << (100 - SH))
        lo[MESH - j], hi[MESH - j] = -hi[j], -lo[j]
    lo[MESH] = hi[MESH] = -ONE
    require(all(x > y for x, y in zip(lo, lo[1:])) and all(x > y for x, y in zip(hi, hi[1:])),
            "arithmetic", "cosine table is not decreasing")
    above = [-x for x in hi]
    above[MESH] = HUGE * HUGE
    below = [-x for x in lo]
    below[0] = -HUGE * HUGE
    squares = [-up_div(x * x, ONE) for x in hi[:half + 1]]
    return above, below, squares


class Edge:
    """A grid abscissa x with brackets of 1/sqrt(1-x^2) and 1/(1-x^2)."""
    __slots__ = ("x", "inv_lo", "inv_hi", "sq", "inv_sq", "sin_hi")

    def __init__(self, x):
        rest = SQ - x * x
        require(rest >= 0, "arithmetic", "abscissa outside [-1,1]")
        s_lo, s_hi = root_down(rest), root_up(rest)
        self.x, self.sq, self.sin_hi = x, x * x, s_hi
        self.inv_lo = SQ // s_hi if s_hi else HUGE
        self.inv_hi = up_div(SQ, s_lo) if s_lo else HUGE
        self.inv_sq = (1 << (3 * SH)) // rest if rest else HUGE


def corner_most(cs, x, c, above):
    """Upper shares at the corner (x,c) for increasing half-angle cosines cs."""
    p = up_div(x.x * c.x, ONE)
    k = bisect_left(cs, p)
    far, near = up_div(x.inv_hi * c.inv_hi, ONE), x.inv_lo * c.inv_lo >> SH
    return ([bisect_left(above, -((v - p) * far >> SH)) for v in cs[:k]]
            + [bisect_left(above, -((v - p) * near >> SH)) for v in cs[k:]])


def corner_least(cs, x, c, below):
    """Lower shares at the corner (x,c)."""
    p = x.x * c.x >> SH
    k = bisect_left(cs, p)
    far, near = up_div(x.inv_hi * c.inv_hi, ONE), x.inv_lo * c.inv_lo >> SH
    return ([bisect_right(below, (p - v) * near >> SH) - 1 for v in cs[:k]]
            + [bisect_right(below, (p - v) * far >> SH) - 1 for v in cs[k:]])


def shares_most(cs, x0, x1, c0, c1, tables):
    """Largest share over [x0,x1] x [c0,c1] for each C in cs, 0 <= C < 1 (PROOF 8.2).

    The minimum of t lies on x = x1 or c = c1. It is the corner (x1,c1) while C c1 <= x1 and
    C x1 <= c1, then a stationary value, then the next corner.
    """
    above, _, squares = tables
    if x1.x <= c1.x:
        first = bisect_right(cs, (x1.x << SH) // c1.x) if c1.x > 0 else len(cs)
        second = bisect_left(cs, up_div(x1.x << SH, c0.x)) if c0.x > 0 else len(cs)
        fixed, other = x1, (x1, c0)
    else:
        first = bisect_right(cs, (c1.x << SH) // x1.x)
        second = bisect_left(cs, up_div(c1.x << SH, x0.x))
        fixed, other = c1, (x0, c1)
    second = max(first, second)
    out = corner_most(cs[:first], x1, c1, above)
    if second > first:
        sq, inv = fixed.sq, fixed.inv_sq
        out += [bisect_left(squares, -((v * v - sq) * inv >> (2 * SH))) for v in cs[first:second]]
    if second < len(cs):
        out += corner_most(cs[second:], other[0], other[1], above)
    return out


def least_on_side(cs, x0, x1, c, below):
    """Lower shares over x in [x0,x1] at fixed c. t falls until x = c/C and then rises."""
    if c.x <= 0:
        return corner_least(cs, x1, c, below)
    a = bisect_right(cs, (c.x << SH) // x1.x)
    b = max(a, bisect_left(cs, up_div(c.x << SH, x0.x)))
    out = corner_least(cs[:a], x0, c, below)
    if b > a:
        out += map(min, corner_least(cs[a:b], x0, c, below), corner_least(cs[a:b], x1, c, below))
    return out + corner_least(cs[b:], x1, c, below)


def shares_least(cs, x0, x1, c0, c1, tables):
    """Smallest share over the rectangle. The maximum of t is always at a corner."""
    below = tables[1]
    out = least_on_side(cs, x0, x1, c0, below)
    split = bisect_right(cs, (x0.x << SH) // c1.x) if c1.x > 0 else len(cs)
    if split < len(cs):
        out[split:] = map(min, out[split:], least_on_side(cs[split:], x0, x1, c1, below))
    return out


# ---------------------------------------------------------------- stage 5, one row

def radial_knots(cert, row):
    n0, n1, n2 = cert["row_tiers"][row["tier"]][:3]
    knots = set(Fraction(3 * k, 4 * n0) for k in range(n0 + 1))
    knots.update(Fraction(3, 4) + Fraction(6 * k, 5 * n1) for k in range(n1 + 1))
    knots.update(Fraction(39, 20) + Fraction(k, 20 * n2) for k in range(n2 + 1))
    extra = cert["rho"] + cert["vc"] + [row["rp"], cert["rs"] * row["rp"], 2 * row["rmax"],
                                        cert["r_cut"]]
    knots.update(x for x in extra if 0 <= x <= 2)
    out = sorted(knots)
    require(out[0] == 0 and out[-1] == 2, "arithmetic", "radial knots")
    return out


def polar_knots(nth):
    out = []
    for j in range(nth + 1):
        u = Fraction(2 * j - nth, nth)
        out.append(u * (3 - u * u) * Fraction(1, 2))
    require(out[0] == -1 and out[-1] == 1 and all(x < y for x, y in zip(out, out[1:])),
            "arithmetic", "polar knots")
    return out


def ring_kernels(row, tier, v, c, tables, needed):
    """E_0 from below, and cell upper bounds for K and W, stored as [polar][radial].

    c may be any run of consecutive polar knots. E_0 does not depend on it. Every share is at most
    one, so W <= S = sum of the ring weights, and needed(S) lists the radial ranges in which W can
    influence the loss at all. W is left at zero elsewhere.
    """
    nr, bp, rmax = tier[4], row["bp"], row["rmax"]
    nv, nc = len(v) - 1, len(c) - 1
    k_sum = [[0] * nv for _ in range(nc)]
    w_sum = [[0] * nv for _ in range(nc)]
    if bp == 0:
        return 0, k_sum, w_sum
    k_step = [[0] * (nv + 1) for _ in range(nc)]
    v_lo = [fx_down(x) for x in v[:-1]]
    v_hi = [fx_up(x) for x in v[1:]]
    half = [x >> 1 for x in v_lo]
    left = [Edge(fx_down(x)) for x in c[:-1]]
    right = [Edge(fx_up(x)) for x in c[1:]]
    energy = 0
    x_far = Fraction(1)
    rings = []
    for k in range(1, nr + 1):
        r = bp + (rmax - bp) * Fraction(k, nr)
        a, b = r.numerator, r.denominator
        x_near = bp * Fraction(b, a)
        cube = r ** 3
        eps = (1 - cube) * (1 - row["y0"] - row["y1"] * Fraction(k, nr))
        q = cube + eps
        require(0 < eps and q < 1 and 0 < x_near < x_far, "row-domain", "ring")
        z = cube_root_down((q.numerator << (3 * SH)) // q.denominator)
        r_lo, r_hi = fx_down(r), fx_up(r)
        # g(q)/r and f_0(q)/r decrease in q^(1/3); use z+1 below and z above.
        phi_lo = (ONE - z - 1) ** 2 * (2 * ONE + z + 1) // (2 * r_hi * ONE)
        phi_hi = up_div((ONE - z) ** 2 * (2 * ONE + z), 2 * r_lo * ONE)
        s_lo = (SQ - (z + 1) ** 2) * SQ // (2 * r_hi * (z + 1) ** 2)
        s_hi = up_div((SQ - z * z) * SQ, 2 * r_lo * z * z)
        front = row["lam"] * (x_far - x_near) * Fraction(1, 2) * Fraction(a, b - a)
        f_lo, f_hi = fx_down(front), fx_up(front)
        energy += (f_lo * phi_lo >> SH) * ((phi_lo >> 1) + (s_lo * fx_down(eps) >> SH)) >> SH
        k_coef = mul_up(mul_up(f_hi, phi_hi), s_hi)
        ratio = Fraction((b - a) * (2 * b + a), 2 * (b * b + a * b + a * a))
        w_coef = mul_up(mul_up(f_hi, phi_hi), fx_up(ratio))
        rings.append((a, b, x_near, x_far, k_coef, w_coef))
        x_far = x_near
    spans = needed(sum(ring[5] for ring in rings))
    for a, b, x_near, x_far, k_coef, w_coef in rings:
        inner = [x * b // (2 * a) for x in v_lo]
        outer = [up_div(x * b, 2 * a) for x in v_hi]
        x0, x1 = Edge(fx_down(x_near)), Edge(fx_up(x_far))
        for j in range(nc):
            c0, c1 = left[j], right[j]
            # share is 0 once C >= max cos(A-B), and 1 while C <= cos(A+B) at (x1,c1)
            if c1.x < x0.x:
                empty = up_div(x0.x * c1.x + x0.sin_hi * c1.sin_hi, ONE)
            elif c0.x > x1.x:
                empty = up_div(x1.x * c0.x + x1.sin_hi * c0.sin_hi, ONE)
            else:
                empty = ONE
            full = (x1.x * c1.x - x1.sin_hi * c1.sin_hi) >> SH
            # the lower share is 1 while C <= min cos(A+B)
            sure = (x0.x * c0.x - x0.sin_hi * c0.sin_hi) >> SH if x0.x + c0.x >= 0 else -ONE
            empty = min(empty, ONE)
            i0, i1 = bisect_right(inner, full), bisect_left(inner, empty)
            if i0:
                k_step[j][0] += k_coef
                k_step[j][i0] -= k_coef
            if i1 > i0:
                col = k_sum[j]
                got = shares_most(inner[i0:i1], x0, x1, c0, c1, tables)
                col[i0:i1] = [y + k_coef * s for y, s in zip(col[i0:i1], got)]
            first, last = bisect_right(outer, sure), bisect_left(half, empty)
            for low_end, high_end in spans:
                i0, i1 = max(first, low_end), min(last, high_end)
                if i1 <= i0:
                    continue
                m = min(max(bisect_right(half, full), i0), i1)
                most = [MESH] * (m - i0) + shares_most(half[m:i1], x0, x1, c0, c1, tables)
                m = min(max(bisect_left(outer, ONE), i0), i1)
                least = shares_least(outer[i0:m], x0, x1, c0, c1, tables) + [0] * (i1 - m)
                col = w_sum[j]
                col[i0:i1] = [y + w_coef * (p - s) if p > s else y
                              for y, p, s in zip(col[i0:i1], most, least)]
    for j in range(nc):
        acc, col, step = 0, k_sum[j], k_step[j]
        for i in range(nv):
            acc += step[i]
            col[i] = acc + up_div(col[i], MESH)
        w_sum[j] = [up_div(x, MESH) for x in w_sum[j]]
    return energy, k_sum, w_sum


def low_density_loss(q, slope):
    """Upper bound of sup over 0 <= y <= 1 of slope*y - q*y^2, exact inputs in units 2^-60."""
    if 2 * q <= slope:
        return slope - q
    return up_div(slope * slope, 4 * q)


def dense_segments(cert, pair_list, v1, v2, inside, mu_up, mu_down):
    """Pieces (A, D, slope, x_a, x_b): T + mu-term >= A x^2 + D + slope x for x = z-1 in [x_a,x_b]."""
    top = cert["z0"] * ONE
    cuts = {ONE, 3 * ONE >> 1, 2 * ONE, 3 * ONE, 4 * ONE, top}
    live = []
    for r, t, coef in pair_list:
        if r < v2:
            continue
        cap = (r.numerator * v2.denominator) ** 3 * ONE // (r.denominator * v2.numerator) ** 3
        cap = min(max(cap, ONE), top)
        w = min(r, t)
        if w <= v1:
            start = ONE
        elif v1 == 0:
            start = top
        else:
            start = up_div((w.numerator * v1.denominator) ** 3 * ONE,
                           (w.denominator * v1.numerator) ** 3)
            start = min(max(start, ONE), top)
        cuts.update((cap, start))
        live.append((fx_down(coef * Fraction(v2.denominator, v2.numerator)), cap, start))
    cuts = sorted(cuts)
    out = []
    for a, b in zip(cuts, cuts[1:]):
        quad = const = slope = 0
        for coef, cap, start in live:
            if start <= a:
                if cap > a:
                    quad += coef
                else:
                    const += coef * (cap - ONE) ** 2 // SQ
        if inside:
            # z^(4/3) >= (4uz - u^4)/3 for the exact grid number u near a^(1/3)
            u = min(max(cube_root_down(a << (2 * SH)), ONE), 2 * ONE)
            slope = 4 * mu_down * u // (3 * ONE)
            const += slope - up_div(mu_up * (3 * SQ * SQ + u ** 4), 3 * SQ * SQ)
        out.append((quad, const, slope, a - ONE, b - ONE))
    return out


def dense_loss(kernel, segments):
    """Upper bound for G_+ from the exact maximum of each concave piece."""
    best = 0
    for quad, const, slope, xa, xb in segments:
        rate = kernel - slope
        if rate <= 0 and -const <= best:
            continue
        if rate << SH <= 2 * quad * xa:
            value = up_div(rate * xa * ONE - quad * xa * xa, SQ)
        elif rate << SH >= 2 * quad * xb:
            value = up_div(rate * xb * ONE - quad * xb * xb, SQ)
        else:
            value = up_div(rate * rate, 4 * quad)
        if value - const > best:
            best = value - const
    return best


def column_block(cert, coef, row, tables, j0, j1):
    """Loss integrals over the polar cells j0..j1-1, and the maximum of K there for each radius."""
    tier = cert["row_tiers"][row["tier"]]
    v, c = radial_knots(cert, row), polar_knots(tier[3])[j0:j1 + 1]
    mu, rp = cert["mu"], row["rp"]
    shell_end = cert["rs"] * rp
    slope = fx_up(mu * Fraction(4, 3))
    curve = fx_down(mu * Fraction(2, 9))
    mu_up, mu_down = fx_up(mu), fx_down(mu)
    width = [fx_up((y - x) * Fraction(1, 2)) for x, y in zip(c, c[1:])]
    pair_list = [(r, t, coef[m][k]) for m, r in enumerate(cert["rho"])
                 for k, t in enumerate(cert["vc"]) if coef[m][k] > 0]
    zones = []
    for v1, v2 in zip(v, v[1:]):
        inside = v2 <= rp
        shell = v1 >= rp and v2 <= shell_end
        require(inside or shell or v1 >= shell_end, "arithmetic", "cell straddles a radius")
        weight = row["m_in"] if v2 <= cert["r_cut"] else row["m_out"]
        minus = fx_down(sum((q for r, t, q in pair_list if min(r, t) >= v2), Fraction(0))
                        * Fraction(v2.denominator, v2.numerator))
        zones.append((inside, shell, fx_up(mu * (weight - 1)), minus))

    def low_loss(zone, w):
        """Upper bound for G_- when W <= w (nonpositive values mean zero loss)."""
        inside, shell, offset, minus = zone
        if inside:
            return low_density_loss(minus + curve - w, slope)
        if shell:
            return max(offset + low_density_loss(minus + curve - w, slope), w - minus)
        return w - minus

    def needed(total):
        spans = []
        for i, zone in enumerate(zones):
            if low_loss(zone, total) > 0:
                if spans and spans[-1][1] == i:
                    spans[-1][1] = i + 1
                else:
                    spans.append([i, i + 1])
        return spans

    energy, k_cell, w_cell = ring_kernels(row, tier, v, c, tables, needed)
    loss = loss_zero = 0
    peaks = []
    for i, zone in enumerate(zones):
        v1, v2, inside = v[i], v[i + 1], zone[0]
        segments = dense_segments(cert, pair_list, v1, v2, inside, mu_up, mu_down)
        zero = max(low_loss(zone, 0), 0)
        ring_volume = fx_up(v2 ** 3 - v1 ** 3)
        loss_zero += mul_up(ring_volume, zero)
        peak, line, seen = 0, 0, {}
        for j, dc in enumerate(width):
            kk, ww = k_cell[j][i], w_cell[j][i]
            if kk > peak:
                peak = kk
            top = seen.get(kk)
            if top is None:
                top = seen[kk] = dense_loss(kk, segments)
            low = low_loss(zone, ww)
            line += dc * (low if low > top else top)
        loss += mul_up(ring_volume, up_div(line, ONE))
        peaks.append(peak)
    return energy, loss, loss_zero, peaks


def close_row(cert, row, pack, blocks):
    """Section 8. Joins the blocks: Phi (lower), n (upper) and radial-bin maxima of K and K^s."""
    require(all(b[0] == blocks[0][0] and b[2] == blocks[0][2] for b in blocks), "arithmetic", "blocks")
    energy, loss_zero = blocks[0][0], blocks[0][2]
    phi = energy + fx_down(pack) - sum(b[1] for b in blocks)
    need = fx_up(cert["delta"]) - fx_down(pack) + loss_zero
    shift = fx_down(cert["mu"] * Fraction(4, 3) * CBRT5_LOW)
    v = radial_knots(cert, row)
    k_bins, s_bins = [0] * BINS, [0] * BINS
    for i in range(len(v) - 1):
        peak = max(b[3][i] for b in blocks)
        spike = max(peak - shift, 0) if v[i + 1] <= row["rp"] else peak
        b0 = 100 * v[i].numerator // v[i].denominator
        b1 = up_div(100 * v[i + 1].numerator, v[i + 1].denominator)
        for b in range(b0, min(b1, BINS)):
            k_bins[b] = max(k_bins[b], peak)
            s_bins[b] = max(s_bins[b], spike)
    return phi, need, k_bins, s_bins


# ---------------------------------------------------------------- stage 6

def spike_model(cert, dims):
    """Tables of Section 9 that do not depend on the witness."""
    nt, na, nd, nx, nz = dims
    tau, z0 = cert["tau"], cert["z0"]
    theta = [THETA_LOW + (THETA_HIGH - THETA_LOW) * Fraction(k, nt) for k in range(nt + 1)]
    ball = [A_LOW + (tau - A_LOW) * Fraction(k, na) for k in range(na + 1)]
    inv_d3 = Fraction(cert["dball"].denominator, cert["dball"].numerator) ** 3

    def inv_power(x, n):
        return Fraction(x.denominator ** n, x.numerator ** n)

    t4 = [(inv_power(a, 4) - inv_power(b, 4)) * Fraction(1, 4) for a, b in zip(theta, theta[1:])]
    t7 = [(inv_power(a, 7) - inv_power(b, 7)) * Fraction(1, 7) for a, b in zip(theta, theta[1:])]
    f4 = [a ** 4 * Fraction(1, 8) - a ** 8 * Fraction(1, 16) for a in ball]
    f1 = [a * Fraction(1, 2) - a ** 5 * Fraction(1, 10) for a in ball]
    pay = [[fx_down(inv_d3 * x * (f4[k + 1] - f4[k])) for k in range(na)] for x in t4]
    bill = [[fx_up(inv_d3 * x * (f1[k + 1] - f1[k])) for k in range(na)] for x in t7]
    step = 2 * THETA_HIGH * tau * Fraction(1, nd)
    overlap = []
    for a in theta[1:]:
        overlap.append([])
        for b in ball[1:]:
            unit = step * Fraction((a * b).denominator, (a * b).numerator)
            line = []
            for k in range(nd + 1):
                x = unit * k
                line.append(fx_up((2 - x) ** 2 * (4 + x) * Fraction(1, 16)) if x < 2 else 0)
            overlap[-1].append(line)
    z = [1 + (z0 - 1) * Fraction(k * (k + nz), 2 * nz * nz) for k in range(nz + 1)]
    density = [[min(ONE, fx_up(b ** 3 * y)) for y in z[1:]] for b in theta[1:]]
    chord = []
    for k in range(nd):
        b = step * k
        area = step * Fraction(1, nx)
        chord.append((fx_up(area * (Fraction(3, 2) * b * b + b * step + step * step * Fraction(1, 4))),
                      fx_up(area * (Fraction(3, 2) * b * b + 2 * b * step
                                    + step * step * Fraction(3, 4)))))
    return {"dims": dims, "theta": theta, "ball": ball, "pay": pay, "bill": bill,
            "overlap": overlap, "density": density, "step": step, "chord": chord,
            "cube": [b ** 3 for b in ball[1:]],
            "z_left": [fx_down(y - 1) for y in z[:-1]], "z_right": [fx_up(y - 1) for y in z[1:]]}


def distance_bracket(ra, rb, d1, d2, xa, xb, unit, nx):
    """Bracket of |u| for |u|^2 = r^2 + d^2 + 2 r d x, integers r, d in units 1/unit, x in 1/nx."""

    def value(r, d, x):
        return nx * nx * (r * r + d * d) + 2 * nx * r * d * x

    if xa >= 0:
        least = value(ra, d1, xa)
    else:
        least = None
        for fixed, lo, hi in ((ra, d1, d2), (d1, ra, rb)):
            star = -fixed * xa
            if star <= lo * nx:
                got = value(fixed, lo, xa)
            elif star >= hi * nx:
                got = value(fixed, hi, xa)
            else:
                got = fixed * fixed * (nx * nx - xa * xa)
            least = got if least is None or got < least else least
    most = max(value(r, d, xb) for r in (ra, rb) for d in (d1, d2))
    scale = (unit * nx) ** 2
    return root_down((least << (2 * SH)) // scale), root_up(up_div(most << (2 * SH), scale))


def spike_box(cert, coef, box, model, need, reserve, k_bins, s_bins):
    """Section 9. Returns None for a vacuous box, else the certified slack (>= 0)."""
    top = max(s_bins[box["lo"]:box["hi"]])
    if top == 0:
        return None
    nt, na, nd, nx, nz = model["dims"]
    mass = ((need + reserve) << SH) // top
    outer = Fraction(box["hi"], 100)
    limits = [min(ONE, mass * q.denominator // q.numerator) for q in model["cube"]]
    mode, wit = box["mode"], box["wit"]
    paid = 0
    spread = [[0] * (nd + 1) for _ in range(nt)]
    for it in range(nt):
        inv = Fraction(model["theta"][it].denominator, model["theta"][it].numerator)
        for ia in range(na):
            if outer * inv + model["ball"][ia + 1] > cert["dball"]:
                continue
            if mode == "c":
                k = (wit[0] << SH) // 10 ** 4
            elif mode == "r1":
                k = (wit[0][it] * wit[1][ia] << SH) // 10 ** 8
            else:
                k = (wit[it][ia] << SH) // 10 ** 4
            k = min(k, limits[ia])
            if k == 0:
                continue
            paid += model["pay"][it][ia] * k * (2 * ONE - k) >> (2 * SH)
            twice = 2 * k * model["bill"][it][ia]
            spread[it] = [y + twice * o for y, o in zip(spread[it], model["overlap"][it][ia])]
    spread = [[up_div(y, SQ) for y in line] for line in spread]
    columns = list(zip(*model["density"]))
    lift = [[up_div(sum(map(mul, line, col)), ONE) for col in columns] for line in zip(*spread)]
    s = Fraction(box["s"], 1000)
    s_lo, s_hi = fx_down(s), fx_up(s)
    # distances on one exact integer lattice
    step = model["step"]
    unit = 100 * step.denominator
    ra, rb, dd = box["lo"] * step.denominator, box["hi"] * step.denominator, 100 * step.numerator
    pairs = [(fx_down(r), [(fx_up(t), fx_down(q)) for t, q in zip(cert["vc"], line) if q > 0])
             for r, line in zip(cert["rho"], coef)]
    z_left, z_right = model["z_left"], model["z_right"]
    bill = 0
    for d in range(nd):
        w1, w2 = model["chord"][d]
        f1, f2 = lift[d], lift[d + 1]
        sum1 = sum2 = 0
        for x in range(nx):
            near, far = distance_bracket(ra, rb, dd * d, dd * (d + 1), 2 * x - nx, 2 * x + 2 - nx,
                                         unit, nx)
            live = []
            for r, line in pairs:
                if r < far:
                    continue
                q = sum([e for t, e in line if t <= near])
                if q:
                    ratio = (r << SH) // far
                    live.append(((q << SH) // far, (ratio ** 3 >> (2 * SH)) - ONE))
            b0, b1 = 100 * near >> SH, 100 * far >> SH
            kernel = max(k_bins[b0:b1 + 1], default=0)
            quad = sum([q for q, _ in live])
            if quad == 0:
                sum1 += f1[-1]
                sum2 += f2[-1]
                continue
            flat, at = 0, 0
            best1 = best2 = 0
            for iz in range(nz):
                y = z_left[iz]
                while at < len(live) and live[at][1] <= y:
                    q, cap = live[at]
                    quad -= q
                    flat += q * cap * cap
                    at += 1
                credit = (quad * y * y + flat) >> (2 * SH)
                rest = credit - mul_up(kernel, z_right[iz])
                back = s_lo * credit >> SH
                debit = back + (rest if rest > 0 else 0)
                best1 = max(best1, f1[iz] - debit)
                best2 = max(best2, f2[iz] - debit)
                # F and the credit grow with z, so no later interval can exceed F(last) - s*credit
                if f1[-1] - back <= best1 and f2[-1] - back <= best2:
                    break
            sum1 += best1
            sum2 += best2
        bill += w1 * sum1 + w2 * sum2
    owed = up_div(bill, ONE) + mul_up(ONE + s_hi, need)
    require(paid >= owed, "spike", "payment fails on bins [" + str(box["lo"]) + ","
            + str(box["hi"]) + ")")
    return paid - owed


# ---------------------------------------------------------------- driver

def finish_row(ctx, index, blocks):
    cert, coef, _, models, cache = ctx
    row = cert["rows"][index]
    pack = packing_term(cert, row, cache)[0]
    phi, need, k_bins, s_bins = close_row(cert, row, pack, blocks)
    margin = phi - fx_up(cert["delta"])
    require(margin >= 0, "row", "Phi < delta on row " + str(index))
    active, vacuous, worst, covered = 0, 0, None, [False] * BINS
    if need > 0:
        for box in row["boxes"]:
            slack = spike_box(cert, coef, box, models[box["st"]], need, margin, k_bins, s_bins)
            if slack is None:
                vacuous += 1
            else:
                active += 1
                worst = slack if worst is None else min(worst, slack)
            covered[box["lo"]:box["hi"]] = [True] * (box["hi"] - box["lo"])
        missing = [b for b in range(BINS) if s_bins[b] > 0 and not covered[b]]
        require(not missing, "uncovered", "bin " + str(missing[:1]) + " on row " + str(index))
    else:
        vacuous = len(row["boxes"])
    positive = sum(1 for x in s_bins if x > 0) if need > 0 else 0
    return index, margin, active, vacuous, worst, positive


_CTX = []


def _start(ctx):
    _CTX[:] = [ctx]


def _block(job):
    cert, coef, tables, _, _ = _CTX[0]
    index, j0, j1 = job
    return index, j0, column_block(cert, coef, cert["rows"][index], tables, j0, j1)


def _finish(job):
    return finish_row(_CTX[0], *job)


def split_rows(cert):
    """Blocks of polar columns of similar cost, largest first. They cover every column once."""
    jobs = []
    for index, row in enumerate(cert["rows"]):
        t = cert["row_tiers"][row["tier"]]
        cost = (t[0] + t[1] + t[2]) * t[3] * t[4]
        parts = min(t[3], 1 + cost // BLOCK_COST)
        marks = [t[3] * k // parts for k in range(parts + 1)]
        jobs += [(-cost // parts, index, a, b) for a, b in zip(marks, marks[1:])]
    return [job[1:] for job in sorted(jobs)]


def front_stages(cert, pi):
    """Stages 1 to 4 and 7. Returns what the row checks need."""
    rogers = stage_constants(cert, pi)
    pairs, pieces = stage_variance(cert)
    coef, prefixes = stage_pairs(cert)
    cache = {}
    rings, slacks = stage_coverage(cert, cache)
    stage_endpoint(cert["delta"], cert["upper_bound"], pi)
    return rogers, pairs, pieces, coef, prefixes, cache, rings, slacks


def workers():
    return max(1, min(16, (os.cpu_count() or 1) - 2))


def verify(path, serial):
    clock = time.monotonic_ns()

    def say(text):
        print("[V1 " + str((time.monotonic_ns() - clock) // 10 ** 9).rjust(4) + "s] " + text, flush=True)

    with open(path, "rb") as handle:
        raw = handle.read()
    cert = parse(load_text(raw))
    require(cert["delta"] == THEOREM_DELTA and cert["upper_bound"] == THEOREM_UPPER, "theorem",
            "certificate is for a different statement")
    say("certificate sha256 " + hashlib.sha256(raw).hexdigest())
    pi = pi_bracket()
    rogers, pairs, pieces, coef, prefixes, cache, rings, slacks = front_stages(cert, pi)
    say("stage 1 PASS  Rogers constant < " + show(rogers >> (WIDE - SH), 17) + "... < " + str(cert["kappa"]))
    say("stage 2 PASS  variance N=" + str(cert["variance"][0]) + " tau=" + str(cert["tau"]) + ", "
        + str(pairs) + " distinct weight pairs, " + str(pieces) + " integrated pieces")
    say("stage 3 PASS  " + str(len(prefixes)) + " inclusive prefixes; " + ", ".join(
        "r<=" + str(r) + ": " + str(u) + "<=" + str(m) for r, u, m in prefixes[:3]))
    worst = min(slacks)
    say("stage 4 PASS  " + str(len(cert["rows"])) + " rows, " + str(rings) + " rings, "
        + str(len(slacks)) + " active packing rows, least B_c-(m_in-m_out)T_0^3 = "
        + show(fx_down(worst[0]), 6) + " (row " + str(worst[1]) + ")")
    tables = cosine_tables(pi)
    models = [spike_model(cert, dims) for dims in cert["spike_tiers"]]
    ctx = (cert, coef, tables, models, cache)

    jobs = split_rows(cert)

    def run(mapper):
        parts = {}
        for index, j0, block in mapper(_block, jobs):
            parts.setdefault(index, []).append((j0, block))
        require(sum(map(len, parts.values())) == len(jobs), "arithmetic", "lost block")
        work = [(index, [b for _, b in sorted(got, key=lambda g: g[0])]) for index, got in parts.items()]
        return list(mapper(_finish, work))

    if serial:
        _start(ctx)
        results = run(map)
    else:
        with ProcessPoolExecutor(max_workers=workers(), initializer=_start, initargs=(ctx,)) as pool:
            results = run(pool.map)
    require(sorted(r[0] for r in results) == list(range(len(cert["rows"]))), "arithmetic", "lost row")
    least = min((r[1], r[0]) for r in results)
    say("stage 5 PASS  " + str(len(results)) + " rows, least Phi - delta = " + show(least[0])
        + " (row " + str(least[1]) + ")")
    active, vacuous = sum(r[2] for r in results), sum(r[3] for r in results)
    supplied = sum(len(r["boxes"]) for r in cert["rows"])
    require(active + vacuous == supplied, "arithmetic", "lost box")
    slack = min((r[4], r[0]) for r in results if r[4] is not None)
    say("stage 6 PASS  boxes supplied " + str(supplied) + ", active " + str(active) + ", vacuous "
        + str(vacuous) + ", positive bins covered " + str(sum(r[5] for r in results))
        + ", least slack " + show(slack[0]) + " (row " + str(slack[1]) + ")")
    stage_endpoint(cert["delta"], cert["upper_bound"], pi)
    say("stage 7 PASS  (9/10 - " + str(cert["delta"]) + ")(4 pi/3)^(1/3) < " + str(cert["upper_bound"]))
    print("V1 VERIFIED: all 7 stages pass", flush=True)


# ---------------------------------------------------------------- hostile controls

def _box_at(data, row, lo):
    return next(b for b in data["rows"][row]["spikes"] if b["i"] == lo)


def _silence(data, row, lo):
    box = _box_at(data, row, lo)
    for key in ("q", "qt", "qa"):
        box.pop(key, None)
    box.update(m="c", c=0)


ROW_ATTACKS = (
    ("row 114 unchanged", None, 114, lambda d: None),
    ("row 184 with its vacuous box zeroed", None, 184, lambda d: _silence(d, 184, 170)),
    ("spike box removed", "uncovered", 114, lambda d: d["rows"][114]["spikes"].remove(_box_at(d, 114, 192))),
    ("spike multiplier zeroed", "spike", 114, lambda d: _silence(d, 114, 192)),
    ("spike debit weight s tripled", "spike", 114,
     lambda d: _box_at(d, 114, 192).update(s=3 * _box_at(d, 114, 192)["s"])),
    ("delta raised to 3330/10^9", "row", 114, lambda d: d.update(delta="3330/1000000000")),
    ("screening factor lambda cut to 9/10", "row", 114, lambda d: d["rows"][114].update(lam="9/10")))


def row_attack(job):
    """Runs the full row and spike check of one edited row and reports the outcome as text."""
    data, which = job
    _, _, index, change = ROW_ATTACKS[which]
    change(data)
    try:
        cert = parse(data)
        coef = stage_pairs(cert)[0]
        ctx = (cert, coef, cosine_tables(pi_bracket()), [spike_model(cert, t) for t in cert["spike_tiers"]], {})
        columns = cert["row_tiers"][cert["rows"][index]["tier"]][3]
        block = column_block(cert, coef, cert["rows"][index], ctx[2], 0, columns)
        got = finish_row(ctx, index, [block])
    except ValueError as exc:
        return str(exc)
    return "ACCEPTED margin " + show(got[1])


def self_test(path):
    with open(path, "rb") as handle:
        raw = handle.read()
    text = raw.decode("utf-8")
    base = load_text(raw)
    pi = pi_bracket()
    results = []

    def expect(name, tag, action):
        try:
            action()
        except ValueError as exc:
            message = str(exc)
            good = message.startswith(tag + ":")
        else:
            message, good = "ACCEPTED", False
        results.append(good)
        print(("  rejected  " if good else "  PROBLEM   ") + name + "  [" + message[:96] + "]", flush=True)

    def edited(change):
        data = copy.deepcopy(base)
        change(data)
        return data

    def reads(change):
        return lambda: parse(edited(change))

    def fronts(change):
        return lambda: front_stages(parse(edited(change)), pi)

    def swap(old, new):
        require(text.count(old) >= 1, "self-test", "pattern missing")
        return lambda: parse(load_text(text.replace(old, new, 1).encode("utf-8")))

    def put(data, *path_value):
        node = data
        for key in path_value[:-2]:
            node = node[key]
        node[path_value[-2]] = path_value[-1]

    print("V1 self-test: input attacks", flush=True)
    expect("duplicate key", "schema", swap('"z0"', '"tau": "6034/10000", "z0"'))
    expect("float literal", "schema", swap('"z0": 5' if '"z0": 5' in text else '"z0":5', '"z0": 5.0'))
    expect("NaN constant", "schema", swap('"z0": 5' if '"z0": 5' in text else '"z0":5', '"z0": NaN'))
    expect("boolean in an integer field", "schema", reads(lambda d: put(d, "share", 0, 0, False)))
    expect("unknown key", "schema", reads(lambda d: put(d, "comment", "x")))
    expect("ragged share table", "schema", reads(lambda d: d["share"][3].pop()))
    expect("zero mesh size", "schema", reads(lambda d: put(d, "row_tiers", 2, 4, 0)))
    expect("negative multiplier in a full witness", "schema", reads(
        lambda d: put(next(b for b in d["rows"][114]["spikes"] if b["m"] == "f"), "q", 0, 0, -1)))

    def bad_unused(d):
        box = next(b for b in d["rows"][184]["spikes"] if b["i"] == 170)
        for key in ("c", "qt", "qa"):
            box.pop(key, None)
        box.update(m="f", q=[[0]])
    expect("malformed witness in a vacuous box", "schema", reads(bad_unused))

    print("V1 self-test: attacks on stages 1 to 4 and 7", flush=True)
    expect("kappa below the Rogers constant", "rogers", fronts(lambda d: put(d, "kappa", "7796355/10000000")))
    expect("negative r_s with a valid square", "constants", fronts(lambda d: put(d, "rs", "-" + d["rs"])))
    expect("r_s = 1224744871/10^9 < sqrt(3/2)", "constants",
           fronts(lambda d: put(d, "rs", "1224744871/1000000000")))
    expect("tau = 0.6040 with the same table", "variance", fronts(lambda d: put(d, "tau", "6040/10000")))
    expect("one epsilon set to zero", "variance", fronts(lambda d: put(d, "variance", "table", 5, 0, 0, 0)))
    expect("kernel pair failing by 2e-43", "variance", lambda: check_kernel_pair(
        Fraction(1, 4), Fraction(253392683210784964914840214887157429320842, 10 ** 42)))

    def pile(d):
        d["share"] = [[0] * len(d["vc"]) for _ in d["rho"]]
        d["share"][2][0] = 10000
    expect("all 10000 shares at radius 1.20001", "budget", fronts(pile))

    def heavy(d):
        d["share"][0][8] += 6300
        d["share"][25][0] -= 520
        for line in d["share"][3:]:
            for k in range(len(line)):
                line[k] = 0
        d["share"][25][0] = 10000 - sum(map(sum, d["share"]))
    expect("7367 shares at radius 1.08, capacity 7322", "budget", fronts(heavy))
    expect("9999 shares in total", "budget", fronts(lambda d: put(d, "share", 25, 0, 519)))
    expect("steep shell weight 1 -> 0", "monotonicity",
           fronts(lambda d: d["rows"][15].update(m_in="1/1", m_out="0/1")))
    expect("row removed", "coverage", fronts(lambda d: d["rows"].pop(100)))
    expect("last row stops short of zero", "coverage", fronts(lambda d: put(d, "rows", 247, "rp", "1/1000")))
    expect("trial excess outside (0,1)", "row-domain", fronts(lambda d: put(d, "rows", 55, "y0", "13/10")))
    expect("decimal endpoint one unit lower", "endpoint",
           fronts(lambda d: put(d, "upper_bound", "1450787406801/1000000000000")))

    print("V1 self-test: attacks on rows and spikes", flush=True)
    with ProcessPoolExecutor(max_workers=min(8, workers())) as pool:
        verdicts = list(pool.map(row_attack, [(base, k) for k in range(len(ROW_ATTACKS))]))
    for (name, tag, _, _), message in zip(ROW_ATTACKS, verdicts):
        if tag is None:
            require(message.startswith("ACCEPTED"), "self-test", name + ": " + message)
            print("  accepted  " + name + "  [positive control, " + message[9:] + "]", flush=True)
        else:
            good = message.startswith(tag + ":")
            results.append(good)
            print(("  rejected  " if good else "  PROBLEM   ") + name + "  [" + message[:96] + "]", flush=True)
    bad = results.count(False)
    print("V1 self-test: " + str(len(results) - bad) + " of " + str(len(results))
          + " hostile controls rejected for the intended reason", flush=True)
    require(bad == 0 and len(results) >= 12, "self-test", str(bad) + " controls failed")
    print("V1 SELF-TEST PASS", flush=True)


def main(argv):
    flags = [a for a in argv if a.startswith("--")]
    names = [a for a in argv if not a.startswith("--")]
    require(set(flags) <= {"--self-test", "--serial"} and len(names) <= 1, "usage",
            "verify_v1.py [cert.json] [--self-test] [--serial]")
    path = names[0] if names else os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert.json")
    if "--self-test" in flags:
        self_test(path)
    else:
        verify(path, "--serial" in flags)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, OSError) as problem:
        print("V1 REJECTED: " + str(problem), file=sys.stderr, flush=True)
        sys.exit(1)
