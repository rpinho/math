#!/usr/bin/env python3
"""Exact verifier for the certificate of C_106a < 11063/100000.

Usage (standard library only):
    python3 -B -O -I -S verify_v1.py cert.json [--jobs N]
    python3 -B -O -I -S verify_v1.py --self-test [--jobs N]

All arithmetic is fractions.Fraction or int. Intermediate values are rounded
outwards to the grid 2^-80, always in the direction that weakens the claim.
Every failed condition raises ValueError, so the checks survive python -O.
Section and lemma numbers refer to PROOF.md. Exit status: 0 accepted, 1 rejected.
"""
import copy
import json
import multiprocessing
import os
import sys
from fractions import Fraction as Q

GRID = 1 << 80
TARGET = Q(11063, 100000)
SLACK = Q(10**9 + 1, 10**9)      # the time l_0 lies in (n0 k+, n0 k+ SLACK)
ZERO, ONE, HALF = Q(0), Q(1), Q(1, 2)
THIRD, QUARTER, SIXTH, TWELFTH = Q(1, 3), Q(1, 4), Q(1, 6), Q(1, 12)


# ---------------------------------------------------------------- primitives

def need(condition, message):
    if condition is not True:
        raise ValueError(message)


def ceil_int(x):
    return -((-x.numerator * GRID) // x.denominator)


def up(x):
    return Q(ceil_int(x), GRID)


def down(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def floor_sqrt(n):
    """Integer square root by Newton iteration, checked before it is returned."""
    need(type(n) is int and n >= 0, "square root domain")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) // 2)
    while True:
        s = (r + n // r) // 2
        if s >= r:
            break
        r = s
    need(r * r <= n < (r + 1) * (r + 1), "square root check")
    return r


def sqrt_up(x):
    n = -((-x.numerator * GRID * GRID) // x.denominator)
    r = floor_sqrt(n)
    return Q(r if r * r == n else r + 1, GRID)


def decimal_text(x, places=18):
    """Decimal digits of x, truncated towards zero, without any float."""
    scaled = abs(x.numerator) * 10**places // x.denominator
    digits = str(scaled).rjust(places + 1, "0")
    return ("-" if x < 0 else "") + digits[:-places] + "." + digits[-places:]


# -------------------------------------------------------- strict JSON schema

def reject_token(token):
    raise ValueError("schema: number is not an integer: " + str(token)[:40])


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "schema: duplicate key " + repr(key))
        out[key] = value
    return out


def parse_text(text):
    try:
        return json.loads(text, parse_float=reject_token, parse_constant=reject_token,
                          object_pairs_hook=unique_object)
    except RecursionError:
        raise ValueError("schema: nesting too deep") from None


def as_object(x, keys, where):
    need(type(x) is dict and set(x) == set(keys), "schema: keys of " + where)
    return x


def as_list(x, low, high, where):
    need(type(x) is list and low <= len(x) <= high, "schema: list " + where)
    return x


def as_int(x, low, high, where):
    need(type(x) is int, "schema: integer type " + where)
    need(low <= x <= high, "schema: integer range " + where)
    return x


def as_rational(x, where):
    need(type(x) is list and len(x) == 2 and type(x[0]) is int and type(x[1]) is int
         and x[1] > 0, "schema: rational " + where)
    return Q(x[0], x[1])


def read_chain(x, positive, where):
    as_object(x, ("n0", "ri", "rows"), where)
    if positive:
        as_int(x["ri"], 0, 5000, where + ".ri")
    else:
        need(x["ri"] is None, "schema: ri must be null in " + where)
    rows = []
    for r in as_list(x["rows"], 1, 12, where + ".rows"):
        as_list(r, 5, 5, where + ".row")
        a, a2, eta = (as_rational(v, where + ".row") for v in r[:3])
        need(ZERO < a < a2 < ONE and eta > 0, "schema: row order " + where)
        blocks = [(as_int(as_list(b, 2, 2, where + ".block")[0], 1, 10**6, where + ".B"),
                   as_int(b[1], 2, 5000, where + ".j"))
                  for b in as_list(r[3], 1, 200, where + ".blocks")]
        need(type(r[4]) is bool, "schema: cap flag " + where)
        rows.append((a, a2, eta, blocks, r[4]))
    return {"n0": as_int(x["n0"], 1, 1000, where + ".n0"), "ri": x["ri"], "rows": rows}


def read_band(x, where):
    as_object(x, ("c", "L1", "bridge", "slices"), where)
    as_list(x["c"], 2, 2, where + ".c")
    out = {"c": tuple(as_rational(v, where + ".c") for v in x["c"]),
           "L1": as_rational(x["L1"], where + ".L1"), "bridge": [], "slices": []}
    need(ZERO <= out["c"][0] < out["c"][1], "schema: band order " + where)
    for b in as_list(x["bridge"], 1, 1000, where + ".bridge"):
        as_object(b, ("Lb", "n", "ri"), where + ".bridge")
        out["bridge"].append((as_rational(b["Lb"], where + ".bridge.Lb"),
                              as_int(b["n"], 1, 5000, where + ".bridge.n"),
                              as_int(b["ri"], 0, 5000, where + ".bridge.ri")))
    for s in as_list(x["slices"], 1, 1000, where + ".slices"):
        as_object(s, ("La", "Lb", "nH", "pos", "zero"), where + ".slice")
        out["slices"].append({
            "La": as_rational(s["La"], where + ".La"),
            "Lb": None if s["Lb"] is None else as_rational(s["Lb"], where + ".Lb"),
            "nH": None if s["nH"] is None else as_int(s["nH"], 1, 5000, where + ".nH"),
            "pos": read_chain(s["pos"], True, where + ".pos"),
            "zero": None if s["zero"] is None else read_chain(s["zero"], False, where + ".zero")})
    return out


def read_certificate(text):
    """Parse everything first, so nothing malformed can hide behind a skipped branch."""
    raw = as_object(parse_text(text), ("theta", "cut", "cmax", "alb", "steps", "cgrid", "bands"),
                    "certificate")
    cert = {k: as_rational(raw[k], k) for k in ("theta", "cut", "cmax", "alb")}
    need(cert["theta"] == TARGET, "target: theta is not 11063/100000")
    cert["steps"] = as_int(raw["steps"], 1, 1000, "steps")
    grid = [as_rational(x, "cgrid") for x in as_list(raw["cgrid"], 2, 1000, "cgrid")]
    need(grid[0] == cert["cut"] and grid[-1] == cert["cmax"], "cover: cgrid endpoints")
    need(all(x < y for x, y in zip(grid, grid[1:])), "cover: cgrid order")
    bands = [read_band(b, "band " + str(i))
             for i, b in enumerate(as_list(raw["bands"], 1, 1000, "bands"))]
    need(bands[0]["c"][0] == 0 and bands[-1]["c"][1] == cert["cut"], "cover: band endpoints")
    need(all(x["c"][1] == y["c"][0] for x, y in zip(bands, bands[1:])), "cover: band order")
    cert["cgrid"], cert["bands"] = grid, bands
    return cert


# -------------------------------------------- rank loss (PROOF Lemmas 3 and 4)

def loss_mixing(b, f):
    """P1: maximum of p(2b+f-1-p)/b over 0 <= p <= min(b, f)."""
    p = max(ZERO, min(b, f, b - (1 - f) * HALF))
    return Q(p * (2 * b + f - 1 - p), b)


def loss_middle(b, f):
    """P2: maximum of 2p(b+f-1/2-p) over 0 <= p <= min(b, f, 1/2)."""
    p = max(ZERO, min(b, f, HALF, (b + f - HALF) * HALF))
    return 2 * p * (b + f - HALF - p)


def rank_step(b, f, middle, rho_low=ZERO):
    need(ZERO < b <= ONE and ZERO <= f <= HALF, "rank step domain")
    loss = loss_mixing(b, f)
    if middle:
        loss = max(loss, loss_middle(b, f), rho_low * f * f)
    return up(b - loss)


def rank_bounds(cl, ch, L, n, middle):
    """Upper bounds B_0, B_1, ... (at most n steps, stopping when no step is left)."""
    k, inverse = ch * ch * HALF, Q(1, 1 - cl * cl)
    out = [ONE]
    for j in range(1, n + 1):
        z = L - (j + 2) * k
        if z <= 0:
            break
        out.append(rank_step(out[-1], down(2 * z * inverse), middle))
    return out


def rank_drop(cl, ch, L, i):
    """(4/(1-c^2)^2)(z^3/(3k)+z^2/2) at z = L-(i+3)k, rounded to the safe endpoint."""
    k = ch * ch * HALF
    z = L - (i + 3) * k
    need(i >= 0 and k > 0 and z > 0, "rank drop domain")
    return Q(4 * (Q(z**3, 3 * k) + z * z * HALF), (1 - cl * cl)**2)


def rho_upper(cl, ch, L, i):
    seq = rank_bounds(cl, ch, L, i, True)
    need(len(seq) == i + 1 and seq[i] > THIRD, "rho bound domain")
    return up(Q(seq[i] - THIRD, rank_drop(cl, ch, L, i)))


# --------------------------------------------------- savings (PROOF Section 5)

def base_saving(cl, ch):
    return Q(cl * (1 + cl), 18) + Q(cl * (2 - 5 * ch)**2, 72)


def fourth_saving(ch, cap):
    w = min(TWELFTH, max(ZERO, QUARTER - cap))
    return (1 - ch) * w * (QUARTER - cap - w * HALF)


def bridge_saving(cl, ch, cap, right, rho_max):
    """Lower bound for S(c+, cap - s rho) - (1-c-) right rho/3 on 0 <= rho <= rho_max."""
    need(SIXTH <= cap < QUARTER, "bridge cap range")
    s, price, w = Q(1 - ch * ch, 3), Q((1 - cl) * right, 3), QUARTER - cap
    slope = (1 - ch) * w * s - price
    if slope >= 0:
        return fourth_saving(ch, cap)
    if cap - s * rho_max >= SIXTH:
        r = min(rho_max, Q(Q(price, (1 - ch) * s) - w, s))
        return fourth_saving(ch, cap - s * r) - price * r
    return fourth_saving(ch, cap) + slope * rho_max        # tangent of a convex function


def capped_piece(cl, half_c, x0, x1, cap):
    """Integral over [x0,x1] of max(cl(s-c+/2)_+, 1/2-s-cap), for cap <= 1/2-c+/2."""
    if x1 <= x0:
        return ZERO
    meet = Q(HALF - cap + cl * half_c, 1 + cl)
    y = max(x0, min(x1, meet))
    total = (HALF - cap) * (y - x0) - (y * y - x0 * x0) * HALF
    low = max(y, half_c)
    if x1 > low:
        total += cl * ((x1 - half_c)**2 - (low - half_c)**2) * HALF
    return total


def row_saving(cl, ch, D, T, cap):
    """V(D) of PROOF Lemma 9: saving below 1/9 before the excess is paid."""
    half_c, start = ch * HALF, (1 - D) * HALF
    top, four = Q(1 - cl, 3), Q(1 - cl, 4)
    lo, hi = min(start, four), max(start, four)
    need(half_c < lo and hi <= top, "saving domain")
    need(T < HALF - half_c and (cap is None or cap < HALF - half_c), "cap size")
    total = Q(cl * (1 + cl), 18) + cl * (lo - half_c)**2 * HALF
    middle = T if start < four else cap
    if middle is None:
        total += cl * ((hi - half_c)**2 - (lo - half_c)**2) * HALF
    else:
        total += capped_piece(cl, half_c, lo, hi, middle)
    return total + capped_piece(cl, half_c, hi, top, T if cap is None else min(T, cap))


# ------------------------------------------ doubling (PROOF Lemmas 6 to 11)

def check_clique_branch(iota, b, eta):
    """Lemma 7 needs 0 <= iota < b as well as the square: beyond b + sqrt(eta b) only the
    square holds, and the pole of the clique map would lie inside the interval."""
    need(ZERO <= iota < b and (b - iota)**2 >= eta * b, "clique branch")


def clique_bound(iota, b, eta, j):
    """j-1 iterations of x -> x(1 - eta/(b-x)), rounded up, in grid integers."""
    X = ceil_int(iota)
    scaled_b, factor, bd = b.numerator * GRID, eta.numerator * b.denominator * GRID, b.denominator
    ed = eta.denominator
    for _ in range(j - 1):
        gap = scaled_b - X * bd
        need(gap > 0 and X >= 0, "clique iterate domain")
        X -= X * factor // (ed * gap)
    return Q(X, GRID)


def power_bounds(j, B):
    """Grid bounds lo <= (1-2/j)^B <= hi by binary powering."""
    r, lo, hi = Q(j - 2, j), ONE, ONE
    for bit in bin(B)[2:]:
        lo, hi = down(lo * lo), up(hi * hi)
        if bit == "1":
            lo, hi = down(lo * r), up(hi * r)
    return lo, hi


def row_margin(cl, ch, row, l_min, cap, demand, rho_is_zero):
    a, a2, eta, blocks, _ = row
    b, b2, h, k = 1 - a, 1 - a2, l_min * SLACK, ch * ch * HALF
    need(eta < b2 and b * HALF <= Q(1 - ch, 3) and b2 > ch, "row domain")
    e = a2 - a + eta
    q = sqrt_up(b * e) if 16 * e <= b else 2 * e + b * Q(1, 8)
    need(q < b, "closure threshold")
    T = up((a + q)**2 * HALF + 2 * h)
    R = a * HALF - T
    need(R > 0 and T - h > k, "row time")
    if rho_is_zero:
        need(12 * T >= 1, "row time below 1/12")
    sup, mass = R + h, h * R + h * h * HALF
    area, slope, weight, count = ZERO, ZERO, ONE, 0
    for B, j in blocks:
        iota = up(b * HALF + sup)
        check_clique_branch(iota, b2, eta)
        iota = clique_bound(iota, b, eta, j)
        lo, hi = power_bounds(j, B)
        g_lo, g_hi = Q(j - 2, 2) * (1 - hi), Q(j - 2, 2) * (1 - lo)
        push = iota * h * HALF
        area = up(area + mass * g_hi + push * (B - g_lo))
        slope = up(slope + weight * g_hi)
        weight = up(weight * hi)
        mass = up(hi * mass + push * (1 - lo))
        sup = up(hi * sup + iota * HALF * (1 - lo))
        count += B
    elapsed = count * l_min
    need(min(R, elapsed) - cl * (b - ch) * HALF >= slope * h, "row monotonicity 1")
    turn = Q(1 + cl, 2)
    if cap is not None and a < turn:
        rest = max(ZERO, min(a2, turn) * HALF - T - elapsed)
        need(cap - T >= slope * h + rest, "row monotonicity 2")
    tail = max(ZERO, R - elapsed)
    margin = row_saving(cl, ch, a, T, cap) - area - tail * tail * HALF - demand
    need(margin > 0, "row margin")
    return margin


def check_chain(cl, ch, delta, alb, sl, chain, positive):
    k, g0, La = ch * ch * HALF, Q(1 + 5 * ch * ch, 6), sl["La"]
    A, n0, rows, cap = base_saving(cl, ch), chain["n0"], chain["rows"], None
    if sl["Lb"] is not None:
        cap, n = 2 * sl["Lb"] + g0, sl["nH"]
        if n is not None:
            seq = rank_bounds(cl, ch, La, n, False)
            need(len(seq) == n + 1 and seq[n] < 2 * alb, "slice cap")
            cap = min(cap, sl["Lb"] + n * k + g0)
        if cap >= QUARTER:
            cap = None
    demand = delta
    if positive:
        demand += Q(1 - cl, 3) * rho_upper(cl, ch, La, chain["ri"]) * La
        ceiling = Q(2 + ch, 3)
    else:
        u = 6 * (delta - A)
        if cap is not None:
            u = min(u, 12 * (delta - A - fourth_saving(ch, cap)))
        ceiling = 1 - Q(1 - ch, 3) + max(ZERO, u)
    seq = rank_bounds(cl, ch, La, n0 << (len(rows) - 1), positive)
    reached, worst = ZERO, None
    for i, row in enumerate(rows):
        reached = max(reached, 1 - (1 - cl) * seq[min(len(seq) - 1, n0 << i)])
        need(row[0] <= reached, "row start")
        margin = row_margin(cl, ch, row, (n0 << i) * k, cap if row[4] else None, demand,
                            not positive)
        worst = margin if worst is None else min(worst, margin)
        reached = max(reached, row[1])
    need(reached > ceiling, "chain ceiling")
    return len(rows), sum(len(r[3]) for r in rows), worst


def check_band(band, delta, alb):
    (cl, ch), L = band["c"], band["L1"]
    k, g0, A = ch * ch * HALF, Q(1 + 5 * ch * ch, 6), base_saving(cl, ch)
    need(ZERO < L < QUARTER, "small L range")
    need(A + bridge_saving(cl, ch, 2 * L + g0, L, HALF) > delta, "small L")
    for right, n, i in band["bridge"]:
        need(L < right < QUARTER, "bridge order")
        seq = rank_bounds(cl, ch, L, n, False)
        need(len(seq) == n + 1 and seq[n] < 2 * alb, "bridge cap")
        rho_max = min(HALF, rho_upper(cl, ch, L, i))
        need(A + bridge_saving(cl, ch, right + n * k + g0, right, rho_max) > delta,
             "bridge saving")
        L = right
    rows = blocks = chains = 0
    worst, last = None, len(band["slices"]) - 1
    for t, sl in enumerate(band["slices"]):
        need(sl["La"] == L and L < QUARTER, "slice order")
        need((sl["Lb"] is None) == (t == last), "last slice")
        # The last slice runs up to 1/4 without any cap, so its nH field is not used.
        if sl["Lb"] is not None:
            need(L < sl["Lb"] < QUARTER, "slice order")
        need(sl["zero"] is not None or A > delta, "zero chain missing")
        for chain, positive in ((sl["pos"], True), (sl["zero"], False)):
            if chain is None:
                continue
            r, b, m = check_chain(cl, ch, delta, alb, sl, chain, positive)
            chains, rows, blocks = chains + 1, rows + r, blocks + b
            worst = m if worst is None else min(worst, m)
        L = sl["Lb"]
    return {"bands": 1, "bridges": len(band["bridge"]), "slices": last + 1, "chains": chains,
            "rows": rows, "blocks": blocks, "margin": worst}


# ----------------------------------- global constants and boxes (PROOF 3 and 7)

def check_constants(cert):
    th, cut, cmax, alb = (cert[x] for x in ("theta", "cut", "cmax", "alb"))
    delta = Q(1, 9) - th
    need(delta == Q(433, 900000), "constants: delta")
    need(ZERO < cut < Q(1, 50) < cmax <= Q(2, 5), "constants: c range")
    need(Q(2, 27) < th and Q(1, 10) < th, "constants: degree profile")
    c = Q(1, 20)
    need(Q(3, 32) + 3 * c * c * HALF < th, "constants: high rank, small c")
    need(Q(1, 9) + Q(c * (-3 + 6 * c - 7 * c * c), 54) < th, "constants: high rank")
    need(cmax * HALF < alb < HALF and alb * (1 - alb) * HALF < th, "constants: alpha")
    need(Q(1 - cmax + 3 * cmax**2 - 4 * cmax**3, 8) < th and Q(3, 32) < th, "constants: cmax")
    need(cmax**2 + HALF - alb < QUARTER, "constants: L below 1/4")
    need(Q(1 - 2 * cmax, 1 - cmax) > Q(HALF, 1 - cmax**2), "constants: degree lift")
    need(base_saving(cut, Q(1, 50)) > delta and Q(1, 50 * 18) > delta, "constants: A above delta")
    return delta


def check_boxes(delta, c_lo, c_hi, steps):
    stack = [(c_lo, c_hi, ZERO, HALF, ZERO, QUARTER)]
    count, volume = {"third": 0, "rank": 0, "integral": 0}, ZERO
    while stack:
        box = stack.pop()
        c0, c1, r0, r1, l0, l1 = box
        k, a0 = c1 * c1 * HALF, Q(1 + r0, 3)
        g = c1 * c1 + (1 - c0 * c0) * (HALF - a0)
        reason = "third" if l0 > 2 * k + g else None
        if reason is None:
            demand = delta + Q((1 - c0) * r1, 3) * min(l1, Q(1 + 5 * c1**2 - (1 - c1**2) * r1, 6))
            b, cap, A, inverse = ONE, 2 * l1 + g, base_saving(c0, c1), Q(1, 1 - c0 * c0)
            for i in range(steps + 1):
                z = l0 - (i + 3) * k
                if b < a0 + (r0 * rank_drop(c0, c1, l0, i) if z > 0 else 0):
                    reason = "rank"
                    break
                if b < 2 * a0:
                    cap = min(cap, l1 + i * k + g)
                if A + fourth_saving(c1, cap) > demand:
                    reason = "integral"
                    break
                if z <= 0:
                    break
                b = rank_step(b, down(2 * z * inverse), True, r0)
        if reason is not None:
            count[reason] += 1
            volume += (c1 - c0) * (r1 - r0) * (l1 - l0)
            continue
        widths = (3 * (c1 - c0), r1 - r0, 4 * (l1 - l0))
        need(max(widths) > Q(1, 10**6), "unresolved box")
        d = 2 * widths.index(max(widths))
        mid = (box[d] + box[d + 1]) * HALF
        stack.append(box[:d + 1] + (mid,) + box[d + 2:])
        stack.append(box[:d] + (mid,) + box[d + 1:])
    need(volume == (c_hi - c_lo) * Q(1, 8), "box volume")
    return count


# -------------------------------------------------------------------- driver

def run_job(job):
    kind, args = job
    return check_band(*args) if kind == "band" else check_boxes(*args)


def make_jobs(cert, delta):
    jobs = [("band", (b, delta, cert["alb"])) for b in cert["bands"]]
    grid = cert["cgrid"]
    return jobs + [("box", (delta, x, y, cert["steps"])) for x, y in zip(grid, grid[1:])]


def verify_text(text, pool=None):
    cert = read_certificate(text)
    jobs = make_jobs(cert, check_constants(cert))
    results = list(map(run_job, jobs) if pool is None else pool.imap(run_job, jobs))
    need(len(results) == len(jobs) == len(cert["bands"]) + len(cert["cgrid"]) - 1, "job manifest")
    total = {}
    for part in results:
        for key, value in part.items():
            if key == "margin":
                total[key] = min(total.get(key, value), value)
            else:
                total[key] = total.get(key, 0) + value
    return total


def report(total):
    print("boxes: " + ", ".join(k + " " + str(total[k]) for k in ("third", "rank", "integral"))
          + ", total " + str(total["third"] + total["rank"] + total["integral"]))
    print(", ".join(k + " " + str(total[k])
                    for k in ("bands", "bridges", "slices", "chains", "rows", "blocks")))
    print("smallest row margin (truncated): " + decimal_text(total["margin"]))


# ----------------------------------------------------------------- self-test

def tampered(data):
    """(name, expected reason, text). Each text differs from the certificate in one place."""
    out = []

    def add(name, reason, edit):
        x = copy.deepcopy(data)
        edit(x)
        out.append((name, reason, json.dumps(x)))

    def put(*path):
        def edit(x):
            for key in path[:-2]:
                x = x[key]
            x[path[-2]] = path[-1]
        return edit

    first = ("bands", 0, "slices", 0)
    row = first + ("pos", "rows", 0)
    last = len(data["bands"][0]["slices"]) - 1
    text = json.dumps(data)
    out.append(("truncated JSON", "Expecting", text[:-1]))
    out.append(("duplicate key", "duplicate key", '{"theta": [11063, 100000], ' + text[1:]))
    for name, token in (("decimal literal", "[0.11063, 1]"), ("NaN literal", "[NaN, 1]")):
        out.append((name, "not an integer", text.replace("[11063, 100000]", token, 1)))
    add("stronger target", "target", put("theta", [11062, 100000]))
    add("weaker target", "target", put("theta", [11064, 100000]))
    add("unknown key", "schema: keys", put("note", 1))
    add("three-entry rational", "schema: rational", put("cut", [47, 10000, 1]))
    add("zero denominator", "schema: rational", put("cut", [47, 0]))
    add("boolean as numerator", "schema: rational", put("bands", 0, "c", [[False, 1], [1, 1000]]))
    add("boolean as block length", "schema: integer type", put(*row, 3, 0, 0, True))
    add("integer as cap flag", "schema: cap flag", put(*row, 4, 1))
    add("negative rank index", "schema: integer range", put(*first, "pos", "ri", -1))
    add("negative bridge index", "schema: integer range", put("bands", 0, "bridge", 0, "ri", -1))
    add("negative cap index", "schema: integer range", put(*first, "nH", -1))
    add("bands swapped", "cover: band", lambda x: x["bands"].insert(0, x["bands"].pop(1)))
    add("reversed band", "schema: band order", put("bands", 0, "c", [[1, 1000], [0, 1]]))
    add("band missing", "cover: band", lambda x: x["bands"].pop(3))
    add("box grid gap", "cover: cgrid", lambda x: x["cgrid"].pop())
    add("box grid disorder", "cover: cgrid", lambda x: x["cgrid"].insert(1, x["cgrid"].pop(2)))
    add("slice missing", "slice order", lambda x: x["bands"][0]["slices"].pop(1))
    add("last slice missing", "last slice", lambda x: x["bands"][0]["slices"].pop(last))
    add("zero chain removed", "zero chain missing", put(*first, "zero", None))
    add("bridge reaches too far", "bridge saving", put("bands", 0, "bridge", 0, "Lb", [6, 100]))
    add("row starts too high", "row start", put(*row, 0, [36, 100]))
    add("row target raised", "row", put(*row, 1, [38, 100]))
    add("eta too large", "row time", put(*row, 2, [1, 10]))
    add("chain cut short", "chain ceiling", lambda x: x["bands"][0]["slices"][0]["pos"]["rows"].pop())
    add("one block dropped", "row", lambda x: x["bands"][0]["slices"][0]["pos"]["rows"][0][3].pop())
    add("alpha bound raised", "constants: alpha", put("alb", [34, 100]))
    return out


def direct_controls():
    """Conditions that an edited certificate cannot reach first."""
    cl, ch, L = Q(0), Q(1, 1000), Q(1, 16)
    calls = (("clique size beyond the pole", check_clique_branch, (Q(3, 5), HALF, Q(1, 100))),
             ("clique map past its critical point", check_clique_branch, (Q(9, 20), HALF, Q(1, 100))),
             ("rank index -1 passed to the lemma", rank_drop, (cl, ch, L, -1)),
             ("rank argument above 1/2", rank_step, (ONE, Q(3, 5), True)))
    out = []
    for name, function, args in calls:
        try:
            function(*args)
            out.append((name, False, "ACCEPTED"))
        except ValueError as error:
            out.append((name, True, str(error)))
    return out


def run_control(control):
    name, reason, text = control
    try:
        verify_text(text)
    except ValueError as error:
        return name, reason in str(error), str(error)[:70]
    return name, False, "ACCEPTED"


def self_test(pool):
    # The unrestricted quadratic for P2 would give 9/8 here; the true maximum is 1.
    need(loss_middle(ONE, ONE) == 1, "self-test: P2 at (1,1)")
    for bi in range(1, 25):
        for fi in range(0, 13):
            b, f = Q(bi, 24), Q(fi, 24)
            grid = [Q(p, 96) for p in range(97) if Q(p, 96) <= min(b, f)]
            need(loss_mixing(b, f) == max(Q(p * (2 * b + f - 1 - p), b) for p in grid),
                 "self-test: P1 against enumeration")
            need(loss_middle(b, f) == max(2 * p * (b + f - HALF - p) for p in grid if p <= HALF),
                 "self-test: P2 against enumeration")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert.json")
    text = load(path)
    report(verify_text(text, pool))
    print("positive control: untouched certificate accepted")
    controls = tampered(parse_text(text))
    results = pool.map(run_control, controls, chunksize=1) + direct_controls()
    for name, good, message in results:
        print(("rejected  " if good else "FAILED    ") + name + " -> " + message)
    need(len(results) == len(controls) + 4 and len(controls) >= 12 and all(r[1] for r in results),
         "self-test: a negative control was not rejected for the expected reason")
    print("PASS self-test: " + str(len(results)) + " of " + str(len(controls) + 4)
          + " negative controls rejected")


def load(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


def run_cli(argv):
    args, workers = list(argv), min(8, os.cpu_count() or 1)
    if len(args) >= 2 and args[-2] == "--jobs":
        need(args[-1] in [str(n) for n in range(1, 65)], "usage: --jobs takes 1 to 64")
        workers, args = int(args[-1]), args[:-2]
    need(len(args) == 1 and (args[0] == "--self-test" or not args[0].startswith("-")),
         "usage: verify_v1.py cert.json | --self-test  [--jobs N]")
    with multiprocessing.get_context("spawn").Pool(workers) as pool:
        if args[0] == "--self-test":
            self_test(pool)
        else:
            report(verify_text(load(args[0]), pool))
            print("PASS verify_v1: C_106a < 11063/100000")


if __name__ == "__main__":
    try:
        run_cli(sys.argv[1:])
    except (ValueError, OSError) as failure:
        print("REJECTED: " + str(failure), file=sys.stderr)
        sys.exit(1)
