#!/usr/bin/env python3
"""Ball-arithmetic verifier for the certificate of C_106a < 11063/100000.

Usage (needs python-flint):
    python3 -B -O verify_v2_arb.py cert.json [--jobs N]
    python3 -B -O verify_v2_arb.py --self-test [--jobs N]

No code or helper name is shared with verify_v1.py, and the formulas differ:
* rank losses use branchless differences of squared positive parts;
* the saving uses closed cap integrals, and the bridges a tangent-line bound;
* every contraction interval is iterated one by one, with no closed geometric sum.
Real quantities are arb balls. For balls, a > b is true only when every point of a
exceeds every point of b, so an undecided comparison counts as a failure. Exact
comparisons (cover, ordering, choice of case) are made on fmpq rationals.
Lemma numbers refer to PROOF.md. Exit status: 0 accepted, 1 rejected.
"""
import collections
import json
import multiprocessing
import os
import sys

from flint import arb, ctx, fmpq

ctx.prec = 192

CLAIM = (11063, 100000)
F0, F1, FH, FQ = fmpq(0), fmpq(1), fmpq(1, 2), fmpq(1, 4)
NIL, UNIT = arb(0), arb(1)
SAFE_L = fmpq(10**9 + 1, 10**9)


class Refused(ValueError):
    """Raised whenever a condition is not certified."""


def certify(flag, why):
    if flag is not True:
        raise Refused(why)


def ball(x):
    return arb(x)


def plus(x):
    """Enclosure of the positive part."""
    return x.max(NIL)


# ------------------------------------------------------------- input reading

def no_real_numbers(token):
    raise Refused("format: non-integer number " + str(token)[:30])


def no_repeats(items):
    table = dict(items)
    certify(len(table) == len(items), "format: repeated key")
    return table


def decode(document):
    try:
        return json.loads(document, parse_float=no_real_numbers, parse_constant=no_real_numbers,
                          object_pairs_hook=no_repeats)
    except RecursionError:
        raise Refused("format: nested too deeply") from None
    except json.JSONDecodeError as bad:
        raise Refused("format: not JSON: " + str(bad)) from None


def fields(obj, names):
    certify(type(obj) is dict and sorted(obj) == sorted(names.split()), "format: fields " + names)
    return [obj[n] for n in names.split()]


def whole(x, least, most):
    certify(type(x) is int and least <= x <= most, "format: integer")
    return x


def ratio(x):
    certify(type(x) is list and len(x) == 2, "format: ratio shape")
    certify(type(x[0]) is int and type(x[1]) is int and x[1] >= 1, "format: ratio entries")
    return fmpq(x[0], x[1])


def sequence(x, most):
    certify(type(x) is list and 1 <= len(x) <= most, "format: array")
    return x


ChainSpec = collections.namedtuple("ChainSpec", "first index steps")
StepSpec = collections.namedtuple("StepSpec", "low high eta runs capped")
SliceSpec = collections.namedtuple("SliceSpec", "left right loss positive zero")
BandSpec = collections.namedtuple("BandSpec", "lo hi small links slices")


def chain_spec(obj, with_index):
    first, index, rows = fields(obj, "n0 ri rows")
    certify(with_index or index is None, "format: index on a zero chain")
    steps = []
    for item in sequence(rows, 12):
        certify(type(item) is list and len(item) == 5, "format: row shape")
        certify(type(item[4]) is bool, "format: row flag")
        runs = []
        for pair in sequence(item[3], 200):
            certify(type(pair) is list and len(pair) == 2, "format: block shape")
            runs.append((whole(pair[0], 1, 10**6), whole(pair[1], 2, 5000)))
        steps.append(StepSpec(ratio(item[0]), ratio(item[1]), ratio(item[2]), runs, item[4]))
        certify(F0 < steps[-1].low < steps[-1].high < F1 and steps[-1].eta > F0, "format: row order")
    return ChainSpec(whole(first, 1, 1000), whole(index, 0, 5000) if with_index else None, steps)


def slice_spec(obj):
    left, right, loss, positive, zero = fields(obj, "La Lb nH pos zero")
    return SliceSpec(ratio(left), None if right is None else ratio(right),
                     None if loss is None else whole(loss, 1, 5000), chain_spec(positive, True),
                     None if zero is None else chain_spec(zero, False))


def band_spec(obj):
    ends, small, links, slices = fields(obj, "c L1 bridge slices")
    certify(type(ends) is list and len(ends) == 2, "format: band ends")
    chain = []
    for link in sequence(links, 1000):
        right, n, index = fields(link, "Lb n ri")
        chain.append((ratio(right), whole(n, 1, 5000), whole(index, 0, 5000)))
    return BandSpec(ratio(ends[0]), ratio(ends[1]), ratio(small), chain,
                    [slice_spec(s) for s in sequence(slices, 1000)])


def interpret(document):
    names = "theta cut cmax alb steps cgrid bands"
    theta, cut, cmax, alb, steps, cgrid, bands = fields(decode(document), names)
    ratio(theta)
    certify(theta[0] * CLAIM[1] == theta[1] * CLAIM[0], "claim: wrong theta")
    cut, cmax, alb = ratio(cut), ratio(cmax), ratio(alb)
    walls = [ratio(x) for x in sequence(cgrid, 1000)]
    parsed = [band_spec(b) for b in sequence(bands, 1000)]
    # The bands must tile [0, cut] and the box columns must tile [cut, cmax].
    edge = F0
    for b in parsed:
        certify(b.lo == edge and b.hi > b.lo, "tiling: bands")
        edge = b.hi
    certify(edge == cut, "tiling: bands stop before the cut")
    certify(len(walls) >= 2 and walls[0] == cut and walls[-1] == cmax, "tiling: columns")
    certify(all(walls[i] < walls[i + 1] for i in range(len(walls) - 1)), "tiling: columns")
    return cut, cmax, alb, whole(steps, 1, 1000), walls, parsed


# ---------------------------------------------------- rank descent (Lemmas 3, 4)

def descend(b, f, second, rho=None):
    """Upper end of b minus the best available loss, for an exact ball b and 0 <= f <= 1/2.

    P1 = ((b-(1-f)/2)_+^2 - (b-(1+f)/2)_+^2)/b and, for f <= 1/2,
    P2 = ((b+f-1/2)_+^2 - (b-f-1/2)_+^2)/2.
    """
    half = ball(FH)
    loss = (plus(b - (1 - f) / 2)**2 - plus(b - (1 + f) / 2)**2) / b
    if second:
        loss = loss.max((plus(b + f - half)**2 - plus(b - f - half)**2) / 2)
        if rho is not None:
            loss = loss.max(rho * f * f)
    return (b - loss).upper()


def ladder(lo, hi, L, count, second):
    """Balls B_0..B_count. A step whose argument is not positive leaves the bound unchanged."""
    levels, scale = [UNIT], 1 / (1 - lo * lo)
    for j in range(1, count + 1):
        f = (2 * L - (j + 2) * hi * hi) * scale
        if f > F0:
            certify(f <= FH, "rank argument above 1/2")
            levels.append(descend(levels[-1], ball(f), second))
        else:
            levels.append(levels[-1])
    return levels


def quadratic_mass(lo, hi, L, i):
    """Lower bound for the sum of F_j^2 over j > i, by the trapezoid estimate of Lemma 4."""
    z = L - fmpq(i + 3, 2) * hi * hi
    certify(i >= 0 and z > F0, "remaining length not positive")
    return ball(4 * z * z / (1 - lo * lo)**2) * (ball(FH) + ball(2 * z / (3 * hi * hi)))


def largest_rho(lo, hi, L, i):
    top = ladder(lo, hi, L, i, True)[i] - ball(fmpq(1, 3))
    certify(top > 0, "rank bound below one third")
    return (top / quadratic_mass(lo, hi, L, i)).upper()


# ----------------------------------------------------- savings (Lemmas 5 and 9)

def linear_gain(lo, hi):
    return ball(lo * (1 + lo) / 18 + lo * (fmpq(1, 3) - fmpq(5, 6) * hi)**2 / 2)


def cap_gain(hi, height):
    """S(c+, height) as a difference of squares."""
    return ball(1 - hi) * (plus(ball(FQ) - height)**2 - plus(ball(fmpq(1, 6)) - height)**2) / 2


def tangent_gain(lo, hi, height, right, rho_top):
    """min over 0 <= x <= rho_top of cap_gain(height - s x) - (1-lo) right x/3.

    The function is convex and C^1 in x. Its tangent at any chosen point is a lower
    bound, so the choice of the contact point affects sharpness but not validity.
    """
    s, price = ball((1 - hi * hi) / 3), ball((1 - lo) * right / 3)
    gap, weight = ball(FQ - height), ball(1 - hi)
    certify(gap > 0, "bridge height")
    contact = ((price / (weight * s) - gap) / s).mid()
    if not contact > 0:
        contact = NIL
    if contact > rho_top:
        contact = rho_top
    value = cap_gain(hi, ball(height) - s * contact) - price * contact
    slope = weight * s * (gap + s * contact).min(ball(fmpq(1, 12))) - price
    return value + (-slope * contact).min(slope * (rho_top - contact))


def truncated_gain(lo, hi, D, T, height):
    """V(D): the linear correction plus the closed integrals of (P - cap)_+ below m/3.

    P(s) - cap = 1/2 - s - lo(s - hi/2) - cap is affine with slope -(1+lo) beyond hi/2, so
    its positive part integrates to a difference of squares divided by 2(1+lo).
    """
    start, four, end, bend = (1 - D) / 2, (1 - lo) / 4, (1 - lo) / 3, hi / 2
    certify(bend < min(start, four) and max(start, four) <= end, "gain geometry")

    def excess(x, y, cap):
        at = [plus(ball(FH - w - lo * (w - bend)) - cap)**2 for w in (x, y)]
        return (at[0] - at[1]) / ball(2 * (1 + lo))

    gain = ball(lo * (1 + lo) / 18 + lo * (end - bend)**2 / 2)
    if height is None:
        return gain + excess(start, end, T)
    level = ball(height)
    if start < four:
        gain += excess(start, four, T)
    else:
        gain += excess(four, start, level)
    return gain + excess(max(start, four), end, T.min(level))


# ------------------------------------------- one doubling row (Lemmas 6 to 10)

def branch_is_safe(x, floor_b, eta):
    """Lemma 7: the clique size must lie below b, not merely satisfy the square condition."""
    room = floor_b - x
    certify(x > 0 and room > 0, "clique size not below b")
    certify(room * room > floor_b * eta, "clique map not monotone")


def examine_step(lo, hi, spec, shortest, height, price, rank_small):
    b, floor_b = 1 - spec.low, 1 - spec.high
    certify(spec.eta < floor_b and b / 2 <= (1 - hi) / 3 and floor_b > hi, "step geometry")
    longest = shortest * SAFE_L
    e = spec.high - spec.low + spec.eta
    q = ball(b * e).sqrt() if 16 * e <= b else ball(2 * e + b / 8)
    certify(q < ball(b), "closure threshold too large")
    h, B, eta = ball(longest), ball(b), ball(spec.eta)
    T = (ball(spec.low) + q)**2 / 2 + 2 * h
    R = ball(spec.low / 2) - T
    certify(R > 0 and T - h > ball(hi * hi / 2), "step time")
    if rank_small:
        certify(12 * T > 1, "step time not above 1/12")
    peak, mass, drift = R + h, h * R + h * h / 2, UNIT
    paid, rate, passed = NIL, NIL, 0
    for length, j in spec.runs:
        x = ball(b / 2) + peak
        branch_is_safe(x, ball(floor_b), eta)
        for _ in range(j - 1):
            x = x * (1 - eta / (B - x))
        keep, add_peak, add_mass = ball(fmpq(j - 2, j)), x / j, x * h / j
        for _ in range(length):
            mass = keep * mass + add_mass
            peak = keep * peak + add_peak
            drift = keep * drift
            paid += mass
            rate += drift
        passed += length
    spent = ball(passed * shortest)
    slope = rate * h
    certify(R.min(spent) - ball(lo * (b - hi) / 2) > slope, "saving may decrease in D")
    crossing = (1 + lo) / 2
    if height is not None and spec.low < crossing:
        far = ball(min(spec.high, crossing) / 2) - T - spent
        certify(ball(height) - T > slope + plus(far), "saving may decrease under the cap")
    margin = truncated_gain(lo, hi, spec.low, T, height) - paid - plus(R - spent)**2 / 2 - price
    certify(margin > 0, "step margin not positive")
    return margin.lower(), passed


def examine_chain(lo, hi, delta, alb, piece, chain, positive):
    k, g0 = hi * hi / 2, (1 + 5 * hi * hi) / 6
    height = None
    if piece.right is not None:
        height = 2 * piece.right + g0
        if piece.loss is not None:
            certify(ladder(lo, hi, piece.left, piece.loss, False)[-1] < ball(2 * alb),
                    "cap needs a smaller rank")
            height = min(height, piece.right + piece.loss * k + g0)
        if height >= FQ:
            height = None
    price, linear = ball(delta), linear_gain(lo, hi)
    if positive:
        rho = largest_rho(lo, hi, piece.left, chain.index)
        price += ball((1 - lo) * piece.left / 3) * rho
        goal = ball((2 + hi) / 3)
    else:
        deficit = 6 * (ball(delta) - linear)
        if height is not None:
            deficit = deficit.min(12 * (ball(delta) - linear - cap_gain(hi, ball(height))))
        goal = ball((2 + hi) / 3) + plus(deficit)
    levels = ladder(lo, hi, piece.left, chain.first * 2**(len(chain.steps) - 1), positive)
    settled, multiple, least, intervals = F0, chain.first, None, 0
    for spec in chain.steps:
        refreshed = 1 - ball(1 - lo) * levels[multiple]
        certify(spec.low <= settled or ball(spec.low) < refreshed, "step starts above known defect")
        margin, passed = examine_step(lo, hi, spec, multiple * k,
                                      height if spec.capped else None, price, not positive)
        least = margin if least is None or margin < least else least
        intervals += passed
        settled, multiple = max(settled, spec.high), 2 * multiple
    certify(ball(settled) > goal, "chain stops below the ceiling")
    return len(chain.steps), sum(len(s.runs) for s in chain.steps), intervals, least


def examine_band(spec, delta, alb):
    lo, hi, L = spec.lo, spec.hi, spec.small
    k, g0, linear = hi * hi / 2, (1 + 5 * hi * hi) / 6, linear_gain(lo, hi)
    certify(F0 < L < FQ, "small length range")
    certify(linear + tangent_gain(lo, hi, 2 * L + g0, L, ball(FH)) > ball(delta), "small length")
    for right, n, index in spec.links:
        certify(L < right < FQ, "link order")
        certify(ladder(lo, hi, L, n, False)[-1] < ball(2 * alb), "link needs a smaller rank")
        top = largest_rho(lo, hi, L, index).min(ball(FH))
        certify(linear + tangent_gain(lo, hi, right + n * k + g0, right, top) > ball(delta),
                "link saving")
        L = right
    tally = collections.Counter(bands=1, bridges=len(spec.links), slices=len(spec.slices))
    least = None
    for piece in spec.slices:
        certify(L is not None and piece.left == L and L < FQ, "pieces do not join")
        certify(piece.right is None or piece.left < piece.right < FQ, "pieces do not join")
        chains = [(piece.positive, True)]
        if piece.zero is None:
            certify(linear > ball(delta), "case rho = 0 left open")
        else:
            chains.append((piece.zero, False))
        for chain, positive in chains:
            rows, blocks, intervals, margin = examine_chain(lo, hi, delta, alb, piece, chain, positive)
            tally.update(chains=1, rows=rows, blocks=blocks, intervals=intervals)
            least = margin if least is None or margin < least else least
        L = piece.right
    certify(L is None, "pieces stop before 1/4")
    return dict(tally), least.str(25, radius=False)


# --------------------------------------------------- constants, boxes (Section 7)

def examine_constants(cut, cmax, alb):
    goal = ball(fmpq(*CLAIM))
    delta = fmpq(1, 9) - fmpq(*CLAIM)
    certify(F0 < cut < fmpq(1, 50) < cmax <= fmpq(2, 5), "constant: c range")
    split = ball(fmpq(1, 20))
    listed = [("full degree", ball(fmpq(2, 27))), ("large b", ball(fmpq(1, 10))),
              ("small c", ball(fmpq(3, 32)) + 3 * split**2 / 2),
              ("large alpha", ball(fmpq(1, 9)) - split * (3 - 6 * split + 7 * split**2) / 54),
              ("alpha", ball(alb * (1 - alb) / 2)),
              ("large c", ball((1 - cmax**2 - cmax * (1 - 2 * cmax)**2) / 8))]
    for name, value in listed:
        certify(value < goal, "constant: " + name)
    certify(cmax / 2 < alb < FH, "constant: alpha range")
    certify(ball(cmax**2 + FH - alb) < ball(FQ), "constant: L range")
    certify(ball((1 - 2 * cmax) * (1 + cmax)) > ball(FH), "constant: lift")
    certify(linear_gain(cut, fmpq(1, 50)) > ball(delta) and ball(fmpq(1, 900)) > ball(delta),
            "constant: A below delta")
    return delta


def classify(cell, delta, steps):
    """Reason for discarding the cell, or None when no test is certified."""
    (c0, c1), (r0, r1), (l0, l1) = cell
    k, a0 = c1 * c1 / 2, (1 + r0) / 3
    g = c1 * c1 + (1 - c0 * c0) * (FH - a0)
    if l0 > 2 * k + g:
        return "third"
    extra = min(l1, (1 + 5 * c1 * c1 - (1 - c1 * c1) * r1) / 6)
    budget = ball(delta + (1 - c0) * r1 / 3 * extra) - linear_gain(c0, c1)
    height, b, rho = 2 * l1 + g, UNIT, ball(r0)
    for i in range(steps + 1):
        rest = l0 - (i + 3) * k
        needed = ball(a0)
        if rest > F0:
            needed += rho * quadratic_mass(c0, c1, l0, i)
        if b < needed:
            return "rank"
        if b < ball(2 * a0):
            height = min(height, l1 + i * k + g)
        if cap_gain(c1, ball(height)) > budget:
            return "integral"
        if not rest > F0:
            return None
        f = 2 * rest / (1 - c0 * c0)
        certify(f <= FH, "rank argument above 1/2")
        b = descend(b, ball(f), True, rho)
    return None


def examine_column(left, right, delta, steps):
    """Recursive bisection. The two halves of a cell cover it, so all leaves cover the column."""
    leaves, covered = collections.Counter(), F0
    todo = [(((left, right), (F0, FH), (F0, FQ)), 0)]
    while todo:
        cell, depth = todo.pop()
        verdict = classify(cell, delta, steps)
        if verdict is not None:
            leaves[verdict] += 1
            covered += (cell[0][1] - cell[0][0]) * (cell[1][1] - cell[1][0]) * (cell[2][1] - cell[2][0])
            continue
        certify(depth < 60, "cell not resolved")
        spans = [w * (y - x) for w, (x, y) in zip((3, 1, 4), cell)]
        axis = spans.index(max(spans))
        x, y = cell[axis]
        for part in ((x, (x + y) / 2), ((x + y) / 2, y)):
            todo.append((cell[:axis] + (part,) + cell[axis + 1:], depth + 1))
    certify(covered == (right - left) / 8, "cells do not cover")
    return dict(leaves), None


# ----------------------------------------------------------- running the checks

def perform(task):
    """Workers read the document again: flint rationals are not sent between processes."""
    document, kind, i = task
    cut, cmax, alb, steps, walls, parsed = interpret(document)
    delta = examine_constants(cut, cmax, alb)
    if kind == "band":
        return examine_band(parsed[i], delta, alb)
    return examine_column(walls[i], walls[i + 1], delta, steps)


def examine_all(document, mapper):
    cut, cmax, alb, _, walls, parsed = interpret(document)
    examine_constants(cut, cmax, alb)
    plan = [("band", i) for i in range(len(parsed))] + [("column", i) for i in range(len(walls) - 1)]
    outcome = list(mapper(perform, [(document, kind, i) for kind, i in plan]))
    certify(len(outcome) == len(plan) == len(parsed) + len(walls) - 1, "missing results")
    tally, margins = collections.Counter(), []
    for counts, margin in outcome:
        tally.update(counts)
        if margin is not None:
            margins.append(margin)
    certify(len(margins) == len(parsed), "missing margins")
    return tally, min(margins, key=arb)


def summarize(tally, margin):
    kinds = ("third", "rank", "integral")
    print("cells: " + ", ".join("%s %d" % (k, tally[k]) for k in kinds)
          + ", total %d" % sum(tally[k] for k in kinds))
    print(", ".join("%s %d" % (k, tally[k]) for k in
                    ("bands", "bridges", "slices", "chains", "rows", "blocks", "intervals")))
    print("smallest row margin (25 digits): " + margin)


# ------------------------------------------------------------ hostile documents

def hostile(document):
    """Yield (label, expected fragment, document) with one defect each."""
    def edited(change):
        fresh = decode(document)
        change(fresh)
        return json.dumps(fresh)

    def rows_of(x, band=0, piece=0, side="pos"):
        return x["bands"][band]["slices"][piece][side]["rows"]

    yield "empty document", "not JSON", ""
    yield "array at top level", "format: fields", "[]"
    yield "repeated key", "repeated key", document.replace("{", '{"steps": 60, ', 1)
    yield "real number", "non-integer", document.replace("11063", "11063.0", 1)
    yield "infinite number", "non-integer", document.replace("11063", "Infinity", 1)
    yield "theta 0.11062", "claim", edited(lambda x: x.update(theta=[11062, 100000]))
    yield "theta 0.111", "claim", edited(lambda x: x.update(theta=[111, 1000]))
    yield "missing field", "format: fields", edited(lambda x: x.pop("alb"))
    yield "true as integer", "format: integer", edited(lambda x: x.update(steps=True))
    yield "true in a ratio", "format: ratio", edited(lambda x: x["bands"][0].update(L1=[True, 40]))
    yield "negative denominator", "format: ratio", edited(lambda x: x.update(cut=[-47, -10000]))
    yield "long ratio", "format: ratio", edited(lambda x: x.update(alb=[33033, 100000, 7]))
    yield "negative rank index", "format: integer", edited(
        lambda x: x["bands"][5]["slices"][0]["pos"].update(ri=-1))
    yield "string flag", "format: row flag", edited(lambda x: rows_of(x)[0].__setitem__(4, "true"))
    yield "bands out of order", "tiling: bands", edited(lambda x: x["bands"].reverse())
    yield "band deleted", "tiling: bands", edited(lambda x: x["bands"].pop())
    yield "columns out of order", "tiling: columns", edited(lambda x: x["cgrid"].insert(1, [1, 25]))
    yield "piece deleted", "do not join", edited(lambda x: x["bands"][0]["slices"].pop(3))
    yield "tail piece deleted", "stop before", edited(lambda x: x["bands"][0]["slices"].pop())
    yield "link stretched", "link saving", edited(
        lambda x: x["bands"][0]["bridge"][0].update(Lb=[6, 100]))
    yield "cap taken after one step", "smaller rank", edited(
        lambda x: x["bands"][0]["slices"][0].update(nH=1))
    yield "step start raised", "above known defect", edited(
        lambda x: rows_of(x)[0].__setitem__(0, [36, 100]))
    yield "step target raised", "margin", edited(lambda x: rows_of(x)[0].__setitem__(1, [38, 100]))
    yield "block deleted", "margin", edited(lambda x: rows_of(x)[0][3].pop())
    yield "last step deleted", "below the ceiling", edited(lambda x: rows_of(x).pop())
    yield "zero chain deleted", "left open", edited(
        lambda x: x["bands"][0]["slices"][0].update(zero=None))
    yield "smaller alpha bound", "constant", edited(lambda x: x.update(alb=[2, 10]))
    yield "too few box steps", "cell not resolved", edited(lambda x: x.update(steps=1))


def direct_refusals():
    """Conditions that an edited document cannot reach first."""
    half, eta = ball(FH), ball(fmpq(1, 100))
    trials = [("clique size beyond the pole", lambda: branch_is_safe(ball(fmpq(3, 5)), half, eta)),
              ("clique size past the critical point",
               lambda: branch_is_safe(ball(fmpq(9, 20)), half, eta)),
              ("undecided clique ball", lambda: branch_is_safe(arb("0.4 +/- 0.2"), half, eta)),
              ("rank index -1 passed to the lemma",
               lambda: quadratic_mass(F0, fmpq(1, 1000), fmpq(1, 16), -1))]
    for label, action in trials:
        try:
            action()
        except Refused as why:
            yield label, True, str(why)
        else:
            yield label, False, "ACCEPTED"


def attempt(case):
    label, fragment, document = case
    try:
        examine_all(document, map)
    except Refused as why:
        return label, fragment in str(why), str(why)[:70]
    return label, False, "ACCEPTED"


def trial(workers):
    third = ball(fmpq(1, 3))
    certify(not third > third and not third < third, "trial: undecided comparison accepted")
    certify(not arb(1, 1) > arb(0) and arb(3, 1) > arb(1), "trial: ball comparison")
    tiny = arb("0 +/- 1e-50")
    # Branchless losses against the defining maximum over a grid of admissible p.
    for i in range(1, 21):
        for j in range(0, 11):
            b, f = fmpq(i, 20), fmpq(j, 20)
            grid = [fmpq(p, 80) for p in range(81) if fmpq(p, 80) <= min(b, f)]
            one = max(p * (2 * b + f - 1 - p) / b for p in grid)
            two = max(2 * p * (b + f - FH - p) for p in grid)
            certify(descend(ball(b), ball(f), False).overlaps(ball(b - one) + tiny),
                    "trial: P1")
            certify(descend(ball(b), ball(f), True).overlaps(ball(b - max(one, two)) + tiny),
                    "trial: P2")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert.json"),
              encoding="utf-8") as source:
        document = source.read()
    summarize(*examine_all(document, workers.imap))
    print("positive control: untouched certificate accepted")
    cases = list(hostile(document))
    verdicts = workers.map(attempt, cases, chunksize=1) + list(direct_refusals())
    for label, good, why in verdicts:
        print("%-9s %s -> %s" % ("rejected" if good else "FAILED", label, why))
    certify(len(verdicts) == len(cases) + 4 and len(cases) >= 12 and all(v[1] for v in verdicts),
            "trial: a hostile document was not refused for the expected reason")
    print("PASS self-test: %d of %d negative controls rejected" % (len(verdicts), len(cases) + 4))


def command_line(words):
    count = min(8, os.cpu_count() or 1)
    if len(words) == 3 and words[1] == "--jobs":
        certify(words[2] in [str(n) for n in range(1, 65)], "usage: --jobs takes 1 to 64")
        count, words = int(words[2]), words[:1]
    certify(len(words) == 1 and (words[0] == "--self-test" or words[0][:1] != "-"),
            "usage: verify_v2_arb.py cert.json | --self-test  [--jobs N]")
    with multiprocessing.get_context("spawn").Pool(count) as workers:
        if words[0] == "--self-test":
            trial(workers)
            return
        with open(words[0], encoding="utf-8") as source:
            summarize(*examine_all(source.read(), workers.imap))
        print("PASS verify_v2_arb: C_106a < 11063/100000")


if __name__ == "__main__":
    try:
        command_line(sys.argv[1:])
    except (ValueError, OSError) as problem:
        print("REFUSED: " + str(problem), file=sys.stderr)
        sys.exit(1)
