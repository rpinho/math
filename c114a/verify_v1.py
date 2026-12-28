"""Verifier 1 for the certificate behind C_114a <= 553/800.

Standard library only, integers only. Every real number is an interval
[lo, hi] of integers in units of 2**-BITS, rounded outward by floor and
ceiling division. The file contains no binary floating point, no true
division and no assert statement, so "python3 -O" removes nothing.

    python3 -B -O -I -S verify_v1.py cert.json
    python3 -B -O -I -S verify_v1.py --self-test [cert.json]

The inequalities checked here are stated and proved in PROOF.md. Section
numbers in the comments refer to that file. Every failure raises ValueError
with a short tag as its first argument.
"""
import hashlib
import json
import sys

BITS = 128
ONE = 1 << BITS
CLAIM = (553, 800)
FORMAT = "c114a-kinetic-v1"
MAX_DEPTH = 40
SLICES = 16
DUAL_STEPS = 200


def need(condition, tag, *where):
    """Reject unless condition is exactly True."""
    if condition is not True:
        raise ValueError(tag, *where)


# ---------------------------------------------------------------- intervals

def isqrt_floor(n):
    """Largest integer s with s*s <= n (Newton from above)."""
    need(n >= 0, "arithmetic", "square root of a negative integer")
    if n == 0:
        return 0
    s = 1 << ((n.bit_length() + 1) // 2)
    while True:
        t = (s + n // s) // 2
        if t >= s:
            return s
        s = t


class Iv:
    """Closed interval with integer endpoints in units of 2**-BITS."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError("arithmetic", "reversed interval")
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other):
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        if a >= 0 and c >= 0:
            return Iv((a * c) >> BITS, -((-(b * d)) >> BITS))
        products = (a * c, a * d, b * c, b * d)
        return Iv(min(products) >> BITS, -((-max(products)) >> BITS))

    def times(self, k):
        """Multiply by a nonnegative integer, exactly."""
        return Iv(self.lo * k, self.hi * k)

    def over(self, k):
        """Divide by a positive integer."""
        return Iv(self.lo // k, -((-self.hi) // k))

    def inverse(self):
        if self.lo <= 0:
            raise ValueError("arithmetic", "divisor is not certified positive")
        square = ONE * ONE
        return Iv(square // self.hi, -((-square) // self.lo))

    def by(self, other):
        """Quotient by an interval certified positive."""
        return self * other.inverse()

    def root(self):
        if self.lo < 0:
            raise ValueError("arithmetic", "square root not certified real")
        low = isqrt_floor(self.lo << BITS)
        n = self.hi << BITS
        high = isqrt_floor(n)
        return Iv(low, high if high * high == n else high + 1)

    def below(self, other):
        """Certified strict inequality."""
        return self.hi < other.lo

    def floor(self):
        return Iv(self.lo, self.lo)

    def ceiling(self):
        return Iv(self.hi, self.hi)


def ratio(n, d):
    return Iv((n << BITS) // d, -((-(n << BITS)) // d))


def least(x, y):
    return Iv(min(x.lo, y.lo), min(x.hi, y.hi))


def greatest(x, y):
    return Iv(max(x.lo, y.lo), max(x.hi, y.hi))


ZERO, UNIT, HALF, EIGHTH = Iv(0, 0), Iv(ONE, ONE), ratio(1, 2), ratio(1, 8)
HUNDREDTH = ratio(1, 100)
NUDGE = Iv(ONE >> 40, ONE >> 40)


# ------------------------------------------------------ elementary functions

def arctan_series(x):
    """arctan x for 0 <= x <= 1/4: alternating series, first omitted term."""
    need(x.lo >= 0 and 4 * x.hi <= ONE, "arithmetic", "arctan range")
    square, power, total, k = x * x, x, ZERO, 1
    while power.hi > 4:
        term = power.over(k)
        total = total + term if k % 4 == 1 else total - term
        power = power * square
        k += 2
    return total + Iv(-power.hi, power.hi)


def arctan(x):
    """arctan x for 0 <= x <= 1 by two half-angle reductions."""
    need(x.lo >= 0 and x.hi <= ONE + 1024, "arithmetic", "arctan range")
    for _ in range(2):
        x = x.by(UNIT + (UNIT + x * x).root())
    return arctan_series(x).times(4)


def arccos(x):
    """arccos x for 0 <= x < 1 as 2 arctan sqrt((1 - x)/(1 + x))."""
    need(x.lo >= 0 and x.hi < ONE, "arithmetic", "arccos range")
    return arctan((UNIT - x).by(UNIT + x).root()).times(2)


def machin_pi():
    a = arctan_series(ratio(1, 5)).times(16)
    return a - arctan_series(ratio(1, 239)).times(4)


PI = machin_pi()


def bessel(order, x):
    """J_order(x), order 0 or 1, for 0 <= x with x*x < 8.

    The terms alternate. From the third one on they decrease in modulus, since
    their ratio is at most (x*x/4)/(k*(k+order)) < 1. The remainder is at
    most the first omitted term.
    """
    need(order in (0, 1) and x.lo >= 0, "arithmetic", "Bessel domain")
    y = (x * x).over(4)
    need(y.hi < 2 * ONE, "arithmetic", "Bessel argument")
    term = UNIT if order == 0 else x.over(2)
    total, k = ZERO, 0
    while k < 3 or term.hi > 4:
        total = total + term if k % 2 == 0 else total - term
        k += 1
        term = (term * y).over(k * (k + order))
    return total + Iv(-term.hi, term.hi)


def first_zero():
    """Bracket j_0. J_0' = -J_1 < 0 on (0, sqrt 8), so one sign change is it."""
    low = ratio(240482555769577276862163187932645, 10 ** 32)
    high = ratio(240482555769577276862163187932646, 10 ** 32)
    need((high * high).hi < 8 * ONE, "arithmetic", "zero bracket range")
    need(bessel(0, low).lo > 0 and bessel(0, high).hi < 0, "arithmetic", "zero bracket")
    return Iv(low.lo, high.hi)


J0ZERO = first_zero()
J1ZERO = bessel(1, J0ZERO)


# --------------------------------------------------------- certificate input

def parse_rational(text, *where):
    """Nonnegative rational "n" or "n/d" in lowest terms, as (n, d)."""
    need(type(text) is str and 0 < len(text) <= 80 and text.isascii(), "number", *where)
    top, slash, bottom = text.partition("/")
    need(top.isdigit() and (bottom.isdigit() if slash else True), "number", *where)
    n, d = int(top), int(bottom) if slash else 1
    need(d > 0, "number", *where)
    a, b = n, d
    while b:
        a, b = b, a % b
    need(a == 1, "number", *where)
    need(text == (str(n) if d == 1 else str(n) + "/" + str(d)), "number", *where)
    return n, d


def less(x, y):
    return x[0] * y[1] < y[0] * x[1]


def unique_keys(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "json", "duplicate key", key)
        out[key] = value
    return out


def forbid(token):
    raise ValueError("json", "numbers must be exact rational strings", token)


def load(text):
    data = json.loads(text, object_pairs_hook=unique_keys, parse_float=forbid,
                      parse_int=forbid, parse_constant=forbid)
    need(type(data) is dict, "json", "top level")
    need(sorted(data) == ["claim", "format", "kappa", "rows", "tau"], "json", "keys")
    need(data["format"] == FORMAT, "json", "format")
    claim, tau, kappa = (parse_rational(data[k], k) for k in ("claim", "tau", "kappa"))
    need(type(data["rows"]) is list and len(data["rows"]) > 0, "json", "rows")
    rows = []
    for i, row in enumerate(data["rows"]):
        need(type(row) is dict and sorted(row) == ["P", "R", "a"], "json", "row", i)
        need(type(row["R"]) is list and type(row["P"]) is list, "json", "row", i)
        a = parse_rational(row["a"], i, "a")
        R = [parse_rational(x, i, "R", k) for k, x in enumerate(row["R"])]
        P = [parse_rational(x, i, "P", k) for k, x in enumerate(row["P"])]
        need(len(R) == len(P) and len(R) >= 2, "shape", i)
        need(all(less(x, y) for x, y in zip(R, R[1:])), "radii", i)
        need(all(less(x, y) for x, y in zip(P, P[1:])), "heights", i)
        need(R[-1] == (1, 1), "last radius", i)
        need(P[0] == (0, 1), "first height", i)
        need(a[0] > 0 and not less(R[0], a), "threshold", i)
        need(less(a, (1, 1)), "threshold", i)
        if rows:
            need(less(rows[-1][0], a), "row order", i)
        rows.append((a, R, P))
    return claim, tau, kappa, rows


# --------------------------------------------- Section 2: weight lower bounds

def cap_argument(a, top, i):
    """A number z with z >= j_0/sqrt(1 - P(1)a^2) and z*z <= 1.05 j_0^2 < 8."""
    gain = a * a * top
    need(gain.below(UNIT), "gain", i)
    z = J0ZERO.by((UNIT - gain).root()).ceiling()
    square, limit = z * z, (J0ZERO * J0ZERO).times(21).over(20)
    need(square.below(limit) and square.hi < 8 * ONE, "cap", i)
    return z


def cell_weights(R, z, i):
    """Lower bound for w_s on every cell, uniform over 1 <= s <= s_*.

    With h(t) = z^2/(t J_1(zt)^2), log-convex and so convex, the trapezoid sum
    is an upper bound for the integral of h. No Y_1 is needed.
    """
    near = [bessel(1, z * r) for r in R]
    need(all(v.lo > 0 for v in near), "weight", i)
    top = [(J0ZERO * r * bessel(1, J0ZERO * r) * v).by(z) for r, v in zip(R, near)]
    h = [(z * z).by(r * v * v) for r, v in zip(R, near)]
    loss = J1ZERO.by(J0ZERO) * greatest(-bessel(0, z), ZERO)
    scale = UNIT.times(2).by(J1ZERO * J1ZERO)
    integral, out = ZERO, []
    for k in range(len(R) - 2, -1, -1):
        integral = integral + ((R[k + 1] - R[k]) * (h[k] + h[k + 1])).over(2)
        kept = UNIT - loss * integral
        need(kept.lo > 0, "weight", i, k)
        w = (scale * least(top[k], top[k + 1]) * kept).floor()
        need(w.lo > 0, "weight", i, k)
        out.append(w)
    out.reverse()
    return out


# ------------------------------------------- Section 6: the kinetic boxes

def crescent_exceeds(g, t, area):
    """Does |B_{1-g}(t e_1) minus B_1(0)| provably exceed area? (Lemma C, 6)"""
    k = (UNIT - (UNIT - g) * (UNIT - g) + t * t).over(2)
    if not (k.lo > 0 and k.below(t)):
        return False
    inner = t * t - k * k
    quotient = k.by(t)
    if inner.lo <= 0 or quotient.hi >= ONE:
        return False
    return area.below((inner.root() - k * arccos(quotient)).times(2))


def kinetic_cell(bmin, bmax, H, D, where):
    """Prove (6.2) on one radial cell. bmin = a/R_2 and bmax = a/R_1.

    H >= P(R_2)a/W and D >= P'a^2/W. Returns the number of boxes used.
    """
    H, D, bmin, bmax = H.ceiling(), D.ceiling(), bmin.floor(), bmax.ceiling()
    need(0 < bmin.lo and bmin.lo <= bmax.hi <= ONE, "cell radii", *where)
    need(0 < H.lo and H.below(ratio(1, 25)) and D.lo >= 0, "cell size", *where)
    need((D + H.times(4)).below(ratio(20, 41)), "cell holes", *where)
    need((D + H.times(13).over(2)).below(UNIT.times(2)), "cell large d", *where)
    square = bmin * bmin
    need(D.below(square.by(UNIT.times(4) + square)), "cell clipped", *where)
    penalty = H.times(2) * bmax

    def slack(S, u):
        z = UNIT + S.times(2)
        kept = S.times(2).by(z) - H * H * z * (z + HUNDREDTH)
        return kept - H.times(4) * u * S - D

    need(penalty.below(slack(EIGHTH, UNIT)), "cell tail", *where)
    boxes = 1
    for n in range(SLICES):
        l, u = ratio(n, SLICES), ratio(n + 1, SLICES)
        start = bmin.by(UNIT + (UNIT - l * bmin).root()).floor()
        if start.lo >= HALF.lo:
            continue
        stack = [(start, HALF, 0)]
        while stack:
            A, B, depth = stack.pop()
            S = least(A * A.by((UNIT - l * A).times(2)), EIGHTH).floor()
            budget = slack(S, u).by(penalty)
            if UNIT.below(budget):
                boxes += 1
                continue
            need(budget.lo > 0, "cell budget", *where)
            g = u * B
            t = (UNIT - g - (UNIT + budget).inverse() - NUDGE).floor()
            if t.lo > 0:
                room = UNIT - g - t
                if (room.lo > 0 and (room.inverse() - UNIT).below(budget)
                        and crescent_exceeds(g, t, PI * u * bmax)):
                    boxes += 1
                    continue
            need(depth < MAX_DEPTH, "cell box", *where)
            middle = (A.lo + B.lo) // 2
            need(A.lo < middle < B.lo, "cell box", *where)
            middle = Iv(middle, middle)
            stack.append((A, middle, depth + 1))
            stack.append((middle, B, depth + 1))
    return boxes


def check_row(row, i):
    a = ratio(*row[0])
    R, P = [ratio(*x) for x in row[1]], [ratio(*x) for x in row[2]]
    weights = cell_weights(R, cap_argument(a, P[-1], i), i)
    need(len(weights) == len(R) - 1, "weight", i)
    boxes = 0
    for k, w in enumerate(weights):
        H = (P[k + 1] * a).by(w)
        slope = (P[k + 1] - P[k]).by(R[k + 1] - R[k])
        D = (slope * a * a).by(w)
        boxes += kinetic_cell(a.by(R[k + 1]), a.by(R[k]), H, D, (i, k))
    return len(weights), boxes


# ------------------------------------------------- Section 7: packing dual

def check_dual(claim, tau, kappa, rows):
    """Lower bound for the margin in (7.3) over all of 0 <= alpha <= 1."""
    need(kappa[0] > 0 and not less((1, 1), kappa), "kappa")
    need(tau[0] > 0 and claim[0] > 0, "tau")
    tau, kappa = ratio(*tau), ratio(*kappa)
    v = UNIT.times(4).by(J0ZERO * J0ZERO * ratio(*claim))
    square = (PI * v).by(UNIT.times(12).root() * tau)
    need(ratio(3, 4).below(square) and square.below(UNIT), "hexagon")
    p = square.root()
    caps = (arccos(p) - p * (UNIT - square).root()).times(6).by(PI)
    target = v + kappa * tau * (UNIT - caps)
    best, saved, previous, count = None, ZERO, (0, 1), 0
    for a, top in [(row[0], row[2][-1]) for row in rows] + [((1, 1), (0, 1))]:
        need(less(previous, a), "row order")
        height = ratio(*top)
        d = previous[1] * a[1] * DUAL_STEPS
        left = previous[0] * a[1] * DUAL_STEPS
        step = a[0] * previous[1] - previous[0] * a[1]
        for k in range(DUAL_STEPS):
            x, y = ratio(left + k * step, d), ratio(left + (k + 1) * step, d)
            gain = greatest(saved, (height * x * x).floor())
            need(gain.below(UNIT) and (kappa * y).hi <= ONE, "dual range")
            s = (UNIT - gain).inverse().floor()
            value = s * (UNIT - kappa * y) + kappa * least(s, tau) - target
            need(value.lo > 0, "dual", k)
            best = value.lo if best is None else min(best, value.lo)
            count += 1
        saved = greatest(saved, (height * ratio(*a) * ratio(*a)).floor())
        previous = a
    return best, count


# ----------------------------------------------------------------- driver

def verify(text, expected=CLAIM):
    claim, tau, kappa, rows = load(text)
    need(claim == expected, "claim")
    margin, intervals = check_dual(claim, tau, kappa, rows)
    cells = boxes = 0
    for i, row in enumerate(rows):
        c, b = check_row(row, i)
        cells, boxes = cells + c, boxes + b
    need(cells == sum(len(row[1]) - 1 for row in rows), "coverage")
    return len(rows), cells, boxes, intervals, margin


def decimal(n, places):
    """Rounded-down decimal string of a nonnegative fixed-point number."""
    digits = str((n * 10 ** places) >> BITS).rjust(places + 1, "0")
    return digits[:-places] + "." + digits[-places:]


def controls(text):
    """Yield (name, thunk, expected tag). Each thunk has to be rejected."""
    def edit(change):
        data = json.loads(text)
        change(data)
        return lambda: verify(json.dumps(data))

    def add(value, n, d):
        top, _, bottom = value.partition("/")
        p, q = int(top) * d + n * int(bottom or "1"), int(bottom or "1") * d
        a, b = p, q
        while b:
            a, b = b, a % b
        return str(p // a) + ("" if q == a else "/" + str(q // a))

    def scale(value, n, d):
        top, _, bottom = value.partition("/")
        return add("0", int(top) * n, int(bottom or "1") * d)

    def referee_malformed(data):
        for r in data["rows"]:
            r["R"], r["P"] = [r["R"][0], "1"], ["0", "0", r["P"][-1]]

    def unchecked_terminal(data):
        for r in data["rows"]:
            r["R"], r["P"] = [r["R"][0], "1"], ["0", r["P"][-1]]

    def reversed_interval(data):
        data["rows"] = [{"a": "1/10", "R": ["9/10", "4/5", "1"], "P": ["0", "1/10", "1/10"]}]

    def swap_radii(data):
        R = data["rows"][3]["R"]
        R[60], R[61] = R[61], R[60]

    def flat_segment(data):
        data["rows"][0]["P"][1] = "0"

    def terminal(data):
        P = data["rows"][0]["P"]
        P[-1] = scale(P[-1], 51, 50)

    def interior(data):
        P = data["rows"][0]["P"]
        P[70] = add(P[69], 999, 1000 * 10 ** 3)
        P[71:] = [add(x, 1, 1000) for x in P[71:]]

    def late_row(data):
        r = data["rows"][15]
        r["P"] = [scale(x, 6, 5) for x in r["P"]]

    def lost_last_cell(data):
        r = data["rows"][5]
        r["R"].pop()
        r["P"].pop()

    def nonzero_start(data):
        data["rows"][2]["P"][0] = "1/1000000000"

    def bigger_threshold(data):
        # Row 0 pushed to a = 1/25, where a direct scan shows it is false.
        data["rows"][0]["a"] = "1/25"
        del data["rows"][1:6]

    def set_top(key, value):
        def change(data):
            data[key] = value
        return change

    def swap_rows(data):
        r = data["rows"]
        r[4], r[5] = r[5], r[4]

    def huge_gain(data):
        data["rows"][-1]["P"][-1] = "100"

    def threshold_above_radius(data):
        r = data["rows"][-1]
        r["a"] = "9999/10000"

    def missing_rows(data):
        data["rows"] = data["rows"][4:]

    def binary_number(data):
        data["rows"][0]["a"] = 7

    def zero_denominator(data):
        data["rows"][0]["P"][5] = "1/0"

    def unreduced(data):
        data["rows"][0]["a"] = "28/1000"

    def negative(data):
        data["rows"][0]["P"][0] = "-1"

    def referee_cell():
        # Row a = 2/125, cell 125 of the first draft: accepted there, false.
        a, low, high = ratio(2, 125), ratio(*OLD_CELL[0]), ratio(*OLD_CELL[1])
        w, p, q = ratio(*OLD_CELL[2]), ratio(*OLD_CELL[3]), ratio(*OLD_CELL[4])
        slope = (q - p).by(high - low)
        H, D = (q * a).by(w), (slope * a * a).by(w)
        # Starting the search at a/R_1, as the draft did, accepts the cell.
        need(kinetic_cell(a.by(low), a.by(low), H, D, ("draft",)) > 0, "self-test")
        return kinetic_cell(a.by(high), a.by(low), H, D, ("repaired",))

    stronger = (691, 1000)
    yield "referee attack: R=[R0,1], P=[0,0,P(1)]", edit(referee_malformed), "shape"
    yield "same attack with matching lengths", edit(unchecked_terminal), "weight|cell"
    yield "referee attack: reversed radial interval", edit(reversed_interval), "radii"
    yield "first-draft cell with the wrong endpoint", referee_cell, "cell"
    yield "two radii swapped", edit(swap_radii), "radii"
    yield "zero-slope first segment", edit(flat_segment), "heights"
    yield "terminal height raised by 2 percent", edit(terminal), "cell"
    yield "interior height jump", edit(interior), "cell"
    yield "row 15 raised by 20 percent", edit(late_row), "cell"
    yield "last radial cell removed", edit(lost_last_cell), "last radius"
    yield "first height nonzero", edit(nonzero_start), "first height"
    yield "row 0 stretched to threshold 1/25", edit(bigger_threshold), "cell"
    yield "threshold a above first radius", edit(threshold_above_radius), "threshold"
    yield "rows out of order", edit(swap_rows), "row order"
    yield "gain at least one", edit(huge_gain), "gain|dual range|cap"
    yield "first four rows removed", edit(missing_rows), "dual"
    yield "no rows", edit(set_top("rows", [])), "json"
    yield "claim edited in the file", edit(set_top("claim", "691/1000")), "claim"
    yield ("bound 691/1000 really attempted",
           lambda: verify(text.replace('"553/800"', '"691/1000"'), stronger), "dual")
    yield "kappa above one", edit(set_top("kappa", "3/2")), "kappa"
    yield "kappa zero", edit(set_top("kappa", "0")), "kappa"
    yield "tau outside the hexagon range", edit(set_top("tau", "2")), "hexagon"
    yield "JSON number instead of a string", edit(binary_number), "json"
    yield "zero denominator", edit(zero_denominator), "number"
    yield "fraction not in lowest terms", edit(unreduced), "number"
    yield "negative number", edit(negative), "number"
    yield ("duplicate key", lambda: verify(text.replace(
        '"claim"', '"claim": "1/2", "claim"', 1)), "json")


# R_1, R_2, weight lower bound, P(R_1), P(R_2), rounded to nine decimals, of the
# cell where the first draft of this certificate failed under review.
OLD_CELL = ((91524731, 100000000), (465801383, 500000000), (1045153047, 500000000),
            (123192217, 250000000), (249949743, 500000000))


def self_test(text):
    result = verify(text)
    print("positive control accepted:", *result[:4])
    passed = 0
    for name, attack, tags in controls(text):
        try:
            attack()
        except ValueError as error:
            tag = str(error.args[0]) if error.args else ""
            need(any(tag.startswith(x) for x in tags.split("|")),
                 "self-test", name, "rejected for another reason", *error.args)
            passed += 1
            print("rejected [" + tag + "]:", name)
        else:
            raise ValueError("self-test", "accepted a hostile control", name)
    need(passed >= 12, "self-test", "too few controls")
    print("SELF-TEST PASS:", passed, "of", passed, "hostile controls rejected")


def read(path):
    with open(path, "rb") as handle:
        return handle.read()


def main(argv):
    if argv[:1] == ["--self-test"] and len(argv) <= 2:
        folder = __file__.rpartition("/")[0] or "."
        self_test(read(argv[1] if len(argv) == 2 else folder + "/cert.json").decode("ascii"))
        return
    need(len(argv) == 1 and not argv[0].startswith("-"), "usage", "verify_v1.py cert.json")
    raw = read(argv[0])
    rows, cells, boxes, intervals, margin = verify(raw.decode("ascii"))
    print("certificate sha256", hashlib.sha256(raw).hexdigest())
    print(rows, "rows,", cells, "radial cells,", boxes, "kinetic boxes,",
          intervals, "dual intervals")
    print("dual margin >", decimal(margin, 18))
    print("PASS: C_114a <=", str(CLAIM[0]) + "/" + str(CLAIM[1]), "= 0.69125")


if __name__ == "__main__":
    main(sys.argv[1:])
