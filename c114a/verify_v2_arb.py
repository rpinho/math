"""Verifier 2 for the certificate behind C_114a <= 553/800.

Rigorous ball arithmetic with python-flint (Arb). Shares no code and no helper
names with verify_v1.py, and takes a different route at each step:

  * weights use the closed form of the integral of t/m^2 through Y_1,
  * the crescent test uses the exact two-disk intersection area,
  * the search splits (h, G) rectangles, not fixed slices in h,
  * the minimum over d uses chords of the concave function z/(1+z),
  * the packing dual is covered by adaptive bisection.

    python3 -B -O verify_v2_arb.py cert.json
    python3 -B -O verify_v2_arb.py --self-test [cert.json]

An Arb comparison x < y is True only if it holds for every point of both
balls. Only True counts, so an undecided comparison never accepts anything.
Proofs are in PROOF.md. A failed check raises Refuted, a ValueError. Text that
is not JSON at all raises the ValueError of the json module.
"""
import copy
import hashlib
import json
import re
import sys
from pathlib import Path

from flint import arb, ctx

ctx.prec = 160
STATEMENT = "553/800"
SCHEMA = "c114a-kinetic-v1"
RATIONAL = re.compile(r"(0|[1-9][0-9]{0,39})(?:/([1-9][0-9]{0,39}))?", re.ASCII)


class Refuted(ValueError):
    """Raised with (stage, details) as soon as one check is not certified."""

    @property
    def stage(self):
        return self.args[0]


def certify(outcome, stage, *details):
    if outcome is not True:
        raise Refuted(stage, *details)


def bottom_of(ball):
    return arb(ball.lower())


def top_of(ball):
    return arb(ball.upper())


def smaller(p, q):
    """Exact lower bound for min(p, q)."""
    p, q = bottom_of(p), bottom_of(q)
    return p if p < q else q


def larger(p, q):
    """Exact lower bound for max(p, q), given exact lower bounds."""
    return q if p < q else p


# ------------------------------------------------------------- file reading

def to_ball(value, spot):
    certify(isinstance(value, str), "syntax", spot)
    found = RATIONAL.fullmatch(value)
    certify(found is not None, "syntax", spot, value)
    numerator, denominator = int(found[1]), int(found[2] or 1)
    p, q = numerator, denominator
    while q:
        p, q = q, p % q
    certify(p == 1 and found[2] != "1", "syntax", spot, "not in lowest terms")
    return arb(numerator) / denominator


def object_without_repeats(items):
    names = [name for name, _ in items]
    certify(len(set(names)) == len(names), "syntax", "repeated key")
    return dict(items)


def no_numbers(token):
    raise Refuted("syntax", "bare JSON number", token)


def decode(blob):
    return json.loads(blob, object_pairs_hook=object_without_repeats,
                      parse_int=no_numbers, parse_float=no_numbers,
                      parse_constant=no_numbers)


def inspect_document(doc, statement):
    """Validate the whole structure before any mathematics is done."""
    certify(isinstance(doc, dict) and set(doc) == {"format", "claim", "tau", "kappa", "rows"},
            "syntax", "top level")
    certify(doc["format"] == SCHEMA, "syntax", "format")
    certify(doc["claim"] == statement, "statement", doc["claim"])
    certify(isinstance(doc["rows"], list) and bool(doc["rows"]), "syntax", "rows")
    table = []
    for number, entry in enumerate(doc["rows"]):
        certify(isinstance(entry, dict) and set(entry) == {"a", "R", "P"}, "syntax", number)
        nodes, heights = entry["R"], entry["P"]
        certify(isinstance(nodes, list) and isinstance(heights, list), "syntax", number)
        certify(len(nodes) == len(heights) and len(nodes) > 1, "lengths", number)
        certify(heights[0] == "0", "start", number)
        certify(nodes[-1] == "1", "end", number)
        level = to_ball(entry["a"], (number, "a"))
        radii = [to_ball(v, (number, "R", i)) for i, v in enumerate(nodes)]
        rise = [to_ball(v, (number, "P", i)) for i, v in enumerate(heights)]
        for i in range(len(radii) - 1):
            certify(radii[i] < radii[i + 1], "node order", number, i)
            certify(rise[i] < rise[i + 1], "height order", number, i)
        certify(level > 0 and level < 1, "level", number)
        certify(entry["a"] == nodes[0] or level < radii[0], "level", number)
        if table:
            certify(table[-1][0] < level, "level order", number)
        table.append((level, radii, rise))
    return arb(553) / 800 if statement == STATEMENT else to_ball(statement, "statement"), \
        to_ball(doc["tau"], "tau"), to_ball(doc["kappa"], "kappa"), table


# ---------------------------------------------------------------- constants

def locate_zero():
    """j_0 by certified bisection on [2, 5/2]. J_0' = -J_1 < 0 there."""
    left, right = arb(2), arb(5) / 2
    certify(left.bessel_j(0) > 0 and right.bessel_j(0) < 0 and right * right < 8, "zero")
    for _ in range(140):
        centre = arb(((left + right) / 2).mid())
        sign = centre.bessel_j(0)
        if sign > 0:
            left = centre
        elif sign < 0:
            right = centre
        else:
            break
    certify(left < right and left.bessel_j(0) > 0 and right.bessel_j(0) < 0, "zero")
    return left.union(right)


ZETA = locate_zero()
SLOPE = ZETA.bessel_j(1)


# ----------------------------------------- PROOF.md, Section 2: the weight

def floor_weights(level, radii, summit, number):
    """Uniform lower bounds for the weight on the cells of one row."""
    profit = level * level * summit
    certify(profit < 1, "profit", number)
    ceiling = top_of(1 / (1 - profit))
    certify(ceiling > 1 and ceiling * 20 < 21, "ceiling", number)
    mu = ZETA * ceiling.sqrt()
    certify(mu * mu < 8, "ceiling", number)
    first = [(mu * r).bessel_j(1) for r in radii]
    for value in first:
        certify(value > 0, "positivity", number)
    quotient = [(mu * r).bessel_y(1) / v for r, v in zip(radii, first)]
    front = [r * (ZETA * r).bessel_j(1) * v for r, v in zip(radii, first)]
    shape = SLOPE / ZETA * abs(mu.bessel_j(0)) * arb.pi() * mu * mu / 2
    bounds = []
    for i in range(len(radii) - 1):
        lost = shape * (quotient[-1] - quotient[i])
        certify(lost < 1, "positivity", number, i)
        product = 2 * ZETA * smaller(front[i], front[i + 1]) * (1 - lost) / (mu * SLOPE ** 2)
        certify(product > 0, "positivity", number, i)
        bounds.append(bottom_of(product))
    return bounds


# ------------------------------------- PROOF.md, Section 6: kinetic estimate

def escapes(rho, shift, amount):
    """Is |B_rho(shift) minus B_1(0)| certified larger than amount?"""
    if not (rho > 0 and rho < 1 and shift < rho and shift + rho > 1):
        return False
    alpha = (shift * shift + rho * rho - 1) / (2 * shift * rho)
    gamma = (shift * shift + 1 - rho * rho) / (2 * shift)
    if not (alpha > -1 and alpha < 1 and gamma > -1 and gamma < 1):
        return False
    heron = (1 + rho - shift) * (shift + rho - 1) * (shift + 1 - rho) * (shift + rho + 1)
    if not heron > 0:
        return False
    common = rho * rho * alpha.acos() + gamma.acos() - heron.sqrt() / 2
    return bool(arb.pi() * rho * rho - common > amount)


KNOTS = [arb(0), arb(1) / 25, arb(1) / 5, arb(1)]


def static_surplus(static, upper_h, eta, drift):
    """Lower bound over 0 <= d <= 1 of
       F(2S + 4d^2) - 4 eta d - 4 eta u S - drift,  F(z) = z/(1+z).
    F is concave, so on each piece the chord in d^2 lies below it. What is
    left is a convex quadratic in d."""
    values = []
    for d in KNOTS:
        z = 2 * static + 4 * d * d
        values.append(z / (1 + z))
    worst = None
    for i in range(len(KNOTS) - 1):
        p, q = KNOTS[i], KNOTS[i + 1]
        steep = (values[i + 1] - values[i]) / (q * q - p * p)
        certify(steep > 0, "chord")
        # quadratic: values[i] + steep (d^2 - p^2) - 4 eta d, vertex 2 eta/steep
        if 2 * eta < steep * p:
            piece = values[i] - 4 * eta * p
        else:
            piece = values[i] - steep * p * p - 4 * eta * eta / steep
        worst = bottom_of(piece) if worst is None else smaller(worst, piece)
    return bottom_of(worst - 4 * eta * upper_h * static - drift)


def settle_cell(b_small, b_large, eta, drift, spot):
    """Certify the differential inequality on one radial cell by covering the
    set of (h, G) in [0,1] x [0,1/2] with rectangles, plus G >= 1/2."""
    b_small, b_large = bottom_of(b_small), top_of(b_large)
    eta, drift = top_of(eta), top_of(drift)
    certify(b_small > 0 and (b_large < 1 or b_large == 1), "cell scale", spot)
    certify(eta > 0 and eta * 25 < 1 and drift > 0, "cell scale", spot)
    certify((drift + 4 * eta) * 41 < 20, "cell topology", spot)
    certify(2 * drift + 13 * eta < 4, "cell far offset", spot)
    certify(drift * (4 + b_small ** 2) < b_small ** 2, "cell saturated", spot)
    price = 2 * eta * b_large
    certify(static_surplus(arb(1) / 8, arb(1), eta, drift) > price, "cell thin", spot)
    half, eighth = arb(1) / 2, arb(1) / 8
    pending, used = [(arb(0), arb(1), arb(0), half, 0)], 0
    while pending:
        h0, h1, g0, g1, age = pending.pop()
        # Static inequality h b <= 2 h G - h^2 G^2 with h >= h0, b >= b_small.
        entry = bottom_of(b_small / (1 + (1 - h0 * b_small).sqrt()))
        if g1 < entry:
            continue
        g0 = larger(g0, entry)
        used += 1
        static = smaller(g0 * g0 / (2 * (1 - h0 * g0)), eighth)
        spare = static_surplus(static, h1, eta, drift) / price
        if spare > 1:
            continue
        rho = 1 - h1 * g1
        if spare > 0:
            shift = bottom_of((rho - 1 / (1 + spare)) * (1 - arb(2) ** -30))
            if (shift > 0 and rho - shift > 0 and 1 / (rho - shift) - 1 < spare
                    and escapes(rho, shift, arb.pi() * h1 * b_large)):
                continue
        certify(age < 60, "cell rectangle", spot)
        if h1 - h0 > g1 - g0:
            cut = arb(((h0 + h1) / 2).mid())
            certify(h0 < cut and cut < h1, "cell rectangle", spot)
            pending += [(h0, cut, g0, g1, age + 1), (cut, h1, g0, g1, age + 1)]
        else:
            cut = arb(((g0 + g1) / 2).mid())
            certify(g0 < cut and cut < g1, "cell rectangle", spot)
            pending += [(h0, h1, g0, cut, age + 1), (h0, h1, cut, g1, age + 1)]
    return used


def settle_row(number, level, radii, rise):
    floors = floor_weights(level, radii, rise[-1], number)
    used = 0
    for i, floor_value in enumerate(floors):
        drift = (rise[i + 1] - rise[i]) / (radii[i + 1] - radii[i]) * level ** 2 / floor_value
        used += settle_cell(level / radii[i + 1], level / radii[i],
                            rise[i + 1] * level / floor_value, drift, (number, i))
    return len(floors), used


# ------------------------------------------ PROOF.md, Section 7: the dual

def packing_margin(bound, tau, kappa, table):
    certify(kappa > 0 and (kappa < 1 or kappa == 1), "multiplier")
    certify(tau > 0 and bound > 0, "disk size")
    v = 4 / (ZETA ** 2 * bound)
    apothem = (arb.pi() * v / (2 * arb(3).sqrt() * tau)).sqrt()
    certify(apothem ** 2 * 4 > 3 and apothem < 1, "hexagon shape")
    segment = apothem.acos() - apothem * (1 - apothem ** 2).sqrt()
    goal = v + kappa * tau * (1 - 6 * segment / arb.pi())
    lowest, pieces, banked, begin = None, 0, arb(0), arb(0)
    for finish, summit in [(row[0], row[2][-1]) for row in table] + [(arb(1), arb(0))]:
        certify(begin < finish, "level order")
        # Exact endpoints outside [begin, finish], so that nothing is skipped.
        work = [(bottom_of(begin), top_of(finish), 0)]
        while work:
            x, y, age = work.pop()
            reward = larger(banked, bottom_of(summit * x * x))
            certify(reward < 1, "reward")
            size = bottom_of(1 / (1 - reward))
            certify(kappa * y < 1, "multiplier")
            spare = size * (1 - kappa * y) + kappa * smaller(size, tau) - goal
            if spare > arb(1) / 400000 or (age >= 14 and spare > 0):
                spare = bottom_of(spare)
                lowest = spare if lowest is None else smaller(lowest, spare)
                pieces += 1
                continue
            certify(age < 24, "packing", str(x), str(y))
            cut = arb(((x + y) / 2).mid())
            certify(x < cut and cut < y, "packing")
            work += [(x, cut, age + 1), (cut, y, age + 1)]
        banked = larger(banked, bottom_of(summit * finish * finish))
        begin = finish
    certify(lowest > 0, "packing")
    return lowest, pieces


# --------------------------------------------------------------- execution

def judge(doc, statement=STATEMENT):
    bound, tau, kappa, table = inspect_document(doc, statement)
    margin, pieces = packing_margin(bound, tau, kappa, table)
    report = [settle_row(k, *row) for k, row in enumerate(table)]
    cells = sum(r[0] for r in report)
    certify(cells == sum(len(entry["R"]) - 1 for entry in doc["rows"]), "coverage")
    return len(table), cells, sum(r[1] for r in report), pieces, margin


def attack_list(blob):
    """(label, action, accepted stages). Every action must raise Refuted."""
    honest = decode(blob)

    def planted(mutate):
        fake = copy.deepcopy(honest)
        mutate(fake["rows"], fake)
        return lambda: judge(fake)

    def multiplied(value, p, q):
        n, _, d = value.partition("/")
        n, d = int(n) * p, int(d or 1) * q
        x, y = n, d
        while y:
            x, y = y, x % y
        return str(n // x) if d == x else "%d/%d" % (n // x, d // x)

    def three_heights(rows, _):
        for r in rows:
            r.update(R=[r["R"][0], "1"], P=["0", "0", r["P"][-1]])

    def one_cell(rows, _):
        for r in rows:
            r.update(R=[r["R"][0], "1"], P=["0", r["P"][-1]])

    def backwards(rows, _):
        rows[:] = [dict(a="1/10", R=["9/10", "4/5", "1"], P=["0", "1/20", "1/10"])]

    def mirrored(rows, _):
        rows[7]["R"][20:41] = rows[7]["R"][20:41][::-1]

    def repeated_node(rows, _):
        rows[1]["R"][9] = rows[1]["R"][8]

    def falling(rows, _):
        rows[1]["P"][30] = rows[1]["P"][10]

    def raise_all(rows, _):
        rows[0]["P"] = [multiplied(v, 26, 25) for v in rows[0]["P"]]

    def raise_end(rows, _):
        rows[-3]["P"][-1] = multiplied(rows[-3]["P"][-1], 6, 5)

    def coarse(rows, _):
        rows[0].update(R=rows[0]["R"][::26], P=rows[0]["P"][::26])

    def cut_short(rows, _):
        rows[-1]["R"].pop()
        rows[-1]["P"].pop()

    def head_start(rows, _):
        rows[0]["P"][0] = "1/1000000000000"

    def wide_level(rows, _):
        # Row 0 pushed to a = 1/25, where a direct scan shows it is false.
        rows[0]["a"] = "1/25"
        del rows[1:6]

    def level_past_node(rows, _):
        rows[-1]["a"] = "99/100"

    def same_row_twice(rows, _):
        rows.insert(1, copy.deepcopy(rows[0]))

    def thin_table(rows, _):
        del rows[3:]

    def monstrous(rows, _):
        rows[-1]["P"][-1] = "3"

    def with_field(field, value):
        def mutate(_, fake):
            fake[field] = value
        return mutate

    def draft_endpoint():
        """Cell 125 of the draft row a = 2/125: false, but accepted if the
        search starts at a/R_1 instead of a/R_2."""
        a = arb(2) / 125
        low, high = arb(91524731) / 10 ** 8, arb(465801383) / (5 * 10 ** 8)
        floor_value = arb(1045153047) / (5 * 10 ** 8)
        p, q = arb(123192217) / (25 * 10 ** 7), arb(249949743) / (5 * 10 ** 8)
        eta, drift = q * a / floor_value, (q - p) / (high - low) * a * a / floor_value
        try:
            settle_cell(a / low, a / low, eta, drift, "draft")
        except Refuted as problem:
            raise RuntimeError("draft endpoint was expected to accept") from problem
        settle_cell(a / high, a / low, eta, drift, "repaired")

    sharper = copy.deepcopy(honest)
    sharper["claim"] = "691/1000"
    return [
        ("referee: R=[R0,1] with P=[0,0,P(1)]", planted(three_heights), ("lengths",)),
        ("unchecked terminal height, equal lengths", planted(one_cell),
         ("positivity", "cell")),
        ("referee: reversed radial interval", planted(backwards), ("node order",)),
        ("draft cell, lower radial endpoint only", draft_endpoint, ("cell",)),
        ("block of radii mirrored", planted(mirrored), ("node order",)),
        ("zero-width cell", planted(repeated_node), ("node order",)),
        ("decreasing height", planted(falling), ("height order",)),
        ("row 0 heights raised 4 percent", planted(raise_all), ("cell",)),
        ("terminal height of a late row raised 20 percent", planted(raise_end), ("cell",)),
        ("only every 26th node kept", planted(coarse), ("cell", "positivity")),
        ("last cell removed", planted(cut_short), ("end",)),
        ("nonzero starting height", planted(head_start), ("start",)),
        ("row 0 stretched to level 1/25", planted(wide_level), ("cell",)),
        ("level a beyond the first node", planted(level_past_node), ("level",)),
        ("duplicated row", planted(same_row_twice), ("level order",)),
        ("only three rows kept", planted(thin_table), ("packing",)),
        ("gain of at least one", planted(monstrous), ("profit", "reward")),
        ("claim field altered", planted(with_field("claim", "69/100")), ("statement",)),
        ("691/1000 attempted for real", lambda: judge(sharper, "691/1000"), ("packing",)),
        ("kappa = 2", planted(with_field("kappa", "2")), ("multiplier",)),
        ("kappa = 0", planted(with_field("kappa", "0")), ("multiplier",)),
        ("tau = 1/2", planted(with_field("tau", "1/2")), ("hexagon shape",)),
        ("tau as a decimal string", planted(with_field("tau", "1.0005")), ("syntax",)),
        ("tau not a string", planted(with_field("tau", True)), ("syntax",)),
        ("extra key", planted(with_field("note", "0")), ("syntax",)),
        ("NaN token", lambda: judge(decode(blob.replace('"7/250"', "NaN"))), ("syntax",)),
        ("repeated key", lambda: judge(decode(blob.replace(
            '"tau"', '"tau": "1", "tau"'))), ("syntax",)),
    ]


def run_attacks(blob):
    print("honest certificate accepted:", *judge(decode(blob))[:4])
    refused = 0
    for label, action, stages in attack_list(blob):
        try:
            action()
        except Refuted as problem:
            if not problem.stage.startswith(stages):
                raise RuntimeError("%s: refused at the wrong stage %r" % (label, problem.args)) \
                    from problem
            refused += 1
            print("refused at <%s>: %s" % (problem.stage, label))
        else:
            raise RuntimeError("hostile certificate accepted: " + label)
    if refused < 12:
        raise RuntimeError("fewer than 12 hostile controls ran")
    print("SELF-TEST PASS: %d/%d hostile controls refused" % (refused, refused))


def command_line(words):
    if words and words[0] == "--self-test" and len(words) < 3:
        path = Path(words[1]) if len(words) == 2 else Path(__file__).with_name("cert.json")
        run_attacks(path.read_text(encoding="ascii"))
        return
    if len(words) != 1 or words[0].startswith("-"):
        raise SystemExit("usage: verify_v2_arb.py cert.json | --self-test [cert.json]")
    blob = Path(words[0]).read_bytes()
    rows, cells, used, pieces, margin = judge(decode(blob.decode("ascii")))
    print("certificate sha256", hashlib.sha256(blob).hexdigest())
    print("%d rows, %d radial cells, %d rectangles, %d dual intervals"
          % (rows, cells, used, pieces))
    scaled = (margin * 10 ** 18).floor().unique_fmpz()
    certify(scaled is not None, "printing")
    print("dual margin >", "0." + str(scaled).rjust(18, "0"))
    print("PASS: C_114a <= 553/800 = 0.69125")


if __name__ == "__main__":
    command_line(sys.argv[1:])
