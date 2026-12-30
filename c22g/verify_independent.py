"""Start with a creased material strip. Use homogeneous coordinates and a Jones state sum."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import sys


def check(test, label):
    if not test:
        raise ValueError("Independent audit failed: " + label)


def readq(raw):
    check(isinstance(raw, str), "expected rational")
    return Fraction(raw)


def row_times(row, column):
    return sum(a*b for a, b in zip(row, column))


def apply(matrix, column):
    return tuple(row_times(row, column) for row in matrix)


def compose(m, n):
    return tuple(apply(tuple(zip(*n)), line) for line in m)


def join(u, v):
    """Line through points, or point common to lines (homogeneous cross product)."""
    x, y, z = u
    a, b, c = v
    return y*c-z*b, z*a-x*c, x*b-y*a


def xy(pair):
    x, y = pair
    return readq(x), readq(y), Fraction(1)


def mirror(t, k):
    # Reflect the undeveloped remainder of the strip in x - k*y = t.
    factor = Fraction(2)/(1+k*k)
    return ((1-factor, factor*k, factor*t),
            (factor*k, 1-factor*k*k, -factor*k*t),
            (0, 0, 1))


def isometry(m, parity):
    (a, b, _), (c, d, _), bottom = m
    check(bottom == (0, 0, 1) and a*a+c*c == b*b+d*d == 1
          and a*b+c*d == 0 and a*d-c*b == parity, "rigid frame")


def fold_strip(raw):
    material = raw["strip"]
    check(readq(raw["width"]) == 1 and raw["surface"] == "Mobius", "strip type")
    creases = [(readq(x), readq(k)) for x, k in material["folds"]]
    check(len(creases) == 9, "nine stations")
    period, last = creases[-1]
    check(period == readq(raw["length"]), "period")
    # Use a cut THROUGH panel zero at constant x. Crease -1 is the image
    # of crease 8 after translating by -period and reversing y.
    start = (Fraction(0), -last)
    check(abs(last) < 2*creases[0][0]-abs(creases[0][1]), "rectangular cut")
    dx, dy, _ = xy(material["initial_direction"])
    x0, y0, _ = xy(raw["centerline"][-1])
    placement = ((dx, -dy, x0), (dy, dx, y0), (0, 0, 1))
    frame = placement
    half = Fraction(1, 2)
    rims = (-half, half)

    def ends(m, crease):
        u, w = crease
        return [apply(m, (u+w*y, y, 1)) for y in rims]

    previous = start
    lines, quads, centers = [], [], []
    for index, current in enumerate(creases):
        isometry(frame, (-1)**index)
        left = ends(frame, previous)
        right = ends(frame, current)
        t, k = current
        old_t, old_k = previous
        check(t-old_t > half*abs(k-old_k), "crossed material creases")
        core = apply(frame, (t, 0, 1))
        former = apply(frame, (old_t, 0, 1))
        check(former == (centers[-1] if centers else (x0, y0, 1)), "core join")
        check(sum((core[j]-former[j])**2 for j in (0, 1)) == (t-old_t)**2,
              "panel length")
        if index % 2:
            left.reverse()
            right.reverse()
        lines.append(right)
        quads.append([left[0], right[0], right[1], left[1]])
        centers.append(core)
        new_frame = compose(frame, mirror(t, k))
        check(ends(frame, current) == ends(new_frame, current), "seam mismatch")
        frame, previous = new_frame, current

    # The outgoing placement must be the initial one precomposed with
    # the full material deck transformation, including the transverse flip.
    isometry(frame, -1)
    check(frame == compose(placement, ((1, 0, -period), (0, -1, 0), (0, 0, 1))),
          "Mobius holonomy")
    check(centers == [xy(v) for v in raw["centerline"]], "core reconstruction")
    check(lines == [[xy(v) for v in f] for f in raw["folds"]], "crease reconstruction")
    check(quads == [[xy(v) for v in q] for q in raw["panels"]], "panel reconstruction")
    ceiling = readq(raw["upper_bound"])
    check(0 < period < ceiling <= Fraction(5197, 1000) and ceiling**2 < 48,
          "length comparison")
    return centers, lines, quads, period, ceiling


def stacking(lines, quads, sequence):
    # Strong sufficient test for this witness. A strictly positive half-plane
    # contains every vertex of any intervening face, including its boundary.
    supports = [join(*ends) for ends in lines]
    for i, j in combinations(range(9), 2):
        x, y = apply(lines[j], supports[i])
        check(x*y > 0, "closed folds touch or straddle")
    check(len(sequence) == 9 and set(sequence) == set(range(9)) and
          all(type(z) == int for z in sequence), "invalid total order")
    above = {p: set(sequence[:n]) for n, p in enumerate(sequence)}
    for p, below in above.items():
        check(all(above[q] < below for q in below), "transitivity")
    for i, line in enumerate(supports):
        j = (i+1) % 9
        for neighbor in (i, j):
            distances = apply(quads[neighbor], line)
            check(min(distances) == 0 and distances.count(0) == 2, "fold direction")
        middle = (above[i] ^ above[j]) - {i, j}
        for q in middle:
            check(min(apply(quads[q], line)) > 0, "intermediate panel at fold")
    return above


def core_diagram(vertices, above, declared):
    # Build intersections of infinite projective lines. Test each point
    # using its scalar projection along each finite oriented edge.
    segments = list(zip(vertices[-1:] + vertices[:-1], vertices))
    equations = [join(*s) for s in segments]
    occurrences = {}
    records = []
    signs = []
    for i, j in combinations(range(9), 2):
        x, y, z = join(equations[i], equations[j])
        if z == 0:
            check((x, y) != (0, 0), "coincident supports")
            continue
        p = x/z, y/z, Fraction(1)
        coords = []
        for idx in (i, j):
            a, b = segments[idx]
            delta = [b[k]-a[k] for k in range(2)]
            offset = [p[k]-a[k] for k in range(2)]
            coords.append(row_times(offset, delta)/row_times(delta, delta))
        if (j-i) in (1, 8):
            check(coords == ([1, 0] if j-i == 1 else [0, 1]), "adjacent intersection")
            continue
        if min(coords) < 0 or max(coords) > 1:
            continue
        check(min(coords) > 0 and max(coords) < 1, "singular vertex")
        check(p not in [r[2] for r in records], "triple point")
        top, bottom = (i, j) if j in above[i] else (j, i)
        # Positive crossing when the over tangent rotates clockwise to under.
        signs.append(1 if join(equations[top], equations[bottom])[2] < 0 else -1)
        records.append((top, bottom, p))
        for e, fraction in zip((i, j), coords):
            occurrences[e+fraction] = (len(records)-1, e == top)
    check(all(type(d[k]) is int for d in declared for k in ("over", "under")),
          "nonintegral crossing label")
    check(records == [(d["over"], d["under"], xy(d["point"])) for d in declared],
          "inconsistent crossings")
    check(len(occurrences) == 2*len(records) == 8, "four double points")
    return [occurrences[k] for k in sorted(occurrences)], signs


def jones(visits, signs):
    """Normalized bracket with V(t) at t=A^(-4), V(unknot)=1."""
    # Give each arc between successive visits its own label. At each crossing
    # the incoming and outgoing labels on each strand are consecutive.
    ports = {(label, high): ((k-1) % len(visits), k)
             for k, (label, high) in enumerate(visits)}
    poly = {}
    writhe = sum(signs)
    for state in product((1, -1), repeat=len(signs)):
        # Connected components of arcs joined by the chosen smoothings.
        groups = list(range(len(visits)))
        for idx, choice in enumerate(state):
            a, b = ports[idx, True]
            c, d = ports[idx, False]
            smooth = ((a, d), (b, c)) if choice == signs[idx] else ((a, c), (b, d))
            for start, end in smooth:
                old, new = groups[start], groups[end]
                groups = [new if val == old else val for val in groups]
        power = len(set(groups))-1
        # (-A^3)^(-w) A^sum(state) (-A^2-A^(-2))^power
        for j in range(power+1):
            exp = sum(state)-3*writhe+2*power-4*j
            coeff = (-1)**((power+writhe) % 2) * comb(power, j)
            poly[exp] = poly.get(exp, 0) + coeff
    check(all(k % 4 == 0 for k, v in poly.items() if v), "Jones exponents")
    return {-k//4: v for k, v in poly.items() if v}


def trefoil(visits, signs):
    # Compare the signed rotation data to the closure of (sigma1 sigma2)^2.
    # Use slots in order of increasing radius and the outer strand over.
    check(signs == [1]*4, "handedness")
    slot = 0
    reference = []
    while True:
        for ix, inner in enumerate((0, 1, 0, 1)):
            if slot in (inner, inner+1):
                reference.append((ix, slot != inner))
                slot = 2*inner+1-slot
        if slot == 0:
            break
    for cut in range(len(visits)):
        rotation = visits[cut:] + visits[:cut]
        rename = {a: b for (a, _), (b, _) in zip(reference, rotation)}
        if len(set(rename.values())) == 4 and [(rename[a], v) for a, v in reference] == rotation:
            return
    raise ValueError("Wrong signed cyclic diagram")


def audit(doc):
    points, creases, faces, length, bound = fold_strip(doc)
    relations = stacking(creases, faces, doc["bottom_to_top"])
    word, signs = core_diagram(points, relations, doc["crossings"])
    polynomial = jones(word, signs)
    check(polynomial == {1: 1, 3: 1, 4: -1}, "Jones polynomial")
    trefoil(word, signs)
    return length, bound


if __name__ == "__main__":
    source = Path(__file__).parent / "certificate.json"
    if sys.argv[1:]:
        source = Path(sys.argv[1])
    measured, upper = audit(json.loads(source.read_text(encoding="utf-8")))
    check(jones([(0, True), (0, False)], [1]) == {0: 1}, "unknot calibration")
    print("PASS: reflected strip closes with a flip. All fold and layer tests passed.")
    print("Signed diagram matches trefoil. Jones V(t) = t + t^3 - t^4")
    print(f"{measured} < {upper} < 4 sqrt(3)")
