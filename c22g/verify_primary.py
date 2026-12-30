"""Audit the planar witness directly. All geometry is over the rationals."""
import json
import sys
from copy import deepcopy
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product
from math import isqrt
from pathlib import Path


class Invalid(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Invalid(why)


def number(x):
    require(type(x) is str, "rational string required")
    return Q(x)


def point(x):
    a, b = x
    return number(a), number(b)


def minus(p, q):
    return p[0] - q[0], p[1] - q[1]


def scale(k, v):
    return k * v[0], k * v[1]


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def cross(u, v):
    return u[0]*v[1] - u[1]*v[0]


def side(a, b, p):
    return cross(minus(b, a), minus(p, a))


def meet(a, b, c, d):
    """Closed segments, including collinear contact."""
    if any(max(a[j], b[j]) < min(c[j], d[j]) or
           max(c[j], d[j]) < min(a[j], b[j]) for j in (0, 1)):
        return False
    return (side(a, b, c)*side(a, b, d) <= 0 and
            side(c, d, a)*side(c, d, b) <= 0)


def edges(poly):
    return list(zip(poly, poly[1:] + poly[:1]))


def inside(poly, x, strict=False):
    vals = [side(a, b, x) for a, b in edges(poly)]
    return min(vals) > 0 if strict else min(vals) >= 0


def hits(segment, poly):
    a, b = segment
    return (inside(poly, a) or inside(poly, b) or
            any(meet(a, b, c, d) for c, d in edges(poly)))


def separate(folds):
    for i, j in combinations(range(len(folds)), 2):
        require(not meet(*folds[i], *folds[j]), f"fold contact {i},{j}")


def reflect(axis, v):
    return minus(scale(2*dot(v, axis)/dot(axis, axis), axis), v)


def magnitude(v):
    s = dot(v, v)
    r = Q(isqrt(s.numerator), isqrt(s.denominator))
    require(r > 0 and r*r == s, "edge length")
    return r


def geometry(data, C, F, P):
    require(number(data["width"]) == 1 and data["surface"] == "Mobius",
            "width or topology")
    n = len(C)
    require(n == len(F) == len(P) == 9, "panel count")
    separate(F)
    V = [minus(C[i], C[i-1]) for i in range(n)]
    lengths = list(map(magnitude, V))
    U = [scale(1/d, v) for d, v in zip(lengths, V)]
    strip = data["strip"]
    require(point(strip["initial_direction"]) == U[0], "initial direction")
    stations = list(map(point, strip["folds"]))
    require(len(stations) == n, "station count")
    total = Q(0)
    for i in range(n):
        a, b = F[i]
        j = (i+1) % n
        axis = minus(b, a)
        require(minus(C[i], a) == minus(b, C[i]), "fold midpoint")
        require(cross(U[i], axis) == 1 and cross(U[j], axis) == -1,
                "width across crease")
        require(reflect(axis, U[i]) == U[j] and cross(U[i], U[j]) > 0,
                "reflection")
        require(side(a, b, C[i-1]) > 0 and side(a, b, C[j]) > 0,
                "fold half-plane")
        total += lengths[i]
        # +z follows the left normal on even panels, the right on odd.
        require(stations[i] == (total, (-1)**i * dot(axis, U[i])),
                "strip station or slope")
        right, left = F[i-1][1], F[i-1][0]
        require(P[i] == [right, a, b, left], "boundary incidence")
        for start, end, sign in [(right, a, -1), (left, b, 1)]:
            edge = minus(end, start)
            require(cross(U[i], edge) == 0 and dot(U[i], edge) > 0
                    and 2*cross(U[i], minus(start, C[i-1])) == sign,
                    "longitudinal edge")
        for k, (x, y) in enumerate(edges(P[i])):
            require(side(x, y, P[i][(k+2) % 4]) > 0, "strict convexity")
        require(inside(P[i], (0, 0), True), "common interior")
    # Trace the material boundary by its actual endpoint identifications.
    nxt = {}
    for i in range(n):
        for k in (0, 1):
            nxt[F[i-1][k]] = F[i][1-k]
    x = F[-1][0]
    visited = set()
    while x not in visited:
        visited.add(x)
        x = nxt[x]
    require(len(visited) == 2*n and x == F[-1][0], "Mobius boundary")
    require(number(data["length"]) == total, "stated length")
    bound = number(data["upper_bound"])
    require(total < bound and bound*bound < 48 and bound <= Q(5197, 1000),
            "length bound")
    return total, bound


def layers(order, F, P):
    n = len(P)
    require(all(type(i) is int for i in order) and sorted(order) == list(range(n)),
            "layer permutation")
    # All pairs overlap at the origin. A single rank works at every point.
    rank = [order.index(i) for i in range(n)]
    checked = 0
    for i, fold in enumerate(F):
        lo, hi = sorted((rank[i], rank[(i+1) % n]))
        for j in order[lo+1:hi]:
            require(not hits(fold, P[j]), f"blocked fold {i} by panel {j}")
            checked += 1
    return rank, checked


def diagram(C, rank, table):
    n = len(C)
    V = [minus(C[i], C[i-1]) for i in range(n)]
    crossings, events = [], []
    seen = set()
    for i, j in combinations(range(n), 2):
        a, b, c, d = C[i-1], C[i], C[j-1], C[j]
        if j-i in (1, n-1):  # adjacent directions already strictly turn
            continue
        if not meet(a, b, c, d):
            continue
        den = cross(V[i], V[j])
        require(den != 0, "collinear core contact")
        delta = minus(c, a)
        t, u = cross(delta, V[j])/den, cross(delta, V[i])/den
        require(0 < t < 1 and 0 < u < 1, "vertex contact")
        x = minus(a, scale(-t, V[i]))
        require(x not in seen, "multiple crossing")
        seen.add(x)
        over, under = (i, j) if rank[i] > rank[j] else (j, i)
        require(cross(V[over], V[under]) < 0, "crossing handedness")
        label = len(crossings)
        crossings.append((over, under, x))
        events.extend([(i, t, label, i == over), (j, u, label, j == over)])
    for row in table:
        require(type(row["over"]) is int and type(row["under"]) is int, "edge ID")
    require(len(crossings) == 4 and crossings ==
            [(r["over"], r["under"], point(r["point"])) for r in table],
            "crossing table")
    return crossings, sorted(events)


def fox(events):
    # Give the arc containing the starting point index 0. Advance at underpasses.
    m = len(events)//2
    over, under = {}, {}
    arc = 0
    for _, _, label, high in events:
        if high:
            over[label] = arc
        else:
            under[label] = arc, (arc+1) % m
            arc = (arc+1) % m
    solutions = []
    for color in product(range(3), repeat=m):
        if all((2*color[over[j]] - color[a] - color[b]) % 3 == 0
               for j, (a, b) in under.items()):
            solutions.append(color)
    nonconstant = [v for v in solutions if len(set(v)) > 1]
    require(len(solutions) == 9 and nonconstant, "Fox coloring")
    return nonconstant[0]


def braid(C, crossings):
    # Read the closed braid by sweeping a ray counterclockwise from +x.
    for i, b in enumerate(C):
        require(cross(C[i-1], b) > 0, "polar monotonicity")

    def radii(ray):
        out = []
        for i, b in enumerate(C):
            a = C[i-1]
            if cross(a, ray) >= 0 and cross(ray, b) > 0:
                out.append((cross(a, b)/cross(ray, minus(b, a)), i))
        return sorted(out)

    require(len(radii((1, 0))) == 3, "winding")
    rays = [x for _, _, x in crossings]
    require(all(cross(x, y) != 0 for x, y in combinations(rays, 2)),
            "simultaneous or antipodal crossings")

    def compare(r, s):
        a, b = r[2], s[2]
        if (a[1] < 0) != (b[1] < 0):
            return 1 if a[1] < 0 else -1
        return -cross(a, b)

    word = []
    for high, low, x in sorted(crossings, key=cmp_to_key(compare)):
        rr = radii(x)
        require(x[1] != 0 and len(rr) == 3 and
                {i for t, i in rr if t == 1} == {high, low}, "braid projection")
        word.append(1 + sum(t < 1 for t, i in rr))
    require(word == [1, 2, 1, 2], "trefoil braid")
    return word


def verify(data):
    C = list(map(point, data["centerline"]))
    F = [list(map(point, f)) for f in data["folds"]]
    P = [list(map(point, p)) for p in data["panels"]]
    length, bound = geometry(data, C, F, P)
    rank, count = layers(data["bottom_to_top"], F, P)
    xs, visits = diagram(C, rank, data["crossings"])
    return length, bound, count, braid(C, xs), fox(visits)


def family(data):
    """Auxiliary exact check of the support polynomials in the README."""
    s = (1, 3, 2, 2, 1, 3, 3, 2, 1)
    order = [2, 6, 1, 5, 0, 4, 8, 3, 7]
    require(data["bottom_to_top"] == order, "family order")

    def chart(e):
        E = [(1, 0), (0, 1), (-1, -1)]*3
        H = [(1+e, 1), (-1-e, 0), (e, -1)]*3
        r = [Q(1, 3)+e*t for t in s]
        C = [minus(scale(r[i], E[i]), scale(r[i-1], E[(i+1) % 9]))
             for i in range(9)]
        return C, H

    # Match term 10 to the actual planar data, including endpoint labels.
    p, q = 1, 4
    for _ in range(10):
        p, q = q, 4*q-p
    a, b, c = 2*p*q, q*q-p*p, q*q+p*p
    e = Q(1, 2*a)
    C, H = chart(e)

    def planar(v):
        x, y = v
        return Q(a, 2*b)*(2*x-y), Q(1, 2)*y

    for i in range(9):
        require(planar(C[i]) == point(data["centerline"][i]), "family core")
        for k, sign in enumerate((-1, 1)):
            v = minus(C[i], scale(-sign, H[i]))
            require(planar(v) == point(data["folds"][i][k]), "family fold")
    require((3+18*e)*Q(a+c, b) == number(data["length"]), "family length")

    # Interpolate the quadratic oriented gaps at 0, +1, -1 exactly.
    # The two vectors inside each determinant are affine in e.
    samples = [chart(t) for t in (0, 1, -1)]
    for i in range(9):
        low, high = sorted((order.index(i), order.index((i+1) % 9)))
        needed = {k % 9 for j in order[low+1:high] for k in (j-1, j)}
        require(i not in needed, "incident intermediate panel")
        for j in range(9):
            if i == j:
                continue
            for sign in (-1, 1):
                v0, vp, vm = [
                    3*cross(h[i], minus(minus(u[j], u[i]), scale(-sign, h[j])))
                    for u, h in samples]
                linear = (vp-vm)/2
                quad = (vp+vm)/2-v0
                if (i-j) % 3:
                    require(v0 in (0, 6) and linear >= 3 and quad >= -6,
                            "family different sides")
                else:
                    require(v0 == 0 and abs(linear) >= 3 and abs(quad) <= 6,
                            "family parallel supports")
                    if j in needed:
                        require(linear > 0, "family nesting")


def controls(data):
    def reject(action, expected):
        try:
            action()
        except Invalid as exc:
            if str(exc).startswith(expected):
                return
            raise
        raise RuntimeError(f"missed negative control {expected}")

    first = [(0, 0), (2, 0)]
    for other in [[(2, 0), (2, 1)], [(1, 0), (3, 0)], [(1, -1), (1, 1)]]:
        reject(lambda: separate([first, other]), "fold contact")
    for path, bad, reason in [
        (("width",), "2", "width"),
        (("strip", "folds", 1, 1), "0", "strip station"),
        (("panels", 0, 2, 0), "0", "boundary incidence"),
        (("bottom_to_top", 0), 6, "layer permutation"),
        (("bottom_to_top",), list(range(9)), "blocked fold"),
        (("crossings", 0, "over"), 5, "crossing table"),
        (("length",), "5", "stated length"),
        (("upper_bound",), data["length"], "length bound"),
        (("upper_bound",), "7", "length bound"),
    ]:
        obj = deepcopy(data)
        node = obj
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = bad
        reject(lambda: verify(obj), reason)
    unknot = [(0, 0, i, flag) for i in range(4) for flag in (True, False)]
    reject(lambda: fox(unknot), "Fox")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    witness = json.loads(path.read_text(encoding="utf-8"))
    L, B, checks, word, colors = verify(witness)
    controls(witness)
    family(witness)
    print(f"PASS: unit Mobius strip, 36 disjoint fold pairs, {checks} intermediate panels clear")
    print(f"Trefoil braid {word}, det(over,under) < 0 throughout, Fox colors {colors}")
    print(f"{L} < {B} < 4 sqrt(3). Negative controls and family gap tests passed.")
