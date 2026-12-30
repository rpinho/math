"""Independent integer proof by real congruence and a quadratic discriminant."""

import json
import math
import sys
from pathlib import Path


def load_record(filename):
    def collect(entries):
        record = {}
        for name, item in entries:
            if name in record:
                raise ValueError("repeated field " + name)
            record[name] = item
        return record

    with open(filename, encoding="ascii") as stream:
        data = json.load(stream, object_pairs_hook=collect)
    label = data.pop("constant")
    if label != "118a":
        raise ValueError("wrong constant")

    def unpack(field, places):
        token = data.pop(field)
        if not isinstance(token, str):
            raise ValueError("expected string for " + field)
        whole, point, frac = token.partition(".")
        if not (point and whole.isdigit() and frac.isdigit() and len(frac) == places
                and token.isascii() and str(int(whole)) == whole):
            raise ValueError("invalid decimal in " + field)
        return int(whole + frac)

    parameter = unpack("t0", 280)
    low = unpack("L", 260)
    high = unpack("U", 260)
    if parameter == 0 or not 0 < low < high or high - low >= 10**8:
        raise ValueError("invalid parameter or enclosure")
    start = unpack("lower_250", 250)
    stop = unpack("upper_250", 250)
    nearest = unpack("rounded_250", 250)
    stride = 10**10
    if stop != start + 1 or not start*stride < low < high < stop*stride:
        raise ValueError("incorrect decimal neighbors")
    if max(abs(bound - nearest*stride) for bound in (low, high))*2 >= stride:
        raise ValueError("rounding claim failed")

    vectors = {}
    for size in range(42, 44):
        pairs = data.pop("v_" + str(size))
        if type(pairs) is not list or len(pairs) != size:
            raise ValueError("wrong number of coordinates")
        coords = []
        for pair in pairs:
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("invalid real embedding")
            for component in pair:
                if type(component) is not str or str(int(component)) != component:
                    raise ValueError("noncanonical coordinate")
                coords.append(int(component))
        if not any(coords):
            raise ValueError("empty direction")
        vectors[size] = coords
    if data:
        raise ValueError("unknown fields")
    return parameter, low, high, vectors


def real_form(size, p, q, bound):
    """Integer matrix for H(p/q) - (bound / D) I, scaled by p*q*D*m."""
    D = 10**260
    m = math.lcm(*range(1, size+2))
    total = p*q*D*m
    rank_one = q*q*D*(m // (size+1))
    offset = bound*p*q*m
    rows = []
    for j in range(size):
        x_row, y_row = [], []
        for k in range(size):
            real = rank_one
            if j == k:
                real += p*p*D*(m // (j+1) + m // (size-j)) - offset
                imag = 0
            else:
                imag = total // (j-k)
            x_row.extend((real, -imag))
            y_row.extend((imag, real))
        rows.extend((x_row, y_row))
    return rows


def dot(row, column):
    if len(row) != len(column):
        raise ValueError("incompatible dot product dimensions")
    return sum(map(int.__mul__, row, column))


def interpolate(size, vector, low):
    # At positive integers s the scale of the real form includes s.
    # These evaluations therefore sample a quadratic in s.
    def sample(s):
        form = real_form(size, s, 1, low)
        return dot(vector, [dot(row, vector) for row in form])

    first, second, third = map(sample, (1, 2, 3))
    # Recover twice the polynomial to avoid division.
    a = third - 2*second + first
    b = 2*(second - first) - 3*a
    c = 2*first - a - b
    return a, b, c


def exclude_lower(vectors, parameter, low):
    a, b, c = interpolate(42, vectors[42], low)
    d, e, f = interpolate(43, vectors[43], low)
    # Choose positive integer weights to cancel the derivative at p/q.
    w42 = -(2*d*parameter + e*10**280)
    w43 = 2*a*parameter + b*10**280
    if min(w42, w43) <= 0:
        raise ValueError("cannot form positive combination")
    A = w42*a + w43*d
    B = w42*b + w43*e
    C = w42*c + w43*f
    if A <= 0 or B*B >= 4*A*C:
        raise ValueError("quadratic is not strictly positive")
    print("Positive combination has negative discriminant. Global lower bound passed.")


def basis(matrix):
    """Find integer rows approximately orthogonal for the matrix inner product.

    This search is untrusted. The caller checks the entire congruence exactly.
    Each row is stored up to and including the diagonal.
    """
    shift = 1088
    rows, images, norms = [], [], []
    for i in range(len(matrix)):
        x = [0]*i + [1 << shift]
        for y, image, norm in zip(rows, images, norms):
            # Truncate the projection coefficient to a dyadic grid.
            coefficient = (dot(x, image[:i+1]) << shift) // norm
            for k, entry in enumerate(y):
                x[k] -= (coefficient * entry) >> shift
        ax = [dot(r[:i+1], x) for r in matrix]
        length = dot(x, ax[:i+1])
        if length <= 0:
            raise ValueError("nonpositive quadratic form during basis search")
        rows.append(x)
        images.append(ax)
        norms.append(length)
    return rows


def certify_upper(size, parameter, high):
    form = real_form(size, parameter, 10**280, high)
    matrix = [[-entry for entry in row] for row in form]
    dimension = 2*size
    if matrix != [list(col) for col in zip(*matrix)]:
        raise ValueError("real form must be symmetric")
    rows = basis(matrix)
    if len(rows) != dimension or any(len(r) != i+1 or r[i] == 0
                                    for i, r in enumerate(rows)):
        raise ValueError("invalid triangular basis")
    # Recompute every entry of R M R^T using only M and the proposed R.
    # The omitted suffix in each row of R consists of exact zeros.
    for i, r in enumerate(rows):
        image = [dot(line[:len(r)], r) for line in matrix]
        gram = [dot(s, image[:len(s)]) for s in rows]
        if gram[i] <= sum(abs(z) for j, z in enumerate(gram) if j != i):
            raise ValueError(f"dominance failed for size {size}, row {i}")
    print(f"Size {size} passed strict diagonal dominance in {dimension} real dimensions.")


if __name__ == "__main__":
    args = sys.argv[1:]
    if len(args) > 1:
        raise SystemExit("usage: verify_independent.py [certificate.json]")
    source = args[0] if args else Path(__file__).resolve().parent / "certificate.json"
    try:
        p, lower, upper, witnesses = load_record(source)
        exclude_lower(witnesses, p, lower)
        certify_upper(42, p, upper)
        certify_upper(43, p, upper)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as problem:
        raise SystemExit(f"REJECTED: {problem}") from problem
    print("PASS independent integer verification including all 250-place strings.")
