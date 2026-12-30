"""Certify C_118a with complex interval LDL* and rational Rayleigh quotients."""

import json
import re
import sys
from fractions import Fraction as Q
from pathlib import Path


class Rejected(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def unique_fields(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def reject_number(token):
    raise Rejected("all numbers must be encoded as strings")


def decimal(s, places):
    require(isinstance(s, str) and re.fullmatch(r"(0|[1-9][0-9]*)\.[0-9]+", s)
            and len(s.split(".")[1]) == places, f"expected {places} decimal places")
    return Q(s)


def read_witness(raw, n):
    require(isinstance(raw, list) and len(raw) == n, "wrong vector dimension")
    v = []
    for z in raw:
        require(isinstance(z, list) and len(z) == 2, "expected a complex pair")
        for s in z:
            require(isinstance(s, str) and re.fullmatch(r"0|-?[1-9][0-9]*", s),
                    "expected a signed integer string")
        v.append(tuple(map(int, z)))
    return v


def check_digits(doc, lo, hi):
    require(0 < lo < hi and hi - lo < Q(1, 10**252), "invalid enclosure width or order")
    unit = Q(1, 10**250)
    for key, number in (("lower_250", lo // unit), ("upper_250", lo // unit + 1),
                        ("rounded_250", (lo + unit / 2) // unit)):
        whole, tail = divmod(number, 10**250)
        require(doc[key] == f"{whole}.{tail:0250d}", "incorrect " + key)
    require(decimal(doc["lower_250"], 250) < lo < hi < decimal(doc["upper_250"], 250),
            "enclosure crosses a decimal boundary")
    rounded = decimal(doc["rounded_250"], 250)
    require(rounded - unit / 2 < lo < hi < rounded + unit / 2, "ambiguous rounding")


# An interval (l,h) represents [l,h] / SCALE. In a Schur update the
# product has scale SCALE**2, then division by the pivot restores SCALE.
SCALE = 1 << 1280


def enclose(x):
    numerator = x.numerator * SCALE
    return numerator // x.denominator, -((-numerator) // x.denominator)


def product(a, b):
    l, h = a
    u, v = b
    corners = l*u, l*v, h*u, h*v
    return min(corners), max(corners)


def subtract(a, b):
    return a[0] - b[1], a[1] - b[0]


def divide(a, positive):
    l, h = a
    p, q = positive
    # A positive denominator makes the quotient increasing in the numerator.
    return l // (q if l >= 0 else p), -((-h) // (p if h >= 0 else q))


def prove_pd(n, t, upper):
    """Enclose successive exact Hermitian Schur complements, lower triangle only."""
    base = -Q(1) / (t * (n+1))
    common = enclose(base)
    m = []
    for i in range(1, n+1):
        row = [(common, enclose(Q(1, j-i))) for j in range(1, i)]
        diagonal = upper + base - t * (Q(1, i) + Q(1, n+1-i))
        row.append((enclose(diagonal), (0, 0)))
        m.append(row)

    for k in range(n):
        pivot = m[k][k][0]
        require(pivot[0] > 0, f"nonpositive pivot enclosure n={n} step={k+1}")
        for i in range(k+1, n):
            x, y = m[i][k]
            for j in range(k+1, i+1):
                u, v = m[j][k]
                # (x+iy) conjugate(u+iv) / pivot
                xu, yv = product(x, u), product(y, v)
                real = divide((xu[0]+yv[0], xu[1]+yv[1]), pivot)
                a, b = m[i][j]
                if i != j:
                    imag = divide(subtract(product(y, u), product(x, v)), pivot)
                    b = subtract(b, imag)
                m[i][j] = subtract(a, real), b


def rayleigh(v):
    """Return a,b,c for a*t + b/t + c with v_j = x_j + i*y_j."""
    n = len(v)
    norm = sum(x*x + y*y for x, y in v)
    require(norm > 0, "zero witness")
    a = c = Q(0)
    for j, (x, y) in enumerate(v, 1):
        a += (x*x + y*y) * (Q(1, j) + Q(1, n+1-j))
        for k, (u, w) in enumerate(v[:j-1], 1):
            c += Q(2 * (y*u - x*w), j-k)
    b = Q(sum(x for x, y in v)**2 + sum(y for x, y in v)**2, n+1)
    require(a > 0 and b > 0, "expected positive coefficients for these witnesses")
    return a / norm, b / norm, c / norm


def value(coeff, t):
    a, b, c = coeff
    return a*t + b/t + c


def prove_minimum(increasing, decreasing, t, lower):
    # Isolate the relevant root of t*(r42-r43), using rational endpoints.
    delta = Q(1, 10**270)
    left, right = t - delta, t + delta
    require(left > 0, "invalid crossing bracket")
    a, b, _ = increasing
    d, e, _ = decreasing
    require(a*left**2 > b and d*right**2 < e, "wrong slope signs")
    inc_left = value(increasing, left)
    dec_right = value(decreasing, right)
    require(inc_left < value(decreasing, left) and value(increasing, right) > dec_right,
            "crossing outside bracket")
    # Throughout the bracket r42 increases and r43 decreases. At the
    # crossing their common value exceeds both endpoint lower estimates.
    # To its right r42 increases forever, to its left r43 decreases toward it.
    require(min(inc_left, dec_right) > lower, "insufficient lower bound")


def negative_controls(doc, t, lo, hi, curves):
    def reject(expected, function, *args):
        try:
            function(*args)
        except Rejected as error:
            if str(error) == expected:
                return
            raise
        raise Rejected("control unexpectedly passed: " + expected)

    for n in (42, 43):
        reject(f"nonpositive pivot enclosure n={n} step={n}", prove_pd, n, t, lo)
    reject("insufficient lower bound", prove_minimum, *curves, t, hi)
    reject("wrong slope signs", prove_minimum, *reversed(curves), t, lo)
    reject("zero witness", rayleigh, [(0, 0)] * 42)
    wrong = doc["rounded_250"]
    wrong = wrong[:-1] + str((int(wrong[-1]) + 1) % 10)
    reject("incorrect rounded_250", check_digits, dict(doc, rounded_250=wrong), lo, hi)


def main(path):
    doc = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields,
                     parse_int=reject_number, parse_float=reject_number, parse_constant=reject_number)
    require(isinstance(doc, dict), "expected a JSON object")
    require(set(doc) == {"constant", "t0", "L", "U", "lower_250", "upper_250",
                         "rounded_250", "v_42", "v_43"} and doc["constant"] == "118a",
            "unexpected certificate format")
    t = decimal(doc["t0"], 280)
    lo, hi = decimal(doc["L"], 260), decimal(doc["U"], 260)
    require(t > 0, "nonpositive t0")
    check_digits(doc, lo, hi)
    curves = [rayleigh(read_witness(doc[f"v_{n}"], n)) for n in (42, 43)]
    prove_minimum(*curves, t, lo)
    print("Rayleigh minimum > L, slopes (+, -), both b > 0")
    for n in (42, 43):
        prove_pd(n, t, hi)
        print(f"H_{n} upper bound passed all {n} interval LDL* pivots")
    negative_controls(doc, t, lo, hi, curves)
    print("PASS including six negative controls. Rounded to 250 places")
    print(doc["rounded_250"])


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: verify_primary.py [certificate.json]")
    try:
        main(Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).with_name("certificate.json"))
    except (ValueError, TypeError, OSError, KeyError) as exc:
        sys.exit(f"FAIL: {exc}")
