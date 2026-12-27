#!/usr/bin/env python3
"""Verifier 2 for C_94a: exact integer arithmetic, standard library only.

With T = 10^250 and D = 1387369, the claim N_lb/T < (1363 - sqrt(D))/120 < N_ub/T
is equivalent to

    (1363 T - 120 N_lb)^2 > D T^2 > (1363 T - 120 N_ub)^2,   120 N_ub < 1363 T.

The program checks this, and also rebuilds N_lb from nothing but the closed
form, using an integer square root. No rounding occurs anywhere.

Run: python3 -B -O -I -S verify_c94a_intiv.py
"""

import ast
import json
import os
import sys

PLACES = 250
T = 10 ** PLACES
ALLOWED_IMPORTS = ("ast", "json", "os", "sys")


class VerificationError(Exception):
    def __init__(self, code, detail):
        Exception.__init__(self, code + ": " + detail)
        self.code = code


def fail(code, detail):
    raise VerificationError(code, detail)


def audit_source():
    """Count forbidden syntax in this file; every count has to be zero."""
    with open(os.path.abspath(__file__), "rb") as stream:
        nodes = list(ast.walk(ast.parse(stream.read())))
    counts = {
        "assert": sum(1 for n in nodes if isinstance(n, ast.Assert)),
        "true division": sum(1 for n in nodes if isinstance(n, ast.Div)),
        "float literal": sum(
            1 for n in nodes if isinstance(n, ast.Constant) and type(n.value) is float
        ),
        "float call": sum(
            1 for n in nodes
            if isinstance(n, ast.Call) and getattr(n.func, "id", None) == "float"
        ),
        "from import": sum(1 for n in nodes if isinstance(n, ast.ImportFrom)),
        "foreign import": sum(
            1 for n in nodes if isinstance(n, ast.Import)
            for item in n.names if item.name not in ALLOWED_IMPORTS
        ),
    }
    for label in counts:
        if counts[label] != 0:
            raise RuntimeError("source audit failed: " + label)


def no_floats(token):
    fail("FORMAT", "non-integer number in JSON: " + token)


def decode(text):
    return json.loads(text, parse_float=no_floats)


def field(data, key, kind):
    if type(data) is not dict or key not in data:
        fail("FORMAT", "missing field " + key)
    if type(data[key]) is not kind:
        fail("FORMAT", "wrong type for " + key)
    return data[key]


def canonical_int(text):
    try:
        value = int(text)
    except ValueError:
        fail("FORMAT", "not an integer")
    if value <= 0 or str(value) != text:
        fail("FORMAT", "integer is not in canonical form")
    return value


def fixed_point_int(text):
    """Turn 'w.ffff' with exactly 250 fractional digits into an integer."""
    if text.count(".") != 1:
        fail("STRING", "malformed decimal")
    whole, fraction = text.split(".")
    if len(fraction) != PLACES:
        fail("STRING", "decimal does not have 250 places")
    return canonical_int(whole + fraction)


def floor_sqrt(n):
    """Integer Newton iteration from above, with an exact final check."""
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        fail("SQRT", "integer square root is wrong")
    return x


def verify(data):
    lo = canonical_int(field(data, "N_lb", str))
    hi = canonical_int(field(data, "N_ub", str))
    if fixed_point_int(field(data, "lb_str", str)) != lo:
        fail("STRING", "lb_str differs from N_lb")
    if fixed_point_int(field(data, "ub_str", str)) != hi:
        fail("STRING", "ub_str differs from N_ub")

    poly = field(data, "polynomial_coefficients", list)
    if len(poly) != 3 or any(type(v) is not int for v in poly):
        fail("FORMAT", "polynomial needs three integers")
    a, b, c = poly
    form = field(data, "closed_form", dict)
    p = field(form, "p", int)
    d = field(form, "radicand", int)
    q = field(form, "q", int)

    # The closed form has to be the smaller root of the quadratic.
    if not (a > 0 and p == -b and q == 2 * a and d == b * b - 4 * a * c):
        fail("ALGEBRA", "closed form does not match the quadratic")

    # The certificate has to be about this constant and this quadratic.
    if (a, b, c) != (60, -1363, 1960):
        fail("CLAIM", "unexpected quadratic")
    if field(data, "constant_id", str) != "C_94a":
        fail("CLAIM", "unexpected constant")
    if field(data, "bound_direction", str) != "lower":
        fail("CLAIM", "unexpected direction")
    if field(data, "digits", int) != PLACES:
        fail("CLAIM", "unexpected digit count")
    if field(data, "isolating_interval", list) != [1, 2]:
        fail("CLAIM", "unexpected isolating interval")

    if hi != lo + 1:
        fail("GAP", "endpoints are not consecutive")

    # Square comparison. The branch condition makes both bases positive.
    if not q * hi < p * T:
        fail("BRANCH", "120 N_ub < 1363 T is false")
    target = d * T * T
    if not (p * T - q * lo) ** 2 > target:
        fail("SQUARE_LB", "lower endpoint is not below the root")
    if not target > (p * T - q * hi) ** 2:
        fail("SQUARE_UB", "upper endpoint is not above the root")

    # Exact signs of the homogenized quadratic.
    if not a * lo * lo + b * lo * T + c * T * T > 0:
        fail("POLY_LB", "quadratic is not positive at the lower endpoint")
    if not a * hi * hi + b * hi * T + c * T * T < 0:
        fail("POLY_UB", "quadratic is not negative at the upper endpoint")

    # Values 657 and -526 at 1 and 2, with the vertex to the right of 2.
    if not (a + b + c == 657 and 4 * a + 2 * b + c == -526 and 4 * a + b < 0):
        fail("ISOLATION", "root is not unique in [1, 2]")
    if not (T < lo and hi < 2 * T):
        fail("RANGE", "enclosure is not inside [1, 2]")

    # Rebuild floor(T * root) from the closed form alone.
    if (p * T - floor_sqrt(target) - 1) // q != lo:
        fail("RECONSTRUCT", "N_lb differs from the recomputed floor")

    # Strict improvement over the 10-digit printed value.
    base = canonical_int(field(data, "baseline_numerator", str))
    places = field(data, "baseline_exponent", int)
    if places != 10:
        fail("BASELINE", "unexpected baseline precision")
    if not lo * 10 ** places > base * T:
        fail("IMPROVEMENT", "lower endpoint does not exceed the baseline")
    if base != 15427809064:
        fail("BASELINE", "unexpected baseline value")
    if field(data, "new_digits", int) != PLACES - places:
        fail("GAIN", "digit gain is inconsistent")


def render(n):
    whole, fraction = divmod(n, T)
    return str(whole) + "." + str(fraction).rjust(PLACES, "0")


def endpoints(lo, hi):
    return {"N_lb": str(lo), "N_ub": str(hi), "lb_str": render(lo), "ub_str": render(hi)}


def planted_errors(data):
    """List (label, expected code, replacement fields)."""
    lo = int(data["N_lb"])
    hi = int(data["N_ub"])
    far = (1363 * T + floor_sqrt(1387369 * T * T)) // 120
    middle = 10 ** 125
    return [
        ("both endpoints one unit high", "SQUARE_LB", endpoints(lo + 1, hi + 1)),
        ("both endpoints one unit low", "SQUARE_UB", endpoints(lo - 1, hi - 1)),
        ("middle digit altered", "SQUARE_LB", endpoints(lo + middle, hi + middle)),
        ("endpoints exchanged", "GAP", endpoints(hi, lo)),
        ("upper endpoint loosened", "GAP", endpoints(lo, hi + 1)),
        ("enclosure of the larger root", "BRANCH", endpoints(far, far + 1)),
        ("lb_str digit altered", "STRING", {"lb_str": data["lb_str"][:-1] + "8"}),
        ("ub_str truncated", "STRING", {"ub_str": data["ub_str"][:-1]}),
        ("constant term altered", "ALGEBRA", {"polynomial_coefficients": [60, -1363, 1961]}),
        ("linear term altered", "ALGEBRA", {"polynomial_coefficients": [60, -1364, 1960]}),
        ("radicand altered", "ALGEBRA",
         {"closed_form": {"p": 1363, "radicand": 1387370, "q": 120}}),
        ("denominator altered", "ALGEBRA",
         {"closed_form": {"p": 1363, "radicand": 1387369, "q": 60}}),
        ("rescaled quadratic", "CLAIM",
         {"polynomial_coefficients": [120, -2726, 3920],
          "closed_form": {"p": 2726, "radicand": 5549476, "q": 240}}),
        ("isolating interval altered", "CLAIM", {"isolating_interval": [1, 3]}),
        ("direction reversed", "CLAIM", {"bound_direction": "upper"}),
        ("plus sign in N_lb", "FORMAT", {"N_lb": "+" + data["N_lb"]}),
        ("N_ub replaced by null", "FORMAT", {"N_ub": None}),
        ("baseline above the root", "IMPROVEMENT", {"baseline_numerator": "15427809065"}),
        ("baseline understated", "BASELINE", {"baseline_numerator": "15427809063"}),
        ("digit gain overstated", "GAIN", {"new_digits": 241}),
    ]


def outcome(data):
    try:
        verify(data)
    except VerificationError as problem:
        return problem.code
    return "ACCEPTED"


def main():
    audit_source()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "cert_c94a_250d.json"), "r", encoding="utf-8") as stream:
        text = stream.read()
    try:
        data = decode(text)
        verify(data)
    except VerificationError as problem:
        print("FAIL " + str(problem))
        return 1
    print("Exact integer checks passed")

    cases = planted_errors(data)
    if len(cases) < 12:
        raise RuntimeError("fewer than 12 planted errors")
    for label, expected, changes in cases:
        broken = decode(text)
        broken.update(changes)
        got = outcome(broken)
        if got != expected:
            raise RuntimeError(label + ": expected " + expected + ", got " + got)
        print("  rejected [" + got + "] " + label)
    print("PASS: C_94a certificate valid, " + str(len(cases)) + " planted errors rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
