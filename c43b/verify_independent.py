"""Isolate the positive quartic root and cross-check by interval arithmetic."""

import argparse
import os
import re
from fractions import Fraction
from json import loads

from mpmath import iv


def certificate_object(items):
    if sorted(name for name, _ in items) != ["L", "U", "constant", "decimal_places"]:
        raise ValueError("missing, repeated or unexpected key")
    return dict(items)


def parse_certificate(filename):
    with open(filename, encoding="utf-8") as stream:
        record = loads(stream.read(), object_pairs_hook=certificate_object)
    if type(record) is not dict or record["constant"] != "C_43b":
        raise ValueError("expected a C_43b certificate")
    places = record["decimal_places"]
    if type(places) is not int or places != 250:
        raise ValueError("incorrect decimal precision")
    for key in ("L", "U"):
        s = record[key]
        if type(s) is not str or not re.fullmatch(r"0\.[0-9]{250}", s):
            raise ValueError(f"malformed endpoint {key}")
    return Fraction(record["L"]), Fraction(record["U"])


def polynomial_numerator(x):
    """Return q^4 P(p/q), exactly."""
    p, q = x.numerator, x.denominator
    return 196 * p**4 - 108 * p**2 * q**2 + 9 * q**4


def isolate(left, right):
    start, stop = Fraction(6, 10), Fraction(7, 10)
    if not start < left < right < stop or right - left != Fraction(1, 10**250):
        raise ValueError("invalid location or width")

    # P'(x) = x (784 x^2 - 216). Both factors increase for x > 0.
    if start <= 0 or 784 * start**2 <= 216:
        raise ValueError("could not prove strict monotonicity")
    if not polynomial_numerator(left) < 0 < polynomial_numerator(right):
        raise ValueError("quartic signs do not bracket the root")

    # 196 P(x) = (196 x^2 - 54)^2 - 1152. On this interval the
    # inner expression is positive, selecting +24 sqrt(2) at the root.
    if 196 * start**2 <= 54:
        raise ValueError("could not select the larger positive root")


def cross_check(left, right):
    iv.prec = 1200
    value = iv.sqrt(3) / (4 - iv.sqrt(2))
    low = iv.mpf(left.numerator) / left.denominator
    high = iv.mpf(right.numerator) / right.denominator
    # Require strict separation even after outward rounding of both endpoints.
    if not (low.b < value.a and value.b < high.a):
        raise ValueError("interval arithmetic did not confirm strict containment")
    print(f"PASS: mpmath.iv at {iv.prec} bits confirms strict containment")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default_file = os.path.join(os.path.dirname(__file__), "certificate.json")
    parser.add_argument("certificate", nargs="?", default=default_file)
    args = parser.parse_args()
    try:
        bounds = parse_certificate(args.certificate)
        isolate(*bounds)
        print("PASS: P(L) < 0 < P(U), P' > 0 on (0.6, 0.7), width 10^-250")
        cross_check(*bounds)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"FAIL: {exc}\n")


if __name__ == "__main__":
    main()
