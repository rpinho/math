"""Prove the C_43b enclosure using integer bounds on both square roots."""

import json
import sys
from math import isqrt
from pathlib import Path


DIGITS = 250
DENOMINATOR = 10**DIGITS
SCALE = DENOMINATOR * 10**20


def reject_number(token):
    raise ValueError(f"unexpected noninteger JSON number {token}")


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate certificate field")
    return fields


def numerator(value):
    if not isinstance(value, str) or not value.startswith("0."):
        raise ValueError("expected a decimal string starting with 0.")
    digits = value[2:]
    if len(digits) != DIGITS or not digits.isascii() or not digits.isdigit():
        raise ValueError("expected exactly 250 ASCII decimal places")
    return int(digits)


def read_bounds(path):
    with path.open(encoding="utf-8") as source:
        data = json.load(
            source, object_pairs_hook=unique_fields,
            parse_float=reject_number, parse_constant=reject_number,
        )
    expected = {"constant", "decimal_places", "L", "U"}
    if not isinstance(data, dict) or data.keys() != expected:
        raise ValueError("invalid certificate fields")
    if data["constant"] != "C_43b" or data["decimal_places"] != DIGITS:
        raise ValueError("wrong constant or precision")
    return numerator(data["L"]), numerator(data["U"])


def bracket_root(k):
    target = k * SCALE**2
    a = isqrt(target)
    if a <= 0 or not a**2 < target < (a + 1)**2:
        raise ArithmeticError(f"invalid square bounds for sqrt({k})")
    return a, a + 1


def check_bounds(lo, hi):
    if hi - lo != 1:
        raise ValueError("endpoints must be consecutive and increasing")
    a, b = bracket_root(2)
    c, d = bracket_root(3)
    # The quotient increases with each radical. Its bounds are
    # c/(4*SCALE - a) and d/(4*SCALE - b), with positive denominators.
    if b >= 4 * SCALE:
        raise ArithmeticError("denominator is not strictly positive")
    if lo * (4 * SCALE - a) >= c * DENOMINATOR:
        raise ValueError("lower bound failed")
    if hi * (4 * SCALE - b) <= d * DENOMINATOR:
        raise ValueError("upper bound failed")


def negative_controls(lo, hi):
    # Both translations preserve width, so each tests a strict inequality.
    for left, right in ((lo - 1, hi - 1), (lo + 1, hi + 1),
                        (lo, hi + 1), (hi, lo)):
        try:
            check_bounds(left, right)
        except ValueError:
            continue
        raise RuntimeError("negative control accepted an invalid interval")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: verify_primary.py [certificate.json]")
    filename = Path(__file__).with_name("certificate.json")
    if len(sys.argv) == 2:
        filename = Path(sys.argv[1])
    try:
        lower, upper = read_bounds(filename)
        check_bounds(lower, upper)
        negative_controls(lower, upper)
    except (OSError, ValueError, ArithmeticError, RuntimeError) as error:
        sys.exit(f"FAIL: {error}")
    print("PASS: L < sqrt(3)/(4 - sqrt(2)) < U, width 10^-250, 4 negative controls")
