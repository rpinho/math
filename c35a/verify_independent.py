#!/usr/bin/env python3
"""Check C_35a by Pell arithmetic and a separate repeated-root log enclosure."""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from json import JSONEncoder, loads
from math import floor, isqrt
from pathlib import Path
import re


def pell_step(a, b, bit):
    """Square a + b sqrt(2), then multiply by 1 + sqrt(2) for a set bit."""
    c = a*a + 2*b*b
    d = 2*a*b
    if bit == "1":
        return c + 2*d, c + d
    return c, d


def power_test(p, r, q):
    # At prefix n of q, the exact coefficients of (1+sqrt(2))**n
    # are between (a,b)*2**scale and (A,B)*2**scale, componentwise.
    a = A = 1
    b = B = scale = 0
    bits = 2048
    for digit in format(q, "b"):
        a, b = pell_step(a, b, digit)
        A, B = pell_step(A, B, digit)
        drop = max(0, A.bit_length() - bits)
        mask = (1 << drop) - 1
        a, b = a >> drop, b >> drop
        A, B = (A + mask) >> drop, (B + mask) >> drop
        scale = 2*scale + drop

    # Cancel the common power of two before constructing either threshold.
    if not (0 <= p-scale < r-scale <= bits+2 and 0 < a <= A and 0 < b <= B):
        raise ValueError("incompatible binary exponents or Pell intervals")
    left = (1 << (p-scale)) - a
    right = (1 << (r-scale)) - A
    if left >= 0 and left*left >= 2*b*b:
        raise ValueError("could not prove 2^p < (1+sqrt(2))^q")
    if right <= 0 or right*right <= 2*B*B:
        raise ValueError("could not prove (1+sqrt(2))^q < 2^r")


def root_logs():
    """Use 1 - 1/y < ln(y) < y - 1, with y = x**(1/2**1200)."""
    unit = 1 << 2560
    rounds = 1200

    def sqrt_interval(lo, hi):
        # ceil(sqrt(t)) = 1 + floor(sqrt(t-1)) for positive integer t.
        return isqrt(lo * unit), 1 + isqrt(hi * unit - 1)

    def logarithm(lo, hi):
        for _ in range(rounds):
            lo, hi = sqrt_interval(lo, hi)
        lower = Fraction((lo-unit) << rounds, lo)
        upper = Fraction((hi-unit) << rounds, unit)
        if not 0 < lower < upper or (upper-lower) * (1 << 1100) >= 1:
            raise ValueError("insufficient logarithm precision")
        return lower, upper

    two = 2*unit
    s, t = sqrt_interval(two, two)
    return logarithm(two, two), logarithm(unit+s, unit+t)


def cell(interval, scale):
    """Return the unique grid cell containing the entire strict interval."""
    lo, hi = interval
    first = floor(lo * scale)
    if hi * scale >= first+1:
        raise ValueError("insufficient precision to locate the cell")
    return {"lower": str(first), "upper": str(first+1)}


def audit(content):
    record = loads(content)
    claim = record["statement"]
    for field in ("L", "U"):
        if not re.fullmatch(r"1\.[0-9]{250}", claim[field]):
            raise ValueError("expected 250 digits after the decimal point")
    q = 10**250
    p = q + int(claim["L"][2:])
    r = q + int(claim["U"][2:])
    if r-p != 1:
        raise ValueError("endpoints are not adjacent")
    power_test(p, r, q)

    log_two, log_silver = root_logs()
    ratio = (log_silver[0] / log_two[1], log_silver[1] / log_two[0])
    if not Fraction(claim["L"]) < ratio[0] < ratio[1] < Fraction(claim["U"]):
        raise ValueError("repeated-root quotient outside certificate")

    den = 10**300
    expected = {
        "L": claim["L"], "U": claim["U"], "decimal_places": 250,
        "constant": "C_35a", "expression": "log_2(1+sqrt(2))", "width": "1e-250",
        "logs": {"ln2": cell(log_two, den), "ln1_plus_sqrt2": cell(log_silver, den),
                 "denominator": str(den)},
    }
    if expected != claim:
        raise ValueError("unexpected log numerators, denominator or metadata")

    encoder = JSONEncoder(sort_keys=True, separators=(",", ":"))
    messages = {"statement": encoder.encode(expected), "L": claim["L"], "U": claim["U"]}
    digests = {key: sha256(value.encode()).hexdigest() for key, value in messages.items()}
    if record["sha256"] != digests:
        raise ValueError("invalid SHA-256")
    canonical = JSONEncoder(indent=2, sort_keys=True).encode(
        {"statement": expected, "sha256": digests})
    if content != canonical.encode() + b"\n":
        raise ValueError("unexpected certificate encoding or fields")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent / "certificate.json")
    args = parser.parse_args()
    try:
        audit(args.file.read_bytes())
    except (ValueError, TypeError, KeyError, OSError, ArithmeticError) as problem:
        parser.exit(1, f"FAIL independent: {problem}\n")
    print("PASS independent: both Pell power inequalities, repeated-root logs and ratio, SHA-256")
