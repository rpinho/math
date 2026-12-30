#!/usr/bin/env python3
"""Prove the silver exponent enclosure with integer atanh bounds."""

import hashlib
import json
import sys
from math import isqrt
from pathlib import Path


PLACES = 250
Q = 10**PLACES
D = 10**300
S = 10**320
TERMS = 400
HEADER = {
    "constant": "C_35a",
    "expression": "log_2(1+sqrt(2))",
    "decimal_places": PLACES,
    "width": "1e-250",
}


def ceil_div(n, d):
    return -(-n // d)


def log_cell(a, b):
    """Enclose 2 atanh(z) for a/S <= z <= b/S in one cell of size 1/D."""
    if not 0 < a <= b < S:
        raise ValueError("atanh argument outside (0,1)")
    aa, bb, unit = a*a, b*b, S*S
    low_power, high_power = a, b
    low_sum = high_sum = 0
    for odd in range(1, 2*TERMS, 2):
        # Powers and sums are in units of 1/S. Round every step outwards.
        low_sum += 2*low_power // odd
        high_sum += ceil_div(2*high_power, odd)
        low_power = low_power * aa // unit
        high_power = ceil_div(high_power * bb, unit)

    # high_power now bounds S*z**(2*TERMS+1). Freeze all later denominators.
    high_sum += ceil_div(2*high_power * unit, (2*TERMS+1) * (unit-bb))
    left = low_sum * D // S
    if high_sum * D >= (left+1) * S:
        raise ArithmeticError("logarithm bounds straddle a grid line")
    return {"lower": str(left), "upper": str(left+1)}


def prove_logs():
    root = isqrt(2*S*S)
    if not root*root < 2*S*S < (root+1)**2:
        raise ArithmeticError("invalid square root bracket")
    # (x-1)/(x+1) is 1/3 for x=2 and sqrt(2)-1 for x=1+sqrt(2).
    return {
        "denominator": str(D),
        "ln2": log_cell(S // 3, ceil_div(S, 3)),
        "ln1_plus_sqrt2": log_cell(root-S, root+1-S),
    }


def decimal_string(p):
    whole, part = divmod(p, Q)
    return f"{whole}.{part:0{PLACES}d}"


def make_statement(logs):
    p = Q * int(logs["ln1_plus_sqrt2"]["lower"]) // int(logs["ln2"]["upper"])
    return dict(HEADER, L=decimal_string(p), U=decimal_string(p+1), logs=logs)


def digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def pack(statement):
    compact = json.dumps(statement, sort_keys=True, separators=(",", ":"))
    hashes = {"statement": digest(compact), "L": digest(statement["L"]),
              "U": digest(statement["U"])}
    return {"statement": statement, "sha256": hashes}


def render(document):
    return (json.dumps(document, sort_keys=True, indent=2) + "\n").encode("ascii")


def reject_number(token):
    raise ValueError("unexpected JSON number " + token)


def verify(raw, proven):
    doc = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    if render(doc) != raw:
        raise ValueError("noncanonical JSON")
    data = doc["statement"]
    if doc != pack(data):
        raise ValueError("checksum mismatch")
    if data != dict(HEADER, L=data["L"], U=data["U"], logs=proven):
        raise ValueError("metadata or logarithm mismatch")

    p, r = (int(data[key].replace(".", "")) for key in ("L", "U"))
    if data["L"] != decimal_string(p) or data["U"] != decimal_string(r):
        raise ValueError("endpoint format")
    if r != p+1:
        raise ValueError("incorrect width")

    a, b = proven["ln1_plus_sqrt2"], proven["ln2"]
    if p * int(b["upper"]) >= Q * int(a["lower"]):
        raise ValueError("lower inequality failed")
    if r * int(b["lower"]) <= Q * int(a["upper"]):
        raise ValueError("upper inequality failed")


def negative_controls(data, proven):
    def must_fail(doc, reason):
        try:
            verify(render(doc), proven)
        except ValueError as error:
            if str(error) == reason:
                return
            raise
        raise ArithmeticError("accepted negative control: " + reason)

    bad = pack(data)
    bad["sha256"]["statement"] = "0"*64
    must_fail(bad, "checksum mismatch")
    # Recompute hashes so each remaining case exercises a mathematical check.
    logs = dict(proven, ln2=dict(proven["ln2"], lower="1"))
    must_fail(pack(dict(data, logs=logs)), "metadata or logarithm mismatch")
    must_fail(pack(dict(data, U=data["L"])), "incorrect width")
    p = int(data["L"].replace(".", ""))
    must_fail(pack(dict(data, L=data["U"], U=decimal_string(p+2))),
              "lower inequality failed")
    must_fail(pack(dict(data, U=data["L"], L=decimal_string(p-1))),
              "upper inequality failed")


def main():
    logs = prove_logs()
    if sys.argv[1:] == ["--emit"]:
        raw = render(pack(make_statement(logs)))
        verify(raw, logs)
        sys.stdout.buffer.write(raw)
        return
    if len(sys.argv) > 2:
        raise ValueError("usage: verify_primary.py [certificate.json | --emit]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificate.json")
    verify(path.read_bytes(), logs)
    negative_controls(make_statement(logs), logs)
    print("PASS primary: strict log and ratio bounds, width 10^-250, SHA-256, 5 negative controls")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError, ArithmeticError, AttributeError) as exc:
        sys.exit(f"FAIL primary: {exc}")
