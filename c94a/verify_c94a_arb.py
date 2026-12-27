#!/usr/bin/env python3
"""Verifier 1 for C_94a: 1200-bit Arb ball arithmetic (python-flint).

Certifies that r = (1363 - sqrt(1387369)) / 120, the unique root in [1, 2] of
P(r) = 60 r^2 - 1363 r + 1960, lies strictly between N_lb / 10^250 and
N_ub / 10^250.

Method: ball evaluation of P at both endpoints, a ball bound for P' on [1, 2],
and a separate ball evaluation of the closed form.

Run: python3 -O verify_c94a_arb.py
"""

import ast
import copy
import json
import os
import sys

import flint
from flint import arb

PREC_BITS = 1200
DIGITS = 250
HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "cert_c94a_250d.json")

EXPECTED_STATEMENT = {
    "constant_id": "C_94a",
    "bound_direction": "lower",
    "digits": DIGITS,
    "polynomial_coefficients": [60, -1363, 1960],
    "closed_form": {"p": 1363, "radicand": 1387369, "q": 120},
    "isolating_interval": [1, 2],
}

REQUIRED_KEYS = sorted(EXPECTED_STATEMENT) + [
    "N_lb",
    "N_ub",
    "lb_str",
    "ub_str",
    "baseline_numerator",
    "baseline_exponent",
    "new_digits",
]


class VerificationError(Exception):
    """Raised when any certificate check fails."""

    def __init__(self, code, message):
        super().__init__(code + ": " + message)
        self.code = code


def require(condition, code, message):
    # Arb comparisons are True only when certain, so uncertainty is a failure.
    if not condition:
        raise VerificationError(code, message)


def self_audit():
    """Reject assert statements, float literals and float(...) calls."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError("self-audit: assert statement found")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError("self-audit: float literal found")
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            raise RuntimeError("self-audit: float call found")


def reject_json_float(text):
    raise VerificationError("SCHEMA", "floating point number in JSON: " + text)


def load_certificate():
    with open(CERT_PATH, "r", encoding="utf-8") as handle:
        return json.load(handle, parse_float=reject_json_float)


def parse_positive_integer(text, name):
    require(isinstance(text, str), "SCHEMA", name + " must be a string")
    require(
        text.isascii() and text.isdigit() and text[0] != "0",
        "ENCODING",
        name + " is not a canonical positive integer",
    )
    return int(text)


def to_decimal(n):
    digits = str(n)
    return digits[:-DIGITS] + "." + digits[-DIGITS:]


def eval_p(coefficients, x):
    a, b, c = coefficients
    return arb(a) * x * x + arb(b) * x + arb(c)


def eval_dp(coefficients, x):
    a, b, _ = coefficients
    return arb(2 * a) * x + arb(b)


def verify(cert):
    """Raise VerificationError unless every check succeeds."""
    # Certificate shape and pinned mathematical statement.
    require(isinstance(cert, dict), "SCHEMA", "certificate is not an object")
    for key in REQUIRED_KEYS:
        require(key in cert, "SCHEMA", "missing key " + key)
    for key, value in EXPECTED_STATEMENT.items():
        require(cert[key] == value, "STATEMENT", "unexpected value for " + key)

    # Integer endpoints and their decimal renderings.
    n_lb = parse_positive_integer(cert["N_lb"], "N_lb")
    n_ub = parse_positive_integer(cert["N_ub"], "N_ub")
    require(n_ub - n_lb == 1, "WIDTH", "N_ub must equal N_lb + 1")
    require(cert["lb_str"] == to_decimal(n_lb), "DECIMAL_LB", "lb_str mismatch")
    require(cert["ub_str"] == to_decimal(n_ub), "DECIMAL_UB", "ub_str mismatch")

    scale = arb(10 ** DIGITS)
    r_lb = arb(n_lb) / scale
    r_ub = arb(n_ub) / scale
    coefficients = cert["polynomial_coefficients"]
    left, right = cert["isolating_interval"]

    # Sign change of P across the claimed enclosure.
    require(eval_p(coefficients, r_lb) > arb(0), "SIGN_LB", "P(r_lb) > 0 not certified")
    require(eval_p(coefficients, r_ub) < arb(0), "SIGN_UB", "P(r_ub) < 0 not certified")

    # Existence and uniqueness of the root in [1, 2].
    require(
        eval_p(coefficients, arb(left)) > arb(0)
        and eval_p(coefficients, arb(right)) < arb(0),
        "ISOLATION",
        "P has no certified sign change on the isolating interval",
    )
    ball = arb(left).union(arb(right))
    require(
        eval_dp(coefficients, ball) < arb(0),
        "DERIVATIVE",
        "P' < 0 not certified on the isolating interval",
    )
    require(
        r_lb > arb(left) and r_ub < arb(right),
        "RANGE",
        "enclosure is not inside the isolating interval",
    )

    # Separate evaluation of the closed form.
    form = cert["closed_form"]
    root = (arb(form["p"]) - arb(form["radicand"]).sqrt()) / arb(form["q"])
    require(r_lb < root, "CLOSED_LB", "closed form is not certified above r_lb")
    require(root < r_ub, "CLOSED_UB", "closed form is not certified below r_ub")

    # Comparison with the 10-digit printed value.
    require(
        cert["baseline_numerator"] == "15427809064" and cert["baseline_exponent"] == 10,
        "BASELINE",
        "unexpected baseline",
    )
    baseline = arb(int(cert["baseline_numerator"])) / arb(10 ** cert["baseline_exponent"])
    require(r_lb > baseline, "IMPROVEMENT", "r_lb does not exceed the baseline")
    require(
        cert["new_digits"] == DIGITS - cert["baseline_exponent"],
        "GAIN",
        "new_digits is inconsistent",
    )
    return root


def set_endpoints(cert, n_lb, n_ub):
    """Write a consistent set of endpoint fields, so only later checks can fail."""
    cert["N_lb"] = str(n_lb)
    cert["N_ub"] = str(n_ub)
    cert["lb_str"] = to_decimal(n_lb)
    cert["ub_str"] = to_decimal(n_ub)


def build_controls(cert):
    """Return (name, expected error code, corrupted certificate) triples."""
    n_lb = int(cert["N_lb"])
    n_ub = int(cert["N_ub"])
    controls = []

    def add(name, code):
        bad = copy.deepcopy(cert)
        controls.append((name, code, bad))
        return bad

    set_endpoints(add("enclosure shifted up by one unit", "SIGN_LB"), n_lb + 1, n_ub + 1)
    set_endpoints(add("enclosure shifted down by one unit", "SIGN_UB"), n_lb - 1, n_ub - 1)
    shift = 10 ** 125
    set_endpoints(add("middle digit changed", "SIGN_LB"), n_lb + shift, n_ub + shift)
    set_endpoints(add("enclosure widened", "WIDTH"), n_lb, n_ub + 1)
    set_endpoints(add("endpoints swapped", "WIDTH"), n_ub, n_lb)

    bad = add("last digit of lb_str changed", "DECIMAL_LB")
    bad["lb_str"] = bad["lb_str"][:-1] + "8"
    bad = add("last digit of ub_str changed", "DECIMAL_UB")
    bad["ub_str"] = bad["ub_str"][:-1] + "1"

    add("constant coefficient changed", "STATEMENT")["polynomial_coefficients"] = [60, -1363, 1961]
    add("linear coefficient sign flipped", "STATEMENT")["polynomial_coefficients"] = [60, 1363, 1960]
    add("radicand changed", "STATEMENT")["closed_form"]["radicand"] = 1387370
    add("denominator changed", "STATEMENT")["closed_form"]["q"] = 119
    add("isolating interval changed", "STATEMENT")["isolating_interval"] = [1, 3]
    add("bound direction reversed", "STATEMENT")["bound_direction"] = "upper"

    del add("N_ub removed", "SCHEMA")["N_ub"]
    add("N_lb stored as a number", "SCHEMA")["N_lb"] = n_lb
    add("leading zero in N_lb", "ENCODING")["N_lb"] = "0" + str(n_lb)
    add("baseline changed", "BASELINE")["baseline_numerator"] = "15427809065"
    add("digit gain overstated", "GAIN")["new_digits"] = 241
    return controls


def run_negative_controls(cert):
    controls = build_controls(cert)
    if len(controls) < 12:
        raise RuntimeError("fewer than 12 negative controls")
    for name, code, bad in controls:
        try:
            verify(bad)
        except VerificationError as error:
            if error.code != code:
                raise RuntimeError(
                    "control '" + name + "' expected " + code + ", got " + error.code
                )
            print("  rejected [" + code + "] " + name)
            continue
        raise RuntimeError("control '" + name + "' was not rejected")
    return len(controls)


def main():
    self_audit()
    flint.ctx.prec = PREC_BITS
    try:
        cert = load_certificate()
        root = verify(cert)
    except VerificationError as error:
        print("FAIL " + str(error))
        return 1
    print("Certificate verified in " + str(PREC_BITS) + "-bit Arb")
    print("  root = " + root.str(30))
    print("Negative controls:")
    count = run_negative_controls(cert)
    print("PASS: C_94a certificate valid, " + str(count) + " planted errors rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
