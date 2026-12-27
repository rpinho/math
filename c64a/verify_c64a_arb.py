#!/usr/bin/env python3
"""Verifier 1 for C_64a: ball arithmetic on the Li-Yang defining equation.

Run with:  python3 -O verify_c64a_arb.py

Method: evaluate
    g(x) = -(8/25)x - (1/200)(sqrt(2(1-14x)) - 5 sqrt(-1-8x))^2 + 51/200 + x
in 1200-bit Arb at x_hi = -N_lb/(2*10^250) and x_lo = -N_ub/(2*10^250),
certify g(x_lo) < 0 < g(x_hi), and certify g' > 0 on [-7/20, -3/10].
The closed form and the quadratic in the certificate are deliberately not
used here: they are checked only by verify_c64a_intiv.py.
"""

import ast
import copy
import json
import os
import sys

import flint
from flint import arb

flint.ctx.prec = 1200

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "cert_c64a_250d.json")

DIGITS = 250
PRINTED = "0.6289663519"
CELLS = 20

EXPECTED_EQUATION = {
    "linear_coefficient": [-8, 25],
    "square_coefficient": [-1, 200],
    "constant_term": [51, 200],
    "first_radicand": [2, -28],
    "second_radicand": [-1, -8],
    "second_root_multiplier": 5,
    "x_interval": [[-7, 20], [-3, 10]],
}


class VerificationError(Exception):
    """Raised when a certificate fails a check."""

    def __init__(self, code, message):
        super().__init__(code + ": " + message)
        self.code = code


def require(condition, code, message):
    if not condition:
        raise VerificationError(code, message)


def self_audit():
    """Refuse to run if this file has asserts, float literals or float calls."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    asserts = 0
    float_literals = 0
    float_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_literals += 1
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id == "float":
                float_calls += 1
            if isinstance(func, ast.Attribute) and func.attr == "float":
                float_calls += 1
    if asserts > 0:
        raise RuntimeError("self-audit: assert statement found")
    if float_literals > 0:
        raise RuntimeError("self-audit: float literal found")
    if float_calls > 0:
        raise RuntimeError("self-audit: float call found")


def reject_number(text):
    raise VerificationError("json", "non-integer number in certificate: " + text)


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "json", "duplicate key " + key)
        result[key] = value
    return result


def load_certificate(path):
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(
            handle,
            parse_float=reject_number,
            parse_constant=reject_number,
            object_pairs_hook=unique_keys,
        )


def g(x):
    """Li-Yang Definition 1.1, right side moved to the left."""
    first = (arb(2) * (arb(1) - arb(14) * x)).sqrt()
    second = (arb(-1) - arb(8) * x).sqrt()
    diff = first - arb(5) * second
    return (
        -(arb(8) / arb(25)) * x
        - diff * diff / arb(200)
        + arb(51) / arb(200)
        + x
    )


def g_prime(x):
    """Derivative of g: 17/25 - (1/100)(A - 5B)(20/B - 14/A)."""
    first = (arb(2) * (arb(1) - arb(14) * x)).sqrt()
    second = (arb(-1) - arb(8) * x).sqrt()
    diff = first - arb(5) * second
    diff_prime = arb(20) / second - arb(14) / first
    return arb(17) / arb(25) - diff * diff_prime / arb(100)


def check_monotone():
    """Certify g' > 0 on [-7/20, -3/10] using 20 overlapping balls.

    Cell i is [(-140+i)/400, (-139+i)/400]. Its ball has midpoint
    (-279+2i)/800 and radius 1/700, which exceeds the half-width 1/800.
    """
    for i in range(CELLS):
        left = arb(-140 + i) / arb(400)
        right = arb(-139 + i) / arb(400)
        ball = arb(arb(-279 + 2 * i) / arb(800), arb(1) / arb(700))
        require(
            ball.contains(left) and ball.contains(right),
            "monotone",
            "cell " + str(i) + " is not covered by its ball",
        )
        require(
            g_prime(ball) > 0,
            "monotone",
            "g' is not certified positive on cell " + str(i),
        )


def read_bracket(cert):
    digits = cert.get("decimal_digits")
    require(
        type(digits) is int and digits == DIGITS,
        "digits",
        "decimal_digits must be 250",
    )
    for key in ("N_lb", "N_ub"):
        value = cert.get(key)
        ok = (
            isinstance(value, str)
            and value.isascii()
            and value.isdigit()
            and len(value) == DIGITS
            and value[0] != "0"
        )
        require(ok, "format", key + " must be a 250-digit decimal string")
    n_lb = int(cert["N_lb"])
    n_ub = int(cert["N_ub"])
    require(n_ub - n_lb == 1, "width", "N_ub - N_lb must equal 1")
    require(
        cert.get("lb_str") == "0." + cert["N_lb"],
        "string_lb",
        "lb_str does not match N_lb",
    )
    require(
        cert.get("ub_str") == "0." + cert["N_ub"],
        "string_ub",
        "ub_str does not match N_ub",
    )
    return n_lb, n_ub


def verify(cert):
    require(isinstance(cert, dict), "metadata", "certificate is not an object")
    require(cert.get("constant_id") == "C_64a", "metadata", "wrong constant_id")
    require(cert.get("bound_type") == "upper", "metadata", "wrong bound_type")
    require(cert.get("quantity") == "2*theta_star", "metadata", "wrong quantity")

    n_lb, n_ub = read_bracket(cert)

    equation = cert.get("equation")
    require(isinstance(equation, dict), "equation", "equation data missing")
    for key, expected in EXPECTED_EQUATION.items():
        require(
            equation.get(key) == expected,
            "equation",
            key + " differs from Li-Yang Definition 1.1",
        )

    denominator = arb(2 * 10**DIGITS)
    x_hi = arb(-n_lb) / denominator
    x_lo = arb(-n_ub) / denominator

    require(
        x_lo > arb(-7) / arb(20) and x_hi < arb(-3) / arb(10),
        "bracket",
        "bracket is not inside (-7/20, -3/10)",
    )
    check_monotone()
    require(g(x_hi) > 0, "sign_lower", "g(-N_lb/(2*10^250)) is not positive")
    require(g(x_lo) < 0, "sign_upper", "g(-N_ub/(2*10^250)) is not negative")

    prior = cert.get("prior_printed_value")
    require(prior == PRINTED, "prior", "unexpected prior printed value")
    require(
        cert["lb_str"].startswith(prior) and cert["ub_str"].startswith(prior),
        "prior",
        "enclosure does not extend the prior printed value",
    )


def set_bracket(cert, n_lb, n_ub):
    """Write a bracket together with matching decimal strings."""
    cert["N_lb"] = str(n_lb)
    cert["N_ub"] = str(n_ub)
    cert["lb_str"] = "0." + str(n_lb)
    cert["ub_str"] = "0." + str(n_ub)


def shifted(delta_lb, delta_ub):
    def mutate(cert):
        n_lb = int(cert["N_lb"])
        n_ub = int(cert["N_ub"])
        set_bracket(cert, n_lb + delta_lb, n_ub + delta_ub)

    return mutate


def swap_bounds(cert):
    set_bracket(cert, int(cert["N_ub"]), int(cert["N_lb"]))


def halve_bounds(cert):
    half = int(cert["N_lb"]) // 2
    set_bracket(cert, half, half + 1)


def corrupt_lb_string(cert):
    cert["lb_str"] = cert["lb_str"][:-1] + "9"


def truncate_ub_string(cert):
    cert["ub_str"] = cert["ub_str"][:-1]


def corrupt_format(cert):
    cert["N_lb"] = "+" + cert["N_lb"][1:]


def remove_upper(cert):
    del cert["N_ub"]


def set_field(key, value):
    def mutate(cert):
        cert[key] = value

    return mutate


def set_equation(key, value):
    def mutate(cert):
        cert["equation"][key] = value

    return mutate


CONTROLS = [
    ("bracket shifted up by one unit", "sign_lower", shifted(1, 1)),
    ("bracket shifted down by one unit", "sign_upper", shifted(-1, -1)),
    ("mid-expansion digit raised", "sign_lower", shifted(10**125, 10**125)),
    ("mid-expansion digit lowered", "sign_upper", shifted(-(10**125), -(10**125))),
    ("upper bound loosened to width two", "width", shifted(0, 1)),
    ("bounds swapped", "width", swap_bounds),
    ("theta used in place of 2*theta", "bracket", halve_bounds),
    ("last digit of lb_str changed", "string_lb", corrupt_lb_string),
    ("ub_str truncated", "string_ub", truncate_ub_string),
    ("N_lb is not a digit string", "format", corrupt_format),
    ("N_ub missing", "format", remove_upper),
    ("decimal_digits changed", "digits", set_field("decimal_digits", 249)),
    ("constant term changed", "equation", set_equation("constant_term", [52, 200])),
    ("root multiplier changed", "equation", set_equation("second_root_multiplier", 4)),
    (
        "search interval changed",
        "equation",
        set_equation("x_interval", [[-7, 20], [-1, 10]]),
    ),
    ("bound direction reversed", "metadata", set_field("bound_type", "lower")),
    (
        "prior printed value changed",
        "prior",
        set_field("prior_printed_value", "0.6289663520"),
    ),
]


def run_controls(cert):
    seen = [cert]
    for name, expected_code, mutate in CONTROLS:
        bad = copy.deepcopy(cert)
        mutate(bad)
        if bad in seen:
            raise RuntimeError("control is not distinct: " + name)
        seen.append(bad)
        try:
            verify(bad)
        except VerificationError as error:
            if error.code != expected_code:
                raise RuntimeError(
                    "control '" + name + "' failed for the wrong reason: " + str(error)
                )
            print("  rejected [" + error.code + "] " + name)
        else:
            raise RuntimeError("control was not detected: " + name)
    if len(CONTROLS) < 12:
        raise RuntimeError("fewer than 12 negative controls")
    return len(CONTROLS)


def main():
    self_audit()
    print("self-audit: no assert, no float literal, no float call")
    try:
        cert = load_certificate(CERT_PATH)
        verify(cert)
    except VerificationError as error:
        print("FAIL: " + str(error))
        return 1
    print("g' > 0 certified on [-7/20, -3/10] in " + str(CELLS) + " cells")
    print("g(-N_ub/(2*10^250)) < 0 < g(-N_lb/(2*10^250)) certified")
    print("negative controls:")
    count = run_controls(cert)
    print("PASS: 2*theta* lies in (N_lb/10^250, N_ub/10^250); "
          + str(count) + " planted errors rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
