#!/usr/bin/env python3
"""Verifier 1 for the C_108b certificate (python-flint, 1200-bit Arb balls).

Certifies N_lb/10^250 < (1/2)*exp(gamma) < N_ub/10^250 by three routes:
  A. Arb's built-in Euler constant.
  B. The Brent-McMillan Bessel identity, summed here with n = 300.
  C. Gauss's multiplication formula for the digamma function:
     gamma = -(psi(1/3) + psi(2/3) + 3*log(3))/2.

Run: python3 -O verify_c108b_arb.py
"""

import ast
import json
import os
import sys

import flint
from flint import arb

PRECISION_BITS = 1200
CERT_NAME = "cert_c108b_250d.json"
DIGITS = 250

EXPECTED_META = {
    "schema": "c108b-250d-v1",
    "constant": "C_108b",
    "bound_type": "upper",
    "closed_form": "(1/2)*exp(gamma)",
    "source": "Granville and Lumley [GL2023], Section 3.1",
    "table_value_prefix": "0.8905362",
    "scale_exp10": 250,
    "author": "Ricardo Pinho",
    "orcid": "0009-0006-2744-2599",
    "license": "CC-BY-4.0",
}
NUMERIC_KEYS = ("N_lb", "N_ub", "lb_str", "ub_str")


class VerificationError(Exception):
    """Raised when a certificate check fails; carries a short reason code."""

    def __init__(self, code, message):
        super().__init__(code + ": " + message)
        self.code = code


def require(condition, code, message):
    if not condition:
        raise VerificationError(code, message)


def self_audit():
    """Reject assert statements, float literals and float(...) calls."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError("self-audit: assert statement found")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise RuntimeError("self-audit: float literal found")
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            raise RuntimeError("self-audit: float(...) call found")


def reject_number(token):
    raise VerificationError("FORMAT", "non-integer JSON number: " + token)


def load_certificate():
    folder = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(folder, CERT_NAME), "r", encoding="utf-8") as handle:
        return json.load(
            handle, parse_float=reject_number, parse_constant=reject_number
        )


def half_exp(gamma):
    return gamma.exp() / arb(2)


def gamma_brent_mcmillan(n, last):
    """Return Arb balls (low, high) with low <= gamma <= high.

    Terms k = 0..last are summed. For k + 1 >= 2n the terms of I_0 shrink by a
    factor of at most 1/4, and those of S_0 by at most 1/2, so each tail is at
    most twice its first omitted term. Also 0 < K_0(2n)/I_0(2n) < 4*exp(-4n).
    """
    require(last >= 2 * n, "INTERNAL", "truncation point is too small")
    n_squared = arb(n * n)
    term = arb(1)
    harmonic = arb(0)
    bessel_i = arb(0)
    weighted = arb(0)
    for k in range(last + 1):
        bessel_i = bessel_i + term
        weighted = weighted + harmonic * term
        term = term * n_squared / arb((k + 1) * (k + 1))
        harmonic = harmonic + arb(1) / arb(k + 1)
    bessel_high = bessel_i + arb(2) * term
    weighted_high = weighted + arb(2) * harmonic * term
    log_n = arb(n).log()
    low = weighted / bessel_high - log_n - arb(4) * arb(-4 * n).exp()
    high = weighted_high / bessel_i - log_n
    return low, high


def gamma_digamma():
    """gamma from Gauss's multiplication formula at z = 1/3."""
    psi_one_third = (arb(1) / arb(3)).digamma()
    psi_two_thirds = (arb(2) / arb(3)).digamma()
    total = psi_one_third + psi_two_thirds + arb(3) * arb(3).log()
    return -total / arb(2)


def compute_routes():
    """Return a list of (name, low, high) enclosures of (1/2)*exp(gamma)."""
    direct = half_exp(arb.const_euler())
    bm_low, bm_high = gamma_brent_mcmillan(300, 1500)
    digamma_value = half_exp(gamma_digamma())
    routes = [
        ("A: Arb const_euler", direct, direct),
        ("B: Brent-McMillan, n = 300", half_exp(bm_low), half_exp(bm_high)),
        ("C: digamma at 1/3 and 2/3", digamma_value, digamma_value),
    ]
    tolerance = arb(1) / arb(2 ** 1000)
    for name, low, high in routes:
        require(abs(low - direct) < tolerance, "INTERNAL", name + " disagrees (low)")
        require(abs(high - direct) < tolerance, "INTERNAL", name + " disagrees (high)")
    return routes


def parse_numerator(cert, key):
    text = cert[key]
    require(type(text) is str, "FORMAT", key + " must be a string")
    require(len(text) == DIGITS, "FORMAT", key + " must have 250 digits")
    require(all(c in "0123456789" for c in text), "FORMAT", key + " has a non-digit")
    require(text[0] != "0", "FORMAT", key + " has a leading zero")
    return int(text)


def verify_certificate(cert, routes):
    require(type(cert) is dict, "SCHEMA", "certificate must be an object")
    require(
        set(cert) == set(EXPECTED_META) | set(NUMERIC_KEYS),
        "SCHEMA",
        "unexpected or missing keys",
    )
    for key, expected in EXPECTED_META.items():
        require(
            type(cert[key]) is type(expected) and cert[key] == expected,
            "META",
            "wrong value for " + key,
        )
    lower = parse_numerator(cert, "N_lb")
    upper = parse_numerator(cert, "N_ub")
    require(upper - lower == 1, "WIDTH", "N_ub - N_lb must equal 1")
    require(cert["lb_str"] == "0." + cert["N_lb"], "STRING", "lb_str mismatch")
    require(cert["ub_str"] == "0." + cert["N_ub"], "STRING", "ub_str mismatch")
    prefix = cert["table_value_prefix"]
    require(cert["lb_str"].startswith(prefix), "PREFIX", "lb_str misses table value")
    require(cert["ub_str"].startswith(prefix), "PREFIX", "ub_str misses table value")

    scale = arb(10 ** DIGITS)
    lower_ball = arb(lower) / scale
    upper_ball = arb(upper) / scale
    for name, low, high in routes:
        require(lower_ball < low, "LOWER", "lower bound not certified by route " + name)
        require(high < upper_ball, "UPPER", "upper bound not certified by route " + name)


def with_bounds(cert, lower, upper):
    """Copy of cert with new numerators and matching decimal strings."""
    changed = dict(cert)
    changed["N_lb"] = str(lower)
    changed["N_ub"] = str(upper)
    changed["lb_str"] = "0." + str(lower)
    changed["ub_str"] = "0." + str(upper)
    return changed


def with_value(cert, key, value):
    changed = dict(cert)
    changed[key] = value
    return changed


def without_key(cert, key):
    changed = dict(cert)
    del changed[key]
    return changed


def negative_controls(cert, routes):
    low = int(cert["N_lb"])
    high = int(cert["N_ub"])
    jump = 10 ** 125
    controls = [
        ("interval shifted up by one unit", "LOWER", with_bounds(cert, low + 1, high + 1)),
        ("interval shifted down by one unit", "UPPER", with_bounds(cert, low - 1, high - 1)),
        ("interval shifted up by 10^125 units", "LOWER", with_bounds(cert, low + jump, high + jump)),
        ("interval shifted down by 10^125 units", "UPPER", with_bounds(cert, low - jump, high - jump)),
        ("bounds swapped", "WIDTH", with_bounds(cert, high, low)),
        ("upper bound widened", "WIDTH", with_bounds(cert, low, high + 1)),
        ("interval collapsed to a point", "WIDTH", with_bounds(cert, low, low)),
        ("lb_str replaced by ub_str", "STRING", with_value(cert, "lb_str", cert["ub_str"])),
        ("ub_str truncated", "STRING", with_value(cert, "ub_str", cert["ub_str"][:-1])),
        ("N_lb given a leading zero", "FORMAT", with_value(cert, "N_lb", "0" + cert["N_lb"])),
        ("N_ub stored as a JSON integer", "FORMAT", with_value(cert, "N_ub", high)),
        ("N_ub removed", "SCHEMA", without_key(cert, "N_ub")),
        ("unknown key added", "SCHEMA", with_value(cert, "note", "extra")),
        ("scale exponent changed", "META", with_value(cert, "scale_exp10", 249)),
        ("factor 1/2 dropped from closed form", "META", with_value(cert, "closed_form", "exp(gamma)")),
        ("bound direction flipped", "META", with_value(cert, "bound_type", "lower")),
    ]
    for name, expected_code, bad_cert in controls:
        try:
            verify_certificate(bad_cert, routes)
        except VerificationError as error:
            if error.code != expected_code:
                raise RuntimeError(
                    "control '" + name + "' failed for the wrong reason: " + str(error)
                )
            print("  rejected [" + expected_code + "] " + name)
        else:
            raise RuntimeError("control '" + name + "' was accepted")
    return len(controls)


def main():
    self_audit()
    print("self-audit: OK")
    flint.ctx.prec = PRECISION_BITS
    try:
        cert = load_certificate()
        routes = compute_routes()
        verify_certificate(cert, routes)
    except VerificationError as error:
        print("FAIL " + str(error))
        return 1
    for name, _, _ in routes:
        print("certified by route " + name)
    print("negative controls:")
    count = negative_controls(cert, routes)
    print("negative controls rejected: " + str(count) + "/" + str(count))
    print("PASS: N_lb/10^250 < (1/2)*exp(gamma) < N_ub/10^250")
    return 0


if __name__ == "__main__":
    sys.exit(main())
