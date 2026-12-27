#!/usr/bin/env python3
"""Verifier 1 for the C_57b certificate (Landau's constant, upper bound).

Method: direct evaluation of Gamma(1/3)*Gamma(5/6)/Gamma(1/6) in 1200-bit Arb
ball arithmetic, cross-checked against the AGM closed form in Arb.

Run: python3 -O verify_c57b_arb.py
Requires: python-flint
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
CERT_NAME = "cert_c57b_250d.json"
MIN_CONTROLS = 12

PINNED = {
    "certificate": "c57b_250d",
    "schema_version": 1,
    "constant": "C_57b",
    "bound_type": "upper",
    "claim": "C_57b <= L_Rad and N_lb/10^250 < L_Rad < N_ub/10^250",
    "closed_form": "Gamma(1/3)*Gamma(5/6)/Gamma(1/6)",
    "agm_form": "2^(1/3)*AGM(1,(sqrt(6)+sqrt(2))/4)/3^(3/4)",
    "decimal_digits": DIGITS,
    "previous_bound": {"num": 5433, "den": 10000},
}

UNPINNED_KEYS = {
    "name", "N_lb", "N_ub", "lb_str", "ub_str", "source",
    "author", "orcid", "ai_assistance", "license",
}

REQUIRED_KEYS = set(PINNED) | UNPINNED_KEYS


class VerificationError(Exception):
    """Raised when a certificate check fails. The stage names the check."""

    def __init__(self, stage, detail):
        super().__init__(stage + ": " + detail)
        self.stage = stage


def self_audit():
    """Refuse to run if this file has asserts, float literals or float calls."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    n_assert = 0
    n_literal = 0
    n_call = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                n_literal += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_call += 1
    if n_assert or n_literal or n_call:
        raise RuntimeError(
            "AST self-audit failed: asserts=%d float_literals=%d float_calls=%d"
            % (n_assert, n_literal, n_call)
        )


def reject_json_float(text):
    raise VerificationError("schema", "non-integer JSON number " + text)


def load_certificate():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, CERT_NAME)
    with open(path, "r", encoding="utf-8") as handle:
        return json.load(
            handle,
            parse_float=reject_json_float,
            parse_constant=reject_json_float,
        )


def parse_digits(cert, key):
    text = cert[key]
    if type(text) is not str:
        raise VerificationError("digits", key + " is not a string")
    if len(text) != DIGITS:
        raise VerificationError("digits", key + " does not have 250 digits")
    if any(ch not in "0123456789" for ch in text) or text[0] == "0":
        raise VerificationError("digits", key + " is not a plain decimal integer")
    return int(text)


def rational(num, den):
    return arb(num) / arb(den)


def gamma_quotient(p, q, r):
    """Gamma(p)*Gamma(q)/Gamma(r) for rationals given as (num, den) pairs."""
    top = rational(*p).gamma() * rational(*q).gamma()
    return top / rational(*r).gamma()


def agm_closed_form(rad_a, rad_b):
    """2^(1/3) * AGM(1, (sqrt(rad_a)+sqrt(rad_b))/4) / 3^(3/4)."""
    k_prime = (arb(rad_a).sqrt() + arb(rad_b).sqrt()) / arb(4)
    mean = k_prime.agm(arb(1))
    cube_root = arb(2) ** rational(1, 3)
    return cube_root * mean / arb(27).sqrt().sqrt()


def check_window(value, lower, upper, tag):
    """Arb comparisons are True only when they hold for the entire balls."""
    if not (lower < value):
        raise VerificationError(tag + "-lower", "N_lb/10^250 < value not certified")
    if not (value < upper):
        raise VerificationError(tag + "-upper", "value < N_ub/10^250 not certified")


def window_of(n_lb, n_ub):
    scale = 10 ** DIGITS
    return rational(n_lb, scale), rational(n_ub, scale)


def verify_certificate(cert):
    if type(cert) is not dict:
        raise VerificationError("schema", "certificate is not an object")
    if set(cert) != REQUIRED_KEYS:
        raise VerificationError("schema", "unexpected or missing keys")
    for key, want in PINNED.items():
        if type(cert[key]) is not type(want) or cert[key] != want:
            raise VerificationError("pinned", "field " + key + " differs from the spec")

    n_lb = parse_digits(cert, "N_lb")
    n_ub = parse_digits(cert, "N_ub")
    if n_ub - n_lb != 1:
        raise VerificationError("width", "N_ub - N_lb is not 1")
    if cert["lb_str"] != "0." + cert["N_lb"]:
        raise VerificationError("decimal", "lb_str does not match N_lb")
    if cert["ub_str"] != "0." + cert["N_ub"]:
        raise VerificationError("decimal", "ub_str does not match N_ub")

    lower, upper = window_of(n_lb, n_ub)
    previous = cert["previous_bound"]
    if not (upper < rational(previous["num"], previous["den"])):
        raise VerificationError("improvement", "N_ub/10^250 < 5433/10000 not certified")

    by_gamma = gamma_quotient((1, 3), (5, 6), (1, 6))
    check_window(by_gamma, lower, upper, "gamma")

    by_agm = agm_closed_form(6, 2)
    check_window(by_agm, lower, upper, "agm")

    if not by_gamma.overlaps(by_agm):
        raise VerificationError("identity", "Gamma and AGM balls are disjoint")
    if not (abs(by_gamma - by_agm) < rational(1, 10 ** 300)):
        raise VerificationError("identity", "Gamma and AGM values differ by 10^-300 or more")
    return n_lb, n_ub


def set_window(cert, n_lb, n_ub):
    """Write a self-consistent window, so that only later checks can object."""
    cert["N_lb"] = str(n_lb)
    cert["N_ub"] = str(n_ub)
    cert["lb_str"] = "0." + cert["N_lb"]
    cert["ub_str"] = "0." + cert["N_ub"]


def bump_last_digit(text):
    return text[:-1] + str((int(text[-1]) + 1) % 10)


def certificate_controls(n):
    """List of (label, expected stage, in-place mutation)."""
    near = 5433 * 10 ** (DIGITS - 4)
    return [
        ("window shifted up by one unit", "gamma-lower",
         lambda c: set_window(c, n + 1, n + 2)),
        ("window shifted down by one unit", "gamma-upper",
         lambda c: set_window(c, n - 1, n)),
        ("digit 100 raised", "gamma-lower",
         lambda c: set_window(c, n + 10 ** 150, n + 10 ** 150 + 1)),
        ("digit 50 lowered", "gamma-upper",
         lambda c: set_window(c, n - 10 ** 200, n - 10 ** 200 + 1)),
        ("window two units wide", "width",
         lambda c: set_window(c, n, n + 2)),
        ("empty window", "width",
         lambda c: set_window(c, n, n)),
        ("lb_str last digit altered", "decimal",
         lambda c: c.update(lb_str=bump_last_digit(c["lb_str"]))),
        ("ub_str last digit altered", "decimal",
         lambda c: c.update(ub_str=bump_last_digit(c["ub_str"]))),
        ("upper bound equal to 0.5433", "improvement",
         lambda c: set_window(c, near - 1, near)),
        ("N_lb truncated", "digits",
         lambda c: c.update(N_lb=c["N_lb"][:-1])),
        ("N_ub with a letter", "digits",
         lambda c: c.update(N_ub=c["N_ub"][:-1] + "x")),
        ("N_lb stored as an integer", "digits",
         lambda c: c.update(N_lb=n)),
        ("bound_type flipped", "pinned",
         lambda c: c.update(bound_type="lower")),
        ("closed form altered", "pinned",
         lambda c: c.update(closed_form="Gamma(1/3)*Gamma(5/6)/Gamma(1/4)")),
        ("decimal_digits altered", "pinned",
         lambda c: c.update(decimal_digits=249)),
        ("previous bound altered", "pinned",
         lambda c: c["previous_bound"].update(num=5432)),
        ("missing key", "schema",
         lambda c: c.pop("ub_str")),
        ("extra key", "schema",
         lambda c: c.update(note="unexpected")),
    ]


def expect_rejection(label, stage, action):
    try:
        action()
    except VerificationError as err:
        if err.stage != stage:
            raise RuntimeError(
                "control '%s' failed at stage %s, expected %s"
                % (label, err.stage, stage)
            )
        print("  rejected [%s] %s" % (stage, label))
        return
    raise RuntimeError("control '%s' was accepted" % label)


def run_controls(cert, n_lb, n_ub):
    count = 0
    for label, stage, mutate in certificate_controls(n_lb):
        bad = copy.deepcopy(cert)
        mutate(bad)
        expect_rejection(label, stage, lambda: verify_certificate(bad))
        count += 1

    lower, upper = window_of(n_lb, n_ub)
    expect_rejection(
        "wrong Gamma denominator argument 1/5", "gamma-upper",
        lambda: check_window(
            gamma_quotient((1, 3), (5, 6), (1, 5)), lower, upper, "gamma"),
    )
    expect_rejection(
        "wrong AGM radicands (5, 2)", "agm-lower",
        lambda: check_window(agm_closed_form(5, 2), lower, upper, "agm"),
    )
    count += 2
    if count < MIN_CONTROLS:
        raise RuntimeError("too few negative controls")
    return count


def main():
    self_audit()
    flint.ctx.prec = PREC_BITS
    cert = load_certificate()
    n_lb, n_ub = verify_certificate(cert)
    print("PASS certificate: N_lb/10^250 < Gamma(1/3)*Gamma(5/6)/Gamma(1/6) < N_ub/10^250")
    print("PASS AGM cross-check and strict improvement over 5433/10000")
    print("Negative controls:")
    count = run_controls(cert, n_lb, n_ub)
    print("PASS all %d negative controls rejected" % count)
    print("C_57b < " + cert["ub_str"])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (VerificationError, RuntimeError) as failure:
        print("FAIL " + str(failure))
        sys.exit(1)
