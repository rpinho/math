#!/usr/bin/env python3
"""Verifier 2 for the C_108b certificate (pure integer interval arithmetic).

A real x is enclosed by integers (lo, hi) with lo <= x * 2^1400 <= hi. Lower
ends are rounded down and upper ends are rounded up at every step.

Run: python3 -B -O -I -S verify_c108b_intiv.py
"""

import ast
import json
import os
import sys

P = 1400
ONE = 1 << P

BM_LOG2_N = 8
BM_N = 1 << BM_LOG2_N
BM_LAST = 1500
LOG2_TERMS = 500
EXP_LAST = 250
BESSEL_BITS = 1475

PLACES = 250
TEN_POWER = 10 ** PLACES

ALLOWED_IMPORTS = {"ast", "json", "os", "sys"}

FIXED_FIELDS = (
    ("schema", "c108b-250d-v1"),
    ("constant", "C_108b"),
    ("bound_type", "upper"),
    ("closed_form", "(1/2)*exp(gamma)"),
    ("source", "Granville and Lumley [GL2023], Section 3.1"),
    ("table_value_prefix", "0.8905362"),
    ("scale_exp10", PLACES),
    ("author", "Ricardo Pinho"),
    ("orcid", "0009-0006-2744-2599"),
    ("license", "CC-BY-4.0"),
)
BOUND_FIELDS = ("N_lb", "N_ub", "lb_str", "ub_str")


class VerificationError(Exception):
    """A failed check, tagged with the stage at which it failed."""

    def __init__(self, stage, detail):
        Exception.__init__(self, stage + ": " + detail)
        self.stage = stage


def audit_source():
    with open(os.path.abspath(__file__), encoding="utf-8") as src:
        nodes = list(ast.walk(ast.parse(src.read())))
    problems = []
    for node in nodes:
        if isinstance(node, ast.Assert):
            problems.append("assert statement")
        elif isinstance(node, ast.Div):
            problems.append("true division")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                problems.append("float literal")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                problems.append("float call")
        elif isinstance(node, ast.Import):
            for item in node.names:
                if item.name not in ALLOWED_IMPORTS:
                    problems.append("import of " + item.name)
        elif isinstance(node, ast.ImportFrom):
            problems.append("from-import")
    if problems:
        raise RuntimeError("source audit failed: " + ", ".join(problems))


# ---------------------------------------------------------------------------
# Integer interval arithmetic
# ---------------------------------------------------------------------------

def ceil_div(a, b):
    """Ceiling of a over b for b > 0."""
    return -((-a) // b)


def log2_interval():
    """log(2) = 2 * sum over j >= 0 of 1 over ((2j+1) * 3^(2j+1))."""
    lo = 0
    hi = 0
    power = 3
    for j in range(LOG2_TERMS):
        denominator = (2 * j + 1) * power
        lo += (2 * ONE) // denominator
        hi += ceil_div(2 * ONE, denominator)
        power *= 9
    # power is now 3^(2J+1). Later terms shrink by a factor of at least 9, so
    # the tail is below twice its first term.
    if power <= 1 << 1586:
        raise VerificationError("INTERNAL", "3^1001 > 2^1586 failed")
    hi += ceil_div(4 * ONE, (2 * LOG2_TERMS + 1) * power)
    return lo, hi


def bessel_ratio_upper(log2_hi):
    """Scaled upper bound for K_0(2n) over I_0(2n), which is < 4*exp(-4n).

    If 1477*log(2) < 1024 then exp(1024) > 2^1477, so 4*exp(-1024) < 2^(-1475).
    """
    if (BESSEL_BITS + 2) * log2_hi >= 4 * BM_N * ONE:
        raise VerificationError("INTERNAL", "Bessel ratio bound failed")
    return ceil_div(ONE, 1 << BESSEL_BITS)


def gamma_interval():
    """Brent-McMillan identity with n = 256, so log(n) = 8*log(2)."""
    if BM_LAST < 2 * BM_N:
        raise VerificationError("INTERNAL", "truncation point is too small")
    nn = BM_N * BM_N
    t_lo = t_hi = ONE
    h_lo = h_hi = 0
    i_lo = i_hi = 0
    s_lo = s_hi = 0
    for k in range(BM_LAST + 1):
        i_lo += t_lo
        i_hi += t_hi
        s_lo += (h_lo * t_lo) // ONE
        s_hi += ceil_div(h_hi * t_hi, ONE)
        m = k + 1
        t_lo = (t_lo * nn) // (m * m)
        t_hi = ceil_div(t_hi * nn, m * m)
        h_lo += ONE // m
        h_hi += ceil_div(ONE, m)
    # t and h now hold the first omitted index. From here on the terms of I_0
    # shrink by at least 4 and those of S_0 by at least 2.
    i_hi += 2 * t_hi
    s_hi += 2 * ceil_div(h_hi * t_hi, ONE)

    log2_lo, log2_hi = log2_interval()
    ratio_lo = (s_lo * ONE) // i_hi
    ratio_hi = ceil_div(s_hi * ONE, i_lo)
    g_lo = ratio_lo - BM_LOG2_N * log2_hi - bessel_ratio_upper(log2_hi)
    g_hi = ratio_hi - BM_LOG2_N * log2_lo
    if not 0 < g_lo <= g_hi < ONE:
        raise VerificationError("INTERNAL", "gamma is not enclosed in (0, 1)")
    return g_lo, g_hi


def half_exp_interval(g_lo, g_hi):
    """Half of exp(g) for 0 < g < 1, by Taylor series through k = 250."""
    t_lo = t_hi = ONE
    e_lo = e_hi = ONE
    factorial = 1
    for k in range(1, EXP_LAST + 1):
        t_lo = (t_lo * g_lo) // (k * ONE)
        t_hi = ceil_div(t_hi * g_hi, k * ONE)
        e_lo += t_lo
        e_hi += t_hi
        factorial *= k
    factorial *= EXP_LAST + 1
    # The remainder is below 3 over 251!, which is below 2^(-1600).
    if 3 << 1600 >= factorial:
        raise VerificationError("INTERNAL", "Taylor remainder bound failed")
    e_hi += ceil_div(3 * ONE, factorial)
    return e_lo >> 1, (e_hi + 1) >> 1


# ---------------------------------------------------------------------------
# Certificate checks
# ---------------------------------------------------------------------------

def refuse_token(token):
    raise VerificationError("FORMAT", "JSON number is not an integer: " + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise VerificationError("SCHEMA", "duplicate key " + key)
        result[key] = value
    return result


def read_certificate():
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "cert_c108b_250d.json")
    with open(path, encoding="utf-8") as src:
        return json.loads(
            src.read(),
            parse_float=refuse_token,
            parse_constant=refuse_token,
            object_pairs_hook=unique_object,
        )


def digits_to_int(label, text):
    if type(text) is not str:
        raise VerificationError("FORMAT", label + " is not a string")
    if len(text) != PLACES or text.strip("0123456789") != "" or text[0] == "0":
        raise VerificationError("FORMAT", label + " is not a 250-digit numeral")
    value = 0
    for char in text:
        value = 10 * value + "0123456789".index(char)
    return value


def check(cert, u_lo, u_hi):
    names = sorted([name for name, _ in FIXED_FIELDS] + list(BOUND_FIELDS))
    if type(cert) is not dict or sorted(cert) != names:
        raise VerificationError("SCHEMA", "key set is wrong")
    for name, wanted in FIXED_FIELDS:
        if type(cert[name]) is not type(wanted) or cert[name] != wanted:
            raise VerificationError("META", name + " is wrong")

    n_lb = digits_to_int("N_lb", cert["N_lb"])
    n_ub = digits_to_int("N_ub", cert["N_ub"])
    if n_ub != n_lb + 1:
        raise VerificationError("WIDTH", "interval width is not 10^(-250)")
    for number_key, string_key in (("N_lb", "lb_str"), ("N_ub", "ub_str")):
        if cert[string_key] != "0." + cert[number_key]:
            raise VerificationError("STRING", string_key + " does not match")
        if cert[string_key][:9] != cert["table_value_prefix"]:
            raise VerificationError("PREFIX", string_key + " misses table value")

    if not n_lb * ONE < u_lo * TEN_POWER:
        raise VerificationError("LOWER", "N_lb is not strictly below U_lo")
    if not u_hi * TEN_POWER < n_ub * ONE:
        raise VerificationError("UPPER", "N_ub is not strictly above U_hi")


def planted_errors(cert):
    """Yield (description, expected stage, patch); None in a patch deletes."""
    a = int(cert["N_lb"])
    b = int(cert["N_ub"])

    def bounds(x, y):
        return {
            "N_lb": str(x),
            "N_ub": str(y),
            "lb_str": "0." + str(x),
            "ub_str": "0." + str(y),
        }

    yield "last digit up by one", "LOWER", bounds(a + 1, b + 1)
    yield "last digit down by one", "UPPER", bounds(a - 1, b - 1)
    yield "digit 50 perturbed upward", "LOWER", bounds(a + 10 ** 200, b + 10 ** 200)
    yield "digit 200 perturbed downward", "UPPER", bounds(a - 10 ** 50, b - 10 ** 50)
    yield "bounds exchanged", "WIDTH", bounds(b, a)
    yield "lower bound loosened", "WIDTH", bounds(a - 1, b)
    yield "zero-width interval", "WIDTH", bounds(b, b)
    yield "ub_str equal to lb_str", "STRING", {"ub_str": cert["lb_str"]}
    yield "lb_str with an appended digit", "STRING", {"lb_str": cert["lb_str"] + "0"}
    yield "N_ub with a sign", "FORMAT", {"N_ub": "+" + cert["N_ub"][1:]}
    yield "N_lb one digit short", "FORMAT", {"N_lb": cert["N_lb"][:-1]}
    yield "N_lb of integer type", "FORMAT", {"N_lb": a}
    yield "lb_str missing", "SCHEMA", {"lb_str": None}
    yield "unexpected key", "SCHEMA", {"unexpected": "value"}
    yield "wrong constant name", "META", {"constant": "C_108a"}
    yield "wrong scale exponent", "META", {"scale_exp10": 251}
    yield "wrong closed form", "META", {"closed_form": "(1/2)*exp(-gamma)"}


def run_planted_errors(cert, u_lo, u_hi):
    total = 0
    for description, stage, patch in planted_errors(cert):
        bad = dict(cert)
        for key, value in patch.items():
            if value is None:
                del bad[key]
            else:
                bad[key] = value
        caught = None
        try:
            check(bad, u_lo, u_hi)
        except VerificationError as error:
            caught = error.stage
        if caught != stage:
            raise RuntimeError(
                "planted error '" + description + "': expected " + stage
                + ", got " + str(caught)
            )
        total += 1
        print("  caught at " + stage + ": " + description)
    return total


def main():
    audit_source()
    print("source audit: OK")
    try:
        cert = read_certificate()
        g_lo, g_hi = gamma_interval()
        u_lo, u_hi = half_exp_interval(g_lo, g_hi)
        check(cert, u_lo, u_hi)
    except VerificationError as error:
        print("FAIL " + str(error))
        return 1
    print("enclosure width is below 2^" + str((u_hi - u_lo).bit_length() - P))
    print("planted errors:")
    total = run_planted_errors(cert, u_lo, u_hi)
    print("planted errors caught: " + str(total) + "/" + str(total))
    print("PASS: N_lb/10^250 < U_lo <= (1/2)*exp(gamma) <= U_hi < N_ub/10^250")
    return 0


if __name__ == "__main__":
    sys.exit(main())
