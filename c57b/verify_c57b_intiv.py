#!/usr/bin/env python3
"""Verifier 2 for the C_57b certificate (Landau's constant, upper bound).

Method: outward-rounded integer intervals scaled by 2^1400, applied to
    L_Rad = 2^(1/3) * AGM(1, (sqrt(6)+sqrt(2))/4) / 3^(3/4).
No Gamma function is evaluated. The identity is proved in PROOF.md.

Run: python3 -B -O -I -S verify_c57b_intiv.py
Requires: Python 3 standard library only.
"""

import ast
import json
import os
import sys

P = 1400
ONE = 1 << P
AGM_STEPS = 14
TEN250 = 10 ** 250
ALLOWED_IMPORTS = ("ast", "json", "os", "sys")

SPEC = (
    ("certificate", "c57b_250d"),
    ("schema_version", 1),
    ("constant", "C_57b"),
    ("bound_type", "upper"),
    ("claim", "C_57b <= L_Rad and N_lb/10^250 < L_Rad < N_ub/10^250"),
    ("closed_form", "Gamma(1/3)*Gamma(5/6)/Gamma(1/6)"),
    ("agm_form", "2^(1/3)*AGM(1,(sqrt(6)+sqrt(2))/4)/3^(3/4)"),
    ("decimal_digits", 250),
)

FREE_FIELDS = (
    "name", "N_lb", "N_ub", "lb_str", "ub_str", "previous_bound",
    "source", "author", "orcid", "ai_assistance", "license",
)


class VerificationError(Exception):
    def __init__(self, code, message):
        Exception.__init__(self, code + ": " + message)
        self.code = code


def require(condition, code, message):
    if not condition:
        raise VerificationError(code, message)


# ---------------------------------------------------------------- self-audit

def audit_source():
    with open(os.path.abspath(__file__), "rb") as stream:
        nodes = list(ast.walk(ast.parse(stream.read())))
    problems = []
    if sum(1 for x in nodes if isinstance(x, ast.Assert)) != 0:
        problems.append("assert statement")
    if sum(1 for x in nodes if isinstance(x, ast.Div)) != 0:
        problems.append("true division")
    for x in nodes:
        if isinstance(x, ast.Constant) and isinstance(x.value, (float, complex)):
            problems.append("float literal")
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name):
            if x.func.id == "float":
                problems.append("float call")
        if isinstance(x, ast.ImportFrom):
            problems.append("from-import")
        if isinstance(x, ast.Import):
            for alias in x.names:
                if alias.name not in ALLOWED_IMPORTS:
                    problems.append("import of " + alias.name)
    if problems:
        raise RuntimeError("AST self-audit failed: " + ", ".join(problems))


# ------------------------------------------------------ exact integer roots

def floor_sqrt(n):
    """Largest r with r^2 <= n, by Newton descent from above, then checked."""
    require(n >= 0, "root", "negative radicand")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        s = (r + n // r) >> 1
        if s >= r:
            break
        r = s
    require(r * r <= n < (r + 1) * (r + 1), "root", "square root bracket failed")
    return r


def ceil_sqrt(n):
    r = floor_sqrt(n)
    return r if r * r == n else r + 1


def floor_cbrt(n):
    """Largest r with r^3 <= n, by Newton descent from above, then checked."""
    require(n >= 0, "root", "negative radicand")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 2) // 3)
    while True:
        s = (2 * r + n // (r * r)) // 3
        if s >= r:
            break
        r = s
    require(r ** 3 <= n < (r + 1) ** 3, "root", "cube root bracket failed")
    return r


def ceil_div(num, den):
    return -((-num) // den)


# --------------------------------------- intervals (lo, hi) scaled by 2^1400

def sqrt_interval(m):
    n = m << (2 * P)
    return floor_sqrt(n), ceil_sqrt(n)


def cbrt_interval(m):
    r = floor_cbrt(m << (3 * P))
    return r, r + 1


def fourth_root_interval(m):
    lo, hi = sqrt_interval(m)
    return floor_sqrt(lo << P), ceil_sqrt(hi << P)


def agm_interval(k_lo, k_hi, steps):
    """Enclose AGM(1, k) for k in [k_lo, k_hi] scaled, with 0 < k <= 1.

    Exact iterates satisfy b_j <= AGM <= a_j, so [b_lo, a_hi] encloses it.
    """
    require(0 < k_lo <= k_hi <= ONE, "agm-domain", "starting value outside (0, 1]")
    a_lo = a_hi = ONE
    b_lo, b_hi = k_lo, k_hi
    for _ in range(steps):
        next_a_lo = (a_lo + b_lo) >> 1
        next_a_hi = (a_hi + b_hi + 1) >> 1
        next_b_lo = floor_sqrt(a_lo * b_lo)
        next_b_hi = ceil_sqrt(a_hi * b_hi)
        a_lo, a_hi, b_lo, b_hi = next_a_lo, next_a_hi, next_b_lo, next_b_hi
    require(b_lo <= a_hi, "agm-domain", "inverted AGM interval")
    return b_lo, a_hi


def landau_interval(rad_a=6, rad_b=2, cube_rad=2, quart_rad=27, steps=AGM_STEPS):
    """Enclose cube_rad^(1/3)*AGM(1,(sqrt(rad_a)+sqrt(rad_b))/4)/quart_rad^(1/4)."""
    u_lo, u_hi = sqrt_interval(rad_a)
    v_lo, v_hi = sqrt_interval(rad_b)
    k_lo = (u_lo + v_lo) >> 2
    k_hi = ceil_div(u_hi + v_hi, 4)
    m_lo, m_hi = agm_interval(k_lo, k_hi, steps)
    c_lo, c_hi = cbrt_interval(cube_rad)
    t_lo, t_hi = fourth_root_interval(quart_rad)
    return (c_lo * m_lo) // t_hi, ceil_div(c_hi * m_hi, t_lo)


def certify_window(interval, n_lb, n_ub):
    lo, hi = interval
    require(lo <= hi, "enclosure", "inverted interval")
    require(n_lb * ONE < lo * TEN250, "enclosure", "N_lb/10^250 < L_lo fails")
    require(hi * TEN250 < n_ub * ONE, "enclosure", "L_hi < N_ub/10^250 fails")


# -------------------------------------------------------------- certificate

def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "layout", "duplicate key " + key)
        out[key] = value
    return out


def no_reals(text):
    raise VerificationError("layout", "non-integer number " + text)


def read_certificate():
    folder = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(folder, "cert_c57b_250d.json"), "rb") as stream:
        text = stream.read().decode("utf-8")
    return json.loads(
        text,
        object_pairs_hook=no_duplicates,
        parse_float=no_reals,
        parse_constant=no_reals,
    )


def numerator(value, field):
    require(type(value) is str, "numeral", field + " must be a string")
    require(len(value) == 250, "numeral", field + " must have 250 digits")
    total = 0
    for ch in value:
        d = "0123456789".find(ch)
        require(d >= 0, "numeral", field + " has a non-digit")
        total = 10 * total + d
    require(total >= 10 ** 249, "numeral", field + " has a leading zero")
    return total


def verify(cert):
    require(type(cert) is dict, "layout", "top level must be an object")
    names = sorted([key for key, _ in SPEC] + list(FREE_FIELDS))
    require(sorted(cert) == names, "layout", "field names differ from the spec")
    for key, want in SPEC:
        same = type(cert[key]) is type(want) and cert[key] == want
        require(same, "spec", "field " + key + " differs from the spec")
    old = cert["previous_bound"]
    require(type(old) is dict and sorted(old) == ["den", "num"],
            "spec", "previous_bound is malformed")
    require(type(old["num"]) is int and type(old["den"]) is int,
            "spec", "previous_bound must hold integers")
    require(old["num"] == 5433 and old["den"] == 10000,
            "spec", "previous_bound must be 5433 over 10000")

    n_lb = numerator(cert["N_lb"], "N_lb")
    n_ub = numerator(cert["N_ub"], "N_ub")
    require(n_ub == n_lb + 1, "gap", "N_ub must equal N_lb + 1")
    require(cert["lb_str"] == "0." + cert["N_lb"], "string", "lb_str mismatch")
    require(cert["ub_str"] == "0." + cert["N_ub"], "string", "ub_str mismatch")
    require(n_ub * old["den"] < old["num"] * TEN250,
            "sharper", "N_ub/10^250 < 5433/10000 fails")

    certify_window(landau_interval(), n_lb, n_ub)
    return n_lb, n_ub


# -------------------------------------------------------- negative controls

def altered(cert, **changes):
    clone = dict(cert)
    clone.update(changes)
    return clone


def rewindowed(cert, low, high):
    s_low, s_high = str(low), str(high)
    return altered(cert, N_lb=s_low, N_ub=s_high,
                   lb_str="0." + s_low, ub_str="0." + s_high)


def without(cert, field):
    return {key: value for key, value in cert.items() if key != field}


def negative_controls(cert, n_lb, n_ub):
    edge = 5433 * 10 ** 246
    bad_certs = (
        ("window moved up one unit", "enclosure", rewindowed(cert, n_lb + 1, n_ub + 1)),
        ("window moved down one unit", "enclosure", rewindowed(cert, n_lb - 1, n_ub - 1)),
        ("error planted near digit 125", "enclosure",
         rewindowed(cert, n_lb + 10 ** 125, n_ub + 10 ** 125)),
        ("error planted near digit 10", "enclosure",
         rewindowed(cert, n_lb - 10 ** 240, n_ub - 10 ** 240)),
        ("bounds swapped", "gap", rewindowed(cert, n_ub, n_lb)),
        ("window too wide", "gap", rewindowed(cert, n_lb, n_ub + 5)),
        ("lb_str replaced by ub_str", "string", altered(cert, lb_str=cert["ub_str"])),
        ("ub_str truncated", "string", altered(cert, ub_str=cert["ub_str"][:-1])),
        ("no gain over 0.5433", "sharper", rewindowed(cert, edge - 1, edge)),
        ("N_ub has 251 digits", "numeral", altered(cert, N_ub=cert["N_ub"] + "0")),
        ("N_lb has a sign", "numeral", altered(cert, N_lb="-" + cert["N_lb"][1:])),
        ("N_ub is null", "numeral", altered(cert, N_ub=None)),
        ("wrong constant id", "spec", altered(cert, constant="C_57a")),
        ("wrong AGM form", "spec",
         altered(cert, agm_form="2^(1/3)*AGM(1,(sqrt(6)-sqrt(2))/4)/3^(3/4)")),
        ("boolean schema version", "spec", altered(cert, schema_version=True)),
        ("previous bound changed", "spec",
         altered(cert, previous_bound={"num": 5434, "den": 10000})),
        ("field removed", "layout", without(cert, "N_ub")),
        ("field added", "layout", altered(cert, extra=0)),
    )
    bad_formulas = (
        ("wrong modulus radicand", {"rad_a": 5}),
        ("wrong cube root radicand", {"cube_rad": 3}),
        ("wrong fourth root radicand", {"quart_rad": 28}),
        ("AGM stopped after 4 steps", {"steps": 4}),
    )

    tally = 0
    for title, code, bad in bad_certs:
        must_reject(title, code, verify, (bad,))
        tally += 1
    for title, options in bad_formulas:
        must_reject(title, "enclosure", certify_window,
                    (landau_interval(**options), n_lb, n_ub))
        tally += 1
    if tally < 12:
        raise RuntimeError("fewer than 12 negative controls")
    return tally


def must_reject(title, code, function, arguments):
    seen = None
    try:
        function(*arguments)
    except VerificationError as err:
        seen = err.code
    if seen is None:
        raise RuntimeError("planted error accepted: " + title)
    if seen != code:
        raise RuntimeError("planted error '" + title + "' gave code " + seen
                           + ", expected " + code)
    print("  caught (" + code + ") " + title)


def run():
    audit_source()
    cert = read_certificate()
    n_lb, n_ub = verify(cert)
    print("PASS integer-interval enclosure of L_Rad inside the 10^-250 window")
    print("PASS strict improvement over 5433/10000")
    print("Planted errors:")
    tally = negative_controls(cert, n_lb, n_ub)
    print("PASS " + str(tally) + " planted errors caught")
    print("C_57b < " + cert["ub_str"])


if __name__ == "__main__":
    try:
        run()
    except (VerificationError, RuntimeError) as problem:
        print("FAIL " + str(problem))
        sys.exit(1)
    sys.exit(0)
