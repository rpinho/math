#!/usr/bin/env python3
"""Verifier 2 for C_64a: exact integer algebra, standard library only.

Run with:  python3 -B -O -I -S verify_c64a_intiv.py

Method: put x = -t in the Li-Yang equation and clear denominators. With
A = 2 + 28t, B = 8t - 1 and Q = A*B the equation becomes
10*sqrt(Q) = W(t), where W is linear. Both sides are positive on the
interval, so squaring is an equivalence and gives an integer quadratic.
Its root is isolated by endpoint signs, matched to the closed form, and
enclosed by comparing squares of integers. No numerical root is computed.
"""

import ast
import json
import os
import sys

NUMERALS = "0123456789"
PLACES = 250
ALLOWED_IMPORTS = ("ast", "json", "os", "sys")

# Li-Yang Definition 1.1, in the field order used by equation_data().
LI_YANG = (
    (-8, 25),
    (-1, 200),
    (51, 200),
    (2, -28),
    (-1, -8),
    5,
    (-7, 20),
    (-3, 10),
)


class VerificationError(Exception):
    """Certificate rejected. The first argument is the failing stage."""


def fail(stage, detail):
    raise VerificationError(stage, detail)


# ---------------------------------------------------------------- self-audit

def audit_source():
    with open(os.path.abspath(__file__), "rb") as stream:
        tree = ast.parse(stream.read())
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            problems.append("assert statement")
        elif isinstance(node, ast.Div):
            problems.append("true division")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                problems.append("inexact literal")
        elif isinstance(node, ast.Name):
            if node.id == "float":
                problems.append("use of the inexact type")
        elif isinstance(node, ast.ImportFrom):
            problems.append("from-import")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    problems.append("import of " + alias.name)
    if problems:
        raise RuntimeError("self-audit failed: " + ", ".join(problems))


# ------------------------------------------------------- integer utilities

def power_of_ten(count):
    value = 1
    for _ in range(count):
        value *= 10
    return value


def divide_exactly(a, b):
    if b == 0:
        fail("schema", "zero denominator")
    q = a // b
    if q * b != a:
        fail("schema", "denominators do not clear")
    return q


def common_divisor(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a - (a // b) * b
    return a


def digits_to_int(text, label):
    if type(text) is not str or len(text) != PLACES:
        fail("digits_format", label + " must have 250 digits")
    value = 0
    for ch in text:
        d = NUMERALS.find(ch)
        if d < 0:
            fail("digits_format", label + " contains a non-digit")
        value = 10 * value + d
    return value


def int_to_decimal(n):
    """Write n*10^-250 as a decimal string, for 0 <= n < 10^250."""
    out = []
    for _ in range(PLACES):
        q = n // 10
        out.append(NUMERALS[n - 10 * q])
        n = q
    if n != 0:
        fail("string", "value is not below one")
    return "0." + "".join(reversed(out))


# Polynomials are integer lists with the constant term first.

def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_combine(u, p, v, q):
    size = max(len(p), len(q))
    p = list(p) + [0] * (size - len(p))
    q = list(q) + [0] * (size - len(q))
    return [u * a + v * b for a, b in zip(p, q)]


def poly_at(p, point):
    """Return den^deg(p) * p(num over den), which has the sign of p there."""
    num, den = point
    total = 0
    weight = 1
    for c in reversed(p):
        total = total * num + c * weight
        weight *= den
    return total


# ------------------------------------------------------- certificate access

def parse_certificate(text):
    def no_inexact(token):
        fail("schema", "inexact number " + token)

    def no_repeats(pairs):
        table = dict(pairs)
        if len(table) != len(pairs):
            fail("schema", "repeated key")
        return table

    return json.loads(
        text,
        parse_float=no_inexact,
        parse_constant=no_inexact,
        object_pairs_hook=no_repeats,
    )


def an_int(value):
    if type(value) is not int:
        fail("schema", "expected an integer")
    return value


def int_tuple(value, size):
    if type(value) is not list or len(value) != size:
        fail("schema", "expected a list of " + str(size) + " integers")
    return tuple(an_int(v) for v in value)


def sub_object(cert, key):
    value = cert.get(key)
    if type(value) is not dict:
        fail("schema", key + " is missing")
    return value


def equation_data(cert):
    eq = sub_object(cert, "equation")
    span = eq.get("x_interval")
    if type(span) is not list or len(span) != 2:
        fail("schema", "x_interval is malformed")
    return (
        int_tuple(eq.get("linear_coefficient"), 2),
        int_tuple(eq.get("square_coefficient"), 2),
        int_tuple(eq.get("constant_term"), 2),
        int_tuple(eq.get("first_radicand"), 2),
        int_tuple(eq.get("second_radicand"), 2),
        an_int(eq.get("second_root_multiplier")),
        int_tuple(span[0], 2),
        int_tuple(span[1], 2),
    )


# --------------------------------------------------------------- the proof

def reduce_equation(data):
    """Clear denominators at x = -t and square once.

    Returns (A, B, W, P): the equation is 2m*sqrt(A*B) = W, and P is the
    primitive part of W^2 - (2m)^2*A*B.
    """
    linear, square, constant, rad_a, rad_b, m, _, _ = data
    if square[0] != -1 or square[1] <= 0 or m <= 0:
        fail("schema", "unsupported equation shape")
    scale = square[1]

    # scale*(linear*x + constant + x), rewritten in t = -x.
    slope_x = divide_exactly(linear[0] * scale, linear[1]) + scale
    line = [divide_exactly(constant[0] * scale, constant[1]), -slope_x]

    a = [rad_a[0], -rad_a[1]]
    b = [rad_b[0], -rad_b[1]]

    # (sqrt(a) - m*sqrt(b))^2 = a + m^2*b - 2m*sqrt(a*b)
    w = poly_combine(1, poly_combine(1, a, m * m, b), -1, line)
    squared = poly_combine(1, poly_mul(w, w), -4 * m * m, poly_mul(a, b))

    content = 0
    for c in squared:
        content = common_divisor(content, c)
    if content == 0:
        fail("quadratic", "equation is degenerate")
    primitive = [divide_exactly(c, content) for c in squared]
    return a, b, w, primitive


def check_certificate(cert):
    if type(cert) is not dict:
        fail("schema", "certificate is not an object")
    if (cert.get("constant_id"), cert.get("bound_type"), cert.get("quantity")) != (
        "C_64a", "upper", "2*theta_star"
    ):
        fail("metadata", "certificate describes a different claim")

    # Bracket and its decimal forms.
    if an_int(cert.get("decimal_digits")) != PLACES:
        fail("scale", "decimal_digits must be 250")
    low = digits_to_int(cert.get("N_lb"), "N_lb")
    high = digits_to_int(cert.get("N_ub"), "N_ub")
    if high != low + 1:
        fail("width", "bracket must have width one unit")
    if int_to_decimal(low) != cert.get("lb_str"):
        fail("string", "lb_str is inconsistent")
    if int_to_decimal(high) != cert.get("ub_str"):
        fail("string", "ub_str is inconsistent")

    # Step 1: derive the quadratic from the defining equation.
    data = equation_data(cert)
    a, b, w, derived = reduce_equation(data)
    qa, qb, qc = int_tuple(cert.get("quadratic_in_theta"), 3)
    if derived != [qc, qb, qa] or qa <= 0:
        fail("quadratic", "derived quadratic differs from the certificate")

    # Step 2: squaring is reversible, since A, B and W are positive.
    # They are linear, so positivity at both endpoints is enough.
    x_left, x_right = data[6], data[7]
    if x_left[1] <= 0 or x_right[1] <= 0:
        fail("schema", "interval denominators must be positive")
    t_lo = (-x_right[0], x_right[1])
    t_hi = (-x_left[0], x_left[1])
    if t_lo[0] * t_hi[1] >= t_hi[0] * t_lo[1]:
        fail("branch", "interval is empty")
    for poly in (a, b, w):
        if poly_at(poly, t_lo) <= 0 or poly_at(poly, t_hi) <= 0:
            fail("branch", "sign condition fails on the interval")

    # Step 3: P(t_lo) < 0 < P(t_hi) with positive leading coefficient, so
    # the larger root, and only that root, lies in the interval.
    if poly_at(derived, t_lo) >= 0 or poly_at(derived, t_hi) <= 0:
        fail("isolation", "larger root is not isolated by the interval")

    # Step 4: discriminant.
    disc = qb * qb - 4 * qa * qc
    if disc != an_int(cert.get("discriminant")) or disc != 100 * 100 * 1717:
        fail("discriminant", "discriminant mismatch")

    # Step 5: 2t = (-qb + sqrt(disc)) over qa equals (r + c*sqrt(d)) over e.
    form = sub_object(cert, "closed_form_two_theta")
    r = an_int(form.get("rational"))
    c = an_int(form.get("sqrt_coefficient"))
    d = an_int(form.get("radicand"))
    e = an_int(form.get("denominator"))
    if c <= 0 or d <= 0 or e <= 0:
        fail("closed_form", "closed form must describe the larger root")
    if r * qa != -qb * e:
        fail("closed_form", "rational part mismatch")
    if c * c * d * qa * qa != disc * e * e:
        fail("closed_form", "irrational part mismatch")

    # Step 6: enclosure by comparing squares.
    unit = power_of_ten(PLACES)
    left = e * low - r * unit
    right = e * high - r * unit
    target = c * c * d * unit * unit
    if left <= 0:
        fail("lower_sign", "e*N_lb does not exceed r*10^250")
    if left * left >= target:
        fail("lower_bound", "N_lb is not strictly below the root")
    if target >= right * right:
        fail("upper_bound", "N_ub is not strictly above the root")

    # Step 7: the bracket lies strictly inside twice the search interval.
    if low * t_lo[1] <= 2 * t_lo[0] * unit or high * t_hi[1] >= 2 * t_hi[0] * unit:
        fail("containment", "bracket leaves the search interval")

    # Step 8: the data must be exactly Li-Yang Definition 1.1.
    if data != LI_YANG:
        fail("definition", "equation is not Li-Yang Definition 1.1")


# ------------------------------------------------------- negative controls

def write_bracket(cert, low, high):
    cert["N_lb"], cert["N_ub"] = str(low), str(high)
    cert["lb_str"], cert["ub_str"] = int_to_decimal(low), int_to_decimal(high)


def plant(cert, which):
    """Plant one error and return (description, stage that must reject it)."""
    low = digits_to_int(cert["N_lb"], "N_lb")
    eq = cert["equation"]
    form = cert["closed_form_two_theta"]
    if which == 0:
        write_bracket(cert, low + 1, low + 2)
        return "bracket one unit too high", "lower_bound"
    if which == 1:
        write_bracket(cert, low - 1, low)
        return "bracket one unit too low", "upper_bound"
    if which == 2:
        write_bracket(cert, low // 2, low // 2 + 1)
        return "theta in place of 2*theta", "lower_sign"
    if which == 3:
        write_bracket(cert, low, low + 2)
        return "bracket of width two", "width"
    if which == 4:
        cert["lb_str"] = cert["lb_str"][:-1] + "7"
        return "wrong last digit in lb_str", "string"
    if which == 5:
        cert["N_lb"] = "x" + cert["N_lb"][1:]
        return "non-digit in N_lb", "digits_format"
    if which == 6:
        cert["decimal_digits"] = 251
        return "wrong decimal scale", "scale"
    if which == 7:
        eq["constant_term"] = [52, 200]
        return "constant 52/200 in the equation", "quadratic"
    if which == 8:
        eq["second_root_multiplier"] = 4
        return "root multiplier 4 in the equation", "quadratic"
    if which == 9:
        eq["first_radicand"] = [2, -26]
        return "wrong first radicand", "quadratic"
    if which == 10:
        cert["quadratic_in_theta"] = [27524, -13168, 1418]
        return "wrong quadratic coefficient", "quadratic"
    if which == 11:
        cert["discriminant"] = 17170001
        return "wrong discriminant", "discriminant"
    if which == 12:
        form["radicand"] = 1718
        return "wrong radicand", "closed_form"
    if which == 13:
        form["sqrt_coefficient"] = -25
        return "smaller root selected", "closed_form"
    if which == 14:
        form["denominator"] = 13762
        return "denominator of theta, not 2*theta", "closed_form"
    if which == 15:
        eq["x_interval"] = [[-7, 20], [-1, 10]]
        return "interval crossing the branch point", "branch"
    if which == 16:
        eq["x_interval"] = [[-31, 100], [-3, 10]]
        return "interval missing the root", "isolation"
    if which == 17:
        eq["x_interval"] = [[-1, 3], [-3, 10]]
        return "interval not from Definition 1.1", "definition"
    cert["bound_type"] = "lower"
    return "reversed bound direction", "metadata"


PLANTED = 19


def exercise_controls(text):
    for which in range(PLANTED):
        cert = parse_certificate(text)
        description, stage = plant(cert, which)
        caught = None
        try:
            check_certificate(cert)
        except VerificationError as problem:
            caught = problem.args[0]
        if caught is None:
            raise RuntimeError("planted error accepted: " + description)
        if caught != stage:
            raise RuntimeError(
                "planted error '" + description + "' stopped at " + caught
                + ", expected " + stage
            )
        print("  rejected at " + stage + ": " + description)


def run():
    audit_source()
    print("self-audit: Assert == 0, Div == 0, no inexact arithmetic")
    folder = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(folder, "cert_c64a_250d.json"), "rb") as stream:
        text = stream.read().decode("utf-8")
    try:
        check_certificate(parse_certificate(text))
    except VerificationError as problem:
        print("FAIL at " + problem.args[0] + ": " + problem.args[1])
        return 1
    print("Definition 1.1 <=> 27524*t^2 - 13168*t + 1419 = 0 on [3/10, 7/20]")
    print("unique root there: 2*t = (3292 + 25*sqrt(1717))/6881")
    print("integer inequalities for N_lb and N_ub hold strictly")
    print("planted errors:")
    exercise_controls(text)
    print("PASS: exact 250-digit enclosure verified; "
          + str(PLANTED) + " planted errors rejected")
    return 0


if __name__ == "__main__":
    sys.exit(run())
