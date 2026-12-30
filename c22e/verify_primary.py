"""Certify C_22e by rational interval evaluation of the supplied formula."""

import json
import re
from fractions import Fraction
from math import isqrt
from pathlib import Path


PLACES = {"u_L": 280, "u_U": 280, "L_rat": 260, "U_rat": 260,
          "lower_250": 250, "upper_250": 250}
# Coefficients in ascending order.
P = (-1, -3, 28, 44, 45, -225)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_fields(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate certificate key")
    return fields


def reject_number(token):
    raise RuntimeError("certificate values must be decimal strings")


def parse(fields):
    require(isinstance(fields, dict) and fields.keys() == PLACES.keys(),
            "wrong certificate fields")
    values = {}
    for key, digits in PLACES.items():
        s = fields[key]
        pattern = rf"(0|[1-9][0-9]?)\.[0-9]{{{digits}}}"
        require(isinstance(s, str) and re.fullmatch(pattern, s), f"invalid {key}")
        values[key] = Fraction(int(s.replace(".", "")), 10**digits)
    return values


def polynomial_numerator(x):
    """Return d^5 P(n/d) using integers only."""
    n, d = x.numerator, x.denominator
    return sum(c * n**i * d**(5-i) for i, c in enumerate(P))


def check_root(a, b):
    require(0 < a < b < Fraction(1, 3), "root outside domain")
    require(b - a == Fraction(1, 10**280), "wrong root spacing")
    # P itself initially decreases. F(x) = P(x)/x^2 has the same signs.
    # F' = -2*c0/x^3 - c1/x^2 + c3 + 2*c4*x + 3*c5*x^2.
    # Use 1/x > 3, x^2 < 1/9 and discard the positive linear term.
    c0, c1, _, c3, c4, c5 = P
    require(c0 < 0 and c1 < 0 and c4 > 0 and c5 < 0, "derivative signs")
    minimum = -54*c0 - 9*c1 + c3 + Fraction(3*c5, 9)
    require(minimum > 0, "strict monotonicity of P(x)/x^2 failed")
    require(polynomial_numerator(a) < 0 < polynomial_numerator(b),
            "root sign check failed")


def atan_bounds(q, terms):
    """Even partial sum and next odd partial sum for atan(1/q)."""
    require(q > 1 and terms > 0 and terms % 2 == 0, "bad arctangent parameters")
    total = Fraction(0)
    power = q
    for k in range(terms):
        total += Fraction((-1)**k, (2*k + 1) * power)
        power *= q*q
    return total, total + Fraction(1, (2*terms + 1) * power)


def machin():
    a, b = atan_bounds(5, 216)
    c, d = atan_bounds(239, 64)
    lo, hi = 16*a - 4*d, 16*b - 4*c
    require(3 < lo < hi < 4, "invalid pi bounds")
    return lo, hi


def radical(x):
    require(x > 0, "nonpositive radicand")
    scale = 10**300
    n, d = x.numerator * scale**2, x.denominator
    k = isqrt(n // d)
    require(k*k*d <= n < (k+1)**2*d, "integer square root failed")
    return Fraction(k, scale), Fraction(k+1, scale)


def energy(a, b, pi):
    # Bound each signed monomial separately before dividing positive intervals.
    n_lo = 15*a**3 - b*b + a + 1
    n_hi = 15*b**3 - a*a + b + 1
    r_lo, _ = radical(1 + 2*a - 15*b*b)
    _, r_hi = radical(1 + 2*b - 15*a*a)
    require(0 < n_lo < n_hi and 0 < r_lo < r_hi, "invalid factor bounds")
    return 4 + pi[0]**2 * n_lo / (b*r_hi), 4 + pi[1]**2 * n_hi / (a*r_lo)


def verify(fields, pi):
    v = parse(fields)
    a, b = v["u_L"], v["u_U"]
    check_root(a, b)
    low, high = energy(a, b, pi)
    left, right = v["L_rat"], v["U_rat"]
    require(0 < right - left < Fraction(1, 10**252), "wrong rational width")
    require(right - left == Fraction(1, 10**260), "wrong rational spacing")
    require(left < low < high < right, "energy outside rational bounds")
    lower, upper = v["lower_250"], v["upper_250"]
    require(upper - lower == Fraction(1, 10**250), "wrong decimal spacing")
    require(lower < left and right < upper, "wrong decimal enclosure")


def negative_controls(fields, pi):
    # Move an entire adjacent pair, preserving order, precision and spacing.
    for first, last, reason in (
        ("u_L", "u_U", "root sign check failed"),
        ("L_rat", "U_rat", "energy outside rational bounds"),
        ("lower_250", "upper_250", "wrong decimal enclosure"),
    ):
        for step in (-1, 1):
            bad = fields.copy()
            for name in (first, last):
                digits = PLACES[name]
                unit = 10**digits
                integer = int(fields[name].replace(".", "")) + step
                whole, part = divmod(integer, unit)
                bad[name] = f"{whole}.{part:0{digits}d}"
            try:
                verify(bad, pi)
            except RuntimeError as exc:
                if str(exc) != reason:
                    raise
            else:
                raise RuntimeError(f"accepted shifted {first}, {last}")


def main():
    path = Path(__file__).with_name("certificate.json")
    try:
        fields = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=read_fields,
                            parse_float=reject_number, parse_int=reject_number,
                            parse_constant=reject_number)
    except (OSError, ValueError, RecursionError) as exc:
        raise RuntimeError("cannot read certificate") from exc
    pi = machin()
    verify(fields, pi)
    negative_controls(fields, pi)
    print("PASS primary | strict 250-place enclosure | width 10^-260 | 6 controls rejected")


if __name__ == "__main__":
    main()
