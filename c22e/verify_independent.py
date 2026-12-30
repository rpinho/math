"""Independent integer proof via Descartes' rule and an inverse binomial series."""

from json import load
from os.path import dirname, join, realpath


BITS = 1200
S = 1 << BITS


def transformed(t):
    # Set x = t/(3(1+t)). Then Q(t) = 27(1+t)^5 P(x).
    # Here t is represented by the integer t*S. Return S^5 times Q.
    return (((((64*t + 112*S)*t - 136*S**2)*t - 294*S**3)*t
              - 162*S**4)*t - 27*S**5)


def isolate():
    # The coefficients of Q have just one sign change, so Descartes'
    # rule allows at most one positive root. The map onto (0,1/3)
    # is increasing. Start from scratch, without the certificate.
    left, right = 0, 2*S
    if transformed(left) >= 0 or transformed(right) <= 0:
        raise RuntimeError("initial transformed bracket failed")
    while left + 1 < right:
        mid = (left + right) >> 1
        if transformed(mid) > 0:
            right = mid
        else:
            left = mid
    if transformed(left) >= 0 or transformed(right) <= 0:
        raise RuntimeError("dyadic isolation failed")
    return left, right


def pi_squared():
    # pi^2 = 18 sum_{k>=1} 1/(k^2 binom(2k,k)).
    # Round each scaled term down, allowing one unit per rounding.
    # Term 1 is 9 and successive ratios k^2/[2(k+1)(2k+1)] < 1/4.
    # Thus the remaining scaled tail is at most 12*S / 4^count.
    count = 640
    if 12*S >= 4**count:
        raise RuntimeError("tail may exceed a binary unit")
    total, central = 0, 1
    for k in range(1, count + 1):
        central = central * (4*k - 2) // k
        total += (18*S) // (k*k*central)
    return total, total + count + 1


def squared_ratio(t):
    # After substitution, (C-4)^2 / pi^4 is A(t)^2/B(t).
    # Both polynomials increase for positive arguments. Homogenize
    # both to degree six to keep their endpoints on the same scale.
    a = 9*S**3 + 30*t*S**2 + 32*t*t*S + 16*t**3
    b = 3*S * (S+t)**2 * t**2 * (3*S + 8*t)
    return a*a, b


def certify_energy(lo, hi, scale, lower, upper):
    # Compare positive distances from 4 after squaring and clearing
    # denominators. The interval endpoints here are integer pairs.
    if lo <= 4*scale or hi != lo + 1:
        raise RuntimeError("expected adjacent energy endpoints above 4")
    if (lo - 4*scale)**2 * lower[1] >= lower[0] * scale**2:
        raise RuntimeError("lower endpoint does not clear the squared bound")
    if (hi - 4*scale)**2 * upper[1] <= upper[0] * scale**2:
        raise RuntimeError("upper endpoint does not clear the squared bound")


def read_claims():
    filename = join(dirname(realpath(__file__)), "certificate.json")
    try:
        with open(filename, encoding="ascii") as stream:
            pairs = load(stream, object_pairs_hook=tuple, parse_float=lambda _: None)
    except (ValueError, OSError, RecursionError) as error:
        raise RuntimeError("invalid certificate file") from error
    if type(pairs) is not tuple or len(pairs) != 6:
        raise RuntimeError("expected six fields")
    claims = dict(pairs)

    def integer(key, places):
        value = claims.get(key)
        if type(value) is not str:
            raise RuntimeError(f"missing decimal string for {key}")
        whole, _, decimals = value.partition(".")
        if (len(decimals) != places or not decimals.isdigit()
                or not whole.isdigit() or len(whole) > 2
                or not value.isascii() or str(int(whole)) != whole):
            raise RuntimeError(f"bad fixed-point format for {key}")
        return int(whole + decimals)

    return ((integer("u_L", 280), integer("u_U", 280)),
            (integer("L_rat", 260), integer("U_rat", 260)),
            (integer("lower_250", 250), integer("upper_250", 250)))


def run():
    t0, t1 = isolate()
    p0, p1 = pi_squared()
    a0, b0 = squared_ratio(t0)
    a1, b1 = squared_ratio(t1)
    if not (0 < a0 < a1 and 0 < b0 < b1 and 0 < p0 < p1):
        raise RuntimeError("nonpositive or unordered factors")
    lower = p0*p0*a0, S*S*b1
    upper = p1*p1*a1, S*S*b0

    (l, r), tight, printed = read_claims()
    unit = 10**280
    if not (0 < l and r == l + 1 and 3*r < unit):
        raise RuntimeError("invalid root interval")
    if 3*l*(S+t0) >= unit*t0 or 3*r*(S+t1) <= unit*t1:
        raise RuntimeError("root interval misses the transformed bracket")
    if (tight[1] - tight[0]) * 10**252 >= 10**260:
        raise RuntimeError("excessive rational width")
    certify_energy(*tight, 10**260, lower, upper)
    certify_energy(*printed, 10**250, lower, upper)
    print("PASS independent | 1200-bit isolation and pi^2 | both energy bounds verified")


if __name__ == "__main__":
    run()
