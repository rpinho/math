"""Integer interval proof using the infinite trapezoid rule in field coordinates."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
import sys


# [a/S,b/S], inclusive. All endpoint computations are integer operations.
BITS = 1024
S = 1 << BITS


class Box:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        if b < a:
            raise ArithmeticError("empty enclosure")
        self.a, self.b = a, b

    def __add__(self, y):
        return Box(self.a + y.a, self.b + y.b)

    def __neg__(self):
        return Box(-self.b, -self.a)

    def __sub__(self, y):
        return Box(self.a - y.b, self.b - y.a)

    def __mul__(self, y):
        l, h, m, n = self.a, self.b, y.a, y.b
        if l >= 0 and m >= 0:
            return Box(l*m >> BITS, -((-h*n) >> BITS))
        terms = l*m, l*n, h*m, h*n
        return Box(min(terms) >> BITS, -((-max(terms)) >> BITS))

    def __truediv__(self, y):
        if y.a <= 0:
            raise ArithmeticError("denominator")
        return self * Box(S*S // y.b, -(-S*S // y.a))

    def times(self, n):
        if n < 0:
            return Box(self.b*n, self.a*n)
        return Box(self.a*n, self.b*n)

    def over(self, n):
        if n <= 0:
            raise ArithmeticError("divisor")
        return Box(self.a // n, -(-self.b // n))

    def root(self):
        return Box(isqrt(self.a*S), isqrt(self.b*S) + 1)

    def inflate(self, units):
        return Box(self.a - units, self.b + units)

    def radius_from_zero(self):
        return max(-self.a, self.b)

    def __str__(self):
        # Only for display. Round both endpoints out to multiples of 10^-262.
        k = 10**262
        return f"[{self.a*k//S}, {-(-self.b*k//S)}]e-262"


def enclose(l, h=None):
    if h is None:
        h = l
    return Box(int(l*S // 1), -int(-h*S // 1))


unit = Box(S, S)
nil = Box(0, 0)


def atan_inverse(n):
    total = nil
    power = n
    j = 0
    while power <= S:
        term = unit.over(power * (2*j + 1))
        total = total - term if j % 2 else total + term
        j += 1
        power *= n*n
    return total.inflate(1)


PI = atan_inverse(5).times(16) - atan_inverse(239).times(4)
C = unit / PI.times(2).root()


def small_exp(x):
    if 64*x.radius_from_zero() > S:
        raise ArithmeticError("exponential argument")
    # Absolute tail <= 2 * 64^(-181) < 1/S.
    y = unit
    for j in range(180, 0, -1):
        y = unit + (y*x).over(j)
    return y.inflate(1)


def reduced_log(x):
    for _ in range(7):
        x = x.root()
    u = (x-unit) / (x+unit)
    if u.a < 0 or 128*u.b > S:
        raise ArithmeticError("log argument")
    # Bound the positive atanh series by evaluating its endpoints separately.
    # Omitted tail <= 512 * 128^(-161) < 1/S after undoing the roots.
    lo, hi = u.a, u.b
    ll, hh = lo*lo >> BITS, -((-hi*hi) >> BITS)
    low_sum = high_sum = 0
    for odd in range(1, 160, 2):
        low_sum += lo // odd
        high_sum -= -hi // odd
        lo, hi = lo*ll >> BITS, -((-hi*hh) >> BITS)
    return Box(low_sum*256, high_sum*256 + 1)


LOG_TWO = reduced_log(unit.times(2))


def logarithm(x):
    if x.a <= 0:
        raise ArithmeticError("nonpositive log argument")
    exponent = x.a.bit_length() - BITS - 1
    scaled = x.times(1 << -exponent) if exponent < 0 else x.over(1 << exponent)
    return reduced_log(scaled) + LOG_TWO.times(exponent)


N = 144
END = 64
LAST = END * N


def gaussian_grid(v):
    # Successive density ratios themselves form a geometric progression.
    if v.a < S or v.b > 3*S:
        raise ArithmeticError("variance outside strip estimates")
    ratio = small_exp(-(unit / v).over(2*N*N))
    step = ratio * ratio
    y = C / v.root()
    out = []
    for _ in range(LAST + 1):
        out.append(y)
        y = y * ratio
        ratio = ratio * step
    return out


def local_integral(k):
    # h int_0^1 exp(-(k t + t^2/2) h^2) dt, h=1/N.
    # Taylor coefficients c_{-1}, c_0 start at 0,1. Cauchy on |t|=256
    # gives a tail < 1/S from degree 160 onwards (see README).
    l0 = u0 = 0
    l1 = u1 = low = high = S
    for j in range(1, 160):
        divisor = N*N*j
        l2 = (-k*u1 - u0) // divisor
        u2 = -((k*l1 + l0) // divisor)
        low += l2 // (j + 1)
        high -= -u2 // (j + 1)
        l0, u0, l1, u1 = l1, u1, l2, u2
    return Box(low-1, high+1).over(N)


def mills_grid():
    # M(t) = H(t)/phi(t). Step backwards so uncertainty at END decays.
    factors = []
    ratio = small_exp(-unit.over(2*N*N))
    step = ratio * ratio
    for _ in range(LAST):
        factors.append(ratio)
        ratio = ratio * step
    m = enclose(Q(END, END**2+1), Q(1, END))
    grid = [m]
    for k in range(LAST-1, -1, -1):
        m = local_integral(k) + factors[k]*m
        grid.append(m)
    if not (m*C).a <= S//2 <= (m*C).b:
        raise ArithmeticError("normal CDF at zero")
    grid.reverse()
    return grid


def error_units():
    # 2*pi*d*N > 678, END^2/6 > 682, and e > 2.718.
    if not (PI.a*3*N > 2*678*S and END**2 > 6*682):
        raise ArithmeticError("mesh parameters")
    e = Q(2718, 1000)
    alias = 2*10**12 / (e**678 - 1)
    tail = 2*10**8*(1+END)**4 / (20*e**682)
    if alias + tail >= Q(1, 10**278):
        raise ArithmeticError("error estimates")
    return 1 + S // 10**278


def moments(v, noise):
    """Integrate two fields and their variance derivatives at a reference v."""
    weights = gaussian_grid(v)
    if noise:
        mgrid, phi = mills_grid(), gaussian_grid(unit)
        log_c = logarithm(C)
    else:
        decay = small_exp(-unit.times(2).over(N))
        exponential = unit
    values = [nil] * 4
    for k, density in enumerate(weights):
        square = unit.times(k*k).over(N*N)
        w = density.over(N)
        if k == 0:
            w = w.over(2)
        score = (square - v) / (v*v).times(2)
        if noise:
            m = mgrid[k]
            cdf = unit - phi[k]*m
            pos, neg = unit/m, phi[k]/cdf
            first = pos*pos + neg*neg
            second = log_c - square.over(2) + logarithm(m*cdf)
        else:
            t = (unit - exponential) / (unit + exponential)
            first = (t*t).times(2)
            second = (unit.times(k).over(N) + logarithm(unit + exponential)).times(2)
            exponential = exponential * decay
        a, b = first*w, second*w
        for i, term in enumerate((a, b, a*score, b*score)):
            values[i] = values[i] + term
    err = error_units()
    return tuple(x.inflate(err) for x in values)


class Expansion:
    def __init__(self, v, noise):
        self.center = v
        self.x, self.y, self.dx, self.dy = moments(v, noise)

    def at(self, v):
        if v.a < S or v.b > 3*S:
            raise ArithmeticError("Taylor domain")
        delta = v - self.center
        size = delta.radius_from_zero()
        # Both second derivatives have absolute value < 10^6.
        remainder = 500000*size*size // S + 1
        return ((self.x + self.dx*delta).inflate(remainder),
                (self.y + self.dy*delta).inflate(remainder),
                self.dx.inflate(1000000*size))


def decode(path):
    def check_keys(pairs):
        result = {}
        for key, val in pairs:
            if key in result:
                raise ValueError("repeated key")
            result[key] = val
        return result

    raw = json.loads(path.read_bytes(), object_pairs_hook=check_keys)
    names = "alpha_L alpha_U q_L q_U dPsi_dq residual_at_left residual_at_right G_L G_U".split()
    if not isinstance(raw, dict) or sorted(raw) != sorted(names):
        raise ValueError("schema")

    def number(s):
        if type(s) != str or not 1 <= len(s) <= 320 or not s.isascii():
            raise ValueError("expected decimal string")
        base, sep, exp = s.partition("e-")
        if sep and not (exp.isdigit() and len(exp) <= 3):
            raise ValueError("exponent")
        whole, point, digits = base.removeprefix("-").partition(".")
        if not (whole.isdigit() and point and digits.isdigit()):
            raise ValueError("decimal")
        return Q(s)

    a, b = (number(raw[key]) for key in names[:2])
    old = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722
    if not (b-a == Q(1, 10**250) and (a*10**250).denominator == 1
            and old < a*10**100 < b*10**100 < old+1):
        raise ValueError("incorrect loads")
    bounds = {}
    for field in names[2:]:
        item = raw[field]
        if not isinstance(item, list) or len(item) != 2:
            raise ValueError(field)
        l, r = map(number, item)
        if not l < r:
            raise ValueError("unordered " + field)
        if field.startswith("q_"):
            if not (Q("0.5639490800845616362604697185") < l < r <
                    Q("0.5639490800845616362604697186") and r-l <= Q(2, 10**255)):
                raise ValueError("overlap box")
        elif field in ("G_U", "residual_at_right"):
            if r >= 0:
                raise ValueError("negative witness required")
        elif l <= 0 or (field == "dPsi_dq" and r >= 1):
            raise ValueError("invalid positive witness")
        bounds[field] = l, r
    if bounds["q_L"][1] >= bounds["q_U"][0]:
        raise ValueError("overlap order")
    return (a, b), bounds


def certify(path):
    loads, bounds = decode(path)
    start = enclose(bounds["q_L"][0])
    channel = Expansion(start / (unit-start), True)
    spin = Expansion(enclose(loads[0])*channel.x / (unit-start), False)

    def inspect(load, q):
        denom = unit-q
        f, h, df = channel.at(q/denom)
        r = load*f / denom
        p, c, dp = spin.at(r)
        derivative = dp*load*(f + df/denom) / (denom*denom)
        return p-q, c + load*h - (denom*r).over(2), derivative, dp*f/denom

    def inside(key, box):
        lo, hi = bounds[key]
        if not lo*S < box.a <= box.b < hi*S:
            raise ValueError(f"{key} enclosure failure {box}")

    old_load = Q("0.83307859973957923368908690")
    old_left = Q("0.56394908008456163626046972390")
    old_right = Q("0.56394908008456163626046972395")
    _, _, slope, load_deriv = inspect(enclose(loads[0], old_load),
                                      enclose(bounds["q_L"][0], old_right))
    inside("dPsi_dq", slope)
    if load_deriv.a <= 0 or inspect(enclose(old_load), enclose(old_left))[0].a <= 0 or (
            inspect(enclose(old_load), enclose(old_right))[0].b >= 0):
        raise ValueError("historical comparison")
    print("dPsi/dq within", *bounds["dPsi_dq"])
    for side, load in zip(("L", "U"), loads):
        interval = bounds["q_" + side]
        left, right = [inspect(enclose(load), enclose(x))[0] for x in interval]
        energy = inspect(enclose(load), enclose(*interval))[1]
        inside("residual_at_left", left)
        inside("residual_at_right", right)
        inside("G_" + side, energy)
        print(side, "residuals", left, right, " G", energy)
    print("PASS  Gardner bracket width 10^-250, integer trapezoid")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        certify(Path(__file__).parent / "certificate.json")
    elif len(sys.argv) == 2:
        certify(Path(sys.argv[1]))
    else:
        raise SystemExit("expected at most one certificate path")
