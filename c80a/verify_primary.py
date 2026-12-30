"""Direct Gaussian integrals by composite Gauss-Legendre with FLINT Arb."""
import ctypes as ct
import ctypes.util
import json
import re
import sys
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Use FLINT's own allocation for opaque arb_t objects. No ABI layout guesses.
name = ctypes.util.find_library("flint")
if not name:
    sys.exit("Install the native FLINT 3 library with Arb support.")
lib = ct.CDLL(name)
ptr, word, uint = ct.c_void_p, ct.c_long, ct.c_ulong
PREC = 1024


def bind(symbol, result, *args):
    function = getattr(lib, symbol)
    function.argtypes = args
    function.restype = result
    return function


allocate = bind("_arb_vec_init", ptr, word)
dispose = bind("_arb_vec_clear", None, ptr, word)
read = bind("arb_set_str", ct.c_int, ptr, ct.c_char_p, word)
show = bind("arb_get_str", ptr, ptr, word, uint)
free = bind("flint_free", None, ptr)
less = bind("arb_lt", ct.c_int, ptr, ptr)
pad = bind("arb_add_error", None, ptr, ptr)
pi = bind("arb_const_pi", None, ptr, word)
node = bind("arb_hypgeom_legendre_p_ui_root", None, ptr, ptr, uint, uint, word)


def binary(op):
    fn = bind("arb_" + op, None, ptr, ptr, ptr, word)

    def apply(x, y):
        z = Ball()
        fn(z.p, x.p, y.p, PREC)
        return z
    return apply


def unary(op):
    fn = bind("arb_" + op, None, ptr, ptr, word)

    def apply(x):
        z = Ball()
        fn(z.p, x.p, PREC)
        return z
    return apply


class Ball:
    __slots__ = ("p",)

    def __init__(self, decimal=None):
        self.p = allocate(1)
        if decimal is not None:
            require(read(self.p, str(decimal).encode("ascii"), PREC) == 0, "bad Arb input")

    def __del__(self, release=dispose):
        release(self.p, 1)

    def __lt__(self, other):
        return bool(less(self.p, other.p))

    def __str__(self):
        buf = show(self.p, 12, 0)
        try:
            return ct.string_at(buf).decode()
        finally:
            free(buf)

    def widen(self, error):
        pad(self.p, error.p)
        return self

    __add__ = binary("add")
    __sub__ = binary("sub")
    __mul__ = binary("mul")
    __truediv__ = binary("div")
    hull = binary("union")
    sqrt = unary("sqrt")
    log = unary("log")
    exp = unary("exp")
    cosh = unary("cosh")
    tanh = unary("tanh")
    erfc = unary("hypgeom_erfc")


ZERO, ONE, TWO = map(Ball, (0, 1, 2))
PI = Ball()
pi(PI.p, PREC)
NORMAL = ONE / (TWO * PI).sqrt()
NEG_HALF = Ball("-0.5")
CUT, ORDER = 38, 704


@lru_cache(maxsize=1)
def rule():
    # See README for the common analytic bounds on all six paired integrands.
    rho = Ball("1.6")
    inverse = ONE / rho
    require((rho - inverse) / TWO < Ball("0.5"), "ellipse too wide")
    power = ONE
    for _ in range(2 * ORDER):
        power = power * inverse
    quad = Ball(4 * CUT * 10**16) * power / (ONE - inverse)
    tail = Ball(10**16) * (NEG_HALF * Ball(CUT**2)).exp() / Ball(CUT - 1)
    require(quad + tail < Ball("1e-266"), "integration budget")
    base = []
    for k in range(ORDER):
        x, w = Ball(), Ball()
        node(x.p, w.p, ORDER, k, PREC)
        require(Ball(-1) < x < ONE and ZERO < w, "Gauss node or weight")
        base.append((x, w))
    points = []
    for center in range(1, CUT, 2):
        for x, w in base:
            z = Ball(center) + x
            points.append((z, w * NORMAL * (NEG_HALF * z * z).exp()))
    return points, quad + tail


@lru_cache(maxsize=12)
def evaluate(al, ah, ql, qh):
    alpha, q = Ball(al).hull(Ball(ah)), Ball(ql).hull(Ball(qh))
    a = (q / (ONE - q)).sqrt()
    require(ONE < a < Ball("1.2"), "a outside analytic range")
    points, err = rule()
    root2 = TWO.sqrt()
    f, df, noise = Ball(), Ball(), Ball()
    for z, weight in points:
        u = a * z
        h = (u / root2).erfc() / TWO
        density = NORMAL * (NEG_HALF * u * u).exp()
        x, y = density / h, density / (ONE - h)
        xx, yy = x * x, y * y
        f = f + weight * (xx + yy)
        df = df + weight * TWO * z * (xx * (x - u) - yy * (y + u))
        noise = noise + weight * (h * (ONE - h)).log()
    for value in (f, df, noise):
        value.widen(err)
    r = alpha * f / (ONE - q)
    rq = alpha * (f + df * a / (TWO * q)) / ((ONE - q) * (ONE - q))
    b = r.sqrt()
    require(ONE < b < Ball("1.7"), "b outside analytic range")
    p, dp, spin = Ball(), Ball(), Ball()
    for z, weight in points:
        u = b * z
        t = u.tanh()
        w = TWO * weight
        p = p + w * t * t
        dp = dp + w * z * t * (ONE - t * t) / b
        spin = spin + w * (TWO * u.cosh()).log()
    for value in (p, dp, spin):
        value.widen(err)
    residual = p - q
    energy = spin + alpha * noise - (ONE - q) * r / TWO
    return residual, energy, dp * rq, dp * r / alpha, rq


OLD_A = "0.83307859973957923368908690"
OLD_Q = ("0.56394908008456163626046972390", "0.56394908008456163626046972395")
PREFIX = "8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722"
SIGNS = {"dPsi_dq": 1, "residual_at_left": 1, "residual_at_right": -1,
         "G_L": 1, "G_U": -1}


def validate(data):
    require(type(data) is dict and set(data) == set(SIGNS) | {"alpha_L", "alpha_U", "q_L", "q_U"},
            "incorrect certificate fields")
    lower, upper = data["alpha_L"], data["alpha_U"]
    for s in (lower, upper):
        require(type(s) is str and re.fullmatch(r"0\.[0-9]{250}", s)
                and s.startswith("0." + PREFIX), "alpha format or historical bracket")
    require(Fraction(upper) - Fraction(lower) == Fraction(1, 10**250), "alpha width")
    for field in ("q_L", "q_U", *SIGNS):
        pair = data[field]
        require(type(pair) is list and len(pair) == 2, field)
        for s in pair:
            require(type(s) is str and re.fullmatch(r"-?[0-9]{1,3}\.[0-9]{1,300}(?:e-[0-9]{1,3})?", s),
                    "bad decimal in " + field)
        l, h = map(Fraction, pair)
        require(l < h, "reversed " + field)
        if field in SIGNS:
            require((l > 0 if SIGNS[field] > 0 else h < 0), "wrong sign " + field)
            if field == "dPsi_dq":
                require(h < 1, "no contraction")
        else:
            require(all(re.fullmatch(r"0\.[0-9]{258}", s) for s in pair), "q format")
            require(Fraction("0.5639490800845616362604697185") < l < h
                    < Fraction("0.5639490800845616362604697186") and h-l <= Fraction(2, 10**255),
                    "q location or width")
    require(Fraction(data["q_L"][1]) < Fraction(data["q_U"][0]), "q order")


def verify(data):
    validate(data)

    def witness(key, value):
        left, right = map(Ball, data[key])
        require(left < value < right, f"{key} fails for {value}")

    # This larger rectangle includes the historical upper-load cross-check.
    q0 = data["q_L"][0]
    fbox, _, slope, da, rq = evaluate(data["alpha_L"], OLD_A, q0, OLD_Q[1])
    witness("dPsi_dq", slope)
    dg = fbox * rq / TWO
    require(ZERO < da and ZERO < rq and Ball("-1e-10") < dg < Ball("1e-10"), "derivative bound")
    lines = [f"dPsi/dq = {slope}"]
    for side in ("L", "U"):
        alpha = data["alpha_" + side]
        x, y = data["q_" + side]
        f, g, *_ = evaluate(alpha, alpha, x, x)
        width = Ball(y) - Ball(x)
        other = f + (slope - ONE) * width
        witness("residual_at_left", f)
        witness("residual_at_right", other)
        # dG/dq = -F R_q / 2 on this whole interval.
        g = g + Ball().widen(width * Ball("1e-10"))
        witness("G_" + side, g)
        lines.append(f"{side} residuals {f}, {other}   G = {g}")
        if side == "U":
            old = f + da * (Ball(OLD_A) - Ball(alpha))
            a, b = [old + (slope - ONE) * (Ball(t) - Ball(x)) for t in OLD_Q]
            require(ZERO < a and b < ZERO, "historical q check")
    return lines


def controls(original):
    tests = [
        ("alpha_U", original["alpha_L"]),
        ("q_U", original["q_L"]),
        ("q_L", list(reversed(original["q_L"]))),
        ("dPsi_dq", ["0.740", "0.741"]),
        ("residual_at_left", ["1.0e-256", "2.0e-256"]),
        ("residual_at_right", ["-2.0e-256", "-1.0e-256"]),
        ("G_L", ["3.0e-251", "4.0e-251"]),
        ("G_U", ["-7.0e-251", "-6.0e-251"]),
        ("G_L", original["G_U"]),
    ]
    # Keep the left endpoint and only the first quarter of the interval.
    x, y = original["q_L"]
    cut = (3*int(x[2:]) + int(y[2:])) // 4
    tests.append(("q_L", [x, "0." + str(cut)]))
    for key, bad in tests:
        changed = deepcopy(original)
        changed[key] = bad
        try:
            verify(changed)
        except ValueError:
            continue
        raise RuntimeError("accepted negative control for " + key)
    print(f"Rejected {len(tests)}/{len(tests)} negative controls")


def unique(items):
    obj = dict(items)
    require(len(obj) == len(items), "duplicate JSON field")
    return obj


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: verify_primary.py [certificate.json]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificate.json")
    cert = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)
    for line in verify(cert):
        print(line)
    controls(cert)
    print("PASS  Gardner bracket width 10^-250, Gauss-Legendre / Arb")
