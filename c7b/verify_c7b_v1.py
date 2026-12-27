#!/usr/bin/env python3
"""
verify_c7b_v1.py -- exact verifier for the Wave 36 C_7b unit-step
rounded-integer DiskCell certificate (witness_c7b.json, Pin2026-7b).

Run:   python3 -B -O -I -S verify_c7b_v1.py [path-to-witness_c7b.json]
       (with no path, the embedded copy of the witness is checked)

Exit:  0 = every layer PASS (L0, L1, L2, L3 incl. slack1 > 0 and
           slack2 > 0 on every box, L4, self-audit, negative controls)
       1 = FAIL (VerificationError, or any unexpected exception)

References:
  Upstream Lean 4 analytic core: prajaybasu/gamma-measure
  @ commit 8ffad0435afe6242861db27f26575a1fe916c532 (PALOMAR-2026-11-29-000123 v1):
  DiskCell.valid, DiskCell.Margins, clipped_count_lower, clipped_count_upper,
  clipped_node_energy_upper, strip_disk_lower, disk_centroid_uniform,
  separation_of_cell_margins_direct, concrete_conversion.

Arithmetic discipline (enforced at startup by the AST self-audit):
  imports limited to ast, json, sys; zero float literals; zero ast.Div;
  zero ast.Assert; no float(), complex(), eval, exec, compile, __import__;
  no negative literal exponents.  The witness JSON is parsed with float
  and NaN/Infinity rejection.  Every real quantity is an integer interval
  [lo, hi] meaning [lo * 10**-30, hi * 10**-30], rounded outward.  Series
  are summed at 10**42 with explicit truncation-error bounds and then
  rounded outward to 10**30.

Coverage:
  L0  schema, plain-int typing (bool rejected), no-float JSON.
  L1  t(d) = max(t_min, isqrt(d-1)+1); (t_D-1)^2 < D <= t_D^2;
      D+1 <= 2^40; c == 4; DiskCell.valid at the endpoints AND
      exhaustively at every integer t in [t_min, t_D]; the d-ranges of
      consecutive t tile [1, D]; t(d)^3 <= cap*d via the quadratic
      (s-2)t^2 + (2-2s)t + 2s > 0 AND exhaustively per t at the smallest
      d with that t; K domination (exact form plus the spec's two forms).
  L2  Machin pi, ln2, ln, atan, asin, sin, cos with built-in self-tests;
      exact k0-1 Gauss-circle prefix (Lp, S1p, S2p) with an independent
      lattice-count cross-check; Lemma 2 constants eta0, CL, BL, C1, C2.
  L3  per-box quantities (e0, e, e2, pad, ri, ro, hi, ho, T_iv, bs_iv,
      M_norm_iv, x_iv, b_iv, K_iv, rad_iv, r_iv); exhaustive integer proof
      that each integer cell's rows/t, width/(2t), b/t, T_cell/t lie inside
      its box enclosures; and the DiskCell.Margins formulas of
      prajaybasu/gamma-measure (PALOMAR-2026-11-29-000123 v1) as supplied
      with the Wave 36 task: rL, lam, q, clip_area_moment, N, m2, A, Z,
      rho, col, ell, cost, sigma, cf, growth, common, V, vs, gain, n, X,
      s1_norm, s2_norm, hermite, err, slope; geometry checks; then
      slack1 = gain - cost - growth > 0 and
      slack2 = slope - (T + e/10^6)(cost + err) > 0 on every box.
  L4  concrete_conversion integer checks.
  NC  18 planted-error negative controls (15 witness edits through L0-L4,
      2 Layer 3 margin controls, 1 float-smuggling JSON control); each must
      raise VerificationError carrying the expected check tag.

Note on K domination: for integers, ceil(x, q) <= n  iff  x <= q*n, so
slope(d) <= K*d for every d >= 1 follows from slope_num*cap <= K*slope_den
together with t(d)^3 <= cap*d.  The spec's d = 1 direct check and its
2*(K*slope_den - slope_num*cap) >= slope_den - 1 check are also run.
"""

import ast
import json
import sys


# ---------------------------------------------------------------------------
# Embedded witness (verbatim)
# ---------------------------------------------------------------------------
WITNESS_JSON = """{
  "constant": "C_7b",
  "version": "Pin2026-7b",
  "description": "Irrationality measure upper bound for Gamma(1/4) via unit-step rounded-integer DiskCell schedule (slope_offset=3) + exact k0=500 Gauss-circle lattice prefix over prajaybasu/gamma-measure (PALOMAR-2026-11-29-000123 v1)",
  "prior_record_bound": 381151996067599438053,
  "prior_record_reference": "Tir2026-7b-v2",
  "schedule": {
    "t_min": 55,
    "param_den": 1000,
    "Mc_num": 30874,
    "Wc_num": 37198,
    "bs_num": 1513934,
    "T_num": 9076,
    "rank_tenths": 18,
    "outer_tenths": 36,
    "slope_num": 12332956,
    "slope_den": 1000,
    "slope_offset": 3,
    "lattice_k0": 500
  },
  "conversion": {
    "D": 39063941316,
    "K": 2437596421,
    "U": 2437620797,
    "c": 4,
    "m": 29298560650,
    "J": 380895342088234883453
  },
  "t_partition": [
    55, 70, 95, 130, 190, 280, 420, 650, 1000, 1600, 2600, 4200, 7000,
    12000, 20000, 35000, 60000, 100000, 140000, 165000, 180000, 190000,
    194000, 196000, 197000, 197646
  ]
}"""

EXPECTED_CONSTANT = "C_7b"
EXPECTED_VERSION = "Pin2026-7b"
SCHEDULE_KEYS = ("t_min", "param_den", "Mc_num", "Wc_num", "bs_num", "T_num",
                 "rank_tenths", "outer_tenths", "slope_num", "slope_den",
                 "slope_offset", "lattice_k0")
CONVERSION_KEYS = ("D", "K", "U", "c", "m", "J")
WIDTH_CAP = 200000000


# ---------------------------------------------------------------------------
# Errors and integer primitives
# ---------------------------------------------------------------------------
class VerificationError(Exception):
    """A certificate check failed."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def is_int(x):
    return type(x) is int


def cdiv(a, b):
    """ceil(a over b) for integers, b != 0."""
    require(b != 0, "[ARITH] ceil-division by zero")
    return -((-a) // b)


def isqrt(n):
    require(is_int(n) and n >= 0, "[ARITH] isqrt domain")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    require(x * x <= n < (x + 1) * (x + 1), "[ARITH] isqrt self-check")
    return x


def isqrt_ceil(n):
    r = isqrt(n)
    return r if r * r == n else r + 1


# ---------------------------------------------------------------------------
# Outward-rounded integer fixed-point intervals at scale 10**30
# ---------------------------------------------------------------------------
SCALE_DIGITS = 30
S = 10 ** SCALE_DIGITS
GUARD = 10 ** 12
W = S * GUARD          # series working scale 10**42


class Iv(object):
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(is_int(lo) and is_int(hi), "[ARITH] Iv endpoints must be int")
        require(lo <= hi, "[ARITH] Iv inverted")
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        o = coerce(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __sub__(self, o):
        o = coerce(o)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return coerce(o) - self

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o):
        o = coerce(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(min(p) // S, cdiv(max(p), S))

    __rmul__ = __mul__

    def width(self):
        return self.hi - self.lo


def coerce(x):
    if isinstance(x, Iv):
        return x
    require(is_int(x), "[ARITH] interval operand must be Iv or int")
    return Iv(x * S, x * S)


def rat(p, q):
    require(is_int(p) and is_int(q) and q != 0, "[ARITH] rat domain")
    if q < 0:
        p, q = -p, -q
    return Iv((p * S) // q, cdiv(p * S, q))


def div(a, b):
    a = coerce(a)
    b = coerce(b)
    require(b.lo > 0 or b.hi < 0, "[ARITH] division by interval containing 0")
    los = []
    his = []
    for x in (a.lo, a.hi):
        xs = x * S
        for y in (b.lo, b.hi):
            los.append(xs // y)
            his.append(cdiv(xs, y))
    return Iv(min(los), max(his))


def iv_sqrt(a):
    a = coerce(a)
    require(a.lo >= 0, "[ARITH] sqrt of interval with negative part")
    return Iv(isqrt(a.lo * S), isqrt_ceil(a.hi * S))


def iv_sq(a):
    a = coerce(a)
    if a.lo >= 0:
        return a * a
    if a.hi <= 0:
        return (-a) * (-a)
    m = max(-a.lo, a.hi)
    return Iv(0, cdiv(m * m, S))


def iv_max(a, b):
    a = coerce(a)
    b = coerce(b)
    return Iv(max(a.lo, b.lo), max(a.hi, b.hi))


def hull(a, b):
    a = coerce(a)
    b = coerce(b)
    return Iv(min(a.lo, b.lo), max(a.hi, b.hi))


def overlaps(a, b):
    return a.lo <= b.hi and b.lo <= a.hi


def contains_rat(a, p, q):
    """a.lo*10^-30 <= p over q <= a.hi*10^-30, q > 0."""
    return a.lo * q <= p * S and p * S <= a.hi * q


def from_W(lo_w, hi_w):
    return Iv(lo_w // GUARD, cdiv(hi_w, GUARD))


def clip1(a):
    lo = a.lo if a.lo > -S else -S
    hi = a.hi if a.hi < S else S
    require(lo <= hi, "[L2.clip] enclosure lies outside [-1, 1]")
    return Iv(lo, hi)


def fmt_fixed(n):
    sgn = "-" if n < 0 else ""
    ip, fp = divmod(abs(n), S)
    return sgn + str(ip) + "." + str(fp).zfill(SCALE_DIGITS)


def fmt_short(n, digits=6):
    sgn = "-" if n < 0 else ""
    ip, fp = divmod(abs(n), S)
    return sgn + str(ip) + "." + str(fp // 10 ** (SCALE_DIGITS - digits)).zfill(digits)


def fmt(a):
    return "[" + fmt_fixed(a.lo) + ", " + fmt_fixed(a.hi) + "]"


# ---------------------------------------------------------------------------
# Elementary functions (rigorous enclosures)
# ---------------------------------------------------------------------------
CONST = {}


def _atan_inv_W(n):
    """(v, err): |v - W*atan(1 over n)| <= err, integer n >= 2."""
    n2 = n * n
    power = W // n
    total = 0
    k = 0
    sign = 1
    while power:
        total += sign * (power // (2 * k + 1))
        k += 1
        sign = -sign
        power //= n2
    return total, 2 * k + 2


def _compute_pi_W():
    a, ea = _atan_inv_W(5)
    b, eb = _atan_inv_W(239)
    v = 16 * a - 4 * b
    e = 16 * ea + 4 * eb
    return v - e, v + e


def _compute_ln2_W():
    """ln 2 = 2 atanh(1 over 3); every term is truncated downward."""
    power = W // 3
    total = 0
    k = 0
    while power:
        total += power // (2 * k + 1)
        k += 1
        power //= 9
    return 2 * total, 2 * (total + 2 * k + 2)


def _atanh_rat_W(p, q):
    """Enclosure of W*atanh(p over q), 0 <= p, 3p <= q."""
    require(p >= 0 and q > 0 and 3 * p <= q, "[L2.atanh] argument out of range")
    total = 0
    k = 0
    P = p
    Qd = q
    pp = p * p
    qq = q * q
    while True:
        pw = (W * P) // Qd
        if pw == 0:
            break
        total += pw // (2 * k + 1)
        k += 1
        P *= pp
        Qd *= qq
    return total, total + k + 2


def _ln_rat_W(a, b):
    """Enclosure of W*ln(a over b), a, b > 0 integers."""
    require(is_int(a) and is_int(b) and a > 0 and b > 0, "[L2.ln] domain")
    k = a.bit_length() - b.bit_length()
    if k >= 0:
        A = a
        B = b << k
    else:
        A = a << (-k)
        B = b
    p = A - B
    q = A + B
    neg = p < 0
    if neg:
        p = -p
    lo, hi = _atanh_rat_W(p, q)
    if neg:
        lo, hi = -hi, -lo
    l2lo, l2hi = CONST["ln2_W"]
    if k >= 0:
        klo = k * l2lo
        khi = k * l2hi
    else:
        klo = k * l2hi
        khi = k * l2lo
    return 2 * lo + klo, 2 * hi + khi


def ln_int(n):
    lo, hi = _ln_rat_W(n, 1)
    return from_W(lo, hi)


def ln_ratio(a, b):
    """Enclosure of ln(a over b) for positive integers a, b."""
    lo, hi = _ln_rat_W(a, b)
    return from_W(lo, hi)


def iv_ln(x):
    x = coerce(x)
    require(x.lo > 0, "[L2.ln] interval not strictly positive")
    return from_W(_ln_rat_W(x.lo, S)[0], _ln_rat_W(x.hi, S)[1])


def _atan_rat_W(p, q):
    """Enclosure of W*atan(p over q), 0 <= p, 5p <= q."""
    require(p >= 0 and q > 0 and 5 * p <= q, "[L2.atan] argument out of range")
    total = 0
    k = 0
    sign = 1
    P = p
    Qd = q
    pp = p * p
    qq = q * q
    while True:
        pw = (W * P) // Qd
        if pw == 0:
            break
        total += sign * (pw // (2 * k + 1))
        k += 1
        sign = -sign
        P *= pp
        Qd *= qq
    return total - k - 1, total + k + 1


def atan_point(n):
    """Enclosure of atan(n * 10^-30)."""
    require(is_int(n), "[L2.atan] integer numerator required")
    if n < 0:
        r = atan_point(-n)
        return Iv(-r.hi, -r.lo)
    X = Iv(n, n)
    mult = 1
    while 5 * X.hi > S:
        X = div(X, 1 + iv_sqrt(1 + iv_sq(X)))
        mult *= 2
        require(mult < (1 << 30), "[L2.atan] reduction did not converge")
    require(X.lo >= 0, "[L2.atan] reduced argument negative")
    lo_w = _atan_rat_W(X.lo, S)[0]
    hi_w = _atan_rat_W(X.hi, S)[1]
    return from_W(mult * lo_w, mult * hi_w)


def iv_atan(X):
    X = coerce(X)
    return Iv(atan_point(X.lo).lo, atan_point(X.hi).hi)


def asin_point(n):
    """Enclosure of asin(n * 10^-30), |n| <= 10^30."""
    require(is_int(n) and -S <= n <= S, "[L2.asin] domain")
    if n < 0:
        r = asin_point(-n)
        return Iv(-r.hi, -r.lo)
    X = Iv(n, n)
    rad = 1 - iv_sq(X)
    rad = Iv(max(rad.lo, 0), rad.hi)
    V = div(X, 1 + iv_sqrt(rad))
    a = atan_point(V.lo)
    b = atan_point(V.hi)
    return Iv(2 * a.lo, 2 * b.hi)


def iv_asin(X):
    X = coerce(X)
    require(X.lo >= -S and X.hi <= S, "[L2.asin] interval leaves [-1, 1]")
    return Iv(asin_point(X.lo).lo, asin_point(X.hi).hi)


def _sincos_series_W(p, q):
    """Enclosures of W*sin(y), W*cos(y) for y = p over q, |y| <= 1 over 2."""
    neg = p < 0
    a = -p if neg else p
    require(q > 0 and 2 * a <= q, "[L2.sincos] reduced argument out of range")
    aa = a * a
    qq = q * q
    s_tot = 0
    k = 0
    sign = 1
    P = a
    Qd = q
    while True:
        pw = (W * P) // Qd
        if pw == 0:
            break
        s_tot += sign * pw
        k += 1
        sign = -sign
        P *= aa
        Qd *= qq * (2 * k) * (2 * k + 1)
    s_lo = s_tot - k - 1
    s_hi = s_tot + k + 1
    if neg:
        s_lo, s_hi = -s_hi, -s_lo
    c_tot = 0
    k = 0
    sign = 1
    P = 1
    Qd = 1
    while True:
        pw = (W * P) // Qd
        if pw == 0:
            break
        c_tot += sign * pw
        k += 1
        sign = -sign
        P *= aa
        Qd *= qq * (2 * k - 1) * (2 * k)
    return s_lo, s_hi, c_tot - k - 1, c_tot + k + 1


def sincos_point(n):
    """Enclosures (sin, cos) of n * 10^-30."""
    require(is_int(n), "[L2.sincos] integer numerator required")
    an = -n if n < 0 else n
    j = 0
    while 2 * an > (S << j):
        j += 1
    slo, shi, clo, chi = _sincos_series_W(n, S << j)
    s = clip1(from_W(slo, shi))
    c = clip1(from_W(clo, chi))
    for _ in range(j):
        s, c = clip1(2 * (s * c)), clip1(1 - 2 * iv_sq(s))
    return s, c


def iv_sin(X):
    X = coerce(X)
    w = X.hi - X.lo
    s, _c = sincos_point(X.lo)
    return clip1(s + Iv(-w, w))


def iv_cos(X):
    X = coerce(X)
    w = X.hi - X.lo
    _s, c = sincos_point(X.lo)
    return clip1(c + Iv(-w, w))


def init_constants():
    if "pi" in CONST:
        return
    CONST["ln2_W"] = _compute_ln2_W()
    CONST["ln2"] = from_W(CONST["ln2_W"][0], CONST["ln2_W"][1])
    lo, hi = _compute_pi_W()
    CONST["pi"] = from_W(lo, hi)


PI_39 = 3141592653589793238462643383279502884197   # floor(pi * 10^39)
LN2_39 = 693147180559945309417232121458176568075   # floor(ln 2 * 10^39)


def elementary_self_tests():
    pi = CONST["pi"]
    ln2 = CONST["ln2"]
    P39 = 10 ** 39
    require(contains_rat(pi, PI_39, P39) and contains_rat(pi, PI_39 + 1, P39)
            and pi.width() < 100, "[L2.selftest_pi] Machin pi enclosure wrong")
    require(contains_rat(ln2, LN2_39, P39) and contains_rat(ln2, LN2_39 + 1, P39)
            and ln2.width() < 100, "[L2.selftest_ln2] ln2 enclosure wrong")
    l2b = ln_int(2)
    require(contains_rat(l2b, LN2_39, P39) and l2b.width() < 1000,
            "[L2.selftest_ln] ln(2) via range reduction wrong")
    a1 = atan_point(S)
    require(overlaps(4 * a1, pi), "[L2.selftest_atan] 4 atan(1) does not meet pi")
    require(overlaps(6 * asin_point(S // 2), pi), "[L2.selftest_asin_half] 6 asin(1/2) does not meet pi")
    require(overlaps(2 * asin_point(S), pi), "[L2.selftest_asin_one] 2 asin(1) does not meet pi")
    require(overlaps(ln_int(8), 3 * ln2), "[L2.selftest_ln8] ln 8 does not meet 3 ln 2")
    require(contains_rat(iv_ln(coerce(1)), 0, 1), "[L2.selftest_ln1] ln 1 does not contain 0")
    s, c = sincos_point((7 * S) // 10)
    require(contains_rat(iv_sq(s) + iv_sq(c), 1, 1), "[L2.selftest_pythag] sin^2+cos^2 misses 1")
    require(contains_rat(iv_asin(iv_sin(rat(1, 2))), 1, 2), "[L2.selftest_asin_sin] asin(sin(1/2)) misses 1/2")
    require(contains_rat(iv_sin(pi), 0, 1), "[L2.selftest_sin_pi] sin(pi) misses 0")
    require(contains_rat(iv_cos(div(pi, 3)), 1, 2), "[L2.selftest_cos_pi3] cos(pi/3) misses 1/2")
    r2 = iv_sqrt(coerce(2))
    require(contains_rat(r2 * r2, 2, 1), "[L2.selftest_sqrt2] sqrt(2)^2 misses 2")
    require(overlaps(ln_ratio(8, 7) + ln_int(7), ln_int(8)), "[L2.selftest_ln_ratio] ln(8/7) + ln 7 misses ln 8")
    for name, v in (("pi", pi), ("ln2", ln2), ("atan1", a1), ("sin", s), ("cos", c)):
        require(v.width() < 10 ** 6, "[L2.selftest_width] enclosure too wide: " + name)


# ---------------------------------------------------------------------------
# Witness loading and Layer 0
# ---------------------------------------------------------------------------
def _reject_float(txt):
    raise VerificationError("[L0.float] float literal in witness JSON: " + txt)


def _reject_constant(txt):
    raise VerificationError("[L0.float] non-finite constant in witness JSON: " + txt)


def parse_witness_text(text):
    try:
        return json.loads(text, parse_float=_reject_float, parse_constant=_reject_constant)
    except ValueError as exc:
        raise VerificationError("[L0.json] malformed witness JSON: " + str(exc))


def load_witness(argv):
    if len(argv) > 1:
        with open(argv[1], "r", encoding="utf-8") as fh:
            text = fh.read()
        return parse_witness_text(text), argv[1]
    return parse_witness_text(WITNESS_JSON), "embedded copy"


def layer0_schema(w):
    require(isinstance(w, dict), "[L0.type] witness must be a JSON object")
    require(w.get("constant") == EXPECTED_CONSTANT, "[L0.constant] constant must be C_7b")
    require(w.get("version") == EXPECTED_VERSION, "[L0.version] version must be Pin2026-7b")
    require(is_int(w.get("prior_record_bound")) and w["prior_record_bound"] > 0,
            "[L0.type] prior_record_bound must be a positive plain int")
    sch = w.get("schedule")
    require(isinstance(sch, dict), "[L0.type] schedule must be an object")
    for k in SCHEDULE_KEYS:
        require(is_int(sch.get(k)), "[L0.type] schedule." + k + " must be a plain int")
        require(sch[k] > 0, "[L0.range] schedule." + k + " must be positive")
    conv = w.get("conversion")
    require(isinstance(conv, dict), "[L0.type] conversion must be an object")
    for k in CONVERSION_KEYS:
        require(is_int(conv.get(k)), "[L0.type] conversion." + k + " must be a plain int")
    parts = w.get("t_partition")
    require(isinstance(parts, list) and len(parts) >= 2, "[L0.type] t_partition must be a list of >= 2 ints")
    for p in parts:
        require(is_int(p), "[L0.type] t_partition entries must be plain ints")
    return sch, conv, parts


# ---------------------------------------------------------------------------
# Layer 1: schedule, DiskCell.valid, domination
# ---------------------------------------------------------------------------
def cell_dims(sch, t):
    Q = sch["param_den"]
    mm = (sch["Mc_num"] * t) // (2 * Q)
    ww = (sch["Wc_num"] * t) // (2 * Q)
    return 2 * mm + 1, 2 * ww + 1, (sch["bs_num"] * t) // Q, (sch["T_num"] * t) // Q


def t_of_d(t_min, d):
    return max(t_min, isqrt(d - 1) + 1)


def layer1_cheap(sch, conv, parts):
    D = conv["D"]
    K = conv["K"]
    t_min = sch["t_min"]
    Q = sch["param_den"]
    require(conv["c"] == 4, "[L1.c] c must equal 4")
    require(D >= 1, "[L1.D] D must be >= 1")
    require(D + 1 <= 2 ** 40, "[L1.D] D + 1 <= 2**40 fails")
    t_D = isqrt(D - 1) + 1
    require((t_D - 1) * (t_D - 1) < D <= t_D * t_D, "[L1.tD] (t_D-1)^2 < D <= t_D^2 fails")
    require(t_D > t_min, "[L1.tD] t_D must exceed t_min")
    require(sch["Mc_num"] <= sch["Wc_num"], "[L1.Mc_le_Wc] Mc_num <= Wc_num fails")
    require(sch["Mc_num"] < sch["bs_num"], "[L1.Mc_lt_bs] Mc_num < bs_num fails")
    require((sch["bs_num"] - sch["Mc_num"]) * t_min >= 2 * Q,
            "[L1.rows_le_b_all] (bs-Mc)*t_min >= 2Q fails (rows <= b for all t)")
    for i in range(len(parts) - 1):
        require(parts[i] < parts[i + 1], "[L1.partition_order] t_partition not strictly increasing")
    require(parts[0] == t_min, "[L1.partition_start] t_partition must start at t_min")
    require(parts[-1] == t_D, "[L1.partition_end] t_partition must end at t_D")
    k0 = sch["lattice_k0"]
    require(k0 >= 2, "[L1.k0] lattice_k0 must be >= 2")
    rows0, width0, b0, _T0 = cell_dims(sch, t_min)
    rowsD, widthD, _bD, _TD = cell_dims(sch, t_D)
    require(rows0 >= 3, "[L1.rows_min] rows(t_min) >= 3 fails")
    require(rows0 >= max(401, k0 + 1), "[L1.rows_k0] rows(t_min) >= max(401, k0+1) fails")
    require(rows0 <= width0 and rowsD <= widthD, "[L1.rows_le_width] rows <= width fails at an endpoint")
    require(widthD <= WIDTH_CAP, "[L1.width_cap] width(t_D) <= 200000000 fails")
    require(rows0 <= b0, "[L1.rows_le_b] rows(t_min) <= b(t_min) fails")
    require(1 + rows0 * rows0 <= width0 * width0, "[L1.strip_disk_lower] 1 + rows^2 <= width^2 fails at t_min")
    s = sch["slope_offset"]
    require(s > 2, "[L1.slope_offset] slope_offset must exceed 2")
    a2 = s - 2
    a1 = 2 - 2 * s
    a0 = 2 * s
    require(a2 > 0 and a1 * a1 - 4 * a2 * a0 < 0,
            "[L1.quadratic] (s-2)t^2 + (2-2s)t + 2s is not positive definite")
    cap = max(t_min ** 3, t_D + s)
    require(t_min ** 3 <= cap, "[L1.cap] t_min^3 <= cap fails")
    sn = sch["slope_num"]
    sd = sch["slope_den"]
    require(sn * cap <= K * sd, "[L1.K_domination] slope_num*cap <= K*slope_den fails")
    require((sn * t_min ** 3 + sd - 1) // sd <= K, "[L1.K_d1] slope(1) <= K fails")
    require((K * sd - sn * cap) * 2 >= sd - 1, "[L1.K_d2] 2*(K*den - num*cap) >= den - 1 fails")
    return {"t_D": t_D, "cap": cap, "K_margin": K * sd - sn * cap,
            "rows0": rows0, "width0": width0, "b0": b0, "widthD": widthD}


def layer1_exhaustive(sch, conv, parts, d1):
    Q = sch["param_den"]
    two_q = 2 * Q
    Mc = sch["Mc_num"]
    Wc = sch["Wc_num"]
    bs = sch["bs_num"]
    sn = sch["slope_num"]
    sd = sch["slope_den"]
    t_min = sch["t_min"]
    t_D = d1["t_D"]
    cap = d1["cap"]
    D = conv["D"]
    K = conv["K"]
    next_d = 1
    for t in range(t_min, t_D + 1):
        rows = 2 * ((Mc * t) // two_q) + 1
        width = 2 * ((Wc * t) // two_q) + 1
        b = (bs * t) // Q
        if (rows < 3 or rows > width or width > WIDTH_CAP or rows > b
                or 1 + rows * rows > width * width):
            raise VerificationError("[L1.diskcell_all_t] DiskCell.valid fails at t=" + str(t))
        dmin = 1 if t == t_min else (t - 1) * (t - 1) + 1
        dmax = t * t if t < t_D else D
        if dmin != next_d or dmin > dmax:
            raise VerificationError("[L1.cover] d-ranges do not tile [1, D] at t=" + str(t))
        next_d = dmax + 1
        t3 = t * t * t
        if t3 > cap * dmin:
            raise VerificationError("[L1.t3_domination] t^3 > cap*d_min at t=" + str(t))
        if (sn * t3 + sd - 1) // sd > K * dmin:
            raise VerificationError("[L1.slope_K] cell.slope > K*d_min at t=" + str(t))
    require(next_d == D + 1, "[L1.cover_end] d-ranges do not end at D")
    sample = set(parts)
    sample.update(range(t_min, min(t_min + 64, t_D + 1)))
    sample.update(range(max(t_min, t_D - 63), t_D + 1))
    for t in sorted(sample):
        dmin = 1 if t == t_min else (t - 1) * (t - 1) + 1
        dmax = t * t if t < t_D else D
        require(t_of_d(t_min, dmin) == t and t_of_d(t_min, dmax) == t,
                "[L1.t_of_d] t(d) disagrees with the d-range at t=" + str(t))
        if dmin > 1:
            require(t_of_d(t_min, dmin - 1) == t - 1, "[L1.t_of_d] t(d) boundary wrong at t=" + str(t))
    return t_D - t_min + 1


# ---------------------------------------------------------------------------
# Layer 4: concrete_conversion
# ---------------------------------------------------------------------------
def layer4(conv, prior):
    D = conv["D"]
    K = conv["K"]
    U = conv["U"]
    c = conv["c"]
    m = conv["m"]
    J = conv["J"]
    require(m >= 10 ** 9, "[L4.m_min] m >= 10^9 fails")
    require(0 <= K <= U, "[L4.K_range] 0 <= K <= U fails")
    require(10 * K + 100 <= (U - K) * 10 ** 6, "[L4.gap] 10K + 100 <= (U-K)*10^6 fails")
    require(J == U * D + c * K * m + 1, "[L4.J_identity] J == U*D + c*K*m + 1 fails")
    require(625 * J < 208 * D * m, "[L4.ratio] 625*J < 208*D*m fails")
    require(J < prior, "[L4.prior] J < prior_record_bound fails")
    return 208 * D * m - 625 * J


# ---------------------------------------------------------------------------
# Layer 2: Gauss-circle prefix and Lemma 2 constants
# ---------------------------------------------------------------------------
def gauss_prefix(k0):
    R = isqrt(k0) + 5
    norms = []
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if x != 0 or y != 0:
                norms.append(x * x + y * y)
    norms.sort()
    need = k0 - 1
    require(len(norms) >= need, "[L2.gauss_box] enumeration box too small")
    sel = norms[:need]
    nmax = sel[-1]
    require(nmax <= R * R, "[L2.gauss_complete] prefix radius exceeds enumeration box")

    def count_le(n):
        if n <= 0:
            return 0
        r = isqrt(n)
        tot = 0
        for x in range(-r, r + 1):
            tot += 2 * isqrt(n - x * x) + 1
        return tot - 1

    require(count_le(nmax - 1) < need <= count_le(nmax),
            "[L2.gauss_count] independent lattice count disagrees with the sorted prefix")
    mult = {}
    for n in sel:
        mult[n] = mult.get(n, 0) + 1
    Lsum = coerce(0)
    S1 = coerce(0)
    S2 = coerce(0)
    for n in sorted(mult):
        cnt = mult[n]
        Lsum = Lsum + cnt * ln_int(n)
        S1 = S1 + cnt * div(1, iv_sqrt(coerce(n)))
        S2 = S2 + cnt * rat(1, n)
    return div(Lsum, 2), S1, S2, nmax, len(mult)


def layer2(sch):
    k0 = sch["lattice_k0"]
    key = ("lemma2", k0)
    if key in CONST:
        return CONST[key]
    init_constants()
    elementary_self_tests()
    Lp, S1p, S2p, nmax, ndist = gauss_prefix(k0)
    pi = CONST["pi"]
    eta0 = iv_sqrt(div(pi, 2 * (k0 + 1)))
    one_m = 1 - eta0
    require(one_m.lo > 0, "[L2.eta0] eta0 < 1 fails")
    CL = div(iv_sqrt(2 * pi), one_m)
    BL = div(k0 * (ln_int(k0) - 1) - (k0 - 1) * iv_ln(pi), 2) - Lp
    C1 = div(2 * iv_sqrt(pi), one_m)
    C2 = div(pi, iv_sq(one_m))
    consts = {"pi": pi, "ln2": CONST["ln2"], "Lp": Lp, "S1p": S1p, "S2p": S2p,
              "eta0": eta0, "CL": CL, "BL": BL, "C1": C1, "C2": C2,
              "k0": k0, "nmax": nmax, "ndistinct": ndist}
    for name in ("Lp", "S1p", "S2p", "eta0", "CL", "BL", "C1", "C2"):
        require(consts[name].width() < 10 ** 9, "[L2.width] enclosure too wide: " + name)
    CONST[key] = consts
    return consts


# ---------------------------------------------------------------------------
# Layer 3: per-box quantities and integer-to-box link
# ---------------------------------------------------------------------------
def layer3_link(sch, t_lo, t_hi):
    Q = sch["param_den"]
    two_q = 2 * Q
    Mc = sch["Mc_num"]
    Wc = sch["Wc_num"]
    bs = sch["bs_num"]
    Tn = sch["T_num"]
    qt = Q * t_lo
    M_lo = Mc * t_lo - Q
    M_hi = Mc * t_lo + Q
    Wd_lo = Wc * t_lo - Q
    Wd_hi = Wc * t_lo + Q
    B_lo = bs * t_lo - Q
    T_lo = Tn * t_lo - Q
    for t in range(t_lo, t_hi + 1):
        rows = 2 * ((Mc * t) // two_q) + 1
        width = 2 * ((Wc * t) // two_q) + 1
        b = (bs * t) // Q
        tc = (Tn * t) // Q
        if not (M_lo * t <= rows * qt <= M_hi * t
                and Wd_lo * t <= width * qt <= Wd_hi * t
                and B_lo * t <= b * qt and b * Q <= bs * t
                and T_lo * t <= tc * qt and tc * Q <= Tn * t):
            raise VerificationError("[L3.link] integer cell at t=" + str(t) + " escapes box ["
                                    + str(t_lo) + ", " + str(t_hi) + "]")
    return t_hi - t_lo + 1


def box_basics(sch, t_lo, t_hi):
    Q = sch["param_den"]
    Mc = rat(sch["Mc_num"], Q)
    bs = rat(sch["bs_num"], Q)
    T = rat(sch["T_num"], Q)
    half_Wc = rat(sch["Wc_num"], 2 * Q)
    half_Mc = rat(sch["Mc_num"], 2 * Q)
    half = rat(1, 2)
    t_iv = Iv(t_lo * S, t_hi * S)
    e0 = rat(1, t_lo)
    e = div(1, t_iv)
    e2 = iv_sq(e)
    pad = div(iv_sqrt(coerce(2)), 2)
    ri = half_Wc - (half + pad) * e0
    ro = half_Wc + (rat(51, 100) + pad) * e0
    hi = half_Mc - e0
    ho = half_Mc + half * e0
    T_iv = Iv((T - e0).lo, T.hi)
    bs_iv = Iv((bs - e0).lo, bs.hi)
    M_norm_iv = Iv((Mc - e0).lo, (Mc + e0).hi)
    x_iv = T_iv * (10 ** 6) * t_iv
    b_iv = bs_iv * t_iv
    K_iv = M_norm_iv * t_iv + 4
    rad_iv = Iv((half_Wc - half * e0).lo, (half_Wc + half * e0).hi)
    r_iv = Iv((half_Wc + half * rat(1, t_hi)).lo, (half_Wc + rat(3, 2) * e0).hi)
    require(ri.lo > 0 and hi.lo > 0, "[L3.box] inner radius and half-height must be positive")
    require(x_iv.lo > 0 and M_norm_iv.lo > 0 and (bs_iv + e).lo > 0,
            "[L3.box] division denominators must be positive")
    return {"t_lo": t_lo, "t_hi": t_hi, "t_iv": t_iv, "e0": e0, "e": e, "e2": e2,
            "pad": pad, "ri": ri, "ro": ro, "hi": hi, "ho": ho, "T_iv": T_iv,
            "bs_iv": bs_iv, "M_norm_iv": M_norm_iv, "x_iv": x_iv, "b_iv": b_iv,
            "K_iv": K_iv, "rad_iv": rad_iv, "r_iv": r_iv, "schedule": sch}


def layer3_prechecks(sch, parts):
    boxes = []
    cells = 0
    for i in range(len(parts) - 1):
        cells += layer3_link(sch, parts[i], parts[i + 1])
        boxes.append(box_basics(sch, parts[i], parts[i + 1]))
    return boxes, cells


def strip_quantities(bb, consts, ai, ao, mo):
    """N_iv, m2_iv, n_iv, s1_norm_iv, s2_norm_iv exactly as the spec states."""
    require(ai.lo > 0, "[L3.strip] area lower bound must be positive")
    N_iv = Iv(ai.lo, ao.hi)
    q = div(mo, ai)
    require(q.hi >= 0, "[L3.strip] moment ratio must be nonnegative")
    m2_iv = Iv(0, q.hi)
    e = bb["e"]
    e2 = bb["e2"]
    t_iv = bb["t_iv"]
    n_iv = N_iv - e2
    s1 = div(consts["S1p"] * e2 + consts["C1"] * iv_sqrt(N_iv) * e, 2)
    s2 = div(consts["S2p"] * e2 + consts["C2"] * iv_ln(N_iv * t_iv * t_iv) * e2, 4)
    return {"N_iv": N_iv, "m2_iv": m2_iv, "n_iv": n_iv, "s1_norm_iv": s1, "s2_norm_iv": s2}


def a_z_terms(bb, rL, lam):
    """A_iv, Z_iv, out_iv exactly as the spec states."""
    M = bb["M_norm_iv"]
    bsv = bb["bs_iv"]
    x = bb["x_iv"]
    e = bb["e"]
    inv_x = div(1, x)
    A = div(rL * M, bsv + e) + inv_x
    Z = div(4 * A * bsv + 3 * div(bsv, x), M) + inv_x
    return {"A_iv": A, "Z_iv": Z, "out_iv": lam * bb["r_iv"]}


def clip_area_moment(R, h):
    """Clipped disk: u = asin(h/R); area = R^2 (2u + sin 2u);
    moment = R^4 (u + sin(2u)/3 - sin(4u)/12)."""
    R = coerce(R)
    h = coerce(h)
    require(R.lo > 0, "[L3.clip] radius must be positive")
    u = iv_asin(div(h, R))
    s2u = iv_sin(2 * u)
    s4u = iv_sin(4 * u)
    R2 = iv_sq(R)
    area = R2 * (2 * u + s2u)
    moment = iv_sq(R2) * (u + div(s2u, 3) - div(s4u, 12))
    return area, moment


HELPERS = {
    "Iv": Iv, "coerce": coerce, "rat": rat, "div": div, "hull": hull,
    "sqrt": iv_sqrt, "sq": iv_sq, "ln": iv_ln, "ln_int": ln_int,
    "sin": iv_sin, "cos": iv_cos, "atan": iv_atan, "asin": iv_asin,
    "strip_quantities": strip_quantities, "a_z_terms": a_z_terms,
    "clip_area_moment": clip_area_moment, "max": iv_max,
    "require": require, "S": S,
}


# ---------------------------------------------------------------------------
# Layer 3: DiskCell.Margins (prajaybasu/gamma-measure,
# PALOMAR-2026-11-29-000123 v1), formulas as supplied with the task.
# ---------------------------------------------------------------------------
def margin_constants():
    key = "margin_consts"
    if key in CONST:
        return CONST[key]
    init_constants()
    mc = {
        "lx": ln_ratio(5, 4),
        "ln3": ln_int(3),
        "ln4": ln_int(4),
        "ln8": ln_int(8),
        "ln64": ln_int(64),
        "ln87": ln_ratio(8, 7),
        "rs_const": rat(103883, 100000),
    }
    CONST[key] = mc
    return mc


def upstream_margins(bb, consts, H=None):
    sch = bb["schedule"]
    tag = " on box [" + str(bb["t_lo"]) + ", " + str(bb["t_hi"]) + "]"
    mc = margin_constants()

    # Constants
    require(sch["rank_tenths"] > 10, "[L3.rank] rank_tenths must exceed 10")
    rL = rat(sch["rank_tenths"], 10)
    lam = rat(sch["outer_tenths"], 10)
    q = rat(10, sch["rank_tenths"] - 10)
    pi = consts["pi"]
    lx = mc["lx"]
    ln3 = mc["ln3"]
    ln4 = mc["ln4"]
    ln8 = mc["ln8"]
    ln64 = mc["ln64"]
    ln87 = mc["ln87"]
    rs_const = mc["rs_const"]
    million = 10 ** 6
    d_iv = Iv(0, S)
    m1_iv = coerce(0)
    omega_iv = Iv(2 * S, 6 * S)
    slope_iv = rat(sch["slope_num"], sch["slope_den"])
    half = rat(1, 2)
    CL = consts["CL"]
    BL = consts["BL"]

    # Box quantities
    t_iv = bb["t_iv"]
    e = bb["e"]
    e2 = bb["e2"]
    ri = bb["ri"]
    ro = bb["ro"]
    hi = bb["hi"]
    ho = bb["ho"]

    require(0 < ri.lo, "[L3.geometry] 0 < ri.lo fails" + tag)
    require(0 < ro.lo, "[L3.geometry] 0 < ro.lo fails" + tag)
    require(0 <= hi.lo, "[L3.geometry] 0 <= hi.lo fails" + tag)
    require(hi.hi < ri.lo, "[L3.geometry] hi.hi < ri.lo fails" + tag)
    require(ho.hi < ro.lo, "[L3.geometry] ho.hi < ro.lo fails" + tag)

    ai, _mi = clip_area_moment(ri, hi)
    ao, mo = clip_area_moment(ro, ho)
    require(ai.lo > 0, "[L3.area] ai.lo > 0 fails" + tag)
    sq = strip_quantities(bb, consts, ai, ao, mo)
    N_iv = sq["N_iv"]
    m2_iv = sq["m2_iv"]
    n_iv = sq["n_iv"]
    s1_norm_iv = sq["s1_norm_iv"]
    s2_norm_iv = sq["s2_norm_iv"]
    require(n_iv.lo > 0, "[L3.n_pos] n_iv.lo > 0 fails" + tag)

    T_iv = bb["T_iv"]
    bs_iv = bb["bs_iv"]
    M_norm_iv = bb["M_norm_iv"]
    T_million_iv = T_iv * million
    x_iv = T_million_iv * t_iv
    b_iv = bs_iv * t_iv
    K_iv = M_norm_iv * t_iv + 4
    require(T_million_iv.lo > 0 and x_iv.lo > 0 and b_iv.lo > 0 and K_iv.lo > 0,
            "[L3.positivity] T, x, b, K must be positive" + tag)

    az = a_z_terms(bb, rL, lam)
    A_iv = az["A_iv"]
    Z_iv = az["Z_iv"]
    out_iv = az["out_iv"]

    # rho, col, ell, cost
    rho_iv = ln4 + A_iv * lx + div(bs_iv * iv_ln(4 * K_iv), T_million_iv)
    col_iv = A_iv * lx + div(bs_iv, T_iv) + div(bs_iv * iv_ln(3 * K_iv), T_million_iv)
    ell_iv = ln4 + rs_const * (1 + iv_ln(b_iv))

    one_plus_q = 1 + q
    cost_iv = (
        d_iv * (one_plus_q * col_iv + (Z_iv + q) * ell_iv)
        + q * rho_iv * e2
        + div(one_plus_q * (d_iv + e2) * iv_ln((A_iv * x_iv + 1) * (b_iv + 1)), 2 * x_iv)
        + div(ln3 * e2, x_iv)
    )

    # rad, r (out_iv = lam * r_iv comes from a_z_terms)
    rad_iv = bb["rad_iv"]
    r_iv = bb["r_iv"]

    def sigma(wv):
        return ln8 * e2 + div(pi * iv_sq(wv + div(e, omega_iv)), 2)

    cf_iv = 2 * A_iv + div(bs_iv, T_million_iv)
    growth_iv = (
        cf_iv * sigma(out_iv)
        + A_iv * ln3 * e2
        + div(bs_iv, T_million_iv) * iv_ln(1 + 2 * omega_iv * t_iv * out_iv) * e2
    )
    common_iv = (
        cf_iv * sigma(r_iv)
        + A_iv * lx * e2
        + div((ln87 + iv_ln(b_iv)) * e2, x_iv)
        + div(bs_iv, T_million_iv) * iv_ln(4 * K_iv) * e2
    )

    # gain
    def V(wv):
        return iv_sq(wv) + m2_iv + 2 * wv * m1_iv

    vs_iv = div(1, iv_sq(lam) * r_iv)
    denom_vs = 1 - vs_iv * rad_iv
    require(denom_vs.lo > 0, "[L3.denom_vs] denom_vs.lo > 0 fails" + tag)
    gain_iv = N_iv * (iv_ln(div(out_iv, iv_sqrt(V(r_iv))))
                      - vs_iv * m1_iv
                      - div(iv_sq(vs_iv) * m2_iv, 2 * denom_vs))

    # hermite, err
    sqrt_N_e_iv = iv_sqrt(N_iv) * e

    def X(wv):
        arg = div((1 + div(e2, n_iv)) * pi * V(wv), n_iv)
        return (n_iv * (div(iv_ln(arg), 2) + half)
                + CL * sqrt_N_e_iv
                + e2 * (BL + iv_ln(omega_iv * (wv + rad_iv) * t_iv)))

    hermite_iv = (iv_max(X(r_iv), X(out_iv) - gain_iv)
                  + s1_norm_iv + s2_norm_iv
                  + div(iv_ln(2 * N_iv * iv_sq(t_iv) * iv_sq(x_iv)) * e2, x_iv))
    err_iv = iv_max(hermite_iv + ln64 * e2, Z_iv * ln64 * e2) + common_iv

    return {"gain": gain_iv, "cost": cost_iv, "growth": growth_iv,
            "err": err_iv, "slope": slope_iv, "N": N_iv, "m2": m2_iv}


def layer3_margins(ctx, verbose):
    consts = ctx["consts"]
    worst1 = None
    worst2 = None
    for bb in ctx["boxes"]:
        out = upstream_margins(bb, consts, HELPERS)
        require(isinstance(out, dict), "[L3.port] upstream_margins must return a dict")
        for key in ("gain", "cost", "growth", "err", "slope"):
            require(isinstance(out.get(key), Iv), "[L3.port] missing Iv entry: " + key)
        tag = " on box [" + str(bb["t_lo"]) + ", " + str(bb["t_hi"]) + "]"
        slack1 = out["gain"] - out["cost"] - out["growth"]
        require(slack1.lo > 0, "[L3.slack1] gain - cost - growth > 0 fails" + tag
                + " (slack1.lo = " + fmt_short(slack1.lo) + ")")
        slack2 = out["slope"] - (bb["T_iv"] + div(bb["e"], 10 ** 6)) * (out["cost"] + out["err"])
        require(slack2.lo > 0, "[L3.slack2] slope - (T + e/10^6)(cost + err) > 0 fails" + tag
                + " (slack2.lo = " + fmt_short(slack2.lo) + ")")
        if worst1 is None or slack1.lo < worst1[0]:
            worst1 = (slack1.lo, bb["t_lo"], bb["t_hi"])
        if worst2 is None or slack2.lo < worst2[0]:
            worst2 = (slack2.lo, bb["t_lo"], bb["t_hi"])
        if verbose:
            print("    box [" + str(bb["t_lo"]) + ", " + str(bb["t_hi"]) + "]  slack1.lo = "
                  + fmt_short(slack1.lo) + "  slack2.lo = " + fmt_short(slack2.lo))
    require(len(ctx["boxes"]) > 0, "[L3.boxes] no boxes to check")
    return len(ctx["boxes"]), worst1, worst2


# ---------------------------------------------------------------------------
# Driver for Layers 0, 1, 2, 4 and the Layer 3 prechecks
# ---------------------------------------------------------------------------
def verify_implemented(w, verbose):
    sch, conv, parts = layer0_schema(w)
    if verbose:
        print("L0  schema and plain-int typing ........................ PASS")
    d1 = layer1_cheap(sch, conv, parts)
    margin4 = layer4(conv, w["prior_record_bound"])
    nt = layer1_exhaustive(sch, conv, parts, d1)
    if verbose:
        print("L1  t_D = " + str(d1["t_D"]) + ", cap = " + str(d1["cap"])
              + ", K*den - num*cap = " + str(d1["K_margin"]))
        print("    rows(t_min) = " + str(d1["rows0"]) + ", width(t_min) = " + str(d1["width0"])
              + ", b(t_min) = " + str(d1["b0"]) + ", width(t_D) = " + str(d1["widthD"]))
        print("    DiskCell.valid and domination checked at all " + str(nt) + " integer t .. PASS")
        print("L4  concrete_conversion; 208*D*m - 625*J = " + str(margin4) + " ...... PASS")
    consts = layer2(sch)
    if verbose:
        print("L2  elementary-function self-tests ..................... PASS")
        print("    Gauss prefix: k0-1 = " + str(consts["k0"] - 1) + " points, max norm "
              + str(consts["nmax"]) + ", " + str(consts["ndistinct"]) + " distinct norms")
        for name in ("pi", "Lp", "S1p", "S2p", "eta0", "CL", "BL", "C1", "C2"):
            print("    " + name.ljust(5) + fmt(consts[name]))
    boxes, cells = layer3_prechecks(sch, parts)
    if verbose:
        print("L3  " + str(len(boxes)) + " boxes; " + str(cells)
              + " integer cells proven inside their box enclosures .. PASS")
    return {"schedule": sch, "conversion": conv, "parts": parts,
            "consts": consts, "boxes": boxes}


# ---------------------------------------------------------------------------
# Negative controls
# ---------------------------------------------------------------------------
def _rj(w):
    cv = w["conversion"]
    cv["J"] = cv["U"] * cv["D"] + cv["c"] * cv["K"] * cv["m"] + 1


def _nc01(w):
    w["conversion"]["J"] += 1


def _nc02(w):
    w["conversion"]["D"] += 1
    _rj(w)


def _nc03(w):
    w["conversion"]["K"] -= 1
    _rj(w)


def _nc04(w):
    w["conversion"]["c"] = 5
    _rj(w)


def _nc05(w):
    w["conversion"]["m"] = 10 ** 9 - 1
    _rj(w)


def _nc06(w):
    w["prior_record_bound"] = w["conversion"]["J"]


def _nc07(w):
    w["t_partition"][-1] -= 1


def _nc08(w):
    p = w["t_partition"]
    p[3], p[4] = p[4], p[3]


def _nc09(w):
    w["schedule"]["slope_offset"] = 2


def _nc10(w):
    w["schedule"]["lattice_k0"] = 2000


def _nc11(w):
    w["schedule"]["Mc_num"] = w["schedule"]["Wc_num"] + 1


def _nc12(w):
    w["conversion"]["U"] += 10 ** 6
    _rj(w)


def _nc13(w):
    cv = w["conversion"]
    cv["U"] = cv["K"] + cdiv(10 * cv["K"] + 100, 10 ** 6) - 1
    _rj(w)


def _nc14(w):
    w["schedule"]["rank_tenths"] = True


def _nc15(w):
    w["schedule"]["t_min"] -= 1


def _nc16(w):
    # Deflate Wc_num to just above Mc_num: every L0/L1/L4 check and the L3
    # geometry checks still hold, but the strip area N (hence gain) shrinks
    # while cost is unchanged, so slack1 goes negative.
    w["schedule"]["Wc_num"] = w["schedule"]["Mc_num"] + 200


def _nc17(w):
    # Deflate slope_num to a quarter: K domination still holds (slope is
    # smaller), slack1 is untouched, but slope < T*(cost + err) so slack2 < 0.
    w["schedule"]["slope_num"] = w["schedule"]["slope_num"] // 4


CONTROLS = (
    ("J off by one", "[L4.J_identity]", _nc01, False),
    ("D bumped, J recomputed", "[L1.partition_end]", _nc02, False),
    ("K below slope domination, J recomputed", "[L1.K_domination]", _nc03, False),
    ("c = 5, J recomputed", "[L1.c]", _nc04, False),
    ("m below 10^9, J recomputed", "[L4.m_min]", _nc05, False),
    ("prior record not beaten", "[L4.prior]", _nc06, False),
    ("partition stops short of t_D", "[L1.partition_end]", _nc07, False),
    ("partition not increasing", "[L1.partition_order]", _nc08, False),
    ("slope_offset = 2", "[L1.slope_offset]", _nc09, False),
    ("k0 too large for rows(t_min)", "[L1.rows_k0]", _nc10, False),
    ("Mc_num > Wc_num", "[L1.Mc_le_Wc]", _nc11, False),
    ("U inflated, 625J >= 208Dm", "[L4.ratio]", _nc12, False),
    ("U - K gap too small", "[L4.gap]", _nc13, False),
    ("bool masquerading as int", "[L0.type]", _nc14, False),
    ("t_min off by one", "[L1.partition_start]", _nc15, False),
    ("Wc_num deflated to Mc_num + 200 (L3 slack1)", "[L3.slack1]", _nc16, True),
    ("slope_num deflated to a quarter (L3 slack2)", "[L3.slack2]", _nc17, True),
)


def run_negative_controls(w):
    base = json.dumps(w)
    n = 0
    n_l3 = 0
    for name, tag, fn, run_l3 in CONTROLS:
        wm = json.loads(base)
        fn(wm)
        try:
            ctx = verify_implemented(wm, False)
            if run_l3:
                layer3_margins(ctx, False)
        except VerificationError as exc:
            require(tag in str(exc), "[NC] control '" + name + "' raised the wrong error: " + str(exc))
            n += 1
            if run_l3:
                n_l3 += 1
            print("NC  " + str(n).rjust(2) + "  caught  " + name + "  " + tag)
            continue
        raise VerificationError("[NC] negative control not caught: " + name)
    target = '"Mc_num": ' + str(w["schedule"]["Mc_num"])
    require(target in base, "[NC] float-smuggling control could not locate Mc_num")
    bad = base.replace(target, target + ".5", 1)
    try:
        parse_witness_text(bad)
    except VerificationError as exc:
        require("[L0.float]" in str(exc), "[NC] float control raised the wrong error: " + str(exc))
        n += 1
        print("NC  " + str(n).rjust(2) + "  caught  float literal in witness JSON  [L0.float]")
    else:
        raise VerificationError("[NC] float-smuggling control not caught")
    require(n == len(CONTROLS) + 1, "[NC] not every negative control ran")
    require(n_l3 >= 2, "[NC] fewer than 2 Layer 3 negative controls ran")
    return n


# ---------------------------------------------------------------------------
# AST self-audit
# ---------------------------------------------------------------------------
ALLOWED_IMPORTS = ("ast", "json", "sys")
BANNED_NAMES = ("float", "complex", "eval", "exec", "compile", "__import__")


def self_audit():
    try:
        path = __file__
    except NameError:
        raise VerificationError("[AUDIT] __file__ unavailable; cannot self-audit")
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    counts = {"float_literals": 0, "ast_Div": 0, "ast_Assert": 0,
              "forbidden_imports": 0, "banned_names": 0, "negative_pow": 0}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            counts["float_literals"] += 1
        elif isinstance(node, ast.Div):
            counts["ast_Div"] += 1
        elif isinstance(node, ast.Assert):
            counts["ast_Assert"] += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] not in ALLOWED_IMPORTS:
                    counts["forbidden_imports"] += 1
        elif isinstance(node, ast.ImportFrom):
            if node.level or (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                counts["forbidden_imports"] += 1
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            counts["banned_names"] += 1
        elif isinstance(node, ast.Attribute) and node.attr in BANNED_NAMES:
            counts["banned_names"] += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            r = node.right
            if isinstance(r, ast.UnaryOp) and isinstance(r.op, ast.USub):
                counts["negative_pow"] += 1
            elif isinstance(r, ast.Constant) and is_int(r.value) and r.value < 0:
                counts["negative_pow"] += 1
    for key in sorted(counts):
        require(counts[key] == 0, "[AUDIT." + key + "] self-audit found " + str(counts[key]))
    return counts


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main(argv):
    print("verify_c7b_v1.py  integer interval scale 10**" + str(SCALE_DIGITS)
          + "  flags: optimize=" + str(sys.flags.optimize) + " isolated="
          + str(sys.flags.isolated) + " no_site=" + str(sys.flags.no_site))
    try:
        counts = self_audit()
        print("AUDIT  " + ", ".join(k + "=" + str(counts[k]) for k in sorted(counts)) + "  PASS")
        w, src = load_witness(argv)
        print("witness: " + src)
        ctx = verify_implemented(w, True)
        print("L3  DiskCell.Margins per box:")
        nb, worst1, worst2 = layer3_margins(ctx, True)
        print("    min slack1.lo = " + fmt_short(worst1[0]) + " on box [" + str(worst1[1])
              + ", " + str(worst1[2]) + "]; min slack2.lo = " + fmt_short(worst2[0])
              + " on box [" + str(worst2[1]) + ", " + str(worst2[2]) + "]")
        print("L3  slack1 > 0 and slack2 > 0 on all " + str(nb) + " boxes ..... PASS")
        n = run_negative_controls(w)
        print("NC  " + str(n) + " planted errors all caught ............... PASS")
    except VerificationError as exc:
        print("RESULT: FAIL  " + str(exc))
        return 1
    except Exception as exc:
        print("RESULT: FAIL  unexpected " + type(exc).__name__ + ": " + str(exc))
        return 1
    print("RESULT: PASS  C_7b Pin2026-7b: J = " + str(w["conversion"]["J"])
          + " < prior " + str(w["prior_record_bound"]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
