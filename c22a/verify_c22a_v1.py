#!/usr/bin/env python3
"""verify_c22a_v1.py -- standalone exact verifier for cert_c22a.json (C_22a upper bound).

Run:  python3 -B -O -I -S verify_c22a_v1.py [path/to/cert_c22a.json]

Arithmetic: Python integers and fractions.Fraction only. No floating point, no true
division, no assert statements (so -O removes nothing), standard library only.

WHAT IS CHECKED BY COMPUTATION
  1. F, Phi, A, U, X, K built as exact integer polynomials; K = (1 - r) * E exactly.
  2. F > 0 on [0,1]; Phi > 0 and E > 0 on [0,1]^2 (exact Bernstein subdivision).
  3. (A, U) has no common zero on [0,1]^2; U(r,0) has exactly one root on (0,1), it is
     simple with U_r(r,0) < 0, and A(r,0) > 0 on the interval that contains it.
  4. V/pi exactly, and H_lo/pi exactly, where H_lo <= H by the pointwise inequality
     sqrt(E) - (3 E P^2 - E^2 P^6)/2 = sqrt(E) (t - 1)^2 (t + 2)/2 >= 0, t = sqrt(E) P^2.
  5. 12 * pi_hi * (V/pi)^4 < target^4 * (H_lo/pi)^3 with pi < pi_hi (Machin).

WHAT IS TAKEN AS INPUT (not re-derived here)
  The analytic reduction (Gu 2026, Section 2): the formulas for A, U, X, K, V and H in
  terms of F and Phi, the critical-point criterion, and
  C^4 <= 12 V^4 / H^3 = 12 pi (V/pi)^4 / (H/pi)^3.

COORDINATES
  Internally x = 2r - 1 and y = 2w - 1, so T_k^*(r) = T_k(x). A bivariate polynomial p is
  stored as p[j][i] = coefficient of y^j x^i. Integer scalings used below:
    Fh  = D F             Phi2 = 2 D Phi        A2 = 2 D A        U4 = 4 D U
    X8  = 8 D^2 X         K64  = 64 D^4 K       Eq = 32 D^4 E     Ph = Z P

STATUS NOTE: this file was written without being executed against the certificate; its
first run is also its first test.
"""

import ast
import json
import os
import sys
import time
from fractions import Fraction
from operator import add, mul, sub

PROBLEM = "C_22a_upper_bound"
MODEL = "ModelA_pure_rw_segment_on_axis"
PREVIOUS_NUM = 856883943          # Tir2026-22a-v4
PREVIOUS_DEN = 100000000

MAX_DEPTH = 80
MAX_BOXES = 400000
CROSSING_DEPTH = 10

ALLOWED_IMPORTS = {"ast", "json", "os", "sys", "time", "fractions", "operator"}
BANNED_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}
BANNED_ATTRS = {"truediv", "itruediv", "__truediv__", "__rtruediv__", "__itruediv__"}


class VerificationError(Exception):
    """Raised whenever any part of the verification fails."""


def need(condition, message):
    if not condition:
        raise VerificationError(message)


# ---------------------------------------------------------------------------
# AST self-audit
# ---------------------------------------------------------------------------

def audit_source(source):
    tree = ast.parse(source)
    count = 0
    for node in ast.walk(tree):
        count += 1
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ not in ("float", "complex"),
                 "AST audit: non-integer numeric literal")
        elif isinstance(node, ast.Div):
            raise VerificationError("AST audit: true division")
        elif isinstance(node, ast.Assert):
            raise VerificationError("AST audit: assert statement")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                need(alias.name in ALLOWED_IMPORTS,
                     "AST audit: forbidden import " + alias.name)
        elif isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module in ALLOWED_IMPORTS,
                 "AST audit: forbidden import " + str(node.module))
            for alias in node.names:
                need(alias.name not in BANNED_ATTRS and alias.name != "*",
                     "AST audit: forbidden imported name " + alias.name)
        elif isinstance(node, ast.Name):
            need(node.id not in BANNED_NAMES,
                 "AST audit: forbidden name " + node.id)
        elif isinstance(node, ast.Attribute):
            need(node.attr not in BANNED_ATTRS,
                 "AST audit: forbidden attribute " + node.attr)
    return count


def self_audit():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as handle:
        count = audit_source(handle.read())
    # The auditor itself must flag each forbidden construct.
    for snippet in ("a = 1.5", "a = b / c", "a /= b", "assert a", "import math",
                    "from numpy import array", "a = float(b)"):
        flagged = False
        try:
            audit_source(snippet)
        except VerificationError:
            flagged = True
        need(flagged, "AST audit failed to flag: " + snippet)
    return count


# ---------------------------------------------------------------------------
# Certificate parsing
# ---------------------------------------------------------------------------

def _reject_number(token):
    raise VerificationError("certificate contains a non-integer number: " + str(token))


def _unique_pairs(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "duplicate key in certificate: " + str(key))
        out[key] = value
    return out


def parse_certificate(text):
    try:
        cert = json.loads(text, parse_float=_reject_number,
                          parse_constant=_reject_number,
                          object_pairs_hook=_unique_pairs)
    except ValueError as exc:
        raise VerificationError("certificate is not valid JSON: " + str(exc))
    validate_schema(cert)
    return cert


def is_int(value):
    return type(value) is int


def check_matrix(matrix, rows, cols, name):
    need(type(matrix) is list and len(matrix) == rows, name + ": wrong number of rows")
    for row in matrix:
        need(type(row) is list and len(row) == cols, name + ": wrong row length")
        need(all(is_int(v) for v in row), name + ": non-integer entry")


def validate_schema(cert):
    need(type(cert) is dict, "certificate is not a JSON object")
    for key in ("problem", "model", "target_num", "target_den", "deg_F", "deg_Qr",
                "deg_Qw", "D", "f_int", "Q_int", "P_mr", "P_mw", "Z", "P_int"):
        need(key in cert, "missing certificate key: " + key)
    need(cert["problem"] == PROBLEM, "wrong problem identifier")
    need(cert["model"] == MODEL, "wrong model identifier")
    for key in ("target_num", "target_den", "D", "Z"):
        need(is_int(cert[key]) and cert[key] > 0, key + " must be a positive integer")
    for key in ("deg_F", "deg_Qr", "deg_Qw", "P_mr", "P_mw"):
        need(is_int(cert[key]) and 1 <= cert[key] <= 200, key + " out of range")
    coeffs = cert["f_int"]
    need(type(coeffs) is list and len(coeffs) == cert["deg_F"] + 1,
         "f_int: wrong length")
    need(all(is_int(v) for v in coeffs), "f_int: non-integer entry")
    check_matrix(cert["Q_int"], cert["deg_Qr"] + 1, cert["deg_Qw"] + 1, "Q_int")
    check_matrix(cert["P_int"], cert["P_mr"] + 1, cert["P_mw"] + 1, "P_int")


# ---------------------------------------------------------------------------
# Integer helpers
# ---------------------------------------------------------------------------

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm_all(values):
    out = 1
    for v in values:
        out = (out // gcd(out, v)) * v
    return out


def isqrt(n):
    need(n >= 0, "isqrt of a negative integer")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def next_pascal(row):
    return [1] + [row[k] + row[k + 1] for k in range(len(row) - 1)] + [1]


def decimal_string(value, places):
    """Truncated decimal rendering of a nonnegative Fraction (display only)."""
    scaled = value.numerator * 10 ** places // value.denominator
    digits = str(scaled).zfill(places + 1)
    return digits[:-places] + "." + digits[-places:]


# ---------------------------------------------------------------------------
# Bivariate integer polynomials, p[j][i] = coefficient of y^j x^i
# ---------------------------------------------------------------------------

def transpose(m):
    return [list(t) for t in zip(*m)]


def max_bits(p):
    return max(max(map(abs, row)) for row in p).bit_length()


def coefficient_sum(p):
    return sum(sum(row) for row in p)


def _bias(n, nbytes, half):
    return int.from_bytes(half.to_bytes(nbytes, "little") * n, "little")


def _pack(coeffs, nbytes, half, bias):
    data = b"".join([(c + half).to_bytes(nbytes, "little") for c in coeffs])
    return int.from_bytes(data, "little") - bias


def _unpack(value, n, nbytes, half, bias):
    data = (value + bias).to_bytes(n * nbytes, "little")
    return [int.from_bytes(data[k:k + nbytes], "little") - half
            for k in range(0, n * nbytes, nbytes)]


def pmul(a, b):
    """Exact product: Kronecker packing in x, schoolbook in y.

    Every product coefficient is bounded by
    max|a| * max|b| * min(x-lengths) * min(y-lengths) < half, so slots never overlap.
    """
    na, nb, ma, mb = len(a[0]), len(b[0]), len(a), len(b)
    bits = (max_bits(a) + max_bits(b) + min(na, nb).bit_length()
            + min(ma, mb).bit_length() + 2)
    nbytes = (bits + 7) >> 3
    half = 1 << (8 * nbytes - 1)
    bias_a = _bias(na, nbytes, half)
    bias_b = _bias(nb, nbytes, half)
    pa = [_pack(row, nbytes, half, bias_a) for row in a]
    pb = [_pack(row, nbytes, half, bias_b) for row in b]
    acc = [0] * (ma + mb - 1)
    for j, u in enumerate(pa):
        if u:
            for l, v in enumerate(pb):
                acc[j + l] += u * v
    nx = na + nb - 1
    bias_r = _bias(nx, nbytes, half)
    out = [_unpack(v, nx, nbytes, half, bias_r) for v in acc]
    need(coefficient_sum(a) * coefficient_sum(b) == coefficient_sum(out),
         "internal error: polynomial product check")
    return out


def pcomb(p, q, cp, cq):
    """cp * p + cq * q."""
    rows = max(len(p), len(q))
    cols = max(len(p[0]), len(q[0]))
    out = [[0] * cols for _ in range(rows)]
    for poly, c in ((p, cp), (q, cq)):
        for j, row in enumerate(poly):
            target = out[j]
            for i, v in enumerate(row):
                target[i] += c * v
    return out


def diff_x(p):
    if len(p[0]) == 1:
        return [[0] for _ in p]
    return [[i * row[i] for i in range(1, len(row))] for row in p]


def diff_y(p):
    if len(p) == 1:
        return [[0] * len(p[0])]
    return [[j * v for v in p[j]] for j in range(1, len(p))]


def peval(p, x, y):
    total = Fraction(0)
    for row in reversed(p):
        inner = Fraction(0)
        for c in reversed(row):
            inner = inner * x + c
        total = total * y + inner
    return total


def chebyshev_to_power(coeffs):
    """sum c_k T_k(x) -> power basis in x."""
    n = len(coeffs)
    out = [0] * n
    prev, cur = [1], [0, 1]
    for k, c in enumerate(coeffs):
        if k == 0:
            t = prev
        elif k == 1:
            t = cur
        else:
            nxt = [0] + [2 * v for v in cur]
            for i, v in enumerate(prev):
                nxt[i] -= v
            prev, cur = cur, nxt
            t = cur
        for i, v in enumerate(t):
            out[i] += c * v
    return out


def chebyshev2_to_power(matrix):
    """matrix[i][j] T_i(x) T_j(y) -> p[j][i] y^j x^i."""
    in_x = [chebyshev_to_power(col) for col in transpose(matrix)]
    in_y = [chebyshev_to_power(col) for col in transpose(in_x)]
    return transpose(in_y)


# ---------------------------------------------------------------------------
# Construction of Phi, A, U, X, K, E
# ---------------------------------------------------------------------------

def build_phi2(q_int, d):
    # Phi = 1 + (1 - r) Q, 1 - r = (1 - x)/2  =>  2 D Phi = 2 D + (1 - x) (D Q)
    return pcomb(pmul([[1, -1]], chebyshev2_to_power(q_int)), [[2 * d]], 1, 1)


def build_a2_u4(phi2):
    # A = Phi - (1 - w) Phi_w = Phi - (1 - y) Phi_y
    a2 = pcomb(phi2, pmul([[1], [-1]], diff_y(phi2)), 1, -1)
    # U = (2 - 3r) Phi + r (1 - r) Phi_r = [(1 - 3x) Phi + (1 - x^2) Phi_x] / 2
    u4 = pcomb(pmul([[1, -3]], phi2), pmul([[1, 0, -1]], diff_x(phi2)), 1, 1)
    return a2, u4


def build_k64(fh, a2, u4, d):
    # 8 D^2 X = Fh [(1-y) U4 - (1+x)(1+y) A2] + 2 (1-x^2)(1+y) A2 Fh_x
    inner = pcomb(pmul([[1], [-1]], u4), pmul([[1, 1], [1, 1]], a2), 1, -1)
    second = pmul(pmul([[2, 0, -2], [2, 0, -2]], a2), diff_x(fh))
    x8 = pcomb(pmul(fh, inner), second, 1, 1)
    # 64 D^4 K = 64 D^2 Fh^2 - X8^2 - 4 D^2 (1+x)^2 (1-x) (1+y) A2^2
    k64 = pcomb(pmul(fh, fh), pmul(x8, x8), 64 * d * d, -1)
    last = pmul([[1, 1, -1, -1], [1, 1, -1, -1]], pmul(a2, a2))
    return pcomb(k64, last, 1, -4 * d * d)


def divide_by_one_minus_x(k):
    """Exact quotient k / (1 - x); fails unless the remainder is identically zero."""
    quotient = []
    for row in k:
        acc = 0
        out = []
        for c in row[:-1]:
            acc += c
            out.append(acc)
        need(acc + row[-1] == 0, "K is not divisible by (1 - r)")
        quotient.append(out)
    need(pmul([[1, -1]], quotient) == k, "(1 - r) * E == K fails")
    return quotient


def chebyshev_values(n, x):
    t = [Fraction(1), x]
    dt = [Fraction(0), Fraction(1)]
    for k in range(1, n):
        t.append(2 * x * t[k] - t[k - 1])
        dt.append(2 * t[k] + 2 * x * dt[k] - dt[k - 1])
    return t[:n + 1], dt[:n + 1]


def cross_check_construction(cert, phi2, a2, u4, eq):
    """Compare the scaled polynomials with the r,w formulas at rational points."""
    d = cert["D"]
    unit = Fraction(1, d)
    n = max(cert["deg_F"], cert["deg_Qr"], cert["deg_Qw"])
    for r, w in ((Fraction(1, 3), Fraction(2, 7)),
                 (Fraction(5, 8), Fraction(1, 5)),
                 (Fraction(9, 11), Fraction(3, 4))):
        x, y = 2 * r - 1, 2 * w - 1
        tx, dtx = chebyshev_values(n, x)
        ty, dty = chebyshev_values(n, y)
        f = unit * sum(c * tx[k] for k, c in enumerate(cert["f_int"]))
        fp = unit * 2 * sum(c * dtx[k] for k, c in enumerate(cert["f_int"]))
        q = q_r = q_w = Fraction(0)
        for i, row in enumerate(cert["Q_int"]):
            s = sum(c * ty[j] for j, c in enumerate(row))
            ds = sum(c * dty[j] for j, c in enumerate(row))
            q += tx[i] * s
            q_r += 2 * dtx[i] * s
            q_w += 2 * tx[i] * ds
        q, q_r, q_w = q * unit, q_r * unit, q_w * unit
        phi = 1 + (1 - r) * q
        phi_r = (1 - r) * q_r - q
        phi_w = (1 - r) * q_w
        a = phi - (1 - w) * phi_w
        u = (2 - 3 * r) * phi + r * (1 - r) * phi_r
        big_x = f * ((1 - w) * u - r * w * a) + 2 * r * (1 - r) * w * a * fp
        k = f * f - big_x * big_x - 4 * r * r * (1 - r) * w * a * a
        need(peval(phi2, x, y) == 2 * d * phi, "cross-check failed for Phi")
        need(peval(a2, x, y) == 2 * d * a, "cross-check failed for A")
        need(peval(u4, x, y) == 4 * d * u, "cross-check failed for U")
        need(peval(eq, x, y) * (1 - r) == 32 * d ** 4 * k, "cross-check failed for E")


# ---------------------------------------------------------------------------
# Exact Bernstein subdivision (all nets are positive multiples of the true net)
# ---------------------------------------------------------------------------

def to_bernstein(a):
    """Power basis in x on [-1,1] -> positive multiple of the Bernstein coefficients.

    With s = 1 - r: x = r - s and 1 = r + s, so
    sum a_i x^i = sum a_i (r - s)^i (r + s)^(n - i) = sum N_k r^k s^(n-k),
    and the k-th Bernstein coefficient is N_k / C(n, k).
    """
    n = len(a) - 1
    acc = [a[n]]
    binom = [1]
    for i in range(n - 1, -1, -1):
        binom = next_pascal(binom)
        ai = a[i]
        acc = [p - q + ai * c for p, q, c in zip([0] + acc, acc + [0], binom)]
    scale = lcm_all(binom)
    return [v * (scale // c) for v, c in zip(acc, binom)]


def normalize(net):
    """Remove the common power of two (a positive factor)."""
    bits = 0
    for row in net:
        for v in row:
            bits |= v
    if bits == 0:
        return net
    shift = (bits & -bits).bit_length() - 1
    if shift == 0:
        return net
    return [[v >> shift for v in row] for row in net]


def bernstein_net(p):
    in_x = [to_bernstein(row) for row in p]
    in_y = [to_bernstein(col) for col in transpose(in_x)]
    return normalize(transpose(in_y))


def split_line(c):
    """Midpoint de Casteljau; both halves carry the common positive factor 2^n."""
    n = len(c) - 1
    left = [c[0] << n]
    right = [c[-1] << n]
    v = c
    for k in range(1, n + 1):
        v = list(map(add, v, v[1:]))
        left.append(v[0] << (n - k))
        right.append(v[-1] << (n - k))
    right.reverse()
    return left, right


def split_net(net, axis):
    """axis 0 halves the r-range, axis 1 halves the w-range."""
    if axis == 0:
        pairs = [split_line(row) for row in net]
        return (normalize([p[0] for p in pairs]), normalize([p[1] for p in pairs]))
    pairs = [split_line(col) for col in transpose(net)]
    return (normalize(transpose([p[0] for p in pairs])),
            normalize(transpose([p[1] for p in pairs])))


def bend(lines):
    if len(lines[0]) < 3:
        return 0
    best = 0
    for v in lines:
        d = list(map(sub, v[1:], v))
        best = max(best, max(map(abs, map(sub, d[1:], d))))
    return best


def choose_axis(net):
    nr, nw = len(net[0]) - 1, len(net) - 1
    if nw == 0:
        return 0
    if nr == 0:
        return 1
    return 0 if nr * bend(net) >= nw * bend(transpose(net)) else 1


def net_sign(net):
    if min(map(min, net)) > 0:
        return 1
    if max(map(max, net)) < 0:
        return -1
    return 0


def corners(net):
    return (net[0][0], net[0][-1], net[-1][0], net[-1][-1])


def certify_positive(name, net):
    """Strict positivity on the closed box. Returns (leaves, deepest level)."""
    stack = [(net, 0)]
    boxes = leaves = deepest = 0
    while stack:
        c, depth = stack.pop()
        boxes += 1
        need(boxes <= MAX_BOXES, name + ": box limit reached")
        # Corner coefficients are exact values (times a positive factor).
        need(min(corners(c)) > 0, name + ": not strictly positive at a box corner")
        if net_sign(c) > 0:
            leaves += 1
            deepest = max(deepest, depth)
            continue
        need(depth < MAX_DEPTH, name + ": depth limit reached")
        low, high = split_net(c, choose_axis(c))
        stack.append((high, depth + 1))
        stack.append((low, depth + 1))
    return leaves, deepest


def certify_no_common_zero(net_a, net_u):
    """On every leaf box A or U has a strict sign, so A = U = 0 has no solution."""
    stack = [(net_a, net_u, 0, 0)]
    boxes = leaves = 0
    while stack:
        a, u, kr, kw = stack.pop()
        boxes += 1
        need(boxes <= MAX_BOXES, "(A,U): box limit reached")
        if net_sign(a) != 0 or net_sign(u) != 0:
            leaves += 1
            continue
        for va, vu in zip(corners(a), corners(u)):
            need(va != 0 or vu != 0, "(A,U): common zero found")
        need(kr + kw < MAX_DEPTH, "(A,U): depth limit reached")
        axis = 0 if kr <= kw else 1
        a_low, a_high = split_net(a, axis)
        u_low, u_high = split_net(u, axis)
        nr, nw = (kr + 1, kw) if axis == 0 else (kr, kw + 1)
        stack.append((a_high, u_high, nr, nw))
        stack.append((a_low, u_low, nr, nw))
    return leaves


def certify_unique_crossing(u0, a0):
    """u0, a0: power-basis coefficients (in x) of positive multiples of U(r,0), A(r,0).

    The ordered leaves must read + ... + C ... C - ... -, with U_r < 0 on every C leaf.
    Then U(r,0) has exactly one root on [0,1] and it is simple. A(r,0) > 0 is certified
    on every C leaf. Returns the crossing interval (lo, hi).
    """
    du0 = diff_x([u0])[0]
    u, du, a = bernstein_net([u0]), bernstein_net([du0]), bernstein_net([a0])
    need(u[0][0] > 0, "U(0,0) > 0 fails")
    need(u[0][-1] < 0, "U(1,0) < 0 fails")
    stack = [(u, du, a, 0, 0)]
    labels = []
    crossing = []
    boxes = 0
    while stack:
        u, du, a, depth, k = stack.pop()
        boxes += 1
        need(boxes <= MAX_BOXES, "U(r,0): box limit reached")
        sign = net_sign(u)
        if sign > 0:
            labels.append("+")
            continue
        if sign < 0:
            labels.append("-")
            continue
        if depth >= CROSSING_DEPTH and net_sign(du) < 0:
            certify_positive("A(r,0) on the crossing interval", a)
            labels.append("C")
            crossing.append((Fraction(k, 1 << depth), Fraction(k + 1, 1 << depth)))
            continue
        need(depth < MAX_DEPTH, "U(r,0): depth limit reached (root not simple/decreasing)")
        u_low, u_high = split_net(u, 0)
        du_low, du_high = split_net(du, 0)
        a_low, a_high = split_net(a, 0)
        stack.append((u_high, du_high, a_high, depth + 1, 2 * k + 1))
        stack.append((u_low, du_low, a_low, depth + 1, 2 * k))
    word = "".join(labels)
    plus, cross, minus = word.count("+"), word.count("C"), word.count("-")
    need(plus >= 1 and cross >= 1 and minus >= 1
         and word == "+" * plus + "C" * cross + "-" * minus,
         "U(r,0) does not have exactly one sign change")
    return crossing[0][0], crossing[-1][1]


def restrict_to_w0(p):
    """Coefficients in x of p at w = 0, i.e. y = -1."""
    out = [0] * len(p[0])
    for j, row in enumerate(p):
        for i, v in enumerate(row):
            out[i] += -v if j & 1 else v
    return out


# ---------------------------------------------------------------------------
# Exact moments
# ---------------------------------------------------------------------------

def beta_table(count):
    """I_m = int_0^1 r^m sqrt(1-r) dr: I_0 = 2/3, I_m = 2m/(2m+3) I_{m-1}."""
    table = [Fraction(2, 3)]
    for m in range(1, count):
        table.append(table[-1] * Fraction(2 * m, 2 * m + 3))
    return table


def check_beta_table(table):
    """Closed form I_m = 2 * 4^m (m!)^2 / ((2m+3) (2m+1)!)."""
    fact_m = 1
    fact_odd = 1
    for m, value in enumerate(table):
        if m:
            fact_m *= m
            fact_odd *= (2 * m) * (2 * m + 1)
        need(value == Fraction(2 * 4 ** m * fact_m * fact_m, (2 * m + 3) * fact_odd),
             "Beta moment table disagrees with the closed form")


def x_moment_denominator(h):
    # int_{-1}^{1} x^(2h) (1-x^2)^2 dx = 16 / ((2h+1)(2h+3)(2h+5)); odd moments vanish.
    return (2 * h + 1) * (2 * h + 3) * (2 * h + 5)


def y_moments(count):
    """int_0^1 (2s^2-1)^b (1-s^2) ds for b < count.

    With J_b = int_0^1 (2s^2-1)^b ds, integrating d/ds[s y^b] gives
    (2b+1) J_b + 2b J_{b-1} = 1, and 1 - s^2 = (1 - y)/2.
    """
    j = [Fraction(1)]
    for b in range(1, count + 1):
        j.append((1 - 2 * b * j[-1]) * Fraction(1, 2 * b + 1))
    return [(j[b] - j[b + 1]) * Fraction(1, 2) for b in range(count)]


def check_moment_formulas(limit):
    """Compare with int r^a (1-r)^2 dr = 2/((a+1)(a+2)(a+3)) and
    int (1-s^2) s^(2b) ds = 2/((2b+1)(2b+3)) through binomial expansion."""
    ym = y_moments(limit)
    binom = [1]
    for m in range(limit):
        if m:
            binom = next_pascal(binom)
        sx = Fraction(0)
        sy = Fraction(0)
        for k, c in enumerate(binom):
            coeff = c * (1 << k) * (-1 if (m - k) & 1 else 1)
            sx += Fraction(2 * coeff, (k + 3) * (k + 4) * (k + 5))
            sy += Fraction(2 * coeff, (2 * k + 1) * (2 * k + 3))
        expected = Fraction(0) if m & 1 else Fraction(16, x_moment_denominator(m >> 1))
        need(32 * sx == expected, "x-moment formula check failed")
        need(sy == ym[m], "y-moment formula check failed")


def volume_over_pi(fh_row, d, table):
    """V/pi = 4 int_0^1 r sqrt(1-r) F(r) dr."""
    acc = [0]
    for c in reversed(fh_row):               # Horner with x = 2r - 1
        nxt = [0] * (len(acc) + 1)
        for i, v in enumerate(acc):
            nxt[i + 1] += 2 * v
            nxt[i] -= v
        nxt[0] += c
        acc = nxt
    while len(acc) > 1 and acc[-1] == 0:
        acc.pop()
    need(len(acc) + 1 <= len(table), "Beta moment table too short")
    total = sum((c * table[m + 1] for m, c in enumerate(acc)), Fraction(0))
    return total * Fraction(4, d)


def bilinear_moment(g1, g2):
    """L(g1 g2), L(g) = int_{-1}^1 int_0^1 (1-x^2)^2 (1-s^2) g(x, 2s^2-1) ds dx.

    The weight is a product, so the x-moments are contracted first and the full
    bivariate product g1 * g2 is never expanded.
    """
    n1, n2 = len(g1[0]), len(g2[0])
    top = n1 + n2 - 2
    dens = [x_moment_denominator(h) for h in range((top >> 1) + 1)]
    scale_x = lcm_all(dens)
    even_moments = [16 * (scale_x // v) for v in dens]
    windows = [even_moments[(i + (i & 1)) >> 1:] for i in range(n1)]
    contracted = []
    for row in g2:
        parts = (row[0::2], row[1::2])
        contracted.append([sum(map(mul, windows[i], parts[i & 1])) for i in range(n1)])
    by_degree = [0] * (len(g1) + len(g2) - 1)
    for j, row in enumerate(g1):
        for l, col in enumerate(contracted):
            by_degree[j + l] += sum(map(mul, row, col))
    ym = y_moments(len(by_degree))
    scale_y = lcm_all([v.denominator for v in ym])
    total = sum(c * v.numerator * (scale_y // v.denominator)
                for c, v in zip(by_degree, ym))
    return Fraction(total, scale_x * scale_y)


def helicity_lower_over_pi(phi2, eq, ph, d, z):
    """H_lo/pi = 8 int int r^2 (1-r)^2 (1-s^2) Phi (3 E P^2 - E^2 P^6)/2 dr ds.

    r^2 (1-r)^2 dr = (1-x^2)^2 dx / 32, Phi = Phi2/(2D), E = Eq/(32 D^4), P = Ph/Z, so
    H_lo/pi = (1/8) [ 3 L(Phi2 Eq Ph^2)/(64 D^5 Z^2) - L(Phi2 Eq^2 Ph^6)/(2048 D^9 Z^6) ].
    """
    ep2 = pmul(eq, pmul(ph, ph))
    first = bilinear_moment(ep2, phi2)
    ep3 = pmul(ep2, ph)
    second = bilinear_moment(ep3, pmul(ep3, phi2))
    return (first * Fraction(3, 512 * d ** 5 * z ** 2)
            - second * Fraction(1, 16384 * d ** 9 * z ** 6))


# ---------------------------------------------------------------------------
# pi and the final inequality
# ---------------------------------------------------------------------------

def arctan_partial(q, terms):
    """Partial sum of arctan(1/q): odd term count is an upper bound, even a lower one."""
    total = Fraction(0)
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * q ** (2 * k + 1))
        total = total - term if k & 1 else total + term
    return total


def pi_upper_bound():
    # Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)
    value = 16 * arctan_partial(5, 61) - 4 * arctan_partial(239, 20)
    scale = 10 ** 60
    out = Fraction(value.numerator * scale // value.denominator + 1, scale)
    need(Fraction(314159265358979323846, 10 ** 20) < out
         < Fraction(314159265358979323847, 10 ** 20), "pi upper bound out of range")
    return out


def check_final_inequality(v_pi, h_pi, pi_hi, target_num, target_den):
    need(v_pi > 0, "V/pi > 0 fails")
    need(h_pi > 0, "H_lo/pi > 0 fails")
    need(target_num * PREVIOUS_DEN < PREVIOUS_NUM * target_den,
         "target does not strictly improve on Tir2026-22a-v4")
    left = (12 * pi_hi.numerator * v_pi.numerator ** 4
            * target_den ** 4 * h_pi.denominator ** 3)
    right = (target_num ** 4 * h_pi.numerator ** 3
             * pi_hi.denominator * v_pi.denominator ** 4)
    need(left < right, "final inequality 12 pi V^4 < target^4 H^3 fails")


def bound_for_display(v_pi, h_pi, pi_hi, places):
    """Upper bound for (12 pi_hi (V/pi)^4 / (H_lo/pi)^3)^(1/4), rounded up."""
    scale = 10 ** places
    num = 12 * pi_hi.numerator * v_pi.numerator ** 4 * h_pi.denominator ** 3 * scale ** 4
    den = pi_hi.denominator * v_pi.denominator ** 4 * h_pi.numerator ** 3
    return Fraction(isqrt(isqrt(num // den)) + 1, scale)


# ---------------------------------------------------------------------------
# Negative controls
# ---------------------------------------------------------------------------

def run_negative_controls(text, cert, data):
    d = cert["D"]

    def float_in_json():
        parse_certificate(text.replace('"target_num"', '"planted": 0.5, "target_num"', 1))

    def truncated_row():
        bad = dict(cert)
        bad["Q_int"] = [row[:] for row in cert["Q_int"]]
        bad["Q_int"][1].pop()
        validate_schema(bad)

    def negated_f():
        certify_positive("F", bernstein_net([[-v for v in data["fh"][0]]]))

    def shifted_q():
        bad = [row[:] for row in cert["Q_int"]]
        bad[0][0] -= sum(sum(map(abs, row)) for row in bad) + 2 * d
        certify_positive("Phi", bernstein_net(build_phi2(bad, d)))

    def perturbed_k():
        bad = [row[:] for row in data["k64"]]
        bad[0][0] += 1
        divide_by_one_minus_x(bad)

    def e_zero_at_corner():
        bad = [row[:] for row in data["eq"]]
        at_origin = sum(-v if (i + j) & 1 else v
                        for j, row in enumerate(bad) for i, v in enumerate(row))
        bad[0][0] -= at_origin
        certify_positive("E", bernstein_net(bad))

    def common_zero():
        # A -> x and U -> y vanish together at r = w = 1/2.
        certify_no_common_zero(bernstein_net([[0, 1]]), bernstein_net([[0], [1]]))

    def three_crossings():
        # x - 4x^3 has the right endpoint signs but roots at r = 1/4, 1/2, 3/4.
        certify_unique_crossing([0, 1, 0, -4], [1])

    def corrupted_beta():
        bad = list(data["table"])
        bad[3] += Fraction(1, 10 ** 30)
        check_beta_table(bad)

    def overtight_target():
        check_final_inequality(data["v_pi"], data["h_pi"], data["pi_hi"],
                               cert["target_num"] * 99 // 100, cert["target_den"])

    controls = (
        ("non-integer number in the JSON text", float_in_json),
        ("truncated row in Q_int", truncated_row),
        ("F replaced by -F", negated_f),
        ("Q shifted so that Phi(0,0) < 0", shifted_q),
        ("K perturbed by one unit (divisibility)", perturbed_k),
        ("E shifted to vanish at (0,0) (strictness)", e_zero_at_corner),
        ("A and U with a common interior zero", common_zero),
        ("U(r,0) with three sign changes", three_crossings),
        ("corrupted Beta moment", corrupted_beta),
        ("target tightened by one percent", overtight_target),
    )
    for index, (name, action) in enumerate(controls, 1):
        message = None
        try:
            action()
        except VerificationError as exc:
            message = str(exc)
        need(message is not None, "negative control was NOT rejected: " + name)
        print("    [%2d] rejected: %s  <- %s" % (index, name, message), flush=True)
    return len(controls)


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

class Clock:
    def __init__(self):
        self.start = self.last = time.perf_counter_ns()

    def report(self, message):
        now = time.perf_counter_ns()
        print("[ok] %s  (%d ms)" % (message, (now - self.last) // 1000000), flush=True)
        self.last = now

    def total_ms(self):
        return (time.perf_counter_ns() - self.start) // 1000000


def verify(path):
    clock = Clock()
    nodes = self_audit()
    clock.report("AST self-audit: %d nodes" % nodes)

    with open(path, "r", encoding="utf-8") as handle:
        text = handle.read()
    cert = parse_certificate(text)
    d, z = cert["D"], cert["Z"]
    clock.report("certificate schema: " + path)

    fh = [chebyshev_to_power(cert["f_int"])]
    ph = chebyshev2_to_power(cert["P_int"])
    phi2 = build_phi2(cert["Q_int"], d)
    a2, u4 = build_a2_u4(phi2)
    k64 = build_k64(fh, a2, u4, d)
    eq = divide_by_one_minus_x(k64)
    clock.report("(1 - r) * E == K exactly; E has degree (%d, %d) in (r, w)"
                 % (len(eq[0]) - 1, len(eq) - 1))
    cross_check_construction(cert, phi2, a2, u4, eq)
    clock.report("construction agrees with the r,w formulas at 3 rational points")

    clock.report("F > 0 on [0,1]: %d leaves, depth %d"
                 % certify_positive("F", bernstein_net(fh)))
    clock.report("Phi > 0 on [0,1]^2: %d leaves, depth %d"
                 % certify_positive("Phi", bernstein_net(phi2)))
    clock.report("E > 0 on [0,1]^2: %d leaves, depth %d"
                 % certify_positive("E", bernstein_net(eq)))
    clock.report("A = U = 0 has no solution on [0,1]^2: %d leaves"
                 % certify_no_common_zero(bernstein_net(a2), bernstein_net(u4)))
    lo, hi = certify_unique_crossing(restrict_to_w0(u4), restrict_to_w0(a2))
    clock.report("U(r,0) has one simple root, in [%s, %s], with U_r < 0 and A > 0 there"
                 % (lo, hi))

    table = beta_table(cert["deg_F"] + 2)
    check_beta_table(table)
    check_moment_formulas(32)
    v_pi = volume_over_pi(fh[0], d, table)
    need(v_pi > 0, "V/pi > 0 fails")
    clock.report("V/pi = " + decimal_string(v_pi, 18) + "...")
    h_pi = helicity_lower_over_pi(phi2, eq, ph, d, z)
    need(h_pi > 0, "H_lo/pi > 0 fails")
    clock.report("H_lo/pi = " + decimal_string(h_pi, 18) + "...")

    pi_hi = pi_upper_bound()
    check_final_inequality(v_pi, h_pi, pi_hi, cert["target_num"], cert["target_den"])
    clock.report("12 pi_hi (V/pi)^4 < target^4 (H_lo/pi)^3; certified value <= "
                 + decimal_string(bound_for_display(v_pi, h_pi, pi_hi, 12), 12))

    data = {"fh": fh, "k64": k64, "eq": eq, "table": table,
            "v_pi": v_pi, "h_pi": h_pi, "pi_hi": pi_hi}
    count = run_negative_controls(text, cert, data)
    clock.report("%d of %d negative controls rejected" % (count, count))

    print("VERIFIED: C_22a < %d / %d  (previous: %d / %d), total %d ms"
          % (cert["target_num"], cert["target_den"], PREVIOUS_NUM, PREVIOUS_DEN,
             clock.total_ms()))


def main(argv):
    if len(argv) > 2:
        print("usage: verify_c22a_v1.py [cert_c22a.json]", file=sys.stderr)
        return 2
    if len(argv) == 2:
        path = argv[1]
    else:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_c22a.json")
    try:
        verify(path)
    except VerificationError as exc:
        print("VERIFICATION FAILED: " + str(exc), file=sys.stderr)
        return 1
    except OSError as exc:
        print("VERIFICATION FAILED: cannot read file: " + str(exc), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
