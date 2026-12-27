#!/usr/bin/env python3
"""verify_c97a_arb.py -- certified upper bound C_97a = 1/C^+(4) <= 1/J(G).

Witness: G(x) = exp(-c x^2) P(2 c x^2), P = sum d_m L_m^(-1/2), d_m = D_int[m]/10^Q_exp.

    python -O verify_c97a_arb.py [cert.json] [--export-roots [PATH]] [--serial]

Trust base: CPython integers/Fractions and FLINT/Arb (exact polys, balls, root isolation).

Precision: the monomial form of a degree-320 Laguerre sum loses roughly 500 bits to
cancellation, so 384 bits cannot evaluate it. Roots are isolated at ROOT_PRECS, polynomials
and antiderivatives are evaluated at EVAL_PREC, and the integrals, J and 1/J are assembled
at FINAL_PREC = 384. Every step is an enclosure.

Root isolation dominates the cost, so P and P_tilde run in two processes
(--serial disables that).
"""
import argparse
import ast
import json
import multiprocessing
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

from flint import acb, acb_poly, arb, arb_poly, ctx, fmpq, fmpq_poly

ROOT_PRECS = (1024, 2048, 4096)
EVAL_PREC = 1536
FINAL_PREC = 384
DELTA_BITS = 600          # real roots are refined to radius 2^-DELTA_BITS
SCALE_BITS = 10           # roots are isolated for P(2^SCALE_BITS z)
EXPORT_EXP10 = 120        # exported midpoints are integers / 10^EXPORT_EXP10
DIGITS = 35
TARGET_NUM = 85105111965443898551851917317796632
TARGET_DEN = 10 ** DIGITS


class VerifyError(Exception):
    """A certification step did not go through."""


def require(cond, msg):
    if not cond:
        raise VerifyError(msg)


class precision:
    def __init__(self, bits):
        self.bits = bits

    def __enter__(self):
        self.saved = ctx.prec
        ctx.prec = self.bits

    def __exit__(self, *exc):
        ctx.prec = self.saved
        return False


# ---------------------------------------------------------------- self audit

def self_audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    asserts = literals = calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                literals += 1
        elif isinstance(node, ast.Call):
            f = node.func
            name = getattr(f, "id", getattr(f, "attr", None))
            if name == "float":
                calls += 1
    require(asserts == 0, "self-audit: assert statement present")
    require(literals == 0, "self-audit: float literal present")
    require(calls == 0, "self-audit: float call present")


# ---------------------------------------------------------------- certificate

def reject_float(text):
    raise VerifyError("non-integer number in certificate: " + text)


def as_int(value, key):
    require(type(value) in (int, str), "certificate key %s is not an integer" % key)
    return int(value)


def load_cert(path):
    with open(path, encoding="utf-8") as fh:
        raw = json.load(fh, parse_float=reject_float, parse_constant=reject_float)
    cert = {k: as_int(raw[k], k) for k in ("N", "c_num", "c_den", "Q_exp")}
    cert["D"] = [as_int(v, "D_int") for v in raw["D_int"]]
    require(cert["N"] >= 2, "N too small")
    require(len(cert["D"]) == cert["N"] + 1, "D_int must have N+1 entries")
    require(cert["D"][-1] != 0, "leading coefficient d_N is zero")
    require((cert["c_num"], cert["c_den"]) == (9, 5), "expected c = 9/5")
    require(cert["Q_exp"] >= 0, "negative Q_exp")
    cert["claim"] = None
    if raw.get("C97_upper_num") is not None and raw.get("C97_upper_den") is not None:
        num = as_int(raw["C97_upper_num"], "C97_upper_num")
        den = as_int(raw["C97_upper_den"], "C97_upper_den")
        require(den > 0, "claimed denominator must be positive")
        cert["claim"] = (num, den)
    return cert


# ---------------------------------------------------------------- exact algebra

def to_fmpq(fr):
    return fmpq(fr.numerator, fr.denominator)


def laguerre_basis(n, two_alpha):
    """[L_0^(a), ..., L_n^(a)] as exact fmpq_poly, a = two_alpha/2."""
    prev, cur = fmpq_poly([0]), fmpq_poly([1])
    out = [cur]
    for k in range(n):
        lin = fmpq_poly([fmpq(4 * k + 2 + two_alpha, 2), fmpq(-1)])
        nxt = (lin * cur - prev * fmpq(2 * k + two_alpha, 2)) * fmpq(1, k + 1)
        prev, cur = cur, nxt
        out.append(cur)
    return out


def combine(coeffs, basis):
    total = fmpq_poly([0])
    for co, poly in zip(coeffs, basis):
        if co != 0:
            total = total + poly * to_fmpq(co)
    return total


def solve_ode(d):
    """C0, e_0..e_{N-1} with d_m = [m=0] C0 + m e_{m-1} + (m+1/2) e_m, e_N = 0."""
    n = len(d) - 1
    e = [Fraction(0)] * n
    e[n - 1] = d[n] / n
    for m in range(n - 1, 0, -1):
        e[m - 1] = (d[m] - Fraction(2 * m + 1, 2) * e[m]) / m
    return d[0] - e[0] / 2, e


def check_ode(d, c0, e):
    """All N+1 coefficient identities of F'(u) = g(u) in the L^(-1/2) basis."""
    n = len(d) - 1
    require(len(e) == n, "ODE: wrong number of coefficients")
    for m in range(n + 1):
        rhs = c0 if m == 0 else m * e[m - 1]
        if m < n:
            rhs = rhs + Fraction(2 * m + 1, 2) * e[m]
        require(rhs == d[m], "ODE identity fails at m = %d" % m)


def check_basis_identity(lm, lp):
    """(1-s) H + 2 s H' = (k+1) L_{k+1}^(-1/2) + (k+1/2) L_k^(-1/2), H = L_k^(1/2)."""
    one_minus_s, two_s = fmpq_poly([1, -1]), fmpq_poly([0, 2])
    for k, h in enumerate(lp):
        lhs = one_minus_s * h + two_s * h.derivative()
        rhs = lm[k + 1] * fmpq(k + 1) + lm[k] * fmpq(2 * k + 1, 2)
        require(lhs == rhs, "antiderivative basis identity fails at k = %d" % k)


def check_monomial_identity(c0, q, p):
    """C0 + (1-s) Q + 2 s Q' = P, i.e. F' = g directly in the monomial basis."""
    lhs = fmpq_poly([1, -1]) * q + fmpq_poly([0, 2]) * q.derivative()
    require(lhs + fmpq_poly([to_fmpq(c0)]) == p, "monomial ODE identity fails")


# ---------------------------------------------------------------- balls

def dyadic(man, exp):
    if exp >= 0:
        return arb(man * 2 ** exp)
    return arb(fmpq(man, 2 ** (-exp)))


def man_exp(x):
    man, exp = x.man_exp()
    return int(man), int(exp)


def pack(x):
    return man_exp(x.mid()) + man_exp(x.rad())


def unpack(t):
    return arb(dyadic(t[0], t[1]), dyadic(t[2], t[3]))


def sign_of(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise VerifyError("sign not determined by ball evaluation")


# ---------------------------------------------------------------- root isolation

def isolate_roots(coeffs, q_exp):
    """Worker: certified isolation of all roots of sum (coeffs[m]/10^q_exp) L_m^(-1/2).

    The common factor 10^-q_exp does not move roots, so integer coefficients are used.
    Scaling by 2^SCALE_BITS is exact and places the roots near the unit disk."""
    n = len(coeffs) - 1
    poly = combine([Fraction(v) for v in coeffs], laguerre_basis(n, -1))
    scaled = [poly[i] * fmpq(2 ** (SCALE_BITS * i)) for i in range(n + 1)]
    last = "no attempt made"
    for bits in ROOT_PRECS:
        with precision(bits):
            ball_poly = acb_poly([acb(arb(co)) for co in scaled])
            finder = getattr(ball_poly, "complex_roots", None)
            if finder is None:
                finder = ball_poly.roots
            try:
                found = finder()
            except (ValueError, ArithmeticError) as exc:
                last = str(exc)
                continue
            out = []
            for z in found:
                if isinstance(z, tuple):
                    z, mult = z
                    require(int(mult) == 1, "multiple root reported")
                factor = 2 ** SCALE_BITS
                out.append((pack(z.real * factor), pack(z.imag * factor)))
            if len(out) == n:
                return bits, out
            last = "%d of %d roots returned" % (len(out), n)
    raise VerifyError("root isolation failed: " + last)


def audit_roots(balls, n):
    """Classify n disjoint root balls of a real polynomial of degree n.

    n disjoint balls that each contain a root hold exactly one root each. If conj(B_i)
    meets no other ball, the root in B_i equals its own conjugate, so it is real."""
    require(len(balls) == n, "expected %d root balls, got %d" % (n, len(balls)))
    for i in range(n):
        zi = balls[i]
        for j in range(i):
            require(not zi.overlaps(balls[j]), "root balls %d and %d overlap" % (j, i))
    pos, neg, pairs = [], [], []
    for i, z in enumerate(balls):
        conj = acb(z.real, -z.imag)
        hits = [j for j in range(n) if conj.overlaps(balls[j])]
        if z.imag.contains(0):
            require(hits == [i], "root %d: realness not certified" % i)
            if z.real > 0:
                pos.append(i)
            elif z.real < 0:
                neg.append(i)
            else:
                raise VerifyError("real root %d: sign not certified" % i)
        else:
            require(len(hits) == 1 and hits[0] != i,
                    "root %d: conjugate partner not unique" % i)
            if z.imag > 0:
                pairs.append((i, hits[0]))
    require(len(pos) + len(neg) + 2 * len(pairs) == n, "root classes do not sum to N")
    return pos, neg, pairs


def certify_real_root(p, enc):
    """Sign change strictly inside enc, hence a real root in enc."""
    x, h = enc.mid(), enc.rad() / 2
    require(sign_of(p(x - h)) * sign_of(p(x + h)) < 0, "no sign change across real root")


def refine_real(p, dp, ball):
    """Tight enclosure of the unique root in ball (an isolating real ball)."""
    delta = dyadic(1, -DELTA_BITS)
    if ball.rad() <= delta / 2:
        enc = arb(ball.mid(), delta)
        require(enc.contains(ball), "refinement lost the isolating ball")
        certify_real_root(p, enc)
        return enc

    x, tiny = ball.mid(), dyadic(1, -DELTA_BITS - 100)
    for _ in range(16):
        step = p(x) / dp(x)
        x = (x - step).mid()
        if abs(step) < tiny:
            break
    enc = arb(x, delta)
    if not ball.contains(enc):                     # Newton left the ball: bisect
        lo, hi = ball.lower(), ball.upper()
        s_lo = sign_of(p(lo))
        require(s_lo * sign_of(p(hi)) < 0, "isolating ball has no sign change")
        while not (hi - lo < delta / 4):
            mid = ((lo + hi) / 2).mid()
            if sign_of(p(mid)) == s_lo:
                lo = mid
            else:
                hi = mid
        enc = arb(((lo + hi) / 2).mid(), delta)
        require(ball.contains(enc), "refined enclosure is outside its isolating ball")
    certify_real_root(p, enc)
    return enc


def refine_complex(p, dp, z):
    """Newton-polished midpoint of a non-real root (used for the export only)."""
    x = acb(z.real.mid(), z.imag.mid())
    tiny = dyadic(1, -DELTA_BITS - 100)
    for _ in range(16):
        step = p(x) / dp(x)
        y = x - step
        x = acb(y.real.mid(), y.imag.mid())
        if abs(step) < tiny:
            break
    delta = dyadic(1, -DELTA_BITS)
    near = acb(arb(x.real, delta), arb(x.imag, delta))
    require(z.overlaps(near), "polished complex root left its isolating ball")
    return x


# ---------------------------------------------------------------- integrals

def alternating_signs(n_roots, lead_sign):
    return [lead_sign * (-1) ** (n_roots - j) for j in range(n_roots + 1)]


def certify_signs(p, roots, left, claimed):
    """Check order of the roots and the claimed sign of p on each interval of [left, inf)."""
    prev = left
    for r in roots:
        require(prev < r, "roots not strictly ordered right of the left endpoint")
        prev = r
    points = [left]
    for a, b in zip(roots, roots[1:]):
        x = ((a + b) / 2).mid()
        require(a < x and x < b, "sample point does not separate roots")
        points.append(x)
    if roots:
        points.append((roots[-1] + 1).mid())
    require(len(points) == len(claimed), "sign pattern has the wrong length")
    for j, x in enumerate(points):
        require(sign_of(p(x)) == claimed[j], "sign mismatch on interval %d" % j)


def split_at(roots, s1):
    """Roots right of s1. Fails if any enclosure touches s1."""
    tail = []
    for r in roots:
        if r > s1:
            tail.append(r)
        else:
            require(r < s1, "a root enclosure overlaps s_1")
    return tail


class Antiderivative:
    """F(sqrt(s)) = C0 sqrt(pi/2) erf(sqrt(s/2)) + sqrt(s) e^{-s/2} Q(s)."""

    def __init__(self, c0, q, p):
        self.at_inf = arb(to_fmpq(c0)) * (arb.pi() / 2).sqrt()
        self.q, self.p = q, p

    def _raw(self, s):
        return (self.at_inf * (s / 2).sqrt().erf()
                + s.sqrt() * (-s / 2).exp() * self.q(s))

    def __call__(self, s):
        """Mean value form on the ball s > 0; dF/ds = P(s) e^{-s/2} / (2 sqrt(s))."""
        require(s > 0, "antiderivative needs a positive argument")
        m = s.mid()
        slope = self.p(s) * (-s / 2).exp() / (2 * s.sqrt())
        return self._raw(m) + (s - m) * slope


def signed_pieces(values, signs):
    pieces = []
    for j, sg in enumerate(signs):
        piece = (values[j + 1] - values[j]) * sg
        require(not (piece < 0), "integral over interval %d has the wrong sign" % j)
        pieces.append(piece)
    return pieces


def certify_bound(inv, num, den):
    require(inv < arb(fmpq(num, den)), "1/J < %d/%d is not certified" % (num, den))


def floor_scaled(x, scale):
    """floor(x * scale) for an exact arb x."""
    man, exp = man_exp(x)
    v = man * scale
    return v << exp if exp >= 0 else v >> (-exp)


def decimal(num):
    whole, frac = divmod(num, 10 ** DIGITS)
    return "%d.%s" % (whole, str(frac).zfill(DIGITS))


# ---------------------------------------------------------------- export

def export_int(x):
    man, exp = man_exp(x.mid())
    fr = Fraction(man * 2 ** exp) if exp >= 0 else Fraction(man, 2 ** (-exp))
    return round(fr * 10 ** EXPORT_EXP10)


def export_roots(path, cert, items):
    doc = {"N": cert["N"], "c_num": cert["c_num"], "c_den": cert["c_den"],
           "mid_exp10": EXPORT_EXP10,
           "format": "[re, im] integers; root midpoint = (re + i*im) / 10^mid_exp10"}
    for name, it in items:
        cp = acb_poly([acb(arb(co)) for co in it["exact"].coeffs()])
        dcp = acb_poly([acb(arb(co)) for co in it["exact"].derivative().coeffs()])
        rows = [[export_int(r), 0] for r in it["neg"] + it["pos"]]
        for i, _ in it["pairs"]:
            z = refine_complex(cp, dcp, it["balls"][i])
            re, im = export_int(z.real), export_int(z.imag)
            rows += [[re, im], [re, -im]]
        require(len(rows) == cert["N"], "export: wrong number of roots")
        doc[name] = rows
        doc[name + "_counts"] = {"negative": len(it["neg"]), "positive": len(it["pos"]),
                                 "conjugate_pairs": len(it["pairs"])}
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(doc, fh)
        fh.write("\n")


# ---------------------------------------------------------------- main

def real_key(r):
    man, exp = man_exp(r.mid())
    return Fraction(man * 2 ** exp) if exp >= 0 else Fraction(man, 2 ** (-exp))


def prepare(exact, packed, n):
    """Audit the root balls of one polynomial and refine its real roots."""
    balls = [acb(unpack(re), unpack(im)) for re, im in packed]
    pos, neg, pairs = audit_roots(balls, n)
    p = arb_poly([arb(co) for co in exact.coeffs()])
    dp = arb_poly([arb(co) for co in exact.derivative().coeffs()])
    return {"exact": exact, "p": p, "balls": balls, "pairs": pairs,
            "pos": sorted((refine_real(p, dp, balls[i].real) for i in pos), key=real_key),
            "neg": sorted((refine_real(p, dp, balls[i].real) for i in neg), key=real_key),
            "lead": 1 if exact[n] > 0 else -1}


def run_controls(tests):
    caught = 0
    for name, fn in tests:
        try:
            fn()
        except VerifyError as exc:
            caught += 1
            print("  caught  %-34s %s" % (name, str(exc)[:70]))
        else:
            print("  MISSED  %s" % name)
    require(caught == len(tests), "negative controls: %d/%d caught" % (caught, len(tests)))
    print("negative controls: %d/%d caught" % (caught, len(tests)))


def verify(args):
    start = time.perf_counter_ns()

    def log(msg):
        ms = (time.perf_counter_ns() - start) // 10 ** 6
        print("[%3d.%03ds] %s" % (ms // 1000, ms % 1000, msg), flush=True)

    self_audit()
    log("self-audit: no asserts, no float literals, no float calls")

    cert = load_cert(args.cert)
    n, q_exp = cert["N"], cert["Q_exp"]
    dint = cert["D"]
    dint_t = [(-1) ** m * v for m, v in enumerate(dint)]
    log("certificate: N = %d, c = %d/%d, Q_exp = %d" % (n, cert["c_num"], cert["c_den"], q_exp))

    pool = None
    if not args.serial:
        pool = ProcessPoolExecutor(2, mp_context=multiprocessing.get_context("spawn"))
    try:
        jobs = None
        if pool is not None:
            jobs = [pool.submit(isolate_roots, v, q_exp) for v in (dint, dint_t)]

        # Exact part
        d = [Fraction(v, 10 ** q_exp) for v in dint]
        dt = [Fraction(v, 10 ** q_exp) for v in dint_t]
        c0, e = solve_ode(d)
        c0t, et = solve_ode(dt)
        check_ode(d, c0, e)
        check_ode(dt, c0t, et)
        lm, lp = laguerre_basis(n, -1), laguerre_basis(n - 1, 1)
        check_basis_identity(lm, lp)
        p_ex, pt_ex = combine(d, lm), combine(dt, lm)
        q_ex, qt_ex = combine(e, lp), combine(et, lp)
        check_monomial_identity(c0, q_ex, p_ex)
        check_monomial_identity(c0t, qt_ex, pt_ex)
        require(p_ex.degree() == n and pt_ex.degree() == n, "unexpected degree")
        log("exact: 2 x %d ODE identities, basis and monomial identities hold" % (n + 1))

        if jobs is not None:
            results = [job.result() for job in jobs]
        else:
            results = [isolate_roots(v, q_exp) for v in (dint, dint_t)]
    finally:
        if pool is not None:
            pool.shutdown()
    log("complex_roots: %d + %d balls (precision %d, %d bits)"
        % (len(results[0][1]), len(results[1][1]), results[0][0], results[1][0]))

    with precision(EVAL_PREC):
        g = prepare(p_ex, results[0][1], n)
        gt = prepare(pt_ex, results[1][1], n)
        for name, it in (("P", g), ("P_tilde", gt)):
            log("%-7s: %d positive, %d negative, %d conjugate pairs; all isolated, distinct"
                % (name, len(it["pos"]), len(it["neg"]), len(it["pairs"])))

        c_inv = fmpq(cert["c_den"], cert["c_num"])
        s1 = 2 * arb.pi() * arb.pi() * arb(c_inv)

        # ||G||_1
        zero = arb(0)
        signs = alternating_signs(len(g["pos"]), g["lead"])
        certify_signs(g["p"], g["pos"], zero, signs)
        f = Antiderivative(c0, arb_poly([arb(co) for co in q_ex.coeffs()]), g["p"])
        vals = [zero] + [f(r) for r in g["pos"]] + [f.at_inf]
        norm_pieces = signed_pieces(vals, signs)

        # positive part of G_hat outside [-1, 1]
        tail = split_at(gt["pos"], s1)
        signs_t = alternating_signs(len(tail), gt["lead"])
        certify_signs(gt["p"], tail, s1, signs_t)
        ft = Antiderivative(c0t, arb_poly([arb(co) for co in qt_ex.coeffs()]), gt["p"])
        vals_t = [ft(s1)] + [ft(r) for r in tail] + [ft.at_inf]
        pieces_t = signed_pieces(vals_t, signs_t)
        tail_pieces = [x for x, sg in zip(pieces_t, signs_t) if sg > 0]
        log("signs certified: %d intervals on [0,inf), %d on [s_1,inf), sign at s_1 is %+d"
            % (len(signs), len(signs_t), signs_t[0]))

    with precision(FINAL_PREC):
        norm = arb(2 * c_inv).sqrt() * sum(norm_pieces, arb(0))
        outside = 4 * (arb(2) / arb.pi()).sqrt() * sum(tail_pieces, arb(0))
        g0 = arb(p_ex[0])
        numer = g0 - outside
        require(norm > 0, "||G||_1 is not certified positive")
        require(numer > 0, "numerator of J is not certified positive")
        j_val, inv = numer / norm, norm / numer
        print("  G(0)              = " + g0.str(45))
        print("  ||G||_1           = " + norm.str(45))
        print("  4 int (G_hat)_+   = " + outside.str(45))
        print("  J(G)              = " + j_val.str(45))
        print("  1/J(G)            = " + inv.str(45))

        best = floor_scaled(inv.upper(), TARGET_DEN) + 1
        is_tight = floor_scaled(inv.lower(), TARGET_DEN) + 1 == best
        certify_bound(inv, best, TARGET_DEN)
        certify_bound(inv, TARGET_NUM, TARGET_DEN)
        if cert["claim"] is not None:
            certify_bound(inv, *cert["claim"])
        log("bounds certified")

    # Negative controls: each reuses a check that passed above, on damaged data.
    def perturbed_d():
        bad = list(d)
        bad[n // 2] += Fraction(1, 10 ** q_exp)
        check_ode(bad, c0, e)

    def wrong_ode_coeff():
        bad = list(e)
        bad[n // 3] += Fraction(1, 10 ** (q_exp + 20))
        check_ode(d, c0, bad)

    def duplicated_root():
        audit_roots([g["balls"][1]] + g["balls"][1:], n)

    def shifted_root():
        r = g["pos"][len(g["pos"]) // 2]
        certify_real_root(g["p"], arb((r.mid() + 4 * r.rad()).mid(), r.rad()))

    def dropped_positive_root():
        k = len(g["pos"]) // 2
        rest = g["pos"][:k] + g["pos"][k + 1:]
        certify_signs(g["p"], rest, arb(0), alternating_signs(len(rest), g["lead"]))

    def flipped_interval_sign():
        certify_signs(g["p"], g["pos"], arb(0), [-signs[0]] + signs[1:])

    def root_on_s1():
        split_at(gt["pos"] + [arb(s1.mid(), dyadic(1, -DELTA_BITS))], s1)

    require(len(g["pos"]) > 0, "controls need at least one positive root of P")
    with precision(EVAL_PREC):
        run_controls([
            ("d_m off by one unit", perturbed_d),
            ("wrong ODE coefficient e_k", wrong_ode_coeff),
            ("missing (-1)^m in P_tilde", lambda: check_ode(d, c0t, et)),
            ("root dropped from the N balls", lambda: audit_roots(g["balls"][:-1], n)),
            ("root ball duplicated", duplicated_root),
            ("real root enclosure shifted", shifted_root),
            ("positive root dropped from split", dropped_positive_root),
            ("interval sign flipped", flipped_interval_sign),
            ("root planted on s_1", root_on_s1),
            ("claimed bound too small", lambda: certify_bound(inv, best - 1, TARGET_DEN)),
        ])

        if args.export_roots:
            export_roots(args.export_roots, cert, (("P", g), ("P_tilde", gt)))
            log("roots written to %s" % args.export_roots)

    print("CERTIFIED  C_97a <= 1/J(G) < " + decimal(best))
    print("           = %d / 10^%d%s" % (best, DIGITS,
          " (smallest possible numerator)" if is_tight else ""))
    print("           target %s: PASS" % decimal(TARGET_NUM))
    if cert["claim"] is not None:
        print("           certificate claim %d/%d: PASS" % cert["claim"])
    log("done")


def main():
    here = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser(description="Arb verifier for the C_97a upper bound")
    ap.add_argument("cert", nargs="?", default=str(here / "cert_c97a_deg320.json"))
    ap.add_argument("--export-roots", nargs="?", metavar="PATH",
                    const=str(here / "roots_c97a_deg320.json"), default=None)
    ap.add_argument("--serial", action="store_true", help="isolate roots in one process")
    args = ap.parse_args()
    try:
        verify(args)
    except VerifyError as exc:
        print("FAIL: %s" % exc)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
