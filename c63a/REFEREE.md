# Referee report: C_63a, 250-digit upper bound

The certificate is mathematically correct and I found no soundness flaw. One claim is misleading as worded ("strictly improves the published value") and should be fixed before release.

I ran both verifiers from `~/dev/math-certificates/c63a`, and both pass. I spot-checked that folder's `PROOF.md` and digits against your paste, but did not do a full diff. I also recomputed the main facts with my own code.

## 1. Does Li–Yang imply C_63a ≤ θ*?
**Yes, given their theorem.**
- **Source:** the HTML text of arXiv v2 has the same equation (1.4), the same interval [−0.35, −0.3], and "unique solution".
- **Bound:** Theorem 1.2 states Δ(X) = O_ε(X^{θ*+ε}) for all ε > 0, with the raw, unscaled Δ.
- **Definition:** Tao's page defines the constant as the infimum of a ≥ 0 with Δ(x) = O(x^{a+ε}) for all ε > 0. So C ≤ θ* < θ_ub, and the final strict inequality is valid.
- **Not audited:** I did not check Li–Yang's own proof. The result is only as solid as that arXiv preprint.

## 2. Is the algebra exact?
**Yes.**
- **Reduction:** multiplying by 200 gives 10√(2(1+14θ)(8θ−1)) = 364θ − 74.
- **Squaring:** both radicands are positive on the interval, and 182θ − 37 ≥ 17.6 > 0. Squaring is therefore an equivalence there.
- **Quadratic:** the result is 27524θ² − 13168θ + 1419 = 0, with discriminant 17170000 = 100²·1717.
- **Uniqueness:** θ₋ < 0.17 lies outside the interval, and θ₊ lies in (0.313, 0.316). The closed form and uniqueness both hold.

## 3. Are the verifiers sound?
**Yes.**
- **Derivative:** g(x) = (91/50)x + 37/100 + √u/20 with u = 2(112x² + 6x − 1), so u′ = 4(112x + 3) and g′ = 91/50 + u′/(40√u). This matches the code. It also agrees with a central difference to about 10⁻¹²⁰ at three points.
- **Monotonicity:** each of the 8 Arb boxes contains both endpoints of its subinterval, so they cover [−0.35, −0.3]. g′ is about 1.0 and certified positive on every box.
- **Sign change:** g(−θ_ub) ≈ −6.48·10⁻²⁵¹ and g(−θ_lb) ≈ +3.76·10⁻²⁵¹, both with certified signs.
- **Digits:** my own integer-square-root computation gives ⌊10²⁵⁰θ*⌋ = `theta_lb_num` exactly.
- **Comparison:** θ_ub is below 0.3144831759741 by 3.8593264192…·10⁻¹⁴, as claimed.
- **Code hygiene:** neither file has `assert` statements, and Verifier 2 has no division. Verifier 1 passes with and without `-O`, and Verifier 2 passes under its documented flags. All 12 negative controls are rejected in each.
- **Independence:** the core methods really do differ (Arb sign change versus exact integers), and no code is imported between them. The JSON and formatting helpers follow the same template, so "zero shared code" is true of the text but not fully of the design.

## 4. Flaws and misleading claims

**Should fix before release**
1. **"Strictly improves the published value" is misleading.** Li–Yang define θ* exactly and print "0.3144831759741⋯" as a display of it. The true digits are 0.31448317597406…, so that display is θ* rounded up. The certificate evaluates the same exponent more precisely and does not improve the theorem. Suggested wording: "exact closed form and certified 250-digit evaluation of the Li–Yang exponent; no improvement to the exponent itself."

**Minor**

2. **Unchecked field:** neither verifier reads `quadratic_coeffs`. I replaced it with `[1,2,3]` and both still accepted. Check it or remove it.
3. **Unauthenticated record:** the previous record is trusted input. Setting it to 0.9 also passes, so "strict improvement" is only as good as that field.
4. **Verifier 2 scope is overstated:** it starts from the hard-coded squared equation. The step from Definition 1.1 to that equation is proved by hand in `PROOF.md`, not by the script. Verifier 1 covers Definition 1.1 directly, so there is no gap overall.
5. **"Unconditional":** this is right in the sense of assuming no conjecture, but the text should say it relies on an arXiv preprint.
6. **"Zero floats":** both scripts use float timing and a float literal in a negative control. This has no effect on the certification, but "no floats in the certified arithmetic" is more accurate.

None of these affects the truth of θ_lb < θ* < θ_ub or of C_63a < θ_ub. My acceptance covers the mathematics and the certificate, not the "improvement" framing in item 1.

VERDICT: ACCEPT