# Referee report: 160-digit conditional upper bound for C_21b

**I found no soundness flaw in the conditional theorem, the three error bounds, or either verifier.** Several statements need correcting before publication, and one of them concerns this audit.

## Scope and limits
- I audited by reading and hand derivation. I had no execution tools, so the verifier outputs are your reported results. I only checked them for consistency.
- I did not have [Ray2026e] or [Pin2026-21b]. Theorem 2.1 is taken as `PROOF.md` states it.
- **This session was neither blind nor clean-room.** My context included the author's personal configuration, and the README names the author. The README also credits Claude Opus 5.6, the model I am running on. Don't cite this report as a blind or `CLEAN_ROOM` audit.

## 1. Do the three signs imply C_21b < t_ub?
**Yes, given the hypotheses, but the strictness step needs a better argument.**

- **Kernel:** with x = c₀ke^{2u}, applying (d²/du² − 1) to e^u e^{−x} gives e^u(4x² − 8x)e^{−x}. This matches Φ₁₅, and theta self-duality makes Φ₁₅ even.
- **Non-strict bound:** the intermediate value theorem gives two distinct real zeros in B₊. With multiplicity 2 there, evenness, and the exclusion elsewhere, all zeros are real, so C ≤ t_ub.
- **Strictness:** `PROOF.md` credits de Bruijn monotonicity plus simplicity, which alone gives only C ≤ t_ub. The correct argument is:
  1. The three strict signs persist at t_ub − ε, by continuity in t.
  2. Theorem 2.1 holds throughout [t_lo, t_hi], and t_ub > t_lo, so the same argument applies at t_ub − ε.
  3. Hence C ≤ t_ub − ε < t_ub.

**Two hypotheses are not machine-checked:**
- **Box containment:** the code tests a hard-coded window (30.434670, 30.434671) of width 10⁻⁶. `PROOF.md` says only that B₊ is wider than 10⁻¹⁰, so passing this test does not prove [x_L, x_R] ⊂ B₊. Width alone also gives no distance from x₀ to the boundary.
- **Range of t:** neither verifier checks t_ub > t_lo^Ray. By hand, t_ub lies strictly between 0.305270713024307340259337414216 and …217.

Both need checking against Ray's published endpoints. If either fails, the proof fails.

## 2. Analytic error bounds
**All three are valid and implemented correctly in both verifiers.** The split is also correct: Poisson error on the full sum, then the tail j ≥ N with half-weight at N, then the theta tail on the retained nodes.

| Term | Check |
|---|---|
| E_θ | r₁₅(k) ≤ 2d(k) ≤ 2k, and \|4x² − 8x\| ≤ 4x² for x ≥ 1. The maximum over u is at u = 0 by the `K_MONO` check. The required constant is at most 24, and 36 is used. |
| E_disc | k³ ≤ 8^{k−1} justifies the denominator. Log-concavity gives geometric decay at rate λ_U. |
| E_quad | The error is at most 2∫₀^∞\|F(u+iv₀)\|du / (e^{2πv₀/h} − 1). The split at u = 2 and α₂ are correct. |

- **The constant 216:** this is not derived in `PROOF.md`. On the strip, \|4x² − 8x\| ≤ (4 + 8/c₀)\|x\|² ≈ 8.93\|x\|², and Σk³r^{k−1} ≤ 6/(1−r)⁴. With r₁₅(k) ≤ 2k, about 107 suffices. With the stated r₁₅(k) ≤ 6k, the same crude bound gives about 322, which exceeds 216. Use the sharper bound in the text.
- **Magnitude:** my hand estimate of E_θ is about 1.17 × 10⁻²⁴³, matching the Arb output. E_quad is near 10⁻²⁴⁸.

## 3. Verifier soundness
**Arb verifier:** sound.
- Comparisons succeed only when certain, and the error terms are rounded up.
- 320 digits comfortably covers cancellation down to 10⁻¹⁶⁸.

**Integer-interval verifier:** sound.
- Multiplication, division and square root round outward.
- The arctan, exp and cos remainders are covered.
- Cosine doubling stays valid when an interval crosses zero, and the Lipschitz widening is correct.
- A rounding edge case in `iv_exp_point` can push `y_hi` one unit past 1/2, but that raises an error, so it fails closed.
- The reported 2⁻⁷⁶² error is explained by 2⁻⁸⁰⁰ resolution multiplied by the theta prefactor.

**Consistency:** the reported signs imply H_xx ≈ 9.6 × 10⁻⁸ and t_ub − C ≈ 4.9 × 10⁻¹⁶¹. That agrees with rejection at t_ub − 10⁻¹⁶⁰.

**Negative controls:** the mutations are sensible, but any `ValueError` counts as a rejection. They should check the specific failure tag.

## 4. Corrections before publication
1. Put Ray's exact box and t-interval endpoints in the certificate, and check both in each verifier.
2. Replace the strictness argument and add the derivation of 216.
3. Remove the README's claim of a passed blind `CLEAN_ROOM` audit unless a separate, genuinely isolated audit supports it.
4. Change "768-bit" in the README to 800-bit, as in the code.
5. Soften "Zero-Shared-Code". The representation-count routines are nearly identical, and both verifiers use the same analytic formulas, so they would share any error there.
6. State that the two-sided enclosure is also conditional, because its upper half is.
7. Print t_ub in the PASS line and pin the previous bound in code. It is currently read from the certificate.

Minor: "zero floats" is not literally true, since `time.time()` returns one, though only for timing. `pi_iv` is unused in the cosine routine, whose docstring wrongly mentions reduction by 2π.

## Conclusion
Acceptance covers the conditional theorem only. It assumes that Theorem 2.1 is as quoted, that [x_L, x_R] ⊂ B₊, and that t_lo^Ray < t_ub < t_hi^Ray. It does not validate [Ray2026e], [Pin2026-21b], or the README's description of this audit.

VERDICT: ACCEPT