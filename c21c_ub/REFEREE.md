# Referee report: 240-digit upper bound for C_21c

**Scope.** I read all five files and re-derived the bounds by hand. I had no tools, so I executed nothing, and the run outputs are as you reported them. I also had no access to [Ray2026f] or [Pin2026-21c].

**Result.** I found no soundness flaw in the analytic bounds or in either verifier. The theorem depends on two facts about [Ray2026f] that the package asserts but doesn't check (F1, F2). Its strictness argument also needs one more sentence (F3).

## 1. Logical implication

**The implication holds, given x_L, x_M, x_R ∈ B_+ and t_lo^Ray < t_ub ≤ t_hi^Ray.**

- **Reality:** The sign pattern gives two distinct real zeros in B_+. The exact count of 2 makes these all the zeros in B_+, both simple. Evenness handles −B_+, and Theorem 2.2 excludes non-real zeros elsewhere. So all zeros of H_{t_ub} are real, and C_21c ≤ t_ub.
- **Strictness:** PROOF.md attributes this to de Bruijn monotonicity, which only gives ≤. The conclusion is still correct:
  - The three strict signs persist for t ∈ (t_ub − ε, t_ub], by continuity in t.
  - Theorem 2.2 also applies at those t, because t_ub > t_lo^Ray.
  - So H_t has only real zeros slightly below t_ub, and C_21c < t_ub.

## 2. Analytic bounds

**All three bounds are valid and correctly implemented in both verifiers.**

**Evenness of Φ_DH.** The trapezoid and Poisson step needs this, and PROOF.md doesn't state it. It reduces to two identities, which I checked numerically:
- 2(sin 72° + κ sin 144°) = √5
- 2(sin 144° − κ sin 72°) = √5 κ

**E_θ**
- |a(n)| ≤ 1, and successive term ratios for n ≥ K+1 are at most ρ_K.
- The trapezoid weights sum to U + h/2, and e^{3u + tu²} is largest at U.
- The size is about 10^−453, which is negligible.

**E_disc**
- n² − 1 ≥ 3(n − 1) gives Σ n q^{n²} ≤ q/(1 − q³)² ≤ q/(1 − 2q³), which justifies C_tail.
- The log-derivative at U is −α₀. The concavity needed for the geometric tail follows from α₀ > 0 and U ≥ 2.

**E_quad**
- The half-line error is at most 2∫₀^∞ |F(u + iv₀)| du / (e^{2πv₀/h} − 1), which gives the prefactor 16.
- |cos(x(u + iv₀))| ≤ e^{Xv₀}, and |e^{t(u + iv₀)²}| = e^{t(u² − v₀²)}.
- n² ≥ (n² + 1)/2 gives the factor e^{−(A₀/2)e^{4u}}. The remaining sum is at most 1/A₀ + 1/√(A₀e), so S_strip is conservative.
- The split at u₁ = 2 and the tangent-line tail with slope −β₀ are correct.
- 4v₀ = 4/3 < π/2 is checked in both programs.

**Numerical cross-checks**
- My hand estimate of E_quad is about 10^−402.48, or 3.3 × 10^−403. This matches the reported 3.31261 × 10^−403 and 2^−1337.
- Since ∂_t H = −H_xx, the reported signs imply H_xx ≈ 4.55 × 10^−81 and t_ub − C ≈ 2.6 × 10^−241. That is below 10^−240, and it explains why the control at t_ub − 10^−240 fails with `SIGN_M`.

## 3. Verifier soundness

**`verify_c21c_ub_arb.py` is sound.**
- Precision is set before any constant is built, and inputs enter as integers.
- Comparisons succeed only when certain.
- Error terms use upper endpoints, and the final signs use the correct endpoints.

**`verify_c21c_ub_intiv.py` is sound.**

| Component | Finding |
|---|---|
| Multiply, divide, square root | Floor/ceiling directions correct; zero divisors rejected |
| π (Machin) | Alternating tail covered by ±1 ulp |
| exp | Tail covered by +2 ulp; argument halving rounded outward; negatives by reciprocal |
| cos | Reduction interval correct, including straddling 0; tail ±2 ulp; doubling and Lipschitz widening correct |
| Theta recurrence | Produces q^{n²} correctly |
| `q_n2[1] == 0` break | Effectively unreachable, because upper bounds round up; harmless |

Accumulated rounding is roughly 2^−1359, far below |H(x_M)| ≈ 2^−1066.

**Controls and static claims.** Neither file contains an `assert`, and the integer verifier has no true division. All ten controls in each program should fail with their stated codes. No control exercises the box, improvement, decimal-mismatch or `SIGN_R` checks.

## 4. Findings

**Confirm or fix before publication**

- **F1. Containment in B_+ is not actually verified.**
  - Both programs test against [480.69023, 480.69024]. PROOF.md says only that B_+ contains x₀ ≈ 480.69023104 and has width > 10^−10.
  - x_mid is about 2.5 × 10^−10 from that rounded x₀, so the stated facts don't prove containment.
  - I expect containment to hold. At t_hi^Ray the colliding pair should sit about 10^−15 either side of the collision point, and a box containing both would contain all three test points.
  - Quote the exact endpoints of B_+ and check against them.
- **F2. t_lo^Ray < t_ub is asserted but never checked.** Its value appears nowhere in the package. State it, hard-code it and test it.
- **F3. The strictness argument is incomplete.** Add the continuity argument from Section 1.

**Documentation errors**

- **F4.** README says 1400-bit intervals, but the code uses `P = 1380`.
- **F5.** PROOF.md §3 item 1 contains a leftover draft formula ("$? More sharply"). It omits e^{3U} and should be deleted.
- **F6.** README already declared this audit passed with `VERDICT: ACCEPT` before it took place. It also credits Claude Opus 5.6 with assisting, and I am that model. Describe this as an AI referee pass by the same model, not as independent review.
- **F7.** The 10^−240 enclosure is also conditional on Theorem 2.2, and it relies on [Pin2026-21c], which this package doesn't verify.

## Conclusion

The certificate establishes the three signs with a margin above 10^81, and the conditional theorem follows. My acceptance covers the theorem as conditional on Theorem 2.2, **including** B_+ ⊇ [x_L, x_R] and t_lo^Ray < t_ub ≤ t_hi^Ray. If the text of [Ray2026f] contradicts either one, this verdict no longer applies.

VERDICT: ACCEPT