# Referee report: 250-digit upper bound for C_4a

**Summary:** the certificate rigorously establishes C_4a < Γ_ub. I found no flaw that affects soundness. There are two documentation points to fix or confirm before release, plus some minor remarks.

## Scope
- I ran the copies in `~/dev/math-certificates/c4a`. I compared them with your text by reading, not byte for byte, and saw no differences.
- I didn't open the existing `REFEREE.md`.

## Mathematics

| Step | Result |
|---|---|
| **Cited theorem** | Correct. I read arXiv v1: Theorem 4 gives \|A\| ≤ 3m_{(q−1)n/3}, so 3m_{2n/3} for q = 3. Taking α = β = γ = 1 is exactly the cap-set condition. |
| **Monomial bound** | Correct. For x in (0,1), deg ≤ 2n/3 gives x^deg ≥ x^{2n/3}, and the full monomial sum is (1+x+x²)^n. |
| **Limit** | Correct. 3^{1/n} → 1, so C_4a ≤ Γ < Γ_ub, and the strict inequality is justified. |
| **f′, f″, discriminant −39** | Correct, re-derived by hand. |
| **Minimizer x\* = (√33−1)/8** | Correct. It is the unique root in (0,1), and the paper's Corollary 5 has the same value. |
| **Γ³ = (5589+891√33)/512** | Correct, confirmed in exact rational arithmetic over Q(√33). |
| **Integer criterion (§3)** | Correct. The sign condition L > 0 is handled properly in both directions. |

The upper bound doesn't depend on x\* being the minimizer, because f(x) ≥ Γ for every x in (0,1). I used this as a check that avoids the closed form: at a rational x near x\*, f(x)³ < Γ_ub³ holds exactly.

## Certificate
- **Digits:** my own integer cube root with 80 guard digits reproduces all 251 digits of Γ_lb. The next digits are 1854…, so Γ is not close to either endpoint.
- **Improvement:** 2.755105 − Γ_ub = 3.869763669997787…×10⁻⁷, as claimed. The abbreviated numerator in the README is also correct.

## Verifiers
- **Runs:** both pass with exit code 0 and 12/12 controls rejected with the expected codes. Verifier 1 needed an environment with `python-flint` (0.9.0 here).
- **Verifier 2 scaling:** 512·S³ = 4096·(a+b√33)·X², with X = 8x and S = 64(1+x+x²), is correct.
- **AST claims:** `Assert == 0` in both and `Div == 0` in Verifier 2 are true. The only floor division is in the timing line, and `float()` appears only in a negative control.
- **My own mutations:** shifts of ±1, ±2, ±10⁵ and ±10¹⁰⁰, altered identity constants, missing fields and wrong types were all rejected, except for two harmless variants:
  - Verifier 1 accepts the identity scaled by 2, which is mathematically equivalent.
  - Both accept `true` for `1` in `x_star_poly`.
- **Precision:** Verifier 1 rejects at 64, 400 and 830 bits, and accepts at 900, 1200, 2400 and 8000. Low precision therefore fails safely.

## Documentation points
1. **The referee claim may be out of date.** The README says the blind audit passed, but `REFEREE.md` is timestamped 13:58, while the README, `PROOF.md` and both verifiers were modified at 14:00. Tie the claim to a report on the final file hashes.
2. **This is a sharper decimal, not a new bound.** The public C_4a page already lists Γ as this same minimum, with x\* and the value 2.7551046130…. `PROOF.md` says this clearly. Any submission should too, and shouldn't imply a mathematical improvement on Ellenberg–Gijswijt.

## Minor remarks
- The README should state the `python-flint` dependency; the default `python3` on this machine lacks it.
- Some checks are constant and can't fail, such as `disc_fpp < 0` and `1 < 33 < 81`. They document the proof rather than test the certificate.
- Verifier 1 never checks that x\* is a root of 4x²+x−2, but Verifier 2 does.
- The controls hard-code 250, so a valid certificate with `den_pow10 > 250` would fail in the control stage. That is a false rejection, never a false acceptance.
- `isdigit()` admits characters like `²`. These still raise an error, but without a matching error code.

None of these points affects the validity of C_4a < Γ_ub.

VERDICT: ACCEPT