# Referee report: C_22e 250-digit enclosure

**Scope of this verdict.** I audited the numerical enclosure of the stated formula. I did not referee the theorem that this formula equals the least Möbius energy.

## 1. Soundness of the verifiers: pass

**Primary**
- **Uniqueness:** P(x)/x² has the same sign as P. Its derivative on (0, 1/3) exceeds 54 + 27 + 44 − 75 = 50, so there is exactly one root. The signs P(u_L) < 0 < P(u_U) are checked in exact integers.
- **π²:** the Machin identity is correct. The alternating partial sums bound each arctangent on the correct sides, and the subtraction uses the opposite endpoints correctly.
- **Algebraic factor:** each monomial is bounded in the correct direction. The radicand (1−3u)(1+5u) is positive on the domain. Integer square roots are rounded outward and checked by squaring.

**Independent**
- **Root:** the substitution x = t/(3(1+t)) maps t > 0 increasingly onto (0, 1/3). The transformed quintic has one sign change, so Descartes' rule gives at most one positive root. Opposite signs at 0 and 2 give existence.
- **π²:** the series 18 Σ 1/(k² binom(2k,k)) and its differential equation derivation are correct. The allowance of 640 + 1 units covers every floor and the tail.
- **Energy:** the squared formula is correct. Its numerator and denominator are both increasing, and the endpoints are paired outward.

I confirmed both polynomial identities in exact arithmetic at 29 points, more than their degrees require. I also confirmed the Machin identity and all 640 central binomials.

## 2. Independence and asserts: pass

- `ast.Assert` count is 0 in both files, and neither contains a float literal.
- They share no function names or bodies and do not import each other. The only common dependency is Python's standard library, including its JSON parser.
- The root isolation, π² and energy comparison methods all differ.
- Both pass with and without `-O`.
- I ran 16 altered certificates (shifted, swapped, widened, wrong type, missing field). Both verifiers rejected all 16.

## 3. Enclosures: pass

I recomputed the value separately with 400-digit decimals, a Newton root and Chudnovsky π. This is a cross-check, not a proof.

| Pair | Strictly encloses | Width | Position inside |
|---|---|---|---|
| `u_L`, `u_U` | yes | 10^-280 | 0.750 |
| `L_rat`, `U_rat` | yes | 10^-260 | 0.737 |
| `lower_250`, `upper_250` | yes | 10^-250 | 0.331 |

The tight bracket lies strictly inside the 250-digit bracket.

## 4. README: pass, with one edit needed before release

- There are no em dashes and no private or local paths in the README, verifiers or certificate. The mathematical statements are correct.
- The scope is stated accurately: the formula is a premise, and "the geometric identification of the minimum is assumed."

**The premise is weaker than the README suggests.** The folder has no copy of `constants/22e.md`, so I read the current upstream version. The formula matches it exactly, but upstream says:
- The solution is "proposed in a preprint" dated 28 December 2026 that "awaits independent verification". Its bounds are starred as pending.
- [KK1993-22e] supports only the infimum within the torus trefoil family. The global lower bound rests on [Schoen2026-22e] alone.

The README cites both together, does not say the preprint is unverified, and opens with unqualified bounds on C_22e. **Before release:**
1. State the condition beside the headline bounds, for example "conditional on Theorem 1.1 of [Schoen2026-22e], an unverified preprint".
2. Separate what the two sources support.
3. Define the two citation keys, which currently have no reference list.

As a sanity check, I minimised the torus trefoil energy integral numerically. It gave r ≈ 1.85728 and E ≈ 74.4120429, matching the formula to about 8 decimals. This supports the formula as the torus trefoil value, but says nothing about the global lower bound.

## Other notes

- `codex.log` is a working log and is outside my hygiene check. Leave it out of any release.
- `referee_report.md` is empty. I changed no files in the folder.

## Conclusion

The certificate rigorously encloses the stated formula at 250 decimal places, and I found no mathematical or code defect. Acceptance covers that conditional numerical claim only. It does not establish the least Möbius energy unconditionally.

VERDICT: ACCEPT
