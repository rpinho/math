# Referee report: 250-digit bracket for the Gardner root α⋆ (C_80a)

I read only the four package files and `80a.md`; `codex.log` was not opened. I checked the derivations by hand, ran both verifiers, ran my own tamper tests, and solved for the root with separate code.

## 1. Mathematical soundness: pass

**Equations.** With a² = q/(1−q), R = αf/(1−q) and Ψ = E tanh²(√R Z), the fixed-point equation and G are the standard zero-margin Krauth-Mézard / Gardner functionals. The log 2 term is counted once. I re-derived these identities, and the code matches them:
- **q-derivatives:** R_q = α(f + a f_a/(2q))/(1−q)² and L_q = −f/[2(1−q)].
- **Entropy derivatives:** G_q = −F R_q/2 and G_α = L − F R_α/2.
- **Uniqueness:** along the branch dG/dα = L ≤ −log 2, by Jensen. With F_q < 0 and Ψ_α > 0 certified on a rectangle containing both q boxes, the sign change isolates exactly one root there.

**Strip lemmas.** All of these hold with slack:
- |M(w)| ≥ 0.4 M(x) for x ≥ 0; the actual constant is 0.4016.
- For x ≤ 0 the shift in H is at most 0.3964, below 0.41, so H has no zeros in the strip.
- In a sampled numerical check, |X| and |tanh| reached 5% and 57% of their claimed bounds.

**Primary verifier (Gauss-Legendre / Arb).**
- The scaled ellipse half-heights are at most 0.585 and 0.829, inside the 0.75 and 0.85 strips.
- The majorant B = 10¹⁶ covers all six integrands, including the derivatives.
- The error 4·38·B·ρ^(−2n)/(1−ρ⁻¹) is correct and equals about 1.6×10⁻²⁶⁹. The tail B·e^(−722)/37 is also correct. Their sum is checked below 10⁻²⁶⁶, against residuals of about 2.6×10⁻²⁵⁶.
- The mean-value transfers stay inside the certified rectangle.
- The FLINT signatures and `arb_lt` semantics are used correctly.

**Independent verifier (integer trapezoid).**
- The density derivative (t²−v)/(2v²) and the majorant D are correct. ∫D ≈ 3.7×10¹⁰, below the claimed 10¹².
- The aliasing and tail bounds are correct, and the code checks their sum below 10⁻²⁷⁸.
- The second-derivative bound of 10⁶ is very loose; I get at most about 3×10⁴.
- The backward Mills recurrence, its Cauchy tail (2^166.4 < 2^170), and the exp, log and Machin truncations are valid.
- Every multiply, divide, root and series step rounds outward.

## 2. Independence and `-O`: pass

- Neither file imports or references the other. They differ in quadrature, integration variable, arithmetic and special functions.
- The only identical non-trivial line is the `__main__` guard.
- `ast.Assert` count is 0 in both, and neither contains a float literal.
- Both print PASS under `python3 -O` (Python 3.15.2, FLINT 3.6.0), using about 5 s and 4 s of CPU.
- The primary rejects its own 10/10 controls. Both programs rejected all 9 of my mutated certificates and accepted the baseline.

| Quantity | Primary | Independent (×10⁻²⁶²) |
| --- | --- | --- |
| G at α_L | 2.88877673548×10⁻²⁵¹ | [288802767573, 288952579523] |
| G at α_U | −7.97900346300×10⁻²⁵¹ | [−797975252276, −797825440325] |

## 3. Strict enclosure: pass

I ran a 285-digit Newton solve in `mpmath`, using a trapezoid rule in z. It started from (0.83, 0.56) and used no certificate data. This is a non-rigorous cross-check:

- (α⋆ − α_L)·10²⁵⁰ = 0.265811…, strictly inside (0, 1). This also confirms the README's claim that A/10²⁵⁰ is the nearest 250-place rounding.
- q⋆ and ∂_qΨ = 0.74352398798671 agree with the certificate.
- The bracket lies strictly inside the [NW2026-80a] 60-digit bracket and matches the 100-digit [Tir2026-80a-v2] prefix.
- A has exactly 250 digits, and both certificate endpoints match it.

## 4. README: pass

- **Scope:** it claims only the scalar root. Branch identification is attributed to [DS2025] Prop. 1.3, and capacity transfer to [Shm2026] Theorem 1.1 with its computer-assisted hypotheses.
- **Style:** there are zero em dashes and zero private paths. The two en dashes are in proper names.

## Limits of this audit and non-blocking remarks

1. I did not open the cited papers, so the equation numbers, (153) and the theorem wording are unchecked against the PDFs.
2. The primary verifier trusts FLINT. The independent verifier does not, so the result does not rest on FLINT alone.
3. Both verifiers rely on the same strip lemma in the README. The code is independent, but that piece of analysis is shared. I re-derived it by hand.
4. Only the primary has built-in negative controls. Adding some to the independent verifier would help.
5. Leave `codex.log` out of any release, since it has not been audited for private content.
6. Any table entry in `80a.md` should keep the `*` marker, because the capacity interpretation is inherited.

I found no blocking defects.

VERDICT: ACCEPT
