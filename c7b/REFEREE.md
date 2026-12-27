# Clean-Room Referee Report: Pin2026-7b (C_7b ≤ 380,895,342,088,234,883,453)

## What this audit is and is not

- **Method.** I had no execution tools in this session. I did not run either verifier, recompute the SHA-256 digests, or fetch `prajaybasu/gamma-measure@8ffad04`. This is a desk audit of the pasted source, witness and logs. I treat the logs as given and cannot confirm they came from the hashed files.
- **Scope.** As requested, the audit is conditional on the imported Lean core (`DiskCell.valid`, `DiskCell.Margins`, `concrete_conversion` and the clipped-count, centroid and separation lemmas). I did not verify that core, and nothing below endorses it.
- **Citation.** REFEREE.md should say this plainly. It should not present this report as confirming the Lean core, the Palomar registration, or the numerical runs.

## 1. Mathematical upgrades (checked by hand)

**Unit-step domination.**
- For t > 55, d ≥ (t−1)² + 1, and (t+3)((t−1)²+1) − t³ = (t−2)² + 2 > 0.
- cap = t_D + 3 ≥ t + 3 covers every t ≤ t_D.
- At t = 55: 55³ = 166375 ≤ 197649.
- D = 197646² exactly, so t_D = 197646 and the last cell covers [(t_D−1)²+1, D].
- From t³ ≤ cap·d and slope_num·cap ≤ K·slope_den it follows that ⌈slope_num·t³/slope_den⌉ ≤ K·d.
- K·1000 − 12332956·197649 = 2,437,596,421,000 − 2,437,596,420,444 = 556 ≥ 0. ✔

**Lemma 1 (general-k₀ Gauss circle).**
- The k+1 disjoint unit squares lie in the disk of radius r_k + 1/√2.
- So r_k ≥ √((k+1)/π) − 1/√2 = √((k+1)/π)(1 − η_k), with η_k = √(π/(2(k+1))) ≤ η₀ = √(π/1002) ≈ 0.05599 for k ≥ 500. ✔

**Lemma 2 (tail bounds and constants).**
- Using log(1−u) ≥ −u/(1−u) ≥ −u/(1−η₀), Σ_{k=k₀}^{n} (k+1)^{−1/2} ≤ 2√(n+1), Σ 1/(k+1) ≤ log(n+1), and ½Σ log(k+1) ≥ ½[x log x − x] evaluated from k₀ to n+1 (which is ≥ ½(n log n − n) − ½(k₀ log k₀ − k₀)), I recover exactly:
  - C_L = √(2π)/(1−η₀)
  - C₁ = 2√π/(1−η₀)
  - C₂ = π/(1−η₀)²
  - B_L = [k₀(ln k₀ − 1) − (k₀−1) ln π]/2 − L_p ≈ 1018.04 − 1018.74 ≈ −0.698, matching the logs.
- The comparison principle is valid for any n distinct nonzero lattice points. Tie-breaking at norm 160 is irrelevant (3 of the 8 points with r₂(160) = 8 are taken, and count_le(159) < 499 ≤ count_le(160)). ✔

**Box enclosures.** For integer t in [t_lo, t_hi], each enclosure holds with 1/t ≤ e₀ = 1/t_lo:
- width/(2t) ∈ (Wc/2 − 1/(2t), Wc/2 + 1/(2t)], enclosed by rad_iv.
- r_iv = [Wc/2 + 1/(2t_hi), Wc/2 + 3/(2t_lo)] encloses (width+2)/(2t).
- rows/t ∈ [Mc − e₀, Mc + e₀].
- (b+1)/t ∈ (bs, bs + 1/t], contained in bs_iv + e.
- The x, b and K enclosures are sound.
- ri, ro, hi, ho are conservative for the standard √2/2-padded lattice-count argument with N = (n+1)/t². This is consistent with n_iv = N − e², the √(N)·e terms and log(N t²).
- The polar-moment formula R⁴(u + sin2u/3 − sin4u/12) is correct (I derived it as I_x + I_y). Taking mo/ai is a valid upper bound for m₂. ✔

**L4 arithmetic.**
- I recomputed U·D + 4·K·m + 1 = 95,223,075,764,669,148,852 + 285,672,266,323,565,734,600 + 1 = 380,895,342,088,234,883,453 = J. ✔
- The record gaps and percentages in the README are arithmetically correct.

## 2. Implementation soundness

**V1 (integer intervals, scale 10³⁰).**
- `mul`, `div`, `rat`, `iv_sqrt` and `iv_sq` round outward correctly.
- Every series truncation bound is valid:
  - atanh: per-term deficit < 1, plus a geometric tail < 2, gives k+2.
  - Machin: 2k+2.
  - atan, sin and cos: k+1 using the alternating tail.
- The ln range reduction keeps |p/q| < 1/3.
- The atan and asin half-angle reductions are correct, and sin uses the Lipschitz-1 widening.
- The integer-to-box link and DiskCell.valid are checked exhaustively at all 197,592 t values.
- No floats, no `/`, no `assert`; the AST audit is meaningful, and `-O` cannot strip any check.

**V2 (Arb).**
- Ball arithmetic is rigorous. e₀ = 1/t.lower() is conservative.
- `_imax` is a correct interval max. Sub-box bisection uses exact `Fraction` midpoints.
- The slightly lower V2 minima (0.053375 / 0.051008 vs V1's 0.053508 / 0.052278) are what I would expect: a midpoint-radius product is wider than the endpoint product by 2r₁r₂.
- No floats and no asserts.

## 3. Findings (none is a soundness flaw in the certificate under the stated scope)

1. **Common-mode risk, the main residual.**
   - V1 states that its Margins formulas are "as supplied with the Wave 36 task".
   - V2's `_compute_margins` is a structural transcription of the same formulas.
   - Neither verifier reads the Lean source, so a mistranscription of `DiskCell.Margins` would pass both. "Zero shared code" does not mean independent formulas.
   - The k₀ = 500 constants and the unit-step schedule are, as the README admits, not formalized in Lean. Their validity depends on the Lean `certificateNeighborSum` / `separation_of_cell_margins_direct` treating the neighbor-sum bounds parametrically. I cannot confirm that; it belongs to the conditional premise.
2. **V2 is not a complete second verifier.** It does not check:
   - c = 4
   - D + 1 ≤ 2⁴⁰
   - DiskCell.valid at interior t
   - the integer-to-box link

   V1 alone carries these. The README should not call the verification "dual" for those items.
3. **README and log disagree.** The README says V1 min slack2.lo = 0.052282, while the V1 log shows 0.052278. Please regenerate the README from the hashed V1 so it describes the exact artifact.
4. **Minor command mismatch.** The README's V2 command omits `-I`, but the log was run with `-O -I`.

## Conclusion

Conditional on the imported analytic core, and on the supplied Margins formulas matching the Lean `DiskCell.Margins` at 8ffad04, I found no mathematical error, interval bug, floating-point leakage, or assert-stripping vulnerability. Items 2–4 are documentation and coverage fixes that should be made before publication.

VERDICT: ACCEPT