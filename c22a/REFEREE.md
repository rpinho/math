# Referee report: Pin2026-22a, C_22a < 856883928/10^8

I found no soundness flaw in either verifier. My acceptance is conditional on the imported Gu 2026 reduction and on the pasted logs being genuine.

## Scope
- **Nothing was executed.** I had no execution or file access, so this is a source and log audit. I did not recompute the SHA-256 digests.
- **`cert_c22a.json` was not included.** Claims about its contents rest on your logs. Neither verifier hashes its input, so the logs are not cryptographically tied to the listed digests.

## Mathematics, checked by hand

| Item | Finding |
|---|---|
| Square-root bound | With t = √E·P², √E − (3EP² − E²P⁶)/2 = √E(t−1)²(t+2)/2 ≥ 0. With Φ > 0 and nonnegative weights, this gives H_lo ≤ H. |
| Role of P | P is only a witness. A bad P weakens the bound but cannot falsify it, so there is no circularity. |
| V1 scalings | 2DΦ, 2DA, 4DU, 8D²X, 64D⁴K and 32D⁴E are all correct. |
| V2 factored form | X = −F + (1−r)G and E = 2FG − (1−r)G² − 4r²wA² are correct. The code also checks them exactly. |
| Moments | The Beta recursion and closed form, x- and y-moments, and prefactors 3/(512D⁵Z²), 1/(16384D⁹Z⁶) and 4 (V2) are correct. |
| Final inequality | The powers of π are correct. The Machin truncation (61 and 20 terms) gives a true upper bound. |
| Arithmetic | Hand evaluation from the logged V/π and H_lo/π gives about 8.56883927, consistent with the logs. The fraction and the README's stated improvements are correct. |

## Verifier 1
- **Kronecker packing:** the slot width bounds every product coefficient, so slots cannot overlap.
- **Bernstein tests:** conversion, de Casteljau splitting and normalization introduce only positive common factors. All-positive coefficients therefore prove strict positivity on closed boxes.
- **Root test:** the ordered `+…C…−` pattern with U_r < 0 on contiguous C leaves proves exactly one simple root.

## Verifier 2
- **Kronecker stride:** the tracked w-degree of the integrand stays below 256, so there is no aliasing.
- **Enclosures:** the Taylor radii, second-order jets, dual arithmetic and mean-value forms are valid. Arb comparisons succeed only when certain.
- **Coverage:** the initial 8×8 grid covers the closed square, and boxes are dropped only once all conditions hold.
- **Integration:** the sum is exact and is rounded into Arb once.

## Floats and `-O`
- **Floats:** I found no float-producing operation in either file. V2's `/` acts only on `Fraction` or `arb`. V2 does not reject floats while parsing JSON, but its type checks reject them in every field it uses.
- **Asserts:** neither file contains `assert` or depends on `__debug__`. All checks use explicit exceptions, so `-O` strips nothing.

## Non-fatal findings
1. **The result is conditional.** Both verifiers take the formulas for A, U, X, K, V and H, the critical-point criterion, and C⁴ ≤ 12V⁴/H³ as input. An error there would affect both. V1's docstring says this, but the README should too. A and U do match the components of a divergence-free axisymmetric field with r = 1−R² and w = cos²θ, but I did not re-derive the full reduction.
2. **The status notes are stale.** V1 says it was never executed, and V2 says it was written without an interpreter. Both conflict with the logs. Editing them changes the digests, so rerun and rehash.
3. **The README misdescribes V2's integration.** "Direct Arb moment integration" should read "exact integer integration, rounded once into Arb".
4. **The timings differ.** The README gives 5.44 s and 22.35 s, while the logs show 5.514 s and 21.091 s.
5. **One V2 control is mislabeled.** Control 4 ("Φ < 0") is rejected by the axis check, so the Φ gate is not exercised. No V2 control targets the (A,U) gate.
6. **V2 runs without `-I`.** A planted module in the script directory could shadow an import. Use `python3 -I -B -O`.
7. **"Blind" and "independent" are overstated.** The README credits Claude Opus 5.6 with assisting the work, and I am the same model. I was also shown the claimed result and passing logs. Describe this as an AI-assisted source audit without execution, not independent peer review.

None of these invalidates the certified inequality. Items 1 and 7 should be fixed before publication.

VERDICT: ACCEPT