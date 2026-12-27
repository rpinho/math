# Adversarial audit: C_111a > 9.083096588 via twin-K_40

**Scope.** I had no execution tools, so this is a line-by-line reading plus hand arithmetic. The two PASS results are as you reported them. The certificate's middle schedule rows were elided, so I did not see them. I take the [RW2023] geometric input as given, and I did not audit novelty or the "world record" status.

## Mathematics (re-derived)

- **1D identity: correct.** After tilting, bridge mass at k is ½·P(u≥0, v≥0) for a fair monotone walk at time i+j−1−k. The events u<0 and v<0 are disjoint, and P(u<0) = P(F_i < j−k). The index `TA[y+m+1]` and the ½ factors are right, including for i=0 and k=0.
- **Cone lemma: correct.** The delicate boundary step needs g(0,j−1)/2 ≤ 2Φ(j) − Φ(j+1). It follows from concavity and Φ(−1)=0. Shifts Φ(·+k′) stay in the cone.
- **Signed intermediate mass: sound, but under-documented.** Hat-splitting a *negative* density would raise the bound.
  - The valid order is to split the true nonnegative output first, then replace the NB law.
  - The interpolated test function is still nonnegative and nondecreasing, so the loss stays convex and nonincreasing in y.
  - This gives the same formula as the code. The docstrings should say so.
- **Twin functional: correct.** Σ(k+k′+1) = Z(Z+2M). The anchors 8, 72 and 5616 are consistent.

## V1

- **Kronecker:** `min(ma·Σb, mb·Σa)` bounds every slot and every input, so no carry is possible. The batched padding `len(t)-1` prevents block overlap.
- **Grid formula:** the hat weights (d+1)/2 and (d−1)/2 are correct, and the exponent `2*ea-2` matches the factor 4.
- **Rounding:** state vectors round down and NB tables round up. Tails move down in NB tables (raising the loss) and are dropped in states. All of these are in the safe direction.
- **NB levels:** `(2*cap-2).bit_length()` covers `la ≤ 2*cap-1`. Truncation at `la` is exact because TA vanishes there.
- **Target power:** `pow_upper` performs exactly k squarings, all rounded up. `greater` is strict and correct.

## V2

- **NB recurrences:** S(i) = i·C(2i,i)/4^i, and both the up and down ratios are correct.
- **Hoeffding:** both tails are correct. The exponent in the upper tail is convex, so the geometric majorant is valid.
- **`split_law`:** interpolating upper bounds of a convex S, then continuing with slope 1, dominates S. For n≤20 the interpolant is convex by construction, so omitting the sign check is harmless. For n>20 the sign is checked.
- **`settle`, `fit`, `merge_pairs`:** all lower the bound. Exponent bookkeeping is correct.
- **Arb usage:** comparisons are true only when certain, and I found no int/int true division.

## Certificate arithmetic (by hand)

- e₄₀ + 2e₃₉ = 1684560974068 + 2·907693545426 = 3499948064920, which matches `value_exp2`.
- (mantissa · 2^exp2)^(1/2^40) ≈ 9.0830965889664, which matches the stated 9.083096588966.
- The margin over 9.083096588 is about 169 bits in the 2^40-th power, far beyond any rounding concern.

## Non-fatal findings

1. V1 and the certificate's `claim` field name only 9.08309658, and V1's stretch target is 9.083096585. In V1, 9.083096588 follows from the bisected `best` value. Only V2 tests it by name. Add it as an explicit V1 target.
2. V2 checks only the certificate's level and target, not its mantissa, and it skips the check if the file is missing. It is an independent recomputation, not a validator of the certificate.
3. The verifiers share no code but do share the 1D identity, the cone lemma and the [RW2023] theorem. They are not independent of an error in those.
4. The "NOT yet executed" headers and the old V1 filename are stale.
5. Some negative controls are weak: the forged-integer control is a plain equality test, and V2's `cone_dominated` rejects only on proven violation. Soundness does not rest on them.

I found no soundness flaw, unsafe rounding, off-by-one, overflow, tail-bound error or silent assert. Acceptance is conditional on [RW2023] theo:polytwinasym and on the reported runs being of these exact files.

VERDICT: ACCEPT
