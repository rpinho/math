# Referee report: final audit of the C_15b 250-digit certificate

**Method and limits.** This session has no tools that run code, so I did not execute V1 or V2. The exit-0 results and the 12/12 negative controls are as you reported them. I audited the code, the certificate and PROOF.md by reading them, and I hand-checked the reduced-recurrence algebra and the inequality in the N₀ check.

## The five prior items: all resolved

1. **Certificate included.** It is internally consistent:
   - `C_lb_dec` and `C_ub_dec` match `C_lb_num` and `C_ub_num` over `C_den = 10^250`.
   - `alpha_lo_260d` extends the C_lb digits with `…1006070859`. So C_lb < α_box < C_ub, with a margin of about 1.006e-251.
   - That margin is well above the box contribution (half-widths 1e-265 and 1e-264).
   - The prior 20-digit bound is a prefix of the C_lb digits, and the difference is +4.729227581301e-21.
2. **V1 is read-only** (no writes). It accepts `explicit_finite_N0` only if it is at least the required N₀. That is valid because `slope > 0` is checked, so every N above the required one also passes.
3. **V2 has no BURNIN constant.** `k0` comes only from `burnin_steps`, and landing strictly inside B is checked after exactly k0 cycles.
4. **PROOF.md** states the conditional scope, encloses liminf and limsup in (C_lb, C_ub), and says C_ub does not bound C_15b.
5. **Verifiers**: as reported.

## Soundness checks I did by hand

- **Reduced vs. unreduced.** From the Comp_B and Comp_I formulas, with H = ρh_B + (1−ρ)h_max:
  - H' = H_X + H_{Y1} + H_{Y2} + (1−ρ')z exactly, provided the larger colour is aligned in both completions.
  - The δ' formula for Comp_B follows by subtracting the h_A' and h_C' formulas.
  - So `g = omr_new·z` and `H_blocks = 8·D_{Y1} + 96·D_{Y2}` are correct.
- **Induction for k ≥ k0.**
  - `d_mid(B) > 0` gives the "center strictly larger" condition for Comp_A on the mid state.
  - `Y2 sep` gives the same condition on Y2.
  - `z(B) > 0` makes the other colour the new maximum, which is what the A↔C alternation assumes.
  - F(B) ⊂ int(B) then keeps every later state in B, so each later g_k lies in g_box.
  - That gives liminf and limsup inside the hull of α_box.
- **The N₀ inequality in V2.** `2·H_N0_lo·C_den > C_lb_num·b_N0·LN2[1]` is correctly scaled: both sides carry one factor of S, the code is right and only the comment is muddled.
  - The lower bound on H from `cur_H[0] + m_rem·(H_blocks+g_box)[0]` is valid.
  - Using the upper end of ln 2 is the conservative direction.
- **Plausibility.**
  - N₀ ≈ 3.43e248 means b_{N₀} ≈ 3.57e250. That implies a transient offset K ≈ 0.36, which is consistent with the low-rate Y2 seed.
  - k0 = 863 implies a contraction of about 0.49 per cycle.
- **V2 interval arithmetic.**
  - Rounding directions are correct in `iv_mul`, `iv_div`, `iv_div_int`, `ln_lower`/`ln_upper` (range reduction via ln(1+2⁻ᵏ) = 2·atanh(1/(2^{k+1}+1))) and `exp_neg_small`.
  - The clamps on the series tails, and the clamps to 0 (on nb, ni, wB, wI and gap_u), are all mathematically valid.
  - The Machin-type ln 2 identity is correct and is cross-checked against 2·atanh(1/3).
- **V1 (Arb).** It uses strict ball comparisons, and the outward endpoints come from `.lower()` and `.upper()`. That is rigorous.

## Non-blocking notes (fix if convenient)

1. **Unverified JSON fields.** Neither verifier checks `alpha_lo_260d`, `alpha_hi_260d`, `margin_above_tir2026_v2`, `coarse_word_counts` or `digits`. Mark them informational, or check them in V1's cert path.
2. **Missing symmetry lemma.** PROOF.md should state the A↔C symmetry explicitly: the reduced map, which uses only Y_A blocks, equals the true alternating dynamics for every k. Right now this is implicit, and it is what the induction past k0 rests on.
3. **"Strict overlap" is a misnomer.** Overlap is a consistency check, not equality, and the unreduced intervals widen with depth. The proof rests on the algebraic identity above, so say that rather than leaning on the overlap checks.
4. **The two verifiers share a model.** V1 and V2 use the same transcription of the [OAI2026] formulas. They guard against numeric and implementation errors, not against mis-transcription. A blind referee cannot check the transcription without the paper, and that is the main residual risk; it sits inside the stated conditional scope.
5. **The coarse-word count is not used.** The 2·2^m−1 count is verified but never enters the numeric chain. It is fine as a sanity check, but it is not load-bearing.
6. **The improvement is precision only.** This is the same construction with more digits of the same limit. That is legitimate and PROOF.md frames it that way, but the venue should judge whether a gain of +4.7e-21 counts as a new record.
7. **Context outside my knowledge.** Calling this the "dual matrix multiplication exponent α" at about 0.4666 is far above the published α ≥ 0.3213 that I know of (2024 literature). This stands or falls entirely with [OAI2026] or with C_15b's own normalization. The certificate is correctly conditional, but readers will notice the gap.

## Conclusion

The fixes are sound. Within the stated conditional scope, the certificate logic holds: burn-in, invariant box, an enclosure of width 10⁻²⁵⁰ for the cycle rate, and an explicit finite N₀ for a strict lower bound on α. This rests on the reported runs, which I could not execute myself.

VERDICT: ACCEPT
