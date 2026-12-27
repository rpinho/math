# Referee Report: Wave 38 C_84b (Pin2026-84b), Revised Bundle

**Scope and limits.** This is a desk audit of the pasted sources, witness, README and logs. I had no execution tools, so I did not run either verifier or recompute the SHA-256 digests. The verdict is conditional on:

- the imported SDP2026c supply (`log_rd`, `mark_in`, `mark_out`, `real_places_loss`);
- the SDP2026c / Tir2026-84b-v2 product-shell reduction framework, including the margin formula, the `log π` normalisation, and the `10^-6` reserve;
- the logs being genuine runs of the hashed files.

An AI desk audit does not replace independent human refereeing of the reduction lemma, which the bundle imports rather than proves.

## 1. Hand recomputation of the key numbers

| Quantity | My recomputation | Logs |
|---|---|---|
| Fee mass with r_j ≤ a = 0.32 (first 7 atoms) | 188384/10^6 = 5887/31250 | ✓ |
| denom_tail = a·R² − (s−1) | 250.88 − 0.128 = 250.752 = 31344/125 | ✓ |
| B/(a(s−1)) | 0.294341/0.04096 = 7.186060 | ✓ |
| Σ f_j/r_j | ≈ 1.46174 | ✓ (1.461734926) |
| tail_ratio = BΓ(s)/a^s | Γ(1.128) ≈ 0.94066, a^s ≈ 0.27657, ratio ≈ 1.00108 | ✓ |
| gamma_tail = log(tail_ratio)/s | 0.00108313/1.128 = 0.00096022 | ✓ |
| M(0) = B/s + Σf_j | 0.260940 + 0.714791 = 0.975731 | ✓ |
| RHS(0,0) = exp(−2s·φ(1)) | φ(1) = Σ_odd p_j = 0.011579, exp(−0.026122) = 0.974216 | ✓ |
| sup\|2csψ\| bound W_b | 0.227989 × 0.645685 = 0.1472 < 1, giving N = 17 for ε ≤ 10^-30 | ✓ |
| Margin assembly | 2.860429988 − 2.691376829 − 0.212618008 + 1.759970796 − 1.716404 − 0.0000005 = 1.4478e-6 | ✓ |
| Record deltas | −8.0e-7 (Tir), −2.149e-5 (NW), −2.78e-5 (SDP) | ✓ |

- The two verifiers agree to all printed digits on log Z, E_G[φ_rem], the toll, C_tot, the margin and gamma_tail.
- The margin's enclosure radius is about 4e-12, against about 4.5e-7 of headroom over the reserve.
- In V2 control C01, the reported counterexample Q(63/64) ≈ −13.30 is consistent with −156·P₁₂(63/64), using P₁₂(63/64) ≈ J₀(12.5·0.177) ≈ 0.11, plus the baseline Q.
- That counterexample point is also consistent with the DFS pop order (the last interval [31/32, 1] is examined first).
- The V2 box accounting is internally consistent: certified + pruned + splits = boxes in both 4c (28 + 246 + 6 = 280) and stage 5.

## 2. Mathematical soundness checks

**Stage 1 (convexity)**
- G'' = L(1−L)[1 + (1−y²)ψ_yy − 2yψ_y] is correct. I derived it from L' = −L(1−L) and L'' = (1−2L)L(1−L).
- The Legendre eigen-relation gives Q = 1 − Σ j(j+1)d_j P_j. The constant shift for even j is irrelevant to Q.
- V1 shows positivity by Q(±1) > 0 plus zero Sturm roots in (−1, 1].
- V2 checks the polynomial identity exactly and uses a Taylor-bound cover. Both are sound.

**Stage 2 (Gibbs integral)**
- In the L variable, exp(cx − 2csG) dx becomes L^{2cs−c−1}(1−L)^{c−1}e^{−2csψ} dL. V1's Beta(2cs−c, c) moments and V2's exponents e1 and e2 match this.
- V1's Taylor remainder is bounded by ε·B(α,β), and by ε·sup|φ_rem| for the numerator. The sup bounds use |P_j − 1| ≤ 2 for even j and |P_j| ≤ 1 for odd j. B(α,β) cancels in E. This is correct.
- V2's endpoint pieces on [0, δ] and [1−δ, 1] are valid mean-value enclosures with exact weights δ^{p}/p.

**C_tot**
- ∫₀^∞ M(z) dz = B/(a(s−1)) + Σ f_j/r_j is correct for s > 1.

**Stage 4a/4b (tail lower bound on M)**
- The incomplete-gamma tail bound ∫₁^∞ τ^{s−1}e^{−xτ} dτ ≤ e^{−x}/(x−(s−1)) holds via τ^{s−1} ≤ e^{(s−1)(τ−1)}.
- Atoms with r_j ≤ a dominate e^{−az}. Together these give M(z) ≥ BΓ(s)(az)^{−s} for z ≥ R².
- This reduces the tail to gam + φ(L_u) + φ(L_v) + log[(1+u²)(1+v²)/(u+v)²] > 0. Both verifiers check exactly this expression.

**Stage 4c (tail cover)**
- V1, region u ≥ R/2: the bound uv/(u+v) ≥ R/4 is correct, and so is the φ range over L ∈ [0, 4/(4+R²)].
- V1, region u ≤ R/2: the substitution t = 1/v correctly yields gpt(t) − 2log(1+ut). Its partial derivatives are correct, and the outside test t₀ > 1/(R−u₁) is correct.
- The two V1 regions plus the compact region cover all of {0 ≤ u ≤ v}.
- V2's angle coordinates are correct: L = cos²θ, y = cos(πt), and the log term equals −2 log sin(π(t_u+t_v)/2). The derivative −π·cot is right, and so is the prune test via tan.

**Stage 5 (compact region)**
- M is decreasing and M' is increasing, since M'' ≥ 0 when fees are ≥ 0. So the corner-based enclosures of M and M'/M are valid, and both verifiers orient them correctly.
- h'(x) = 2xL(1 − Lφ'(L)) in V1 and the y-form in V2 are correct.
- The series and asymptotic branches for the incomplete gamma are rigorous in both verifiers. This covers the alternating tail for k > 30 > x, the ratio-≤-½ tail, and the asymptotic Γ(s+1) branch with x − s.

**Interval primitives in V1**
- Outward rounding is correct in iv, mul, inv and divi.
- exp range reduction keeps |r| ≤ 1/16, with a degree-20 Taylor tail below 2^-149.
- log normalises w to [0.75, 1.5); the atanh tail factor 9/8 is valid.
- π uses Machin's formula with explicit error terms.
- The Stirling expansion (shift 40, 11 terms) is bounded by the first omitted term.

## 3. Non-blocking remarks

1. **README real_places_loss wording.** The parenthetical "from nrRealPlaces ≤ d/10^8" does not by itself visibly yield 5/10^7. You state the value is verbatim from SDP2026c, it is subtracted in the margin, and all files now agree on 5/10^7. So there is no soundness impact, but a one-line derivation would help readers.
2. **V2 control C09 display.** The printed first line is the 4a header rather than the 4c failure reason. The pass/fail test checks `tag == "4c"`, so this is cosmetic.
3. **V1 control 10 label.** It is labelled "shell" but is caught in stage 5. This is cosmetic.
4. **Hard-coded record.** The "live record" 949471/500000 is hard-coded, so the improvement claim depends on that being current.
5. **Digests.** Recipients should recompute the SHA-256 digests themselves; I could not.

## 4. Conclusion

I found no remaining mathematical or implementation soundness flaw in the revised bundle, within the stated conditional scope. Every stage inequality is correctly derived and rigorously enclosed in two independent implementations. The printed numerics agree with each other and with my hand recomputation. The planted-error controls hit the intended checks.

VERDICT: ACCEPT