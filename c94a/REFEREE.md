# Referee report: c94a

**Scope and limits.** I audited this by reading and hand calculation, and I did not execute either verifier. I checked the decimal expansion by hand only to about 22 places. The remaining digits rest on both programs printing `PASS`. I also did not consult [BBDEL2021]. The bundle credits Claude Opus 5.6, the model writing this report, so this is not a model-independent review.

## 1. PROOF.md

| Item | Finding |
| --- | --- |
| Step 1 | 1363^2 = 1857769 and 4\*60\*1960 = 470400, so the discriminant is 1387369. The smaller root is correctly identified. |
| Step 2 | P(1) = 657, P(2) = -526, and P' <= -1123 on [1, 2]. The larger root exceeds 1363/120 > 2. Uniqueness holds. |
| Step 3, signs | Strict monotonicity gives both directions of the equivalence. |
| Step 3, squares | 120 N_ub < 1363 T makes both bases positive, so squaring preserves order. |
| Step 4 | 1177^2 = 1385329 and 1178^2 = 1387684, so the radicand is not a square. T r\* lies strictly between (A - 1)/120 and A/120, and no integer lies strictly between those bounds. The floor identity follows, and irrationality makes N_lb < T r\* strict. |
| Step 5 | The integer comparison is correct, and the gap 7.296612e-11 matches the digits. |

**Imported theorem.** C_94a >= r\* is explicitly assumed, not proved. The final inequality is conditional on that citation, as PROOF.md states.

**Hand check of digits.** Truncate r at 1.5427809064729661204 and set x = 120 r - 185, so that sqrt(1387369) is approximated by 1178 - x. The residual in 2356 x - x^2 = 315 is about 8.83e-15. This implies a remaining tail of about 3.12e-20, matching the next certificate digits, 312.

## 2. Verifier 1 (Arb)

- **Precision:** 1200 bits is ample for a separation on the scale of 10^-250. An inconclusive ball comparison returns False, so `require` fails closed.
- **Ball soundness:** Integers enter Arb directly, and all divisions and the square root are ball operations. The union of 1 and 2 contains [1, 2], so the derivative bound covers the full interval.
- **Strictness:** Every enclosure inequality is strict.
- **Source audit:** I found no asserts, float literals or `float(...)` calls. The audit does not detect aliases such as `f = float`, but none occur. True division appears only on Arb objects, and the README does not claim otherwise.
- **Controls:** All 18 trace to their expected codes. The two unit shifts and the middle-digit change reach the sign tests with self-consistent fields, so they test the mathematics.
- **Coverage gap:** `CLOSED_LB`, `CLOSED_UB`, `ISOLATION`, `DERIVATIVE`, `RANGE` and `IMPROVEMENT` have no control. This is a test-coverage limit, not a soundness flaw.

## 3. Verifier 2 (exact integers)

- **Independence:** It shares no code or imports with Verifier 1. The main methods differ: square comparison and floor reconstruction versus ball evaluation. The supplementary polynomial signs overlap mathematically with Verifier 1, which PROOF.md discloses.
- **Compatibility:** It imports only `ast`, `json`, `os` and `sys`. I found nothing incompatible with `-B -O -I -S`.
- **Forbidden syntax:** By inspection there are zero `ast.Assert` nodes, zero `ast.Div` nodes and zero floats. The exponent `places` is pinned to 10 before use, so no negative power can produce a float.
- **Rounding:** The enclosure tests are exact, with no series, cube roots or truncation tails. Floors occur only in `floor_sqrt` and in the reconstruction.
- **Square root:** The Newton start is at least sqrt(n), and the result is checked by x^2 <= n < (x + 1)^2.
- **Reconstruction:** `(p*T - floor_sqrt(target) - 1) // q` is exactly floor((A - 1)/120). The -1 is required and present.
- **Controls:** All 20 trace to their expected codes. The larger-root control genuinely exercises the branch condition, and the rescaled quadratic passes the algebra test before failing the claim test, as intended.

## 4. Certificate and README

- N_lb has 251 digits, giving 250 decimal places. N_ub = N_lb + 1.
- `lb_str` and `ub_str` match their integers, and `new_digits` = 250 - 10 = 240.
- The stated control counts and audit rules match the code.
- I found no em dashes.
- The README correctly says that no new bin packing bound is introduced. Describing this bundle elsewhere as a new record bound would be an overstatement, since r\* is the published value.

## 5. Non-blocking recommendations

1. **PROOF.md Step 5 and README Result:** name the source of the "10-digit printed value", and say "10 decimal places", since the value has 11 significant digits. If the paper prints more digits, the gain of 240 is relative only to the named source.
2. **Verifier 1:** add a control with `baseline_numerator` moved above the root. To make it reach `IMPROVEMENT`, place that test before the baseline pin.
3. **Both JSON loaders:** pass `parse_constant` to reject `NaN` and `Infinity` at parse time. Current checks already prevent these from affecting the mathematical claim.
4. **Release gate:** run both verifiers on the final files and archive the output. This report does not replace those runs.

The Python driver script appended after the bundle was not audited as part of it.

## Conclusion

I found no soundness flaw in the proof, the verifier logic or the stated claims. Acceptance covers the bundle as a digit certificate for the published closed form, with the full 250 digits subject to both verifiers printing `PASS`.

VERDICT: ACCEPT
