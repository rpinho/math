# Referee report: C_108b, 250-digit certificate

## Scope and limits of this audit

- **Method:** this audit was done by reading the code and proof and by hand derivation. I had no execution tools, so I ran neither verifier. The 250 digits rest on both scripts printing `PASS`, which should be confirmed and logged before release.
- **Citation:** I did not have [GL2023], so I could not confirm that Section 3.1 states C_108b <= (1/2) exp(gamma), or whether that statement is conditional.
- **Independence:** the bundle credits Claude Opus 5.6 as an assistant, and this referee is the same model. This report is not a fully independent review.
- **Excluded:** the orchestration script after the last file is not part of the bundle and was not audited.

## 1. PROOF.md

| Item | Finding |
|---|---|
| Identity (1) | Correct. With x = 2n, log(x/2) = log(n), and dividing by I_0(2n) > 0 gives the stated formula. |
| Lemma 1, K_0 bound | Correct, from cosh(t) >= 1 + t^2/2. |
| Lemma 1, I_0 bound | Correct, from cos(t) >= 1 - t^2/2 and the Gaussian tail bound T <= exp(-x pi^2/2)/(pi x). |
| Lemma 1, constant | For x >= 1, d is at most about 0.0019, below 1/100. Then pi/(1 - d) < 3.18 < 4. |
| Bessel cutoff | 1477 log(2) is about 1023.78 < 1024, so 4 exp(-1024) < 2^(-1475). Correct. |
| Lemma 2 | Correct. For k > M >= 2n the ratios are at most 1/4 and 1/2, so twice the first omitted term bounds each tail. |
| Lemma 3 | Correct. The tail's first term is 2/((2J+1) 3^(2J+1)), and 9/8 of it is below the stated bound. 3^1001 is about 2^1586.5. |
| Lemma 4 | Correct. The remainder is at most (252/251)/251!, and 251! is about 2^1644, above 3 * 2^1600. |
| Route C formula | Correct. At z = 1/3, -3 gamma = 3 log(3) + psi(1/3) + psi(2/3) - gamma, which gives the stated result. |
| Theorem and corollary | The strict enclosure with N_ub = N_lb + 1 implies floor(10^250 U) = N_lb. The corollary follows if the cited inequality holds. |

## 2. Verifier 1 (Arb)

- **Precision:** 1200 bits is ample for 10^(-250), about 2^(-830.5). The precision is set before any ball is computed.
- **Comparisons:** Arb's `<` is true only when it holds for all points of both balls, so overlap causes rejection.
- **Route B:** after the loop, `term` and `harmonic` hold index `last + 1`, as Lemma 2 requires. The low end uses the larger denominator and subtracts the Bessel bound. The high end uses the smaller denominator and drops the positive K_0 term. Both directions are correct.
- **Routes A and C:** each ball contains U, so using it as both `low` and `high` is valid.
- **Source audit:** there are no assert statements, float literals or `float(...)` calls. Checks use `raise`, so `-O` does not disable them.
- **Negative controls:** I traced all 16, and each reaches its expected code.

## 3. Verifier 2 (integer intervals)

| Step | Lower end | Upper end | Result |
|---|---|---|---|
| t_k recurrence | floor | ceiling | correct |
| H_k sum | floor | ceiling | correct |
| I_0 and S_0 | tail omitted | twice the first omitted term added | correct |
| log(2) | floor, tail omitted | ceiling, tail added | correct |
| S_0/I_0 | floor of s_lo/i_hi | ceiling of s_hi/i_lo | correct |
| gamma | subtracts upper log and upper Bessel bound | subtracts lower log, drops K_0 | correct |
| Taylor terms | floor | ceiling, remainder added | correct |
| Halving | `>> 1` | `(e_hi + 1) >> 1` | correct |

- **Signs:** all multiplied or divided quantities are nonnegative, and 0 < g_lo <= g_hi < 1 is checked before Lemma 4 is used.
- **Operator precedence:** `power <= 1 << 1586` and `3 << 1600 >= factorial` parse as intended.
- **Final test:** both comparisons are strict, exact integer inequalities in the correct direction.
- **Compatibility:** it imports only `ast`, `json`, `os` and `sys`, and nothing in it conflicts with `-B -O -I -S`. It contains no assert, true division or float.
- **Digit check:** `text.strip("0123456789") != ""` rejects interior non-digits as well as those at the ends.
- **Negative controls:** I traced all 17, and each reaches its expected stage.
- **Independence:** no code is shared. The algorithm is not fully disjoint, because Route B and Verifier 2 both use Brent-McMillan. PROOF.md Section 6 and the README disclose this, and Route C avoids identity (1).

## 4. Certificate and README

- N_lb and N_ub each have 250 digits by my hand count, differ by 1, and match `lb_str` and `ub_str`.
- The leading digits agree with (1/2) exp(gamma) = 0.89053620899509899...
- The counts of 243 extra places, 16 controls and 17 controls are correct.
- The README and proof state that this is a sharper evaluation of a known bound, not a smaller bound. "World record" would be an overstatement, and the bundle does not claim it.
- I found no em dashes.

## 5. Non-blocking findings

1. **C_108b is not defined in PROOF.md.** Section 1 should define the constant and quote the [GL2023] statement with any hypotheses.
2. **A control name is misleading.** In Verifier 1, "N_lb given a leading zero" makes a 251-digit string, so the length check rejects it first. Use `"0" + cert["N_lb"][:-1]` to reach the leading-zero check.
3. **Routes B and C are not tested separately by the controls.** Route A rejects every shifted interval first. Run the shifted controls once per route, passing `[route]`.
4. **Some checks have no control.** These are `PREFIX` in both scripts, and duplicate keys and non-integer JSON numbers in Verifier 2.
5. **Verifier 1 accepts duplicate JSON keys.** It silently keeps the last one. Add an `object_pairs_hook`, as in Verifier 2.
6. **The source audits are syntactic.** They would miss `__import__` or an aliased `float`. Neither appears in the code.
7. **The `python-flint` version is not pinned.** Record the tested version in the README.

## Conclusion

I found no soundness flaw in the derivations, truncation bounds, rounding directions or comparison logic. Acceptance covers the enclosure argument and the verifier code as read. It does not replace running both scripts or checking the [GL2023] citation.

VERDICT: ACCEPT
