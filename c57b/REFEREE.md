# Referee report: C_57b certified upper bound (250 digits)

## Scope and limits

- **No execution.** I had no tools in this session. This is a line-by-line reading plus hand calculation. I did not observe a PASS from either verifier.
- **Not fully independent or blind.** I am Claude Opus 5.6, which the bundle credits as an AI assistant, and this session was loaded with the author's configuration. Do not describe this report as an independent or clean-room review.
- **Extra material.** A Python orchestration script followed the last file. I treated it as outside the bundle and did not audit it.
- **Taken as cited.** I did not re-derive Rademacher's inequality C_57b <= L_Rad, and I did not check the table entry 0.5433 against the live table.

## 1. PROOF.md

I re-derived every step.

| Item | Result |
|---|---|
| Reflection: Gamma(1/6)Gamma(5/6) = 2 pi, Gamma(2/3) = 2 pi/(sqrt(3) A) | Correct |
| Duplication at z = 1/6, factor 2^(2/3) | Correct |
| (1) and (2): L_Rad = 2^(5/3) pi^2/(3 A^3) | Correct |
| Beta integral: integrand w^(-5/6)(1-w)^(-1/2), so J = B(1/6,1/2)/3 | Correct |
| (3): J = A^3/(2^(4/3) pi) | Correct |
| t^3 - 1 = 3 sqrt(3) s (s^2 + sqrt(3) s + 1) | Correct |
| dt = sqrt(3) sqrt(s)(1+s) dphi, and s/(1+s)^2 = sin(phi)^2/4 | Correct |
| Prefactor 3^(1/2 - 3/4) = 3^(-1/4), k^2 = (2 - sqrt(3))/4 | Correct |
| Range (0, pi) gives 2K(k), hence (4) | Correct |
| Gauss's formula with complementary modulus k', final constant | Correct |

**Convergence.** The gap identity is correct, and 1 - k' = 0.03407 is below 0.035. The gap falls below 2^-1400 after about 8 steps, so 14 steps are ample.

**Numerical check by hand.** Two AGM steps with a gap correction give AGM(1, k') = 0.9828890828966. This gives 2^(1/3) AGM = 1.2383626452533, which matches 3^(3/4) times the certified value to about 13 significant digits. The remaining digits rest on running the verifiers.

## 2. Verifier 1 (Arb)

- **Soundness:** integers enter Arb exactly, and rationals are formed by ball division. The exponent 1/3 is a ball containing 1/3. Strict Arb comparisons are true only when certain, so the logic fails closed.
- **Precision:** 1200 bits is about 361 digits, enough for a 10^-250 window and the 10^-300 cross-check.
- **Floats and asserts:** I found no `assert`, float literal or `float(...)` call. Every `/` acts on Arb objects.
- **Controls:** there are 18 certificate controls and 2 formula controls, matching the stated 20. I traced each to its expected stage. For example, Gamma(1/5) < Gamma(1/6) pushes the quotient above the window, and radicand 5 lowers the AGM below it.

## 3. Verifier 2 (integer intervals)

- **Independence:** it imports nothing from Verifier 1 and evaluates no Gamma function. Its main method and arithmetic are different.
- **Flags:** it imports only `ast`, `json`, `os` and `sys`, and is compatible with `-B -O -I -S`. No check relies on `assert`.
- **AST conditions:** I found no `ast.Assert`, `ast.Div`, float literal or float call.

| Operation | Lower endpoint | Upper endpoint | Result |
|---|---|---|---|
| Square root | floor | ceiling | Sound |
| Cube root | r | r + 1 | Sound |
| Fourth root | floor of lower | ceiling of upper | Sound |
| k' = sum/4 | shift down | `ceil_div` | Sound |
| Arithmetic mean | shift down | add 1, then shift | Sound |
| Geometric mean | `floor_sqrt` | `ceil_sqrt` | Sound |
| AGM output | b_lo | a_hi | Sound |
| Final quotient | floor, divide by t_hi | ceiling, divide by t_lo | Sound |

- **Roots:** Newton starting values are at or above the true root, and exact bracket checks validate the results.
- **Final comparisons:** all three are exact integer inequalities in the correct direction.
- **Controls:** there are 18 certificate controls and 4 formula controls, matching the stated 22. Each reaches its expected code. Stopping after 4 AGM steps leaves a gap near 10^-37, so that rejection is genuine.

## 4. Certificate and README

- N_lb has 250 digits, N_ub = N_lb + 1, and both decimal strings match their integers.
- All 19 JSON keys match the field sets required by both verifiers, and the pinned strings agree.
- 0.5433 minus the bound is 4.1034657...e-5, as stated.
- The README correctly attributes the closed form to Rademacher and disclaims a new theorem.
- I found no em dashes in the bundle.

## 5. Non-blocking remarks

1. Verifier 1 silently accepts duplicate JSON keys, with the last value winning. Verifier 2 rejects them.
2. Both source audits are syntactic and would miss indirect float creation. I found none by reading.
3. No control would detect a single reversed rounding direction, because the effect is far below 10^-250. That property rests on code review.
4. Verifier 2 uses one code, `enclosure`, for both window sides, so its controls are less specific than Verifier 1's.
5. PROOF.md says the verifiers "use different formulas". More precisely, their primary formulas differ, since Verifier 1 also evaluates the AGM form as a cross-check.
6. Descriptive fields such as `name`, `source` and `license` are not pinned. This does not affect the bound.
7. The gain over 0.5433 comes from removing rounding in a 1943 closed form. It should not be promoted as a new mathematical record.

## Conclusion

I found no soundness flaws in the proof, either verifier, or the certificate's structure. Acceptance covers the mathematics and code as read. Before release, run both documented commands and archive their output with exit status 0.

VERDICT: ACCEPT
