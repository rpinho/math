# Referee Report: Open Erdős Problems Wave 12 (#585, #642, #201), follow-up audit

Audit date: 2026-12-30 (UTC). Scope: the four blocking defects D1 to D4 of the previous report, plus a re-run of the verifiers and the cleanliness checks. All builds were done in scratch copies. This report is the only packet file that the referee changed.

Update, 2026-12-30 (UTC): the author corrected the DOI in `REPORT.md` line 7, and D5 is now PASS. The update was a targeted check of that fix. The solver builds, the exhaustive searches and `verify_b.py` were not run again, and their results below are from the audit before the fix.

Disclosures: this referee is a Claude model, and `REPORT.md` states that `verify_b.py` was written with Claude, so this is not a cross-lab review of that file. The previous referee report was read before this audit, so the audit is a follow-up and not a blind first read.

## Summary

The mathematics and the code pass every check made here. D1 to D4 are fixed. D5, the wrong DOI for the Zenodo record in `REPORT.md`, was the only remaining blocking defect, and it is now fixed too. No blocking defect remains.

| Condition | Result |
|---|---|
| D1. #642 builds and closes all 120 cases | PASS |
| D2. Claimed disproof of #642 disclosed | PASS |
| D3. Johnson and Albayrak credited | PASS |
| D4. #585 builds with 0 errors | PASS |
| D5. Correct DOI for the #642 correction and Johnson's prior work | PASS |
| 5. Verifier, assert count, em dashes, private paths | PASS |

## Resolved defect

### D5. DOI for the #642 correction and for Johnson's prior work: PASS

- Before the fix, `REPORT.md` line 7 cited `10.5281/zenodo.2512116`, which is missing a digit and returned HTTP 404.
- Line 7 now cites `10.5281/zenodo.25121116`. This matches `solvers/e642/PROOF.md` and `solvers/e642/references/A400041.seq`, and the shortened DOI no longer appears in `REPORT.md`.
- `https://doi.org/10.5281/zenodo.25121116` resolves with HTTP 200 to Jamar Johnson's "Cycles with few chords through 18 vertices, a sharp remainder inequality and three restricted bounds".
- By modification and change times, `REPORT.md` is the only packet file altered after the previous version of this report. No earlier copy of `REPORT.md` was available for a line-by-line comparison.
- After the fix, `verify_a.py` passed 16 of 16 witnesses, all eight graph-list SHA-256 values matched, all 16 witness digests matched the `REPORT.md` tables, and `REPORT.md` contained 0 em dashes. A scan of the packet for private paths found none.

The audit request for the previous round contained the same shortened DOI, so any other text drafted from it should be checked too.

## Checks performed

### D1. #642 exhaustive bound: PASS

- `make` in a clean copy of `solvers/e642/` built `verify`, `bounds` and `hunt` with no errors or warnings.
- `python3 run_bounds.py` closed all 120 cases in 13.7 s with Apple Clang 21. Totals: 926,610 decorated components, 11,013,104 prefixes, 964,001 leaves, 0 survivors, 0 unresolved. The prefix and leaf totals match `REPORT.md`.
- A second clean build with GCC 16 closed all 120 cases in 9.7 s. All counts in all 120 cases agree between the two compilers. The Clang counts also match the shipped `crosscheck.log`.
- With the lower-bound witnesses, this reproduces a(19) = 50, a(20) = 53, a(21) = 56, a(22) = 59 and a(23) = 62, subject to the reductions in `PROOF.md`.
- `verify` passed its tests, including all labeled graphs through 7 vertices. Its replay output equals `replay.log`, and its five generated graphs for n = 19 to 23 are byte-identical to the packet witnesses.

Two inputs that the bound relies on were also checked with separate programs written for this audit:

- **Graph lists.** All eight SHA-256 values match. Every listed graph is connected and no list contains two isomorphic graphs. The counts for orders 2 to 9 are 1, 2, 6, 21, 112, 853, 11,117 and 261,080, the known numbers of connected graphs, so the lists are complete. A subset dynamic program over them gave maxima 17 at n = 8 and 20 at n = 9, which agrees with 3n - 7 without using `bounds.cpp`.
- **Incidence lemma.** A fresh enumeration confirmed all five cases: 4, 5, 6, 8 and 9 rows force a violation on 4, 5, 6, 7 and 8 columns respectively. This matters because `rows.cpp` and `eight.cpp` are not shipped.

The case analysis in `PROOF.md` was read against `bounds.cpp`, and no gap was found. This is one reading and not a formal proof. `REPORT.md` correctly says that the upper bounds await independent external review.

### D2. Status of #642: PASS

- `REPORT.md` states that a public claimed disproof, f(n)/n tending to infinity, is linked from the problem page, and names `shubhamphal/erdos-642`. It repeats the note in section 2.
- The live problem page does contain the disproof notice, and the repository is reachable.
- The disproof itself was not checked here. It does not conflict with the finite values.
- The Zenodo reference is now correct, as described in D5.

### D3. Credit for prior work: PASS

- Jamar Johnson is credited for a(14) to a(18) and for the longest-cycle and incidence-lemma framework, both in the introduction and in section 2.
- Alp Albayrak's repository is credited for the #585 lower bounds, for 48 <= a(15) <= 49 and for testing the same 6,006 degree-5 extensions. The new step is correctly described as excluding 49 edges at minimum degree 6.

### D4. #585 build: PASS

- `make` in a clean copy of `solvers/e585/` built all six targets (`check`, `search`, `ladder`, `bound15`, `hubs`, `audit`) with no errors or warnings.
- `make proof` also completed, in 24.8 s. It rejected all 35,260 extensions for a(15), and it reproduced 1, 164 and 3 extremal classes at n = 12, 13 and 14. Order 16 closed as in the previous audit, with 65 graphs of order 15 and 48 edges.
- `audit` passed on all six #585 witnesses.

### 5. Verifiers and cleanliness: PASS

| Verifier | Exit code | Witnesses | Controls | `ast.Assert` count | Observed time |
|---|---:|---|---|---:|---:|
| `verify_a.py` | 0 | 16 of 16 | 31 negative, 10 positive | 0 | 0.33 s |
| `verify_b.py` | 0 | 16 of 16 | 32 negative, 10 positive | 0 | 48.8 s |

- Both were run with `python3 -O` on `manifest.json`.
- All 16 table rows in `REPORT.md` match the manifest and the files on disk in path, size, digest prefix and exactness label.
- Em dashes in `REPORT.md`: 0.
- A scan of every packet file, including the newly added ones, found no private paths, usernames or email addresses.

## Non-blocking remarks

- **N1.** #585 still has no written proof of its reductions, in particular the `relevant()` filter and the thresholds in `ladder.cpp`. A published exact value should have one.
- **N2.** `make report` in `solvers/e642/` calls `summarize.py`, which is not shipped. The default build and the proof do not use it. Remove the target or ship the file.
- **N3.** The 21.96 s run time in `REPORT.md` appears in no shipped log, and `crosscheck.log` does not say which compiler produced it.
- **N4.** `rows.cpp` and `eight.cpp` are only available from Johnson's archive. Shipping them, or a separate lemma checker, would make the packet self-contained.

## Conclusion

D1 to D5 all pass and no blocking defect remains. The non-blocking remarks N1 to N4 still stand, and the upper bounds for #585 and #642 still await independent external review, as `REPORT.md` says.

VERDICT: ACCEPT
