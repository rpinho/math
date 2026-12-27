# 250-Decimal-Digit Certified Lower Bound for $C_{15b}$ (Dual Matrix Multiplication Exponent $\alpha$)

Certifies the asymptotic rate ($\liminf$ and $\limsup$) of the `[Tir2026-15b-v2]` heterogeneous periodic completion cycle (`Y1 = [-2, 2, 2]`, `b1 = 8`; `Y2 = [-2, 2, 2, -3, 2, -2]`, `b2 = 96`; alternating $A \leftrightarrow C$ mirrors, $b_k = 96 + 104k$) conditional on `[OAI2026]` (Section 10.2 Lemma 10.2, Theorem 9.3, Section 12.1 Lemma 12.1, Eqs. (12.6)–(12.9)) to **250 decimal places** (width $10^{-250}$).

Strictly improves the 20-decimal-digit certified lower bound `46655841853801461182 / 10^20` of `[Tir2026-15b-v2]` by `+4.729227581301...e-21` (`+230` additional certified decimal digits), with an explicit finite tree size $N_0$ certified to exceed $C_{\mathrm{lb}}$.

## Certified Lower Bound

- $C_{15b} > C_{\mathrm{lb}} = 0.4665584185380146118247292275813013401459183305787846267671781421263154743611916474704525480577857688862729525663866224745217134603270774638247640508105319362824999561741852655029795062294514402989098996757534670859792572423344591910988758089457318245$
- Cycle-rate upper enclosure (bounds only this cycle's rate, not $C_{15b}$): $C_{\mathrm{ub}} = C_{\mathrm{lb}} + 10^{-250}$
- Certificate: [`cert_c15b_250d.json`](cert_c15b_250d.json)

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c15b_arb.py`)**: `python-flint` 1400-bit Arb ball arithmetic, read-only, `ast.Assert == 0`, zero floats, `0.24s`, `12/12` planted-error negative controls rejected:
   ```bash
   python3 -O verify_c15b_arb.py
   ```
2. **Verifier 2 (`verify_c15b_intiv.py`)**: Pure Python 3 stdlib 1100-bit outward-rounded integer intervals under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, `9.7s`, `12/12` planted-error negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c15b_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
