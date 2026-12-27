# 240-Decimal-Digit Certified Upper Bound for $C_{21c}$ (Davenport-Heilbronn de Bruijn-Newman Constant)

Certifies the 240-decimal-digit strict rational upper bound (conditional on `[Ray2026f]` Theorem 2.2's global exclusion of zeros outside the marked quartet box and exact zero count 2 inside the box):

$$
C_{21c} < t_{\mathrm{ub}} = \frac{230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053950866952927465641087049782723425185885871518797481794539379430544458524062098479668147788650}{10^{240}}
$$

Strictly improves the 30-decimal-digit upper bound `< 0.230607361896454609860659507486*` of `[Ray2026f]` by `-4.649724020815...e-31` (`+210` additional certified decimal digits) and pairs with the 240-digit unconditional lower bound `[Pin2026-21c]` to enclose $C_{21c}$ to width $10^{-240}$.

## Dual Independent Verification

1. **Verifier 1 (`verify_c21c_ub_arb.py`)**: `python-flint` 480-dps Arb ball arithmetic certifying $E_{\mathrm{tot}}^{(0)} < 10^{-402}$ and strict sign alternation $H_{t_{\mathrm{ub}}}(x_L) > 0, H_{t_{\mathrm{ub}}}(x_M) < 0, H_{t_{\mathrm{ub}}}(x_R) > 0$ inside `[Ray2026f]`'s marked-quartet box (`ast.Assert == 0`, no floats in certified arithmetic, `10/10` code-matched negative controls rejected):
   ```bash
   python3 -O verify_c21c_ub_arb.py
   ```
2. **Verifier 2 (`verify_c21c_ub_intiv.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, no floats in certified arithmetic, 1400-bit outward-rounded fixed-point integer intervals (`10/10` code-matched negative controls rejected):
   ```bash
   python3 -B -O -I -S verify_c21c_ub_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
