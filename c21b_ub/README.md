# 160-Decimal-Digit Certified Upper Bound for $C_{21b}$ (Principal Epstein Zeta de Bruijn-Newman Constant)

Certifies the 160-decimal-digit strict rational upper bound (conditional on `[Ray2026e]` Theorem 2.1's global exclusion of zeros outside the marked quartet box and exact zero count 2 inside the box):

$$
C_{21b} < t_{\mathrm{ub}} = \frac{3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293414065621928401495220578842620425701433571041055687937336837}{10^{160}}
$$

Strictly improves the 30-decimal-digit upper bound `< 0.305270713024307340259337414217*` of `[Ray2026e]` by `-3.105006308033...e-31` (`+130` additional certified decimal digits) and pairs with the 160-digit unconditional lower bound `[Pin2026-21b]` to enclose $C_{21b}$ to width $10^{-160}$.

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c21b_ub_arb.py`)**: `python-flint` 320-dps Arb ball arithmetic certifying $E_{\mathrm{tot}}^{(0)}$ and the strict sign alternation $H_{t_{\mathrm{ub}}}(x_L) > 0 > H_{t_{\mathrm{ub}}}(x_M) < 0 < H_{t_{\mathrm{ub}}}(x_R)$ inside `[Ray2026e]`'s marked-quartet box (`ast.Assert == 0`, zero floats, `10/10` negative controls rejected):
   ```bash
   python3 -O verify_c21b_ub_arb.py
   ```
2. **Verifier 2 (`verify_c21b_ub_intiv.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, 768-bit outward-rounded fixed-point integer intervals with Machin $\pi$, `isqrt` $\sqrt{15}$, and range-reduced Taylor $\exp/\cos$ (`10/10` negative controls rejected):
   ```bash
   python3 -B -O -I -S verify_c21b_ub_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
