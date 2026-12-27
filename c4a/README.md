# 250-Decimal-Digit Certified Upper Bound for $C_{4a}$ (Cap Set Constant)

Certifies a sharper 250-decimal-digit enclosure (width $10^{-250}$) of the unconditional Ellenberg-Gijswijt [EG2016] slice-rank constant $\Gamma = \min_{0 < x < 1} x^{-2/3}(1 + x + x^2)$ for the cap set constant $C_{4a}$, with exact closed form $\Gamma^3 = (5589 + 891\sqrt{33})/512$:

$$
C_{4a} < \Gamma_{\mathrm{ub}} = \frac{275510461302363300022127654653\ldots9971259195}{10^{250}}
$$

Tightens the recorded 6-decimal-digit rational upper bound `2.755105` of `[Don2026-4a-EG]` by `-3.869763669997...e-7` (`+244` additional certified decimal digits).

## Certified Enclosure

- $\Gamma_{\mathrm{lb}} = 2.7551046130236330002212765465336861952158754264635253469666029665497729516825909209146592771931215898574329737245569293680888133667343904365410255347675567342965985229844662002628499382110857926653157558993958239244717986938175286145115686699971259194$
- $\Gamma_{\mathrm{ub}} = \Gamma_{\mathrm{lb}} + 10^{-250}$
- Certificate: [`cert_c4a_250d.json`](cert_c4a_250d.json)
- Analytic proof: [`PROOF.md`](PROOF.md)

## Dual Independent Verification

1. **Verifier 1 (`verify_c4a_arb.py`)**: `python-flint` 1200-bit Arb ball arithmetic directly evaluating $f(x) = x^{-2/3}(1 + x + x^2)$ at $x^* = (\sqrt{33}-1)/8$, checking the sign change of $f'(x)$ on $[1/2, 3/4]$, strict convexity $f''(x) > 0$ (discriminant $-39 < 0$), hard-coded comparison against `2755105/10^6`, and $\Gamma \in (\Gamma_{\mathrm{lb}}, \Gamma_{\mathrm{ub}})$, `ast.Assert == 0`, no floats in certified arithmetic, `12/12` code-matched negative controls rejected:
   ```bash
   python3 -O verify_c4a_arb.py
   ```
2. **Verifier 2 (`verify_c4a_intiv.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, no floats in certified arithmetic, exact integer algebra in $\mathbb{Z}[\sqrt{33}]$ proving $\Gamma^3 = (5589 + 891\sqrt{33})/512$ and $\Gamma_{\mathrm{lb}}^3 < \Gamma^3 < \Gamma_{\mathrm{ub}}^3$, hard-coded comparison against `2755105/10^6`, `12/12` code-matched negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c4a_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
