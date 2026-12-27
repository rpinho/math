# Degree-320 Laguerre-Gaussian Primal Upper Bound for $C_{97a} = 1 / \mathcal{C}^+(4)$

Certifies a strict new unconditional upper bound on the reciprocal Carneiro-Milinovich-Soundararajan Fourier extremal constant at $A = 4$:

$$
C_{97a} = \frac{1}{\mathcal{C}^+(4)} < \frac{85105111965443898551846730687885216}{10^{35}} = 0.85105111965443898551846730687885216
$$

via a new degree-$320$ generalized Laguerre-Gaussian primal witness $G(x) = e^{-9x^2/5} P(18x^2/5)$, $P(s) = \sum_{m=0}^{320} d_m L_m^{(-1/2)}(s)$ with exact rational coefficients $d_m = D_m / 10^{45}$.

Strictly improves:
- `[Tir2026-97a-v3]` (degree $310$, `< 0.85105111965443898551851917317796632*`) by `-5.1866299e-23`;
- `[Abd2026c]` (degree $290$, `< 0.85105111965443898551934756`) by `-8.8031e-22`.

## Certified Enclosures

- $\|G\|_1 \in [0.7812630585134325891494076379879490019621,\; 0.7812630585134325891494076379879490019622]$
- $4 \int_{|t|>1} (\widehat{G}(t))_+\,dt \in [0.0820021964947806643853662509761872907379,\; 0.0820021964947806643853662509761872907380]$
- $J(G) \in [1.1750175481891619577280505010872502452690,\; 1.1750175481891619577280505010872502452691]$
- $1/J(G) \in [0.8510511196544389855184673068788521576898,\; 0.8510511196544389855184673068788521576899]$

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c97a_arb.py`)**: `python-flint` Arb/Acb, 1024-bit `acb_poly.complex_roots()` isolation of all 320 + 320 complex roots (150 positive + 85 conjugate pairs for $P$; 156 positive all $> s_1$ + 82 conjugate pairs for $\widetilde{P}$), exact `Fraction` ODE identities (321 + 321), `ast.Assert == 0`, zero floats, `9.7s`, `10/10` negative controls caught:
   ```bash
   python3 -O verify_c97a_arb.py cert_c97a_deg320.json
   ```
2. **Verifier 2 (`verify_c97a_intiv.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, 1280-bit outward-rounded integer intervals + Smith-Gershgorin complex root certification directly in the 3-term Laguerre recurrence (`max radius < 2^-390`), `4.7s`, `10/10` negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c97a_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, 0 soundness flaws, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
