# Degree-(28, 16) Polynomial Meridional Vortex Upper Bound for $C_{22a}$ (Tight Knot Constant)

Certifies a strict new upper bound on the tight knot constant $C_{22a}$ (unit tube-radius convention, Gu 2026 Section 2 smooth closed-braid variational model):

$$
C_{22a} < \frac{107110491}{12500000} = \frac{856883928}{10^8} = 8.56883928
$$

via a new degree-$(28, 16)$ pure $(r, w)$ polynomial meridional vortex (`deg_F = 28`, `deg_Qr = 28`, `deg_Qw = 16`, `D = 10^8`) paired with a degree-$(42, 24)$ auxiliary polynomial `P(r, w)` (`Z = 10^6`) approximating $E^{-1/4}$ in the exact algebraic square-root minorant $L = E P^2 (3 - E P^4)/2 \le \sqrt{E}$.

Strictly improves:
- `[Tir2026-22a-v4]` (`< 856883943 / 10^8 = 8.56883943*`, degree `26 / (26, 14)`) by `-1.5e-7` (`-1.637e-7` unrounded);
- `[NW2026-22a]` (`< 8.56889180*`) by `-5.252e-5`;
- `[Gu2026]` (`8.568893*`) by `-5.372e-5`.

## Certified Enclosures

- $V / \pi = 0.8336808754458886063211179728803276611983 \pm 4.97 \times 10^{-41}$
- $H_{\mathrm{lo}} / \pi = 0.1500424554963931873381899464555059216748 \pm 1.26 \times 10^{-41}$
- $(12 \pi (V/\pi)^4 / (H_{\mathrm{lo}}/\pi)^3)^{1/4} = 8.568839266262136652933163015819223343729 \pm 1.63 \times 10^{-40} < 8.56883928$

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c22a_v1.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, exact integer Bernstein positivity (`F > 0` in 2 leaves, `Phi > 0` in 6 leaves, `E > 0` in 45 leaves, `(A, U) != (0, 0)` in 6 leaves, unique simple root of `U(r, 0)` with `U_r < 0` and `A > 0`), exact rational Beta moments + Machin $\pi$ upper bound (`5.44s`, `10/10` negative controls rejected):
   ```bash
   python3 -B -O -I -S verify_c22a_v1.py cert_c22a.json
   ```
2. **Verifier 2 (`verify_c22a_v2_arb.py`)**: Independent `python-flint` 80-digit Arb ball arithmetic under `-O`, `ast.Assert == 0`, zero floats, zero Bernstein basis (adaptive Arb centered Taylor ball subdivision across 93,192 boxes + direct Arb moment integration, `22.35s`, `10/10` negative controls rejected):
   ```bash
   python3 -O verify_c22a_v2_arb.py cert_c22a.json
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit via native Claude Opus 5.6 (see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
