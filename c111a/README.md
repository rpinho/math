# Twin-$K_{40}$ Koch Chain Lower Bound for $C_{111a}$ (Maximum Number of Triangulations of a Planar Point Set)

Certifies the unconditional lower bound for the maximum triangulation exponential constant $C_{111a} := \limsup_{v \to \infty} \mathrm{tr}_{\max}(v)^{1/v}$:

$$
C_{111a} > \frac{2270774147}{250000000} = \frac{9083096588}{10^9} = 9.083096588
$$

using the twin-$K_{40}$ Koch chain ($m = 2^{40} = 1{,}099{,}511{,}627{,}776$ chain edges) under Rutschmann and Wettstein `[RW2023]` (*J. ACM* **70**(3), 2023, Theorem `theo:polytwinasym`).

Strictly improves:
- `[Tir2026-111a]` (`> 18166193/2000000 = 9.0830965*`, certified `9.083096506` from twin-$K_{32}$) by `+8.8e-8` (`+8.2e-8` above its unrounded certified bound), capturing over 99.8% of the remaining Koch-chain limit gap;
- `[RW2023]` (`9.083095` from twin-$K_{21}$) by `+1.588e-6`.

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c111a_v1.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, Kronecker integer convolution + exact binomial/NB integer tables + monotone coarse-block renormalization (`CAP = 4096` cells, final grid $d = 2^{17}$). Certifies `C_111a > 9.083096588966` (`7.5s`, `10/10` planted-error negative controls caught):
   ```bash
   python3 -B -O -I -S verify_c111a_v1.py
   ```
2. **Verifier 2 (`verify_c111a_v2_arb.py`)**: Independent `python-flint` 256-bit Arb ball arithmetic + `arb_poly` convolution + Arb Hoeffding bounds, `ast.Assert == 0`, zero floats. Certifies `C_111a > 9.083096588931` (`3.0s`, `10/10` planted-error negative controls refused):
   ```bash
   python3 -O verify_c111a_v2_arb.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, 0 soundness flaws, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
