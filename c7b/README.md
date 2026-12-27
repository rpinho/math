# Unit-Step Rounded-Integer `DiskCell` Schedule + Exact $k_0 = 500$ Gauss-Circle Prefix Upper Bound for $C_{7b} = \mu(\Gamma(1/4))$

Certifies a strict new unconditional, table-free effective irrationality measure upper bound for $\Gamma(1/4)$ by plugging our unit-step `DiskCell` schedule and elementary $k_0 = 500$ Gauss-circle neighbor-sum lemmas into the Lean-4-kernel-verified analytic core of `prajaybasu/gamma-measure` (`commit 8ffad0435afe6242861db27f26575a1fe916c532`, `PALOMAR-2026-11-29-000123 v1`: `DiskCell.valid`, `DiskCell.Margins`, `clipped_count_lower`, `clipped_count_upper`, `clipped_node_energy_upper`, `strip_disk_lower`, `disk_centroid_uniform`, `separation_of_cell_margins_direct`, and `concrete_conversion`):

$$
C_{7b} = \mu\bigl(\Gamma(1/4)\bigr) \le 380{,}895{,}342{,}088{,}234{,}883{,}453 < 3.809 \times 10^{20},
$$

and for every integer fraction $p/q$ ($q > 0$) with absolute logarithmic height $h(p/q) = \log\max(|p|, q) \ge 10^6$,

$$
\left|\Gamma(1/4) - \frac{p}{q}\right| > \exp\bigl(-380{,}895{,}342{,}088{,}234{,}883{,}453\,h(p/q)\bigr).
$$

Strictly improves:
- `[Tir2026-7b-v2]` (`381,151,996,067,599,438,053`) by `-256,653,979,364,554,600` (`-0.0673%`, breaking the $3.81 \times 10^{20}$ barrier);
- `[NW2026-7b]` (`615,774,551,456,971,680,793`) by `-234,879,209,368,736,797,340` (`-38.14%`);
- `[Du2026-7b]` (`676,192,086,804,691,384,797`, live unstarred) by `-295,296,744,716,456,501,344` (`-43.67%`).

## Two Structural Upgrades

1. **Unit-Step Rounded-Integer `DiskCell` Schedule (`t(d) = max(55, isqrt(d - 1) + 1)`, `slope_offset = 3`):** Replaces the coarse `q_s = 10` step schedule (`slope_offset = 21`) of prior bounds with unit-step $t(d)$ and rounded integer cell dimensions (`rows(t) = 2*floor(Mc*t/2) + 1`, `width(t) = 2*floor(Wc*t/2) + 1`, `verticalDegree(t) = floor(bs*t)`, `jetScale(t) = floor(T*t)` at `param_den = 1000`: `Mc = 30.874`, `Wc = 37.198`, `bs = 1513.934`, `T = 9.076`, `rank_tenths = 18`, `outer_tenths = 36`, `slope = 12332956/1000`), decoupling ratio precision from `slope_offset` and cutting `slope_scale_cap = t_D + 3` while retaining strict $O(1/t)$ interval enclosures.
2. **Exact Finite Gauss-Circle Lattice Prefix ($k_0 = 500$):** Directly sums the first $499$ exact $\mathbb{Z}^2 \setminus \{(0,0)\}$ lattice points ($L_p \approx 1018.7398$, $S_{1,p} \approx 75.3695$, $S_{2,p} \approx 18.5130$), shrinking $\eta_0 = \sqrt{\pi / 1002} \approx 0.05599$ (vs $\sqrt{\pi / 42} \approx 0.27350$ at $k_0 = 20$) and reducing $(C_L, C_1, C_2)$ by $23\%$–$41\%$ with $B_L \approx -0.6979 < 0$.

### Self-Contained Proof of General-$k_0$ Lemma 2 & Schedule Genericity

- **Schedule genericity (verbatim from `prajaybasu/gamma-measure@8ffad04`):** `GammaDiskShape.lean` defines `DiskCell` with arbitrary natural fields `(lowerDegree, upperDegree, rows, width, verticalDegree, rankTenths, outerTenths, jetScale, slope, nodes, sumEnergy, sumOrdinate)` and `DiskCell.valid` (odd `3 <= rows <= width <= 200000000`, `rows <= verticalDegree`, `10 < rankTenths`, `10 < outerTenths`, `0 < jetScale`, `0 < slope`). `GammaCellSeparation.lean` defines `Margins c false` parametrically in `c` (`contraction` and `separation` in terms of `certificateNeighborSum .logarithm/.reciprocal/.reciprocalSquare false n`), and `GammaConversionEndpoint.lean` defines `concrete_conversion` parametrically in `(D, K, U, c, m, J)`. Nothing in the Lean core hardcodes `q_s = 10` or `k_0 = 20`.
- **Unit-step domination:** For $t(d) = \max(55, \lfloor\sqrt{d-1}\rfloor + 1)$ and $1 \le d \le D = 197646^2$, when $t > 55$ we have $d \ge (t-1)^2 + 1$, and $(t + 3)((t-1)^2 + 1) - t^3 = t^2 - 4t + 6 = (t-2)^2 + 2 > 0$ for all $t \in \mathbb{R}$, hence $t(d)^3 \le (t_D + 3)\,d$. For $t = 55$, $55^3 = 166375 \le 197649 = t_D + 3$.
- **General-$k_0$ Gauss-circle bounds:** Let $0 < r_1 \le r_2 \le \dots$ be the norms of $\mathbb{Z}^2 \setminus \{(0,0)\}$. The $k+1$ open unit squares centered at $(0,0), v_1, \dots, v_k$ are pairwise disjoint and lie inside the closed disk of radius $r_k + 1/\sqrt{2}$, so $k + 1 \le \pi(r_k + 1/\sqrt{2})^2 \implies r_k \ge \sqrt{(k+1)/\pi}(1 - \eta_k)$ where $\eta_k = \sqrt{\pi/(2(k+1))} \le \eta_0 = \sqrt{\pi/(2(k_0+1))} < 1$ for $k \ge k_0$. Splitting at $k_0 = 500$ (exact finite sums $L_p, S_{1,p}, S_{2,p}$ over $1 \le k \le 499$, which hold regardless of mid-shell tie-breaking since all ties have equal norm) and applying $\log(1 - u) \ge -u/(1 - \eta_0)$ with monotone integral comparisons gives $L(n) \ge \frac{n}{2}\log(n/\pi) - \frac{n}{2} - C_L\sqrt{n+1} - B_L$, $S_1(n) \le S_{1,p} + C_1\sqrt{n+1}$, and $S_2(n) \le S_{2,p} + C_2\log(n+1)$ for all $n \ge k_0$.

Note: the general-$k_0$ Lemma 2 tail bounds and the unit-step schedule are self-contained elementary Python-verified upgrades on top of the Lean-4-verified `DiskCell.Margins` / `concrete_conversion` interface (not re-formalized inside Lean).

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c7b_v1.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, $10^{30}$ outward-rounded integer fixed-point interval arithmetic, `min slack1.lo = 0.053508`, `min slack2.lo = 0.052282` across all 25 boxes covering `[55, 197646]`, `18/18` planted-error negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c7b_v1.py witness_c7b.json
   ```
2. **Verifier 2 (`verify_c7b_v2_arb.py`)**: Independent `python-flint` 80-digit Arb ball arithmetic under `-O`, `ast.Assert == 0`, zero floats, `min lower(slack1) = 0.053375`, `min lower(slack2) = 0.051008` across 38 certified boxes, `12/12` negative controls rejected:
   ```bash
   python3 -O verify_c7b_v2_arb.py witness_c7b.json
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit via native Claude Opus 5.6 (see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
