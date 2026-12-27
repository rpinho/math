# 15-Atom LP Gaussian Mixture + Legendre-Perturbed Convex Product Shell Upper Bound for $C_{84b}$ (Real Sum-Product Exponent)

Certifies a strict new upper bound on the real sum-product exponent $C_{84b}$ over the Lean-4 / Palomar-verified field tower and prime-valuation supply of `[SDP2026c]`:

$$
C_{84b} \le \frac{4747353}{2500000} = \frac{18989412}{10^7} = 1.8989412 \qquad \left(c = \frac{1010588}{10^7} = 0.1010588\right)
$$

Strictly improves:
- `[Tir2026-84b-v2]` (`<= 949471 / 500000 = 1.898942*`, 8 Gaussian atoms at $a = 1/4$, $R_{\mathrm{cut}} = 24$) by `-8.0e-7`;
- `[NW2026-84bJ]` (`<= 1.89896269283*`) by `-2.149e-5`;
- `[SDP2026c]` (`1.898969*`) by `-2.78e-5`.

## Reduction Theorem & External Supply Directions

### 1. Imported `[SDP2026c]` Arithmetic Supply (Exact Safe Inequality Directions)

From `[SDP2026c]` (`SumSupply.fields` and `MarkGain`), there exist unbounded-degree number fields $K$ with a real embedding satisfying the exact certified directional bounds:
- Root-discriminant upper bound: $\log(\mathrm{rd}(K)) \le \text{log\_rd} = 413867079 / 10^8 = 4.13867079$;
- Real-places loss upper bound: $\text{real\_places\_loss} \le 5 / 10^7 = 5 \times 10^{-7}$ (from `[SDP2026c]` `nrRealPlaces <= d / 10^8`, verbatim from `witness_c84b_v2.json`);
- Input mark-gain lower bound: $\text{mark\_in} \ge 9268169 / 10^7 = 0.9268169$;
- Output mark-gain upper bound: $\text{mark\_out} \le 1716404 / 10^6 = 1.716404$.

Every imported rational is therefore already an exact safe-direction bound (`log_rd`, `mark_out`, `real_places_loss` upper bounds; `mark_in` lower bound), so no additional rounding uncertainty enters the margin inequality.

### 2. Generalized Convex Product-Shell Reduction Lemma

Following `[SDP2026c]` (`SmoothShell`, `Rates`, `Envelope`) and `[Tir2026-84b-v2]`, let $x = \log(|z|^2) \in \mathbb{R}$, $L(x) = (1 + e^x)^{-1} \in (0, 1)$, and $G(x) = \log(1 + e^x) + \psi(L(x))$ with $\psi$ bounded on $(0, 1)$.

- **Convexity (`Stage 1`):** Under $y = 2L - 1 \in (-1, 1)$, $G''(x) = L(1 - L)[1 + (1-y^2)\psi''(y) - 2y\psi'(y)] = L(1-L)\,Q(y)$ where $Q(y) = 1 - \sum_{j=1}^{12} j(j+1)d_j P_j(y)$. Certifying $Q(y) > 0$ on $[-1, 1]$ proves $G$ is strictly convex on $\mathbb{R}$, so Jensen's inequality $G((x_1 + x_2)/2) \le (G(x_1) + G(x_2))/2$ preserves the doubled product shell (`SmoothShell.doubled`) for the Gibbs input law $p_G(x) = \exp(cx - 2csG(x)) / Z(G)$ and its dilated law $p_{\mathrm{dil}}(x) = \frac{1}{2}p_G(x/2)$.
- **Sumset envelope & linear toll (`Stages 4 & 5`):** Let $M(z) = B\int_0^1 \tau^{s-1}e^{-az\tau}\,d\tau + \sum_{j=1}^{15} f_j e^{-r_j z}$ with $C_{\mathrm{tot}} = \int_{\mathbb{C}} M(|w|^2)\,dw/\pi = B/(a(s-1)) + \sum_j f_j / r_j$. If $M((u+v)^2) \ge ((1+u^2)(1+v^2))^{-s}\exp(-s(\phi_{\mathrm{tot}}(L_u) + \phi_{\mathrm{tot}}(L_v)))$ for all $u, v \ge 0$, then setting $\phi_{\mathrm{rem}} = \phi_{\mathrm{tot}} - \psi$ gives for every pair $x_1 = \log(u^2), x_2 = \log(v^2)$:
  $$-\log M((u+v)^2) \le s\bigl(G(x_1) + G(x_2) + \phi_{\mathrm{rem}}(L(x_1)) + \phi_{\mathrm{rem}}(L(x_2))\bigr).$$
  Taking expectations under independent $X_1, X_2 \sim p_G$, the first moments $H(p_G)$, $\mathbb{E}_G[x]$, and $\mathbb{E}_G[G(x)]$ cancel identically in $(2 - c)\,\mathrm{mainRate} - [(1 - c)\,\mathrm{productRate} + c\,\mathrm{sumRate}]$, while $\phi_{\mathrm{rem}}$ (of either sign) enters linearly as the exact toll $2s\,\mathbb{E}_G[\phi_{\mathrm{rem}}]$.
- **Widening lemma & Gibbs shell-moment check (`Stage 2b` / `Stage 3`):** In `[SDP2026c]` (`Price.lean:43-49`, `Transfer.lean:98-101`), applying the Gaussian lattice estimate directly to the maximum-rate atom ($r_{\max} = 25$) requires $\rho \ge \ell + \log(r_{\max}) + 4 \times 10^{-8}$ where $\ell = 2\log(59.749) - 4/5$, $b = \mathbb{E}_G[2sG - x] - H + \log C_{\mathrm{tot}} + 2s\mathbb{E}_G[\phi_{\mathrm{rem}}] - \log 2$, and $\rho = b - \mathbb{E}_G[x]$. Because $\rho \approx 9.68672 < \ell + \log 25 + 4 \times 10^{-8} \approx 10.59918$, we replace the direct max-rate transfer in the Gaussian upper estimate with the **coordinate-widening lemma**: for any rate tuple $(q_1, \dots, q_n)$ with $d_i = -\log q_i$ and $D = \sum_i d_i$, set $d_i' = d_i + \max(0, -D)/n$. Each local Gaussian kernel $\exp(-\exp((2/m_i)(y_i + z_i - d_i)))$ can only increase, while $\sum_i d_i' = \max(D, 0) \ge 0$ restores $\sum_i(z_i - d_i') \le -n\ell$ as soon as $\rho \ge \ell + 4 \times 10^{-8}$. Applying `[SDP2026c]`'s Gaussian estimate to the widened tuple and integrating against the original mixture measure gives the upper bound
  $$2 e^{w - \sum z_i}\bigl(C_{\mathrm{tot}}^n + M(0)^n\bigr) \le 4 e^{w - \sum z_i} C_{\mathrm{tot}}^n,$$
  where the extra relative term $(M(0)/C_{\mathrm{tot}})^n$ decays exponentially because $M(0)/C_{\mathrm{tot}} \approx 0.112830 < 1$ (so $(M(0)/C_{\mathrm{tot}})^n < 0.11284^n$). Both verifiers explicitly certify the Gibbs first moments ($\mathbb{E}_G[x] \approx -1.96283$, $\mathbb{E}_G[2sG-x] \approx 10.20485$, $b \approx 7.72389$, $\rho \approx 9.68672$), the widening-lemma shell-radius room $\rho - \ell - 4 \times 10^{-8} \approx +2.30642 > 0$, $M(0)/C_{\mathrm{tot}} \approx 0.112830 < 1$, and the real-place credit $B(1/s - a^2/(s+2)) \approx 0.251305 \ge 1/4$ with $2\log(64)/10^8 < 5 \times 10^{-7}$.
- **Margin sufficiency (`Stages 2 & 3`):** Hence
  $$\mathrm{margin} := \log Z(G) - (1-c)(\text{log\_rd} - \log\pi) - c(\log C_{\mathrm{tot}} + 2s\,\mathbb{E}_G[\phi_{\mathrm{rem}}]) + (2-c)\,\text{mark\_in} - \text{mark\_out} - \text{real\_places\_loss} > 10^{-6}$$
  implies $C_{84b} \le 2 - c = 4747353 / 2500000 = 1.8989412$ (with $10^{-6}$ reserve matching `[SDP2026c]`/`[Tir2026-84b-v2]`).

### 3. LP Gaussian-Mixture Upgrade

Retaining $\psi$ and $\phi_{\mathrm{tot}}$ from `[Tir2026-84b-v2]`, we solve a cutting-plane LP over 100 candidate rates with $a = 8/25 = 0.32$, $B = 294341 / 10^6$, and $R_{\mathrm{cut}} = 28$ (15 active atoms vs 8 at $a = 1/4, R_{\mathrm{cut}} = 24$), lowering $C_{\mathrm{tot}}$ from $\approx 8.648460$ to $\approx 8.6477945$ (`-6.66e-4`) and certifying `margin in [0.000001447823, 0.000001447824] > 10^-6`.

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c84b_v1.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, outward-rounded decimal display, exact Sturm sequence convexity proof (`0` roots of $Q$ on $(-1, 1]$), degree-17 Taylor Gibbs enclosure ($\varepsilon \le 10^{-30}$) + exact digamma/Beta-derivative shell moments (`widening room in [2.306416777200, 2.306416777201] > 0`, `M(0)/C_tot in [0.112830109833, 0.112830109834] < 1`), `margin in [0.000001447823, 0.000001447824] > 10^-6`, `63,468` compact boxes + `76` tail boxes, `10/10` planted-error negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c84b_v1.py witness_c84b.json
   ```
2. **Verifier 2 (`verify_c84b_v2_arb.py`)**: Independent `python-flint` 60-digit Arb ball arithmetic under `-O -I`, `ast.Assert == 0`, zero floats, certifies Gibbs shell moments + widening-lemma room (`[2.3064167772 +/- 5.36e-11] > 0`, `M(0)/C_tot = 0.112830109833 < 1`, real credit `>= 1/4`), `48,638` certified compact boxes + cached `M(z)`, `3.80s` total wall time, `10/10` planted-error negative controls rejected:
   ```bash
   python3 -O -I verify_c84b_v2_arb.py witness_c84b.json
   ```
3. **Cross-lab adversarial audit**: Independent desk audit (`REFEREE.md`) plus cross-lab red-team audit (GPT-6.3 Astra) that discovered the max-rate width gap and supplied the coordinate-widening lemma repair.

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
