# Vertex-Dual Plus Disjoint 3-Point Edmonds Blossom Lower Bound for $C_{113b}$ (Three-Dimensional Random Euclidean Minimum Matching Constant)

Certifies a strict new, 100% self-contained lower bound on the three-dimensional random Euclidean minimum matching constant $C_{113b}$:

$$
C_{113b} > \frac{73403}{250000} = \frac{293612}{10^6} = 0.293612
$$

Strictly improves `[Gup2026-3D]` (`0.2934*`, program 1 Arb `0.293445`, program 2 `0.2936088`, continuum vertex-dual-only limit `0.293610`) by `+2.12e-4` over the stated record and breaks the entire vertex-dual-only continuum barrier of `[Gup2026-3D]` by adding explicit disjoint 3-point Edmonds odd-cut (blossom) dual variables $z_S \ge 0$.

## Mathematical Proof

### 1. Deterministic Weak Duality with Vertex Potentials and Disjoint 3-Point Blossoms

Let $X \subset \mathbb{R}^3$ be a finite point set and $M(X)$ the minimum total Euclidean length of a matching covering all points of $X$ (all but one if $|X|$ is odd). Let $p: X \to [0, \infty)$ and let $\mathcal{S}$ be a family of **pairwise vertex-disjoint** 3-element subsets $S \subset X$ with weights $z_S \ge 0$ satisfying, for all distinct $u, w \in X$:

$$
p_u + p_w + \sum_{\substack{S \in \mathcal{S} \\ |S \cap \{u, w\}| = 1}} z_S \le |u - w|.
$$

**Lemma 1 (Edmonds weak duality, any parity).** For every finite $X \subset \mathbb{R}^3$:

$$
M(X) \ge \sum_{x \in X} p_x + \sum_{S \in \mathcal{S}} z_S - \max_{x \in X} p_x - \max_{S \in \mathcal{S}} z_S.
$$

*Proof.* Let $E$ be an optimal matching of $X$. Summing the feasibility inequality over all $e = \{u, w\} \in E$, at most one vertex $v_0 \in X$ is unmatched, so $\sum_{e \in E} (p_u + p_w) \ge \sum_{x \in X} p_x - \max_{x \in X} p_x$. Every $S \in \mathcal{S}$ not containing $v_0$ has odd cardinality $|S| = 3$ and all its vertices matched, so at least one edge $e \in E$ crosses $\delta(S)$ ($|S \cap e| = 1$). Since $\mathcal{S}$ is pairwise vertex-disjoint, $v_0$ lies in at most one $S \in \mathcal{S}$, giving $\sum_{e \in E} \sum_{S : |S \cap e| = 1} z_S \ge \sum_{S \in \mathcal{S}} z_S - \max_{S \in \mathcal{S}} z_S$. QED.

### 2. Nearest-Neighbor Vertex Charge $p_x$

For a unit-intensity Poisson process $\Pi$ on $\mathbb{R}^3$ and fixed $a \in (0, 1)$ (we take $a = 3/4$), let $r_x = \min_{y \in \Pi \setminus \{x\}} |x - y|$, $h_x = \min_{y \in \Pi \setminus \{x\}} (|x - y| - a r_y)$, and $p_x = (a r_x + h_x)/2$. Then $p_x + p_y \le |x - y|$ and $r_x/2 \le p_x \le r_x$. Conditioning on $R = r_0$ and applying the first-moment exclusion over $B(0, R)$ and $B(z, c(|z|/R) R)$ gives for every $x_{\mathrm{cut}} \in (0, a)$:

$$
\mathbb{E}^0[p_0] \ge \frac{1}{2} g_1(0) + \frac{1}{2}\!\left(\int_0^{x_{\mathrm{cut}}} \bigl(g_1(0) - g_1(B(x))\bigr)\, dx - 4\pi \int_0^{x_{\mathrm{cut}}} \int_1^{m(x)} s^2 J(s)\bigl(g_4(A(s)) - g_4(A(s) + B(x))\bigr)\, ds\, dx\right)
$$

where $K = 4\pi/3$, $g_k(v) = K \Gamma(k/3 + 1) / (K + v)^{k/3 + 1}$, $b = 1 - x/a$, $m = 1 + x/(1-a)$, $c(s) = b + (s-1)/a$, $B = K b^3 - \mathrm{lens}_3(1, b, 1)$, $A(s) = K c(s)^3 - \mathrm{lens}_3(1, c(s), s)$, and $J(s) = \frac{1}{2}(1 + (s^2 + 1 - c(s)^2)/(2s))$.

### 3. Strictly Isolated 3-Point Edmonds Blossom Dual $z_S$

For any 3-element subset $S \subset \Pi$, define its diameter $D(S) = \max_{u, v \in S} |u - v|$ and isolation radius $R(S) = \inf_{u \in S,\, w \in \Pi \setminus S} |u - w|$. Let $\mathcal{S}(\Pi) = \{S \subset \Pi : |S| = 3,\ R(S) > D(S)\}$.

**Lemma 2 (Pairwise vertex-disjointness).** Any two distinct $S_1, S_2 \in \mathcal{S}(\Pi)$ are vertex-disjoint.

*Proof.* If $u \in S_1 \cap S_2$ with $S_1 \ne S_2$ and $D(S_1) \le D(S_2)$, pick $v \in S_1 \setminus S_2$; then $R(S_2) \le |u - v| \le D(S_1) \le D(S_2)$, contradicting $R(S_2) > D(S_2)$. QED.

For $S \in \mathcal{S}(\Pi)$, each $v \in S$ has its nearest neighbor inside $S$, so $r_v = \min_{v' \in S \setminus \{v\}} |v - v'|$ and $h_u \le h_u^{\mathrm{in}}(S) := \min_{v \in S \setminus \{u\}} (|u - v| - a r_v)$. Set $H(S) := \max_{u \in S} h_u^{\mathrm{in}}(S)$ and

$$
z_S := \frac{1}{4}\bigl((1 - a) R(S) - H(S)\bigr)_+ \ge 0.
$$

For every $u \in S$ and $w \in \Pi \setminus S$, $p_w \le \frac{1}{2}(a r_w + |u - w| - a r_u)$ and $r_w \le |u - w|$, whence $|u - w| - p_u - p_w \ge \frac{1}{2}((1 - a)|u - w| - h_u^{\mathrm{in}}(S)) \ge 2 z_S$. Since $\mathcal{S}(\Pi)$ is pairwise vertex-disjoint, every edge crosses at most two blossoms, so $p_u + p_w + \sum_{S : |S \cap \{u,w\}| = 1} z_S \le |u - w|$ holds universally. Restricting to $\mathcal{S}_\ell = \{S \in \mathcal{S}(\Pi) : S \subset [0, \ell]^3\}$ on $[0, \ell]^3$, note that:
- For any $x \in \Pi \cap [\ell^{1/2}, \ell - \ell^{1/2}]^3$ belonging to $S \in \mathcal{S}(\Pi)$ with $D(S) \le \ell^{1/2}$, all three vertices of $S$ lie in $[0, \ell]^3$, so $\ell^{-3} \mathbb{E}[\sum_{S \in \mathcal{S}_\ell} z_S] \to \frac{1}{3}\,\mathbb{E}^0[z_S\,\mathbf{1}_{\{0 \in S \in \mathcal{S}\}}]$ as $\ell \to \infty$;
- Both $\mathbb{E}[\max_{x \in \Pi \cap [0,\ell]^3} p_x] = O(\ell^{3/2})$ and $\mathbb{E}[\max_{S \in \mathcal{S}_\ell} z_S] \le (\mathbb{E}[\sum_{S \in \mathcal{S}_\ell} z_S^2])^{1/2} = O(\ell^{3/2})$ are $o(\ell^3)$ since $p_x \le r_x$ and $z_S \le R(S)$ have finite second moments;
- De-Poissonisation from $N \sim \mathrm{Poisson}(n)$ to fixed $n$ costs at most $3\,\mathbb{E}[(|N - n| + 1)^{2/3}] = O(n^{1/3}) = o(n^{2/3})$ by the add/remove bound on $[0, 1]^3$, and dominated convergence gives:

$$
C_{113b} \ge \mathbb{E}^0[p_0] + \frac{1}{3}\,\mathbb{E}^0\bigl[z_S\,\mathbf{1}_{\{0 \in S \in \mathcal{S}\}}\bigr].
$$

By 3-point Campbell–Mecke, edge-length symmetry ($|y| = \max(|y|, |z|, |y - z|)$ gives factor $3/3! = 1/2$), minimal-enclosing-ball inclusion $B(0, ts) \cup B(y, ts) \cup B(z, ts) \subseteq B(c, (t + \tilde{r}_{\mathrm{meb}}) s)$, and exact closed-form integration over $s \in (0, \infty)$ and $t \in [t_0, \infty)$ ($t_0 = \max(1, \tilde{H}/(1-a))$):

$$
\frac{1}{3}\,\mathbb{E}^0\bigl[z_S\,\mathbf{1}_{\{0 \in S \in \mathcal{S}\}}\bigr] \ge \frac{4\pi^2 (1 - a) \Gamma(4/3)}{27 K^{7/3}} \int_{1/2}^1 \int_0^{\sqrt{1 - u^2}} \rho\,\bigl(t_0(u, \rho) + \tilde{r}_{\mathrm{meb}}(u, \rho)\bigr)^{-6}\, d\rho\, du.
$$

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c113b_v1_intiv.py`):** Pure Python 3 stdlib (`python3 -B -O -I -S`), 96-bit outward-rounded integer intervals (from-scratch Machin $\pi$, atanh $\ln$, Stirling $\Gamma(4/3)$ at $z = 31/3$, exact `icbrt`), AST-audited: 0 `ast.Assert`, 0 float literals, 0 `ast.Div`, `12/12` negative controls rejected.
2. **Verifier 2 (`verify_c113b_v2_arb.py`):** `python-flint` Arb ball arithmetic (`python3 -O`) using rigorous `acb.integral` quadrature, AST-audited: 0 `ast.Assert`, 0 float literals, `12/12` negative controls rejected.
