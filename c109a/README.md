# All-$k \ge 5$ Disjoint Isolated Star-Cluster Tail Lower Bound for $C_{109a}$ (Planar Random Euclidean Minimum Spanning Tree Constant)

Conditionally certifies (given the pinned `[Gup2026-109a-lower]` base bound) a strict new lower bound on the planar random Euclidean minimum spanning tree constant $C_{109a}$:

$$
C_{109a} > \frac{80423}{125000} = \frac{643384}{10^6} = 0.643384
$$

Strictly improves `[Gup2026-109a-lower]` (`0.6433831*`, program A v2 `0.643383143353`, program B Arb `0.643383241450`, commit `59846da167b3a6e7b8f3f88d466d647c3a6e9fec`), adding `+9.4595e-7` from pairwise-disjoint isolated star clusters of exact size $k \ge 5$ above the cutoff $R = 113/100$. **Scope / Conditionality:** This bound is conditional on the pinned conservative upstream `[Gup2026-109a-lower]` base bound (`643383143353/10^12`, hard-coded in both verifiers) and its $k \le 4$ tail split on $[113/100, 12/5]$.

## Mathematical Proof

### 1. Component-Count Decomposition and Disjointness from $k \le 4$

For a homogeneous Poisson point process $\Pi$ of intensity $1$ on $\mathbb{R}^2$ under its Palm distribution $\mathbb{P}^0$ (with $0 \in \Pi$), let $G_r(\Pi)$ denote the geometric graph joining pairs of points at Euclidean distance at most $r$, and let $C_r(0)$ be the connected component of $0$ in $G_r(\Pi)$. By Steele's theorem and the component-count representation of Avram–Bertsimas `[AB1992]`:

$$
C_{109a} = \int_0^\infty \kappa(r)\, dr, \qquad \kappa(r) = \mathbb{E}^0\!\left[\frac{1}{|C_r(0)|}\right] = \sum_{k=1}^{\infty} \frac{1}{k}\,\mathbb{P}^0\bigl(|C_r(0)| = k\bigr).
$$

From `[Gup2026-109a-lower]` (pinned at commit `59846da167b3a6e7b8f3f88d466d647c3a6e9fec`, conservative program A v2 value), the short-range integral on $[0, R]$ ($R = 113/100$) plus the tail contributions for $k \in \{1, 2, 3, 4\}$ on $[R, 12/5]$ satisfy:

$$
\int_0^R \kappa(r)\, dr + \sum_{k=1}^{4} \int_R^{12/5} \frac{1}{k}\,\mathbb{P}^0\bigl(|C_r(0)| = k\bigr)\, dr \ge \frac{643383143353}{10^{12}} = 0.643383143353.
$$

Because the events $\{|C_r(0)| = k\}$ for $k \ge 5$ are pairwise disjoint and strictly disjoint from $\{|C_r(0)| \le 4\}$, we have for every $R \le r_{\max}$ and $K_{\max} \ge 5$:

$$
C_{109a} \ge \frac{643383143353}{10^{12}} + \sum_{k=5}^{K_{\max}} \int_R^{r_{\max}} \frac{1}{k}\,\mathbb{P}^0\bigl(|C_r(0)| = k\bigr)\, dr.
$$

### 2. Exact Isolated $k$-Star Event ($k \ge 5$)

Fix $r > 0$ and $k \ge 5$. Define the event $E_k(r)$ that:
1. $B(0, r) \setminus \{0\}$ contains **exactly $k - 1$ points** of $\Pi$, with maximum norm $u := \max_{y \in (\Pi \setminus \{0\}) \cap B(0, r)} |y| \in (0, r)$; and
2. The annulus $B(0, r + u) \setminus B(0, u)$ contains **no points** of $\Pi$.

**Lemma (Exact component size on $E_k(r)$).** Almost surely on $E_k(r)$, $|C_r(0)| = k$.

*Proof.* Every point $y \in (\Pi \setminus \{0\}) \cap B(0, u)$ satisfies $|y - 0| \le u < r$, so all $k$ points of $\Pi \cap B(0, u)$ lie in $C_r(0)$. Conversely, every point $w \in \Pi \setminus B(0, u)$ lies outside $B(0, r + u)$, so $|w| \ge r + u$ (strictly $> r + u$ a.s.); by the triangle inequality, for every $y \in \Pi \cap B(0, u)$, $|w - y| \ge |w| - |y| > (r + u) - u = r$. Hence no edge of $G_r(\Pi)$ connects $\Pi \cap B(0, u)$ to $\Pi \setminus B(0, u)$, giving $C_r(0) = \Pi \cap B(0, u)$ and $|C_r(0)| = k$. QED.

By the Slivnyak–Mecke formula, conditioning on the unique point achieving the maximum radius $u \in (0, r)$ (intensity $2\pi u\, du$), the remaining $k - 2$ points in $B(0, u)$ have Poisson probability $\frac{(\pi u^2)^{k-2}}{(k-2)!} e^{-\pi u^2}$, and the independent empty annulus $B(0, r + u) \setminus B(0, u)$ has probability $e^{-\pi((r+u)^2 - u^2)}$. Their product gives:

$$
\mathbb{P}^0(E_k(r)) = \int_0^r \frac{2\pi u\, (\pi u^2)^{k-2}}{(k-2)!}\, e^{-\pi (r + u)^2}\, du.
$$

Summing over $k = 5, \dots, 20$ and integrating over $r \in [113/100, 2]$ yields the certified strict lower bound:

$$
\Delta_{k \ge 5} \ge \int_{113/100}^{2} \int_0^r \sum_{k=5}^{20} \frac{2\pi u\, (\pi u^2)^{k-2}}{k\,(k-2)!}\, e^{-\pi (r + u)^2}\, du\, dr = 9.45954985 \times 10^{-7} \pm 6.53 \times 10^{-16},
$$

and therefore $C_{109a} \ge 0.643384089307984 > 80423/125000 = 0.643384$.

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c109a_v1_intiv.py`):** Pure Python 3 stdlib (`python3 -B -O -I -S`), 128-bit outward-rounded integer intervals (Machin $\pi$, argument-halved alternating $\exp(-x)$), monotone $400 \times 400$ lower box sum on $[113/100, 2]$, pinned upstream base `643383143353/10^12`. AST-audited: 0 `ast.Assert`, 0 float literals, 0 `ast.Div`. Certifies $\Delta_{k \ge 5} \ge 8.99667 \times 10^{-7}$ and $C_{109a} \ge 0.643384043020 > 80423/125000$ (`13/13` negative controls rejected, including inflated upstream base).
2. **Verifier 2 (`verify_c109a_v2_arb.py`):** `python-flint` Arb ball arithmetic (`python3 -O`) using rigorous complex-strip nested `acb.integral` quadrature after $u = r t$ rescaling, pinned upstream base `643383143353/10^12`. AST-audited: 0 `ast.Assert`, 0 float literals. Certifies $\Delta_{k \ge 5} = 9.45954985 \times 10^{-7} \pm 6.53 \times 10^{-16}$ and $C_{109a} \ge 0.643384089307984 > 80423/125000$ (`13/13` negative controls rejected, including inflated upstream base).
