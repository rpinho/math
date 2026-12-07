# Proof of $C_{3c} > 1.6748942113071162302168908054267773235$

## 1. Entropy Formulation of $C_{3c}$

By the Green–Ruzsa entropy equivalence (`[GR2019]`, Theorem 1.1; see also `teorth/optimizationproblems` `constants/3c.md`), the 4-slope Kakeya-type sum–difference constant $C_{3c} = SD(\{0, 1, 2, \infty\}; -1)$ satisfies
$$C_{3c} = \sup_{(X, Y)} \frac{H(X - Y)}{\max\bigl(H(X),\, H(Y),\, H(X + Y),\, H(X + 2Y)\bigr)},$$
where the supremum ranges over all pairs of finitely supported discrete random variables $(X, Y)$ taking values in $\mathbb{Z}^2$ (equivalently in any torsion-free abelian group) with positive denominator, and $H(\cdot)$ denotes Shannon entropy in natural logarithms.

In particular, for any single pair of finitely supported integer-valued random variables $(\mathbf{X}, \mathbf{Y}) \in \mathbb{Z}^2$,
$$C_{3c} \ge \frac{H(\mathbf{X} - \mathbf{Y})}{\max\bigl(H(\mathbf{X}),\, H(\mathbf{Y}),\, H(\mathbf{X} + \mathbf{Y}),\, H(\mathbf{X} + 2\mathbf{Y})\bigr)}.$$

## 2. Two-Law Base-71 Product Construction

Let $D = 10^{70}$, $M = 35$, and $B = 2M + 1 = 71$.

1. **Component laws $\mu_A$ and $\mu_B$:**
   In [c3c_certificate.json](c3c_certificate.json) (SHA-256 `53be4c5391b613cdc62af3d99e22ab96674056e65b212f0e089a802bbca02058`), we specify two explicit finitely supported probability distributions $\mu_A$ and $\mu_B$ on $\mathbb{Z}^2$:
   - $\operatorname{supp}(\mu_A)$ consists of $71$ distinct centrally symmetric points $(x, y) \in (2\mathbb{Z}) \times \mathbb{Z}$ with $x - y \in \{-35, \dots, 35\}$ strictly injective (one point per difference $d \in [-35, 35]$).
   - $\operatorname{supp}(\mu_B)$ consists of $71$ distinct centrally symmetric points $(x, y) \in (2\mathbb{Z}) \times \mathbb{Z}$ with $x - y \in \{-35, \dots, 35\}$ strictly injective.
   - Every atom weight is an exact positive rational $p_i = c_i / 10^{70}$ ($c_i \in \mathbb{Z}_{>0}$) satisfying $\sum_{i \in A} c_i = 10^{70}$ and $\sum_{i \in B} c_i = 10^{70}$ exactly.
   - Every linear form in $\{x, y, x+y, x+2y, x-y\}$ satisfies
     $$\max\bigl(|x|,\, |y|,\, |x+y|,\, |x+2y|,\, |x-y|\bigr) \le 35 = M$$
     on both $\operatorname{supp}(\mu_A)$ and $\operatorname{supp}(\mu_B)$.

2. **Base-71 digit packing (zero-carry lemma):**
   Set $n = 10^{40}$, with
   $$n_A = 3904137276053282677990305980787737576279, \qquad n_B = 6095862723946717322009694019212262423721,$$
   so $n_A + n_B = n$. Draw $n$ mutually independent pairs $(X_1, Y_1), \dots, (X_n, Y_n)$, with the first $n_A$ drawn from $\mu_A$ and the remaining $n_B$ drawn from $\mu_B$, and define the $\mathbb{Z}$-valued random variables
   $$\mathbf{X} = \sum_{j=0}^{n-1} X_{j+1} B^j, \qquad \mathbf{Y} = \sum_{j=0}^{n-1} Y_{j+1} B^j.$$

   **Lemma (Injectivity of balanced base-$B$ encoding).** For any $L(x, y) \in \{x, y, x+y, x+2y, x-y\}$, the map $(z_0, \dots, z_{n-1}) \mapsto \sum_{j=0}^{n-1} z_j B^j$ is injective on $\{-M, \dots, M\}^n$ whenever $B \ge 2M + 1$.

   *Proof.* If $\sum_{j=0}^{n-1} (z_j - z'_j) B^j = 0$ with $z_j, z'_j \in [-M, M]$ not all equal, let $j_0$ be the smallest index with $z_{j_0} \ne z'_{j_0}$. Then $B \mid (z_{j_0} - z'_{j_0})$, contradicting $0 < |z_{j_0} - z'_{j_0}| \le 2M < B$. $\square$

   Since $L(\mathbf{X}, \mathbf{Y}) = \sum_{j=0}^{n-1} L(X_{j+1}, Y_{j+1}) B^j$ with every digit $L(X_{j+1}, Y_{j+1}) \in [-35, 35]$ and $B = 71 = 2 \cdot 35 + 1$, the map from the $n$-tuple of independent digits $(L(X_1, Y_1), \dots, L(X_n, Y_n))$ to the integer $L(\mathbf{X}, \mathbf{Y})$ is a bijection on its support. By independence and bijection invariance of Shannon entropy,
   $$H\bigl(L(\mathbf{X}, \mathbf{Y})\bigr) = n_A H\bigl(L(X_A, Y_A)\bigr) + n_B H\bigl(L(X_B, Y_B)\bigr)$$
   holds **identically** for every $L \in \{x, y, x+y, x+2y, x-y\}$. Dividing numerator and denominator by $n = 10^{40}$ yields
   $$C_{3c} \ge \frac{\lambda_A H(X_A - Y_A) + \lambda_B H(X_B - Y_B)}{\max_{L \in \{x, y, x+y, x+2y\}} \bigl(\lambda_A H(L(X_A, Y_A)) + \lambda_B H(L(X_B, Y_B))\bigr)},$$
   where $\lambda_A = n_A / n$ and $\lambda_B = n_B / n$.

## 3. Outward-Rounded Interval Certification

The standalone zero-dependency verifier [verify_c3c_independent.py](verify_c3c_independent.py) (pure Python standard library, 120-digit `Decimal` outward-rounded interval arithmetic with `ROUND_FLOOR` / `ROUND_CEILING` and proved $\operatorname{atanh}$ Taylor-series remainder bounds for $\ln$, zero reliance on `Decimal.ln()` rounding) computes exact arbitrary-precision integer pushforwards for all five linear forms on $\mu_A$ and $\mu_B$, verifies all structural and base-$71$ hypotheses, and encloses the per-digit entropies as:

- $H(\mathbf{X}-\mathbf{Y})/n \in [1.9014409255607014508266375652317329837510411749\dots]$
- $H(\mathbf{X})/n \in [1.1352603123971538900783590303161895693234660861\dots]$
- $H(\mathbf{Y})/n \in [1.1352603123971538900783590303161895693234612342\dots]$
- $H(\mathbf{X}+\mathbf{Y})/n \in [1.1352603123971538900783590303161895693234695152\dots]$ (maximum)
- $H(\mathbf{X}+2\mathbf{Y})/n \in [1.1352603123971538900783590303161895693234607920\dots]$

(all four denominator entropies agree to 41 decimal digits), yielding the rigorously certified enclosure
$$C_{3c} \ge 1.67489421130711623021689080542677732350599601649868588113\dots > 1.6748942113071162302168908054267773235.$$

This strictly surpasses both `[J2026]`'s published bound `1.674894211307116` (by $+2.302168908054268 \times 10^{-16}$) and `[T2026b]`'s exact certificate replay of `[J2026]` (`1.67489421130711622876434373706...`, by $+1.452547068366777 \times 10^{-18}$). All `6/6` planted adversarial negative controls are rejected by the verifier. $\blacksquare$
