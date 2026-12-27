# Analytic Proof: 250-Decimal-Digit Certified Upper Bound for $C_{63a}$ (Dirichlet Divisor Problem Exponent)

## 1. Theorem

By Li and Yang [LY2023] (*An improvement on Gauss's Circle Problem and Dirichlet's Divisor Problem*, arXiv:2308.14859v2, Definition 1.1 and Theorem 1.2), the Dirichlet divisor error term satisfies $\Delta(X) = O_\varepsilon(X^{\theta^* + \varepsilon})$ for every $\varepsilon > 0$, hence $C_{63a} \le \theta^*$, where $-\theta^*$ is the unique solution in $[-0.35, -0.3]$ of

$$
-\frac{8}{25}x - \frac{1}{200}\left(\sqrt{2(1 - 14x)} - 5\sqrt{-1 - 8x}\right)^2 + \frac{51}{200} = -x.
$$

**Theorem.** *The Li-Yang exponent $\theta^*$ has the exact quadratic irrational closed form*

$$
\theta^* = \frac{3292 + 25\sqrt{1717}}{13762},
$$

*is the unique root of Definition 1.1 on $[-0.35, -0.3]$, and is strictly enclosed in the width-$10^{-250}$ rational interval $[\theta_{\mathrm{lb}}, \theta_{\mathrm{ub}}]$, giving the unconditional strict rational upper bound*

$$
C_{63a} < \theta_{\mathrm{ub}} = \frac{314483175974061406735807173941\ldots9470754092}{10^{250}}.
$$

This strictly improves the 13-decimal-digit published value `0.3144831759741` of [LY2023] by $-3.859326419282\ldots \times 10^{-14}$ (+237 additional certified decimal digits).

## 2. Exact Closed-Form Derivation and Uniqueness

Set $\theta = -x \in [0.3, 0.35]$. Then $1 - 14x = 1 + 14\theta > 0$ and $-1 - 8x = 8\theta - 1 > 0$. Multiplying Definition 1.1 by $200$ yields

$$
64\theta - \left(2(1 + 14\theta) + 25(8\theta - 1) - 10\sqrt{2(1 + 14\theta)(8\theta - 1)}\right) + 51 = 200\theta.
$$

Simplifying the linear terms:

$$
64\theta - (228\theta - 23) + 51 + 10\sqrt{2(1 + 14\theta)(8\theta - 1)} = 200\theta
\iff 10\sqrt{2(1 + 14\theta)(8\theta - 1)} = 364\theta - 74.
$$

Dividing by $2$:

$$
5\sqrt{2(1 + 14\theta)(8\theta - 1)} = 182\theta - 37.
$$

For every $\theta \in [0.3, 0.35]$, $182\theta - 37 \ge 182(0.3) - 37 = 17.6 > 0$, so squaring both sides is an exact equivalence on $[0.3, 0.35]$:

$$
50(1 + 14\theta)(8\theta - 1) = (182\theta - 37)^2
\iff 5600\theta^2 - 300\theta - 50 = 33124\theta^2 - 13468\theta + 1369
\iff 27524\theta^2 - 13168\theta + 1419 = 0.
$$

Its discriminant is

$$
13168^2 - 4 \cdot 27524 \cdot 1419 = 173396224 - 156226224 = 17170000 = 100^2 \cdot 1717,
$$

giving the two roots

$$
\theta_\pm = \frac{13168 \pm 100\sqrt{1717}}{55048} = \frac{3292 \pm 25\sqrt{1717}}{13762}.
$$

Since $41 < \sqrt{1717} < 42$:
- $\theta_- < (3292 - 25 \cdot 41)/13762 = 2267/13762 < 0.17 < 0.3$, outside $[0.3, 0.35]$.
- $\theta_+ \in (4317/13762, 4342/13762) \subset (0.313, 0.316) \subset [0.3, 0.35]$.

Thus $\theta^* = \theta_+ = (3292 + 25\sqrt{1717})/13762$ is the unique solution on $[0.3, 0.35]$.

## 3. Exact Integer Certification Criterion

For any positive integer $N$ with $13762 N - 3292 \cdot 10^{250} > 0$:
- $N / 10^{250} < \theta^* \iff (13762 N - 3292 \cdot 10^{250})^2 < 625 \cdot 1717 \cdot 10^{500}$,
- $N / 10^{250} > \theta^* \iff (13762 N - 3292 \cdot 10^{250})^2 > 625 \cdot 1717 \cdot 10^{500}$.

Verifier 2 (`verify_c63a_intiv.py`) certifies these exact integer inequalities plus the algebraic equivalence in $\mathbb{Z}[\sqrt{1717}]$ with zero floats and zero division (`ast.Div == 0`), while Verifier 1 (`verify_c63a_arb.py`) independently evaluates Definition 1.1 directly in 1200-bit `python-flint` Arb ball arithmetic, verifying both IVT sign change and strict monotonicity on $[-0.35, -0.3]$.
