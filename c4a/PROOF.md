# Analytic Proof: 250-Decimal-Digit Certified Upper Bound for $C_{4a}$ (Cap Set Constant)

## 1. Theorem

By Ellenberg and Gijswijt [EG2016] (*Ann. of Math.* **185** (2017), 339-343, Theorem 4), every cap set $A \subseteq \mathbb{F}_3^n$ satisfies $|A| \le 3 m_{2n/3}$, where $m_d$ is the number of monomials in $\mathbb{F}_3[x_1, \dots, x_n]$ of degree at most $d$ with individual degree at most $2$ in each variable. For every $x \in (0, 1)$, each monomial of total degree at most $2n/3$ satisfies $x^{\deg} \ge x^{2n/3}$, so summing over all monomials gives

$$
m_{2n/3} \le x^{-2n/3}(1 + x + x^2)^n.
$$

Taking the infimum over $x \in (0, 1)$ gives $|A| \le 3 \Gamma^n$ for every $n \ge 1$, where

$$
\Gamma := \inf_{0 < x < 1} \frac{1 + x + x^2}{x^{2/3}},
$$

and taking $n$-th roots yields $C_{4a} := \limsup_{n \to \infty} r(n)^{1/n} \le \Gamma$.

**Theorem.** *The Ellenberg-Gijswijt constant $\Gamma$ satisfies the exact algebraic identity*

$$
\Gamma^3 = \frac{27(207 + 33\sqrt{33})}{512} = \frac{5589 + 891\sqrt{33}}{512},
$$

*and is strictly enclosed within the width-$10^{-250}$ rational interval $[\Gamma_{\mathrm{lb}}, \Gamma_{\mathrm{ub}}]$, yielding the unconditional strict rational upper bound*

$$
C_{4a} < \Gamma_{\mathrm{ub}} = \frac{275510461302363300022127654653\ldots9971259195}{10^{250}}.
$$

This provides a sharper 250-decimal-digit enclosure of the known Ellenberg-Gijswijt constant $\Gamma$, tightening the recorded 6-decimal-digit rational upper bound $2.755105$ of [Don2026-4a-EG] by $-3.869763669997\ldots \times 10^{-7}$ (+244 additional certified decimal digits).

## 2. Exact Minimizer and Algebraic Reduction

Let $f(x) = x^{-2/3}(1 + x + x^2)$ for $x \in (0, 1)$. Differentiating gives

$$
f'(x) = \frac{4x^2 + x - 2}{3 x^{5/3}}, \qquad f''(x) = \frac{2(2x^2 - x + 5)}{9 x^{8/3}}.
$$

Since $2x^2 - x + 5$ has discriminant $(-1)^2 - 4(2)(5) = -39 < 0$, $f''(x) > 0$ on all of $(0, \infty)$. On $(0, 1)$, $q(x) = 4x^2 + x - 2$ is strictly increasing with $q(0) = -2 < 0$ and $q(1) = 3 > 0$, so $f$ attains its unique global minimum on $(0, 1)$ at the unique positive root

$$
x^* = \frac{\sqrt{33} - 1}{8} \in (0, 1).
$$

Since $4(x^*)^2 + x^* - 2 = 0$, we have $(x^*)^2 = (2 - x^*)/4$ and

$$
1 + x^* + (x^*)^2 = \frac{6 + 3 x^*}{4} = \frac{3(2 + x^*)}{4} = \frac{3(15 + \sqrt{33})}{32}.
$$

Moreover,

$$
\frac{1}{x^*} = \frac{8}{\sqrt{33} - 1} = \frac{\sqrt{33} + 1}{4}, \qquad \frac{1}{(x^*)^2} = \frac{34 + 2\sqrt{33}}{16} = \frac{17 + \sqrt{33}}{8}.
$$

Cubing $\Gamma = f(x^*) = (1 + x^* + (x^*)^2)(x^*)^{-2/3}$ gives

$$
\Gamma^3 = \frac{27(15 + \sqrt{33})^3}{32^3} \cdot \frac{17 + \sqrt{33}}{8}.
$$

Expanding in $\mathbb{Z}[\sqrt{33}]$:

$$
(15 + \sqrt{33})^3 = (3375 + 1485) + (675 + 33)\sqrt{33} = 4860 + 708\sqrt{33} = 12(405 + 59\sqrt{33}),
$$

$$
(405 + 59\sqrt{33})(17 + \sqrt{33}) = (6885 + 1947) + (405 + 1003)\sqrt{33} = 8832 + 1408\sqrt{33} = 128(69 + 11\sqrt{33}).
$$

Therefore

$$
\Gamma^3 = \frac{27 \cdot 12 \cdot 128(69 + 11\sqrt{33})}{32768 \cdot 8} = \frac{27 \cdot 3(69 + 11\sqrt{33})}{512} = \frac{27(207 + 33\sqrt{33})}{512} = \frac{5589 + 891\sqrt{33}}{512}.
$$

## 3. Exact Integer Certification Criterion

For any positive rational $r = N / 10^{250}$, since $r > 0$ and $\Gamma > 0$:
- $r < \Gamma \iff r^3 < \Gamma^3 \iff 512 N^3 - 5589 \cdot 10^{750} < 891 \cdot 10^{750} \sqrt{33}$, which (when $L := 512 N^3 - 5589 \cdot 10^{750} > 0$) is equivalent to the exact integer inequality
  $$
  L^2 < 33 \cdot 891^2 \cdot 10^{1500}.
  $$
- $r > \Gamma \iff L > 0$ and $L^2 > 33 \cdot 891^2 \cdot 10^{1500}$.

Verifier 2 (`verify_c4a_intiv.py`) proves the exact $\mathbb{Z}[\sqrt{33}]$ identity and both integer inequalities with no floats and no division (`ast.Div == 0`), while Verifier 1 (`verify_c4a_arb.py`) independently evaluates $f(x^*) = (1 + x^* + (x^*)^2) / (x^*)^{2/3}$ directly in 1200-bit `python-flint` Arb ball arithmetic, verifies the sign change of $f'(x)$ on $[1/2, 3/4]$ and positivity of the convexity numerator $2x^2 - x + 5$ (discriminant $-39 < 0$), and checks consistency with the algebraic identity.
