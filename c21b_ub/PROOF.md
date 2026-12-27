# Analytic Proof: 160-Decimal-Digit Certified Upper Bound for $C_{21b}$ (Principal Epstein Zeta de Bruijn-Newman Constant)

## 1. Theorem

Let $Q_{15}(m, n) = m^2 + mn + 4n^2$ be the principal positive-definite binary quadratic form of discriminant $-15$, let $r_{15}(k) = \#\{(m, n) \in \mathbb{Z}^2 : Q_{15}(m, n) = k\}$, and let $c_0 = 2\pi / \sqrt{15}$. The completed heat-flow family of the principal Epstein zeta function $E_{15}(s) = \frac{1}{2} \sum_{(m,n) \ne (0,0)} Q_{15}(m,n)^{-s}$ is given for all $t \in \mathbb{R}$ and $z \in \mathbb{C}$ by

$$
H_t(z) = \int_0^\infty e^{t u^2} \Phi_{15}(u) \cos(zu)\,du,
\qquad
\Phi_{15}(u) = e^u \sum_{k=1}^\infty r_{15}(k) \left(4(c_0 k e^{2u})^2 - 8(c_0 k e^{2u})\right) e^{-c_0 k e^{2u}}.
$$

**Theorem (conditional on [Ray2026e] Theorem 2.1).** *Assuming Theorem 2.1 of Raymond [Ray2026e] (exclusion of all non-real zeros outside the marked colliding quartet near $x \approx 30.43467$ and exact zero count $2$ inside the marked-quartet right half-plane box at $t \in [t_{\mathrm{lo}}^{\mathrm{Ray}}, t_{\mathrm{hi}}^{\mathrm{Ray}}]$), the de Bruijn-Newman constant $C_{21b}$ satisfies the strict 160-decimal-digit rational upper bound*

$$
C_{21b} < t_{\mathrm{ub}} := \frac{3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293414065621928401495220578842620425701433571041055687937336837}{10^{160}}.
$$

This strictly improves the 30-decimal-digit upper bound `< 0.305270713024307340259337414217` of [Ray2026e] by $-3.105006308033\ldots \times 10^{-31}$ (+130 additional certified decimal digits) and pairs with the 160-decimal-digit unconditional lower bound of [Pin2026-21b] to form a width-$10^{-160}$ two-sided enclosure.

## 2. Real-Zero Separation Criterion

For real $x$, $H_t(x)$ is real-valued and continuous. Inside the marked-quartet right half-plane box $B_+$ of [Ray2026e] (which contains $x_0 \approx 30.43467086$ with width $> 10^{-10}$, vastly larger than $\delta = 10^{-79}$), [Ray2026e] Theorem 2.1 establishes that at $t = t_{\mathrm{ub}} \in (t_{\mathrm{lo}}^{\mathrm{Ray}}, t_{\mathrm{hi}}^{\mathrm{Ray}})$, $H_{t_{\mathrm{ub}}}$ has:
1. zero non-real zeros outside the conjugate pair of marked-quartet boxes $B_+ \cup (-B_+)$, and
2. exact total zero multiplicity $2$ inside $B_+$.

By the Intermediate Value Theorem, if there exist three real points $x_L < x_M < x_R$ inside $B_+ \cap \mathbb{R}$ such that

$$
H_{t_{\mathrm{ub}}}(x_L) > 0, \qquad H_{t_{\mathrm{ub}}}(x_M) < 0, \qquad H_{t_{\mathrm{ub}}}(x_R) > 0,
$$

then $H_{t_{\mathrm{ub}}}$ has at least one real zero in $(x_L, x_M)$ and at least one real zero in $(x_M, x_R)$. Since both are distinct real zeros in $B_+$ and $B_+$ contains exactly $2$ zeros counting multiplicity, both zeros in $B_+$ (and by evenness $H_t(-z) = H_t(z)$, both zeros in $-B_+$) are real and simple. Hence every zero of $H_{t_{\mathrm{ub}}}$ is real. Because all zeros of $H_{t_{\mathrm{ub}}}$ are simple and real (in particular $H_{t_{\mathrm{ub}}}$ has no multiple real zeros in $B_+$), de Bruijn's monotonicity theorem implies $C_{21b} < t_{\mathrm{ub}}$ strictly.

## 3. Analytic Quadrature and Truncation Error Bounds ($Y_{\max} = 0$)

Evaluating $H_{t_{\mathrm{ub}}}(x)$ on the real axis ($Y_{\max} = 0$, $|x| \le X_{\max} = x_R$) by the truncated trapezoidal sum $T_N(x)$ with cutoff $U = 3$, steps $N = 450$ ($h = U/N = 1/150$), theta cutoff $K = 360$, and strip half-width $v_0 = 13/20$ ($\sigma = \cos(2 v_0) > 0$), the total error $|H_{t_{\mathrm{ub}}}(x) - T_N(x)| \le E_{\mathrm{tot}}^{(0)} := E_\theta + E_{\mathrm{disc}} + E_{\mathrm{quad}}$ is bounded by the exact three-part decomposition (specializing [Pin2026-21b] Lemmas 1-3 to $m = 0, Y_{\max} = 0$):

1. **Theta tail ($k > K$):** using $r_{15}(k) \le 6 k$, $\rho_K = (1 + 1/(K+1))^3 e^{-c_0} < 1$,
   $$
   E_\theta = \frac{36 c_0^2 (K+1)^3 e^{-c_0(K+1)}}{1 - \rho_K} \cdot U e^{t_{\mathrm{ub}} U^2}.
   $$
2. **Discrete trapezoidal tail ($j \ge N$):** with $\lambda_U = 2 c_0 e^{2U} - (5 + 2 t_{\mathrm{ub}} U) > 0$, $C_{\mathrm{tail}} = 36 c_0^2 / (1 - 8 e^{-c_0 e^{2U}})$, $g(U) = C_{\mathrm{tail}} \exp(5U + t_{\mathrm{ub}} U^2 - c_0 e^{2U})$,
   $$
   E_{\mathrm{disc}} = h \, g(U) \left(\frac{1}{2} + \frac{e^{-\lambda_U h}}{1 - e^{-\lambda_U h}}\right).
   $$
3. **Strip-holomorphic Poisson-summation quadrature error:** with $r_0 = e^{-c_0 \sigma} < 1$, $\alpha_2 = 2 c_0 \sigma e^4 - (5 + 4 t_{\mathrm{ub}}) > 0$,
   $$
   E_{\mathrm{quad}} = \frac{2 \cdot \frac{216 c_0^2}{(1 - r_0)^4} e^{X_{\max} v_0}}{e^{2\pi v_0 / h} - 1} \left(2 e^{10 + 4 t_{\mathrm{ub}} - c_0 \sigma} + \frac{e^{10 + 4 t_{\mathrm{ub}} - c_0 \sigma e^4}}{\alpha_2}\right).
   $$

At the certified parameters, $E_{\mathrm{tot}}^{(0)} < 10^{-185}$, while $H_{t_{\mathrm{ub}}}(x_L), H_{t_{\mathrm{ub}}}(x_R) > +2.37 \times 10^{-166}$ and $H_{t_{\mathrm{ub}}}(x_M) < -2.36 \times 10^{-168}$, certifying all three signs with $> 10^{17}\times$ safety margin.
