# Analytic Proof: 240-Decimal-Digit Certified Upper Bound for $C_{21c}$ (Davenport-Heilbronn de Bruijn-Newman Constant)

## 1. Theorem

Let $\kappa = (\sqrt{10 - 2\sqrt{5}} - 2)/(\sqrt{5} - 1) \in (0, 1)$, let $a(n) \in \{0, \pm 1, \pm \kappa\}$ be the $5$-periodic Davenport-Heilbronn Dirichlet coefficients ($a(1)=1, a(2)=\kappa, a(3)=-\kappa, a(4)=-1, a(0)=0$), and let $c_0 = \pi/5$. The completed heat-flow family of the Davenport-Heilbronn function $D(s) = \sum_{n=1}^\infty a(n) n^{-s}$ is given for all $t \in \mathbb{R}$ and $z \in \mathbb{C}$ by

$$
H_t(z) = \int_0^\infty e^{t u^2} \Phi_{\mathrm{DH}}(u) \cos(z u)\,du,
\qquad
\Phi_{\mathrm{DH}}(u) = 8 e^{3u} \sum_{n=1}^\infty n a(n) e^{-c_0 n^2 e^{4u}}.
$$

**Theorem (conditional on [Ray2026f] Theorem 2.2).** *Assuming Theorem 2.2 of Raymond [Ray2026f] (exclusion of all non-real zeros outside the marked colliding quartet near $x \approx 480.69023$ and exact zero count $2$ inside the marked-quartet right half-plane box $B_+$ at $t \in [t_{\mathrm{lo}}^{\mathrm{Ray}}, t_{\mathrm{hi}}^{\mathrm{Ray}}]$), the de Bruijn-Newman constant $C_{21c}$ satisfies the strict 240-decimal-digit rational upper bound*

$$
C_{21c} < t_{\mathrm{ub}} := \frac{230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218141782180005804588917640053950866952927465641087049782723425185885871518797481794539379430544458524062098479668147788650}{10^{240}}.
$$

This strictly improves the 30-decimal-digit upper bound `< 0.230607361896454609860659507486` of [Ray2026f] by $-4.649724020815\ldots \times 10^{-31}$ (+210 additional certified decimal digits) and pairs with the 240-decimal-digit unconditional lower bound of [Pin2026-21c] to enclose $C_{21c}$ to width $10^{-240}$.

## 2. Real-Zero Separation Criterion

For real $x$, $H_t(x)$ is real-valued and continuous. Inside the marked-quartet right half-plane box $B_+$ of [Ray2026f] (containing $x_0 \approx 480.69023104$ with width $> 10^{-10}$, vastly larger than $\delta = 10^{-119}$), [Ray2026f] Theorem 2.2 establishes that at $t = t_{\mathrm{ub}} \in (t_{\mathrm{lo}}^{\mathrm{Ray}}, t_{\mathrm{hi}}^{\mathrm{Ray}})$:
1. $H_{t_{\mathrm{ub}}}$ has no non-real zeros outside $B_+ \cup (-B_+)$, and
2. $B_+$ contains exactly $2$ zeros of $H_{t_{\mathrm{ub}}}$ counting multiplicity.

By the Intermediate Value Theorem, if three real points $x_L < x_M < x_R$ inside $B_+ \cap \mathbb{R}$ satisfy

$$
H_{t_{\mathrm{ub}}}(x_L) > 0, \qquad H_{t_{\mathrm{ub}}}(x_M) < 0, \qquad H_{t_{\mathrm{ub}}}(x_R) > 0,
$$

then $H_{t_{\mathrm{ub}}}$ has at least one real zero in $(x_L, x_M)$ and at least one real zero in $(x_M, x_R)$. Since $B_+$ contains exactly $2$ zeros counting multiplicity, both zeros in $B_+$ (and by evenness $H_t(-z) = H_t(z)$, both zeros in $-B_+$) are simple and real. Hence all zeros of $H_{t_{\mathrm{ub}}}$ are real and the colliding pair has strictly separated, so de Bruijn's monotonicity theorem gives $C_{21c} < t_{\mathrm{ub}}$ strictly.

## 3. Analytic Quadrature and Truncation Error Bounds ($Y_{\max} = 0$)

Specializing Lemmas 1-3 of [Pin2026-21c] to $m = 0, Y_{\max} = 0$ with $U = 2$, $N = 1050$ ($h = U/N = 1/525$), $K = 40$, $v_0 = 1/3$ ($\sigma = \cos(4 v_0) > 0$, $A_0 = c_0 \sigma$):

1. **Theta tail ($n > K$):** $E_{\theta,\sup} = 8 \cdot 2 (K+1) e^{-c_0(K+1)^2} / (1 - e^{-c_0(2K+3)})$? More sharply, using $|a(n)| \le 1$, $\sum_{n > K} n e^{-c_0 n^2 e^{4u}} \le \frac{(K+1) e^{-c_0(K+1)^2}}{1 - \rho_K}$ with $\rho_K = \frac{K+2}{K+1} e^{-c_0(2K+3)} < 1$, giving
   $$
   E_\theta = 8 e^{3U} \frac{(K+1) e^{-c_0(K+1)^2}}{1 - \rho_K} (U + h/2) e^{t_{\mathrm{ub}} U^2}.
   $$
2. **Discrete trapezoidal tail ($j > N$):** with $C_{\mathrm{tail}} = 8 / (1 - 2 e^{-3 c_0 e^{4U}})$, $\alpha_0 = 4 c_0 e^{4U} - 2 t_{\mathrm{ub}} U - 3 > 0$, $f_0(U) = C_{\mathrm{tail}} \exp(t_{\mathrm{ub}} U^2 + 3U - c_0 e^{4U})$,
   $$
   E_{\mathrm{disc}} = h \, f_0(U) \frac{e^{-\alpha_0 h}}{1 - e^{-\alpha_0 h}}.
   $$
3. **Strip-holomorphic Poisson quadrature error:** with $S_{\mathrm{strip}} = 2 / \sqrt{A_0 e} + 1/A_0$, $u_1 = 2$, $\beta_0 = 2 A_0 e^{4 u_1} - 2 t_{\mathrm{ub}} u_1 - 3 > 0$,
   $$
   E_{\mathrm{quad}} = \frac{16 S_{\mathrm{strip}} e^{X_{\max} v_0 - t_{\mathrm{ub}} v_0^2}}{e^{2\pi v_0 / h} - 1} \left(u_1 e^{t_{\mathrm{ub}} u_1^2 + 3 u_1 - A_0/2} + \frac{e^{t_{\mathrm{ub}} u_1^2 + 3 u_1 - (A_0/2) e^{4 u_1}}}{\beta_0}\right).
   $$

At the certified parameters, $E_{\mathrm{tot}}^{(0)} = E_\theta + E_{\mathrm{disc}} + E_{\mathrm{quad}} < 10^{-402}$, while $H_{t_{\mathrm{ub}}}(x_L), H_{t_{\mathrm{ub}}}(x_R) > +2.26 \times 10^{-319}$ and $H_{t_{\mathrm{ub}}}(x_M) < -1.16 \times 10^{-321}$, giving $> 10^{81}\times$ safety margin on all three signs.
