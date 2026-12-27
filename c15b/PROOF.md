# 250-Decimal-Digit Certified Lower Bound for $C_{15b}$ (Dual Matrix Multiplication Exponent $\alpha$)

## Scope and Prior Art

This certificate certifies the asymptotic rate ($\liminf$ and $\limsup$) of the heterogeneous periodic completion cycle of `[Tir2026-15b-v2]` conditional on `[OAI2026]` (Section 10.2 Lemma 10.2, Theorem 9.3, Section 12.1 Lemma 12.1, Equations (12.6)–(12.9), over characteristic zero) to **250 decimal places** (width $10^{-250}$):

$$
C_{\mathrm{lb}} < \liminf_{N \to \infty} \frac{2 D_N}{\ln 2} \le \limsup_{N \to \infty} \frac{2 D_N}{\ln 2} < C_{\mathrm{ub}}, \qquad C_{\mathrm{ub}} - C_{\mathrm{lb}} = 10^{-250},
$$

where $C_{\mathrm{lb}}$ strictly improves the 20-decimal-digit certified lower bound `46655841853801461182 / 10^20` of `[Tir2026-15b-v2]` by `+4.729227581301...e-21` (`+230` additional certified decimal digits). Note that $C_{\mathrm{ub}}$ bounds only the asymptotic rate of this specific completion cycle, not $C_{15b}$ itself.

## Equation-by-Equation Bridge to `[OAI2026]`

1. **Base tensor ($b = 1$):** Starts at $\rho_0 = 1/2$, $h_A = h_B = h_C = 0$, $\delta_0 = 0$, $D_0 = 0$ (`[OAI2026]` Section 12.1).
2. **Coarse-word survival count (`[OAI2026]` Lemma 10.2):** For any completion size $m \ge 2$ and any center color $c \in \{A, B, C\}$, the number of surviving ternary words in $\{0,1,2\}^m$ using at most one non-center color is $2 \cdot 2^m - 1$. Both verifiers check this exhaustively over all $3^m$ words for $m \in \{2, 3\}$ ($7$ and $15$).
3. **Homogeneous $B$-centered step ($k = -m < 0$, `[OAI2026]` Eq. (12.6)):**
   $$b' = m b, \quad \rho' = \rho^m, \quad w_I = \frac{1}{\sum_{j=0}^{m-1} \rho^j}, \quad w_B = 1 - w_I, \quad h_B' = m h_B, \quad h_{A,C}' = m(w_B h_B + w_I h_{A,C}), \quad \delta' = m w_I \delta, \quad D' = D.$$
4. **Homogeneous inactive-centered step ($k = +m > 0$, `[OAI2026]` Eq. (12.7)–(12.9)):**
   With center $i \in \{A, C\}$ having $h_i \ge h_j$ (strictly after step 1),
   $$b' = m b, \quad 1 - \rho' = (1 - \rho)^m, \quad w_B = \frac{1}{\sum_{j=0}^{m-1}(1-\rho)^j}, \quad w_I = 1 - w_B,$$
   $$h_B' = m(w_B h_B + w_I h_i), \quad h_i' = m h_i, \quad z = \ln\!\bigl((1 + e^{-\delta})^m - 1\bigr), \quad h_j' = h_i' + z,$$
   and $\delta' = |z|$, with $D' = D + (1 - \rho') z / b'$ when $z > 0$ (and $D' = D$ when $z < 0$).
5. **Building blocks:**
   - $Y_1$: homogeneous script $[-2, +2, +2]$ ($b_1 = 8$), with $A \leftrightarrow C$ mirror $\overline{Y}_1$.
   - $Y_2$: homogeneous script $[-2, +2, +2, -3, +2, -2]$ ($b_2 = 96$), with $A \leftrightarrow C$ mirror $\overline{Y}_2$.
6. **Heterogeneous size-2 completions (`[OAI2026]` Lemma 12.1):**
   - $\mathrm{Comp}_B(u, v)$: $b' = b_u + b_v$, $\rho' = \rho_u \rho_v$, $h_B' = h_{B,u} + h_{B,v}$, and for $c \in \{A, C\}$,
     $$h_c' = \sum_{r \in \{u, v\}} \left(\frac{\rho_r - \rho'}{1 - \rho'} h_{B,r} + \frac{1 - \rho_r}{1 - \rho'} h_{c,r}\right), \qquad \delta' = \frac{(1-\rho_u)\delta_u + (1-\rho_v)\delta_v}{1 - \rho'}.$$
   - $\mathrm{Comp}_i(u, v)$ ($i \in \{A, C\}$ strictly larger in both $u$ and $v$): $b' = b_u + b_v$, $1 - \rho' = (1-\rho_u)(1-\rho_v)$, $h_i' = h_{i,u} + h_{i,v}$,
     $$h_B' = \sum_{r \in \{u, v\}} \left(\frac{\rho_r}{\rho'} h_{B,r} + \frac{\rho' - \rho_r}{\rho'} h_{i,r}\right), \qquad z = \ln\!\bigl((1+e^{-\delta_u})(1+e^{-\delta_v}) - 1\bigr), \qquad h_j' = h_i' + z.$$
7. **Periodic cycle and invariant box proof:**
   Starting from $X_0 = Y_2$, each cycle applies $\mathrm{Comp}_B(X_k, Y_1)$ then $\mathrm{Comp}_A(X_{k+1/2}, Y_2)$ (alternating $A \leftrightarrow C$ mirrors on odd $k$), adding $b_{\mathrm{cyc}} = 104$ base factors per cycle. Both verifiers:
   - Run $k_0 = 863$ explicit cycles in BOTH reduced $(\rho, \delta, H)$ and unreduced $(h_A, h_B, h_C)$ recurrences, checking strict overlap at every step and strict containment $( \rho_{k_0}, \delta_{k_0} ) \in \operatorname{int}(B)$ at $k = 863$.
   - Certify $F(B) \subset \operatorname{int}(B)$, $d_{\mathrm{mid}}(B) > 0$, and $z(B) > 0$ strictly, so by induction $(\rho_k, \delta_k) \in B$ for all $k \ge 863$.
   - Certify $C_{\mathrm{lb}} < \alpha(B) < C_{\mathrm{ub}}$ with $C_{\mathrm{ub}} - C_{\mathrm{lb}} = 10^{-250}$, and certify an explicit finite $N_0$ such that the finite completion tree $X_{N_0}$ satisfies $2 D_{N_0} / \ln 2 > C_{\mathrm{lb}}$, whence $\alpha = C_{15b} > C_{\mathrm{lb}}$ by `[OAI2026]` Theorem 9.3.
