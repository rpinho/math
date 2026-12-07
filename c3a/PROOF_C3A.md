# Explicit Finite Lower Bound $C_{3a} > 1.214181425095$ via Projected Two-Variable Semigroup Cyclic Compression

## Theorem

Let $C_{3a}$ be the Gyarmati–Hennecart–Ruzsa sum–difference constant: the supremum of all $\theta$ for which there exist arbitrarily large finite sets $A, B \subset \mathbb{Z}$ with $|A + B| \ll |A|$ and $|A - B| \gg |A + B|^\theta$. Then
$$C_{3a} > 1.214181425095.$$

More precisely, the explicit finite construction certified in [c3a_certificate.json](c3a_certificate.json) (SHA-256 `d7ae8e65c8a5752be0b2812d358eb36010194eaa72a56e7f28c2a84869fca265`) establishes
$$C_{3a} \ge 1.2141814250959737101931899130\dots > 1.214181425095,$$
strictly improving the current `teorth/optimizationproblems` `main` record $C_{3a} > 1.21418$ (`[O2026]`, which uses the 1D semigroup $\langle 4, 5 \rangle \cap [0, 80]$ at $N = 10^{13}$) by $+1.425 \times 10^{-6}$, and strictly exceeding the 1D $\langle 4, 5 \rangle$ asymptotic ceiling $2 - 1/1.2725580202134\dots \approx 1.21418121286$ by $+2.122 \times 10^{-7}$.

## Proof

1. **Projected two-variable weighted alphabet.**
   Let $S = \langle 4, 5 \rangle = \mathbb{N}_0 \setminus \{1, 2, 3, 6, 7, 11\}$ and set $(a, b, B) = (71, 72, 13104)$, $(w_s, w_t) = (2215, 2216)$. Define
   $$M = \{ 71 s + 72 t \le B : s, t \in S \} \subset \{0, 1, \dots, B\},$$
   with $|M| = 9762$, $0 \in M$, and digit cost
   $$w(m) = \min \{ 2215 s + 2216 t : s, t \in S,\ 71 s + 72 t = m \}, \qquad w(0) = 0.$$
   For block length $N = 10^{25}$ and budget $L = 169333710531632437801745855912$, define the finite set
   $$\mathcal{V} = \left\{ v = (v_0, \dots, v_{N-1}) \in M^N : \sum_{i=0}^{N-1} w(v_i) \le L \right\} \subset \mathbb{Z}^N.$$
   Clearly $0 = (0, \dots, 0) \in \mathcal{V}$.

2. **Lower bound on $|\mathcal{V} - \mathcal{V}|$.**
   For each positive difference $d \in \{1, \dots, B\}$ listed in `c3a_certificate.json` ($13104$ distinct positive differences), the certificate supplies an explicit witness pair $(a(d), b(d)) \in M^2$ with $a(d) - b(d) = d$, weight $\kappa(d) = w(a(d)) + w(b(d))$, and positive integer count $n_d \ge 19802375$. Extend symmetrically by $(a(-d), b(-d)) = (b(d), a(d))$, $n_{-d} = n_d$, $\kappa(-d) = \kappa(d)$, $(a(0), b(0)) = (0, 0)$, $\kappa(0) = 0$, and $n_0 = 367754137957285538018148$. The verifier checks exact integer identities
   $$n_0 + 2 \sum_{d=1}^{B} n_d = N, \qquad \sum_{d=1}^{B} n_d \kappa(d) = L.$$
   Because $n_d = n_{-d}$ and $w(a(-d)) = w(b(d))$, every word $z \in (M - M)^N$ with coordinate histogram $(n_d)_{d=-B}^{B}$ satisfies $z = \alpha - \beta$ with $\alpha_i = a(z_i), \beta_i = b(z_i) \in M$ and
   $$\sum_{i=0}^{N-1} w(\alpha_i) = \sum_{i=0}^{N-1} w(\beta_i) = \frac{1}{2} \sum_{d=-B}^{B} n_d \kappa(d) = L,$$
   so $\alpha, \beta \in \mathcal{V}$ and $z \in \mathcal{V} - \mathcal{V}$. Hence
   $$|\mathcal{V} - \mathcal{V}| \ge D_N := \frac{N!}{n_0! \prod_{d=1}^{B} (n_d!)^2}.$$

3. **Upper bound on $|\mathcal{V} + \mathcal{V}|$.**
   Since $S + S = S$, every $u = x + y \in M + M$ can be written $u = 71(s_1+s_2) + 72(t_1+t_2)$ with $s_1+s_2, t_1+t_2 \in S$ and $w(x) + w(y) \ge c_+^{\text{lb}}(u) := \min \{2215 s + 2216 t : s, t \in S,\ 71s + 72t = u\}$. For any $v \in \mathcal{V} + \mathcal{V}$, $\sum_{i=0}^{N-1} c_+^{\text{lb}}(v_i) \le 2L$. Therefore, for any $y \in (0, 1)$,
   $$|\mathcal{V} + \mathcal{V}| \le y^{-2L} \left( \sum_{u \in (71S + 72S) \cap [0, 2B]} y^{c_+^{\text{lb}}(u)} \right)^N =: S_N(y).$$
   We evaluate at $y = 999927400078566 / 10^{15}$.

4. **Bertrand cyclic compression and GHR transfer.**
   Let $X = \mathcal{V} - \mathcal{V} \subseteq [-B, B]^N$, so $|X| \ge D_N$. By Bertrand's postulate there exists a prime $p$ with
   $$|X| + 2B + 1 \le p \le 2(|X| + 2B + 1).$$
   Since $p > 2B$, any distinct $x \ne x' \in X$ differ in some coordinate modulo $p$, so for uniform $r \in (\mathbb{Z}/p\mathbb{Z})^N$ and $\phi_r(v) = \sum_{i=0}^{N-1} r_i v_i \bmod p$, $\Pr_r[\phi_r(x) = \phi_r(x')] = 1/p$. Thus
   $$\mathbb{E}_r\left[\sum_{t \in \mathbb{Z}/p\mathbb{Z}} |\phi_r^{-1}(t) \cap X|^2\right] = |X| + \frac{|X|(|X|-1)}{p} < 2|X|.$$
   Pick $r$ achieving $< 2|X|$. By Cauchy–Schwarz, $|\phi_r(X)| > |X|/2$. Let $U \subseteq \{0, 1, \dots, p-1\}$ be the canonical lift of $\phi_r(\mathcal{V})$. Then $0 \in U$, $|U - U| \ge |\phi_r(X)| > |X|/2 \ge D_N / 2 \gg 1$ (so $\max(U) \ge 1$), and $|U + U| \le 2 |\phi_r(\mathcal{V} + \mathcal{V})| \le 2 |\mathcal{V} + \mathcal{V}| \le 2 S_N(y)$.

   Set $V = 2U \subset \{0, 2, \dots, 2p-2\}$. Then $0 \in V$, $\max(V) \ge 2$, $|V + V| = |U + U| \le 2 S_N(y)$, $|V - V| = |U - U| > |X|/2$, and every element of $V - V$ is even in $[-2\max(U), 2\max(U)]$, so $|V - V| \le 2\max(U) + 1 < 4\max(U) + 1 = 2\max(V) + 1 \le 4p - 3 < 8(|X| + 2B + 1)$.

   By the Gyarmati–Hennecart–Ruzsa lemma (`[GHR2007]`),
   $$C_{3a} \ge 1 + \frac{\log(|V - V| / |V + V|)}{\log(2\max(V) + 1)} \ge 1 + \frac{\log(|X| / (4 S_N(y)))}{\log(8(|X| + 2B + 1))}.$$
   Since $x \mapsto \frac{\log(x / (4S))}{\log(8(x + 2B + 1))}$ is strictly increasing for $x \ge D_N > 4S > 1$, substituting $|X| \ge D_N$ gives
   $$C_{3a} \ge 1 + \frac{\log D_N - \log S_N(y) - \log 4}{\log D_N + \log 8 + (2B + 1)/D_N}.$$
   Finally, since $u \mapsto \frac{u - \alpha}{u + \beta}$ is strictly increasing for $\alpha + \beta > 0$, substituting outward-rounded interval enclosures $\log D_N \ge \text{log\_D\_lo}$ (via Robbins' exact Stirling bounds) and $\log S_N(y) \le \text{log\_S\_hi}$ certifies $C_{3a} \ge 1.2141814250959737101931899130\dots > 1.214181425095$. $\blacksquare$
