# An upper bound for the Lieb-Oxford constant with decrement 3.320e-6

## 1. Statement, status and scope

**Definition.** $C_{\rm LO}$ is the least $C$ such that, for every $N\ge1$ and every Borel probability measure $\mathbb P$ on $(\mathbb R^3)^N$ whose coordinate marginals sum to $\rho(x)\,dx$ with $\rho\in L^1\cap L^{4/3}$,

$$
\int\sum_{1\le i<j\le N}\frac1{|x_i-x_j|}\,d\mathbb P\ \ge\ \frac12\iint\frac{\rho(x)\rho(y)}{|x-y|}\,dx\,dy\ -\ C\int\rho^{4/3}\,dx. \tag{1.1}
$$

This is the constant $C_{116a}$ of the [catalogue of optimization constants](https://teorth.github.io/optimizationproblems/constants/116a.html). No symmetry or antisymmetry of $\mathbb P$ is assumed. Wavefunctions are the special case $\mathbb P=|\Psi|^2$ (summed over spins).

**Theorem 1.** Assume the results (P1) to (P4) of Pálsson's preprint [Pal2026] quoted in Section 2. Then

$$
C_{\rm LO}\ \le\ \Big(\frac9{10}-\delta\Big)\Big(\frac{4\pi}3\Big)^{1/3}\ <\ \frac{1450787406802}{10^{12}},\qquad \delta=\frac{3320}{10^9}. \tag{1.2}
$$

The middle expression is $1.450787406801535341966\ldots$

**What the proof consists of.** Sections 4 to 9 reduce (1.1) to finitely many inequalities between explicit numbers. The file `cert.json` holds the parameters. Two programs, `verify_v1.py` and `verify_v2_arb.py`, check the inequalities. Section 11 lists which program step checks which hypothesis.

**What it depends on.** The bound is conditional on (P1) to (P4), which come from a preprint. No human expert has refereed the reduction, the certificate or the programs. On the scale of this repository the result is level L0, because the prose and both checkers were written with the same AI model.

**Sources of the method.** The argument is an adaptation of [But2026], Sections 1 to 9, which builds on [Gre2026], [Det2026], [YongLi2026] and [Kol2026]. The framework is theirs. Differences from [But2026] are:

* the variance lemma uses $N=48$ bins and cutoff $\tau=3017/5000$ in place of 8 bins and $3/5$ ([Col2026-116a] had already made this kind of change, with 32 bins and $1507/2500$);
* the pair budget is stated and checked for every inclusive prefix of radii (Section 5);
* the condition that makes the weighted packing comparison monotone is stated and checked row by row (Section 6);
* the pair weights, shell weights, distance rows and spike witnesses are new;
* all inequalities are checked with outward-rounded integers and, separately, with Arb balls. No binary64 estimate of [But2026] is used. Its Section 10 (the lower bound) and Section 11 (binary64 error analysis) are not needed here.

Prior and competing results are described in Section 12.

## 2. Notation and quoted results

Lengths are unchanged and volume is normalized: $d\nu=\frac3{4\pi}dx$, so a ball of radius $r$ has $\nu$-volume $r^3$. Put $h=\frac{4\pi}3\rho$, so $h\,d\nu=\rho\,dx$, and

$$
I=\int h^{4/3}d\nu=\Big(\frac{4\pi}3\Big)^{1/3}\int\rho^{4/3}dx .\tag{2.1}
$$

$D$ is the Hartree energy (the double integral with factor $\frac12$ in (1.1)), $V_{ee}$ the expected pair repulsion, $\langle\cdot\rangle$ expectation under $\mathbb P$, and $X_1,\ldots,X_N$ the particles. With (2.1), Theorem 1 is equivalent to $D-V_{ee}\le(\frac9{10}-\delta)I$.

* $F(s)=\frac12(3s^{1/3}-s)$ for $0\le s\le1$, $F=1$ for $s\ge1$, $f_0=F'=\frac12(s^{-2/3}-1)$ on $(0,1)$ (a probability density), $g=1-F$. With $\zeta=s^{1/3}\le1$, $g=\frac12(1-\zeta)^2(2+\zeta)$. So $g$ is convex and nonincreasing, and $g'=-f_0$.
* $Q(y,r)=\int_{B(y,r)}h\,d\nu$. The level radius $r_u(y)$ solves $Q(y,r_u)=u$. Put $q=1/r_u$, $b=|\nabla_yr_u|\le1$, $\sigma^2=1-b^2$, let $\bar h$ be the mean of $h$ on the sphere of radius $r_u$ about $y$, and $\kappa=\bar hr_u^3/u$.
* $B(u)=\frac49\int_0^\infty t^{-5}\int[Q^2-(Q-u)_+^2]\,d\nu\,dt$, $H(u)=\int r_u^2\bar h^2\sigma^2d\nu$, $\Lambda(u)=I-u^{-2/3}B(u)$.
* $\varphi_i(y)=g(Q(y,|y-X_i|))/|y-X_i|\ge0$. At fixed $y$ it is a nonincreasing function of $|y-X_i|$, strictly decreasing where positive.

**Quoted from [Pal2026] (arXiv:2612.12980v1).** Here $h>0$ is a Schwartz density of total mass $N$ and $V_{ee}<\infty$.

* **(P1)** Lemma S3, equations (S27) and (S28), averaged over $\mathbb P$ (Step 7 of its proof): $D-V_{ee}\le U-\langle L\rangle$, where $U$ is the trial energy (S2) and $L=\sum_i\int_{A_i^c}[b_0\varphi_i+\frac16|\nabla\varphi_i|^2]d\nu$ with $b_0\ge0$. The set $A_i$ is where $\varphi_i$ is the largest of the $\varphi_j$, ties going to the smallest index. (The remaining field energy $R(X)\ge0$ in (S27) is dropped.)
* **(P2)** Lemma S2(iv), which includes equation (S1): $U\le\frac9{10}I-J_E+\frac38{\rm Var}_{f_0}(Z)$, where $J_E=\frac32\int_0^1(f_0+f_0^2)u^{2/3}\Lambda(u)\,du$ and ${\rm Var}_{f_0}(Z)=\int_0^1f_0\|Z(u)-\int f_0Z\|_2^2du$ for the scaled fields $Z(u)$.
* **(P3)** Lemma S2(iii) and Lemma S4, for $0<u<N$: $B(u)\le Iu^{2/3}$, $H(u)\le B(u)$, $B'(u)=\frac23\int q\bar h\sigma^2d\nu$, $B''(u)=-\frac29\int q^4d\nu$, $\partial_uZ=\frac23\nabla q$.
* **(P4)** Theorem S17: for fixed $N$, if $D\le V_{ee}+aI$ holds for every law with finite $V_{ee}$ and a strictly positive Schwartz marginal density, then it holds for every Borel probability measure on $(\mathbb R^3)^N$ with marginal density in $L^1\cap L^{4/3}$.

These four labels stand for cited theorems. They are not conditions that a configuration might fail to satisfy.

**Reduction of the class of laws.** If $V_{ee}=\infty$ then (1.1) is trivial, since $D<\infty$ by interpolation and the Hardy-Littlewood-Sobolev inequality. If $V_{ee}<\infty$, coincidences have probability zero. By (P4) we may assume that $h$ is a strictly positive Schwartz function. We may also assume $N\ge2$, so that (P3) holds on all of $(0,1]$. For $N=1$ with density $\rho$, take two independent copies, the second translated by $a$. The pair repulsion equals the cross term of the Hartree energy, so $D-V_{ee}=2D[\rho]$ for the two-particle law, while its $I$ tends to $2I[\rho]$ as $|a|\to\infty$, by approximation of $\rho$ in $L^{4/3}$ with compactly supported functions. The case $N=2$ therefore gives the case $N=1$.

## 3. Plan

Put $R=\frac9{10}I-U$. By (P1) it is enough to show

$$R+\langle L\rangle\ge\delta I.\tag{3.1}$$

Give particle $X_i$ the length $s_i=h(X_i)^{-1/3}$ and the weight $w_i=1/s_i$. The definition of the marginal gives, for $G\ge0$,

$$
\Big\langle\sum_iw_iG(X_i)\Big\rangle=\int h^{4/3}G\,d\nu,\qquad\Big\langle\sum_iw_i\Big\rangle=I.\tag{3.2}
$$

Let $z_x(u)=h(x+su)/h(x)$ with $s=h(x)^{-1/3}$ be the density seen from $x$ in its own units. Always $v=|u|$, $\psi_+=(z-1)_+$, $\psi_-=(1-z)_+$. The steps are:

1. $R\ge\int h^{4/3}(x)[J(z_x)+\mathcal K(z_x)]\,d\nu(x)$ (Sections 4 and 5);
2. $\langle\sum_iw_i(C_i-1)\rangle\le0$ for a cell functional $C_i$ (Section 6);
3. a lower bound for the part $L_i$ of $L$ belonging to $X_i$ (Section 7);
4. $J+\mathcal K+s_iL_i+\mu(C_i-1)\ge\delta$ for each particle, with $\mu=1/25000$ (Sections 8 and 9).

Multiplying step 4 by $w_i$, summing, taking expectations and using (3.2) gives (3.1).

## 4. The two-scale variance lemma

Let $\omega(a)=\frac12(1-a^4)$ and $\tau=6034/10000=3017/5000$.

**Lemma 1.** $R\ge\frac94\int_0^\tau\omega(a)\Lambda(a^3)\,da$.

*Proof.* Since $f_0+f_0^2=\frac14(u^{-4/3}-1)$, the substitution $u=a^3$ gives $J_E=\frac94\int_0^1\omega(a)\Lambda(a^3)da$. With $\hat Z=\frac32Z$, (P2) reads $R\ge\frac94\int_0^1\omega\Lambda(a^3)da-\frac16{\rm Var}_{f_0}(\hat Z)$. So it is enough to show

$$
\tfrac16{\rm Var}_{f_0}(\hat Z)\ \le\ \tfrac94\int_\tau^1\omega(a)\Lambda(a^3)\,da.\tag{4.1}
$$

*(a) Right side.* Let $A_0=\int q^4d\nu$, $A_1=\int q^4\kappa\sigma^2d\nu$ and $X=A_0-2A_1+B/u^2$. By (P3), $A_1=\frac32B'/u$ and $\int q^4\kappa^2\sigma^2d\nu=H/u^2\le B/u^2$. Hence $X\ge\int q^4d\,d\nu$ with $d=b^2+\sigma^2(1-\kappa)^2$. Differentiation gives $(u^2\Lambda')'=\frac29u^{4/3}X$. As $B$ is concave with $0\le B\le Iu^{2/3}$, we have $0\le uB'\le B$, and $u^2\Lambda'=\frac23u^{1/3}B-u^{4/3}B'\to0$ as $u\to0$. Integrating twice and dropping $\Lambda(0+)\ge0$ gives $\Lambda(u)\ge\frac29\int_0^us^{4/3}(\frac1s-\frac1u)X(s)ds$. The right side of (4.1) is therefore at least $\int_0^1VX\,ds$ with
$$V(s)=\tfrac14s^{1/3}\int_{\max(\tau,s^{1/3})}^1(1-a^4)(1-s/a^3)\,da.$$

*(b) Left side.* We have $\partial_u\hat Z=\nabla q$ and $|\nabla q|=q^2b$. Write the variance as half the mean squared difference of two independent draws from $f_0$. A first draw lies below $s$ and a second above $t$ with probability $F(s)g(t)$. So the left side of (4.1) is at most
$$\tfrac13\iint_{0<s<t<1}F(s)g(t)\int q_s^2b_sq_t^2b_t\,d\nu\,ds\,dt.$$
Divide $[0,1]$ into 48 equal bins. For $s<t$ let $i=\lfloor48s^{1/3}\rfloor$, $j=\lfloor48t^{1/3}\rfloor$, and let $(\varepsilon,\lambda)(s,t)$ be entry $(i,j-i)$ of `variance.table`, divided by $10^7$. Put $e=b^2/\kappa+\sigma^2(1-\kappa)^2(2+1/\kappa)$. In (d) we show, for each pair in the table,

$$
b\eta-\varepsilon\eta^2\ \le\ (1-\varepsilon)d+\lambda e\qquad(0\le b\le1,\ 0\le\eta\le1,\ \kappa>0).\tag{4.2}
$$

Use it at level $s$ with $\eta=(q_t/q_s)^2b_t\le1$, and note $q_s^4\eta^2=q_t^4b_t^2\le q_t^4d_t$. Expanding, $e=\frac1\kappa-3\kappa\sigma^2+2\kappa^2\sigma^2$, so $\int q^4e\,d\nu\le E:=\int q^4\kappa^{-1}d\nu-3A_1+2B/u^2$. The left side of (4.1) is thus at most $\frac16\int_0^1(KX+LE)ds$, where in this section only
$$K(s)=2F(s)\int_s^1(1-\varepsilon(s,t))g(t)dt+2g(s)\int_0^s\varepsilon(t,s)F(t)dt,\qquad L(s)=2F(s)\int_s^1\lambda(s,t)g(t)dt.$$

*(c) Comparison.* From $\partial_ur_u=r_u/(3u\kappa)$ we get $uA_0'=-\frac43\int q^4\kappa^{-1}d\nu$ (in integrated form, by Tonelli), and (P3) gives $uA_1'=-\frac13A_0-A_1$. Hence $\frac23X-uX'=\frac43E\ge0$. So $Y(u)=u^{-2/3}X(u)$ is nonnegative and nonincreasing, and $E=-\frac34u^{5/3}Y'$. Write $Y(s)=\int_{[s,1]}dm$ with the positive measure $dm=-Y'dt+Y(1)\delta_1$. By Tonelli, $6\int VX\ge\int(KX+LE)$ follows if, for every $z\in(0,1]$ (with $t=z^3$),

$$
P(z)=\frac14\int_\tau^1(1-a^4)\,m^6\Big(3-\frac{2m^3}{a^3}\Big)da-3\int_0^zK(x^3)x^4dx-\frac34z^5L(z^3)\ \ge\ 0,\qquad m=\min(a,z).\tag{4.3}
$$

The atom at $t=1$ is included because $L(1)=0$. Jumps of the weights cause no boundary terms, since only the integral of $3x^4K(x^3)$ is carried across knots. The term with $L$ may jump, and $P$ is tested on each closed bin with the one-sided values of that bin.

On each bin $P$ is a polynomial, by $\int_0^sF=\frac98s^{4/3}-\frac14s^2$ and $\int_0^sg=s-\int_0^sF$. The bin that contains $\tau$ is split there, because the first term of (4.3) changes form at $z=\tau$. This gives 49 pieces. On the first bin the factor $z^6$ is divided out exactly. The programs prove that all 49 polynomials are positive on their closed intervals.

*(d) Pointwise inequality (4.2).* For $b\ge2\varepsilon$ the left side is largest at $\eta=1$. For $b\le2\varepsilon$ its maximum is $b^2/(4\varepsilon)$, and the right side minus this is affine in $b^2$, nonnegative at $b=0$, and equal at $b=2\varepsilon$ to the case $\eta=1$. So $\eta=1$ is enough. Put $x=1/\kappa$. For $x\ge1$ the right side is at least its value at $x=1$. For $0<x\le1$, multiply right minus left by $x^2$. The result is quadratic in $b$ with Bernstein coefficients

$$
p(x),\quad p(x)-\tfrac12x^2,\quad\lambda x^3,\qquad p(x)=\varepsilon x^2+(1-\varepsilon+2\lambda+\lambda x)(1-x)^2.\tag{4.4}
$$

It is nonnegative on $0\le b\le1$ if $p\ge0$, $\lambda\ge0$ and, at each $x$, either $p-\frac12x^2\ge0$ or $(p-\frac12x^2)^2\le p\lambda x^3$. The programs prove this for all 957 distinct pairs in the table (1,176 entries). ∎

**Remark.** The value $\tau=0.6034$ belongs to this table. With $\tau=0.6040$ and the same table, $P(29/48)<0$, approximately $-5.8\cdot10^{-6}$. Both programs reject that change.

## 5. Pair part and spike part

**Lemma 2 (Li).** For $a>0$ let $f_t=\min(t^3h,1)$ and let ${\rm av}$ be the average over $B(y,at)$. Then
$$\tfrac94\Lambda(a^3)=\int_0^\infty\frac{dt}{t^5}\int\Big[{\rm av}(f_t^2)-({\rm av}f_t)^2+\Psi(\gamma,p)\Big]d\nu(y),$$
with $\gamma=1-{\rm av}f_t$, $p={\rm av}(t^3h-1)_+$ and $\Psi(\gamma,p)=\gamma^2-(\gamma-p)_+^2=\max_{0\le k\le p}(2k\gamma-k^2)$.

*Proof.* Let $\phi(x)=x^2-(x-1)_+^2$. Then $\int_0^\infty\phi(t^3h)t^{-5}dt=\frac94h^{4/3}$, so $\frac94I=\int t^{-5}\int{\rm av}\,\phi(t^3h)\,d\nu\,dt$. Replacing $t$ by $at$ in $B(a^3)$ and using $Q(y,at)=a^3{\rm av}(t^3h)$ gives $\frac94a^{-2}B(a^3)=\int t^{-5}\int\phi({\rm av}(t^3h))\,d\nu\,dt$. Finally $\phi(t^3h)=f_t^2+2(t^3h-1)_+$ and $\phi({\rm av}(t^3h))=(1-\gamma+p)^2-(p-\gamma)_+^2$. Subtract. ∎

By Lemma 1, $R\ge\int_0^\tau\omega(a)da\int t^{-5}dt\int[\ldots]d\nu$. The two parts of the bracket are bounded separately.

### 5.1 The pair budget

Put
$$B_*(t)=\int_0^t\tfrac35a^2\omega(a)\,da=\frac3{10}\Big(\frac{t^3}3-\frac{t^7}7\Big)=\frac{t^3}{10}-\frac{3t^7}{70}.$$

**Lemma 3.** Let $c(\rho,v_c)\ge0$ be finitely many weights with $\rho>0$, $v_c\ge0$. Assume that **for every radius $r$ occurring in the table**

$$
\sum_{\rho\le r}\sum_{v_c}c(\rho,v_c)\,\rho^2\ \le\ B_*\big(\min(\tau,\tfrac r2)\big).\tag{5.1}
$$

Put $w=\min(\rho,v_c)$ in each term. Then the part of $R$ with ${\rm av}(f_t^2)-({\rm av}f_t)^2$ is at least $\int h^{4/3}J(z_x)d\nu(x)$, where $J(z)=\int[T(v,z(u))+c_-(v)\psi_-(u)^2]d\nu(u)$ and
$$
T(v,z)=\frac2{3v}\sum_{v<\rho,\ vz^{1/3}\ge w}\frac{c}{\rho^2}\Big[\min\Big(z,\frac{\rho^3}{v^3}\Big)-1\Big]_+^2,\qquad c_-(v)=\frac2{3v}\sum_{v<w}\frac c{\rho^2}.
$$
For fixed $v$, $T(v,z)$ is nondecreasing in $z$.

*Proof.* For $f=f_t$ let $\Delta_f(r)$ be $\int(f(x)-f(x+re))^2d\nu(x)$ averaged over unit vectors $e$. By Plancherel it is an integral of $2|\hat f(k)|^2(1-\frac{\sin kr}{kr})$. The function $(x-\sin x)/x^3$ is nonincreasing, because $3\sin x\le x(2+\cos x)$ for $x\ge0$. So $\Delta_f(r)/r^2$ is nonincreasing in $r$.

Let $\chi$ be the distance of two independent uniform points of the unit ball. Then $\chi\le2$ and $\chi^2$ has mean $\frac65$. The integral $\int[{\rm av}f^2-({\rm av}f)^2]d\nu(y)$ is the mean of $\frac12\Delta_f(at\chi)$, which is at least $\frac35a^2\rho^{-2}\Delta_f(\rho t)$ **for any $\rho\ge2a$**.

The measure available in $a$ is $\frac35a^2\omega(a)da=dB_*(a)$ on $[0,\tau]$. Order the terms by $\rho$ and give them consecutive intervals of this measure, starting at $a=0$, of sizes $c\rho^2$. All terms with radius $\le r$ are finished at the point $a$ where $B_*(a)$ equals the left side of (5.1). By (5.1) this $a$ is at most $\min(\tau,r/2)$, so each interval has $2a\le\rho$ and stays below $\tau$. Integration gives the lower bound $\sum c\int\Delta_{f_t}(\rho t)t^{-5}dt$. With $r=|x-x'|=\rho t$ this equals
$$\sum c\iint\frac{\rho^4}{3r^7}\big(f_t(x)-f_t(x')\big)^2\Big|_{t=r/\rho}d\nu(x)d\nu(x').$$

Take an unordered pair at distance $r$ with $z=h(x')/h(x)\ge1$, and put $v=rh(x)^{1/3}$, $v'=vz^{1/3}$. If $v'<w$ give both ordered terms to $x'$, otherwise give both to $x$. At $x$ the difference vanishes when $v\ge\rho$. Otherwise $f_t(x)=v^3/\rho^3$ and $f_t(x')=(v^3/\rho^3)\min(z,\rho^3/v^3)$, and $d\nu(x')=h(x)^{-1}d\nu(u)$ gives the term of $T$ with prefactor $h(x)^{4/3}$. At $x'$ with $v'<w\le\rho$ neither value is clipped, which gives $c_-(v')(1-1/z)^2$. ∎

**Why every prefix is needed.** (5.1) is necessary for this allocation: the terms with radius at most $r$ can only use $a\le r/2$. Because $B_*(\min(\tau,r/2))$ is constant or increasing in $r$ and the left side jumps only at table radii, the inclusive inequality at each table radius is equivalent to the condition at all $r$. Checking only the group $\rho<6/5$ and the total is not enough once $\tau>3/5$. For example, putting all weight at radius $1.20001<2\tau=1.2068$ passes that weaker test and violates (5.1).

**The certificate.** With integer shares $s_{mk}$ summing to 10,000, set $c(\rho_m,v_k)\rho_m^2=\frac{s_{mk}}{10000}B_*(\tau)$, so that $\frac{2c}{3\rho^2}=\frac23\cdot\frac{s_{mk}}{10000}\cdot\frac{B_*(\tau)}{\rho_m^4}$. There are 26 radii, 9 thresholds and 64 nonzero shares. The prefixes with $r<2\tau$ are:

| Radius $r$ | Shares used through $r$ | Capacity $\lfloor10^4B_*(r/2)/B_*(\tau)\rfloor$ |
|---|---:|---:|
| 27/25 = 1.08 | 1,067 | 7,322 |
| 1143/1000 = 1.143 | 1,597 | 8,596 |
| 120001/100000 = 1.20001 | 1,602 | 9,845 |

For the other 23 radii the capacity is 10,000 and the prefix is at most 10,000. All 26 are checked.

### 5.2 The spike part

**Lemma 4 (Li).** Let $Z_0=5$, $D_0=\frac72$. The part of $R$ with $\Psi$ is at least $\int h^{4/3}\mathcal K(z_x)d\nu(x)$, where
$$\mathcal K(z)=D_0^{-3}\int_{\theta^3\ge1/Z_0}\frac{d\theta}{\theta^8}\int_0^\tau\omega(a)da\int_{|y|\le D_0\theta}\Psi(\gamma,p)\,d\nu(y),$$
with $\gamma=1-{\rm av}\min(\theta^3z,1)$, $p={\rm av}(\theta^3z-1)_+$ and averages over $B(y,a\theta)$.

*Proof.* Insert $1=(D_0t)^{-3}\int1_{|x-y|\le D_0t}d\nu(x)$, exchange $x$ and $y$, and put $t=\theta s(x)$, $y\to x+s(x)y$. Restricting $\theta$ keeps a lower bound because $\Psi\ge0$. ∎

By (3.2) and Lemmas 1 to 4, $R\ge\langle\sum_iw_i[J(z_i)+\mathcal K(z_i)]\rangle$ with $z_i=z_{X_i}$.

## 6. Packing

Let $2\beta_is_i$ be the distance from $X_i$ to the nearest other particle. Choose $\varrho(\beta)\in[0,\beta]$ and $r_i=\varrho(\beta_i)s_i$. Then $|X_i-X_j|\ge2\max(r_i,r_j)$. For $r_i>0$ let
$$D_i=\Big\{y:|y-X_i|<\sqrt{\tfrac32}\,r_i,\ \frac{|y-X_i|}{r_i}<\frac{|y-X_j|}{r_j}\text{ for all }j\ne i\text{ with }r_j>0\Big\}.$$

**Lemma 5 (Rogers, Li).** The sets $D_i$ are disjoint, contain $B(X_i,r_i)$, and $\nu(D_i)\ge r_i^3/\varkappa$ with
$$\varkappa=6\sqrt2\Big(\frac\pi3-\arctan\sqrt2\Big)=0.77963557004425293782545\ldots\ <\ \kappa_{\rm cert}=\frac{7796356}{10^7}.\tag{6.1}$$

*Proof.* Disjointness is clear and $2\max(r_i,r_j)-r_i\ge r_j$ gives the inner ball. Let $X_i=0$, $r_i=1$. For another particle $X_j=d\,e$ with $|e|=1$, $r_j=a$, put $H=\frac d{1+a}$ if $a\le1$ and $H=\frac{d^2-\frac32(a^2-1)}{2d}$ if $a>1$.

(i) $H\ge1$. For $a\le1$ this is $d\ge2$. For $a>1$, $H$ increases in $d\ge2a$ and equals $\frac{5a^2+3}{8a}\ge1$ at $d=2a$.

(ii) If $|y|<\sqrt{3/2}$ and $y\cdot e<H$ then $a|y|<|y-X_j|$. For $a\le1$ and $|y|<H$ this is the triangle inequality, as $d-H=aH$. For $a\le1$ and $|y|\ge H$, $|y-X_j|^2-a^2|y|^2>(1-a^2)H^2+d^2-2dH=0$. For $a>1$, the left side is $>d^2-2dH-\frac32(a^2-1)=0$.

(iii) If $y$ lies on $m\le3$ of the planes $y\cdot e_j=H_j$ then $|y|^2\ge2m/(m+1)$. On such a plane $|y-X_j|^2=|y|^2+\Delta_j$ with $\Delta_j=(a_j^2-1)H_j^2$ for $a_j\le1$ and $\frac32(a_j^2-1)$ for $a_j>1$. Take these $m$ particles and the origin ($a_0=1$), $n=m+1\le4$ points. Since $|x_j-x_k|^2\ge4\max(a_j,a_k)^2=2a_j^2+2a_k^2+2|a_j^2-a_k^2|$,
$$n|y|^2+\sum_j\Delta_j\ge\frac1n\sum_{j<k}|x_j-x_k|^2\ge\frac{2(n-1)}n\sum_ja_j^2+\frac2n\sum_{j\ne0}|a_j^2-1|.$$
The right side is $2(n-1)$ plus $\frac{2(n-2)}n(a_j^2-1)$ for each $a_j<1$ and $2(a_j^2-1)$ for each $a_j>1$. Each of these is at least $\Delta_j$, because $n\le4$ and $H_j\ge1$.

(iv) Let $0<\lambda<1$. Let $\mathcal P$ be the polytope $\{y\cdot e_j\le H_j,\ y\cdot e_k'\le\sqrt{3/2}\}$ with enough extra unit vectors $e_k'$ that $\mathcal P\subset B(0,\sqrt{3/2}/\lambda)$. By (ii) the interior of $\lambda\mathcal P$ lies in $D_i$. By (iii) every point of a face of codimension $m$ has $|y|^2\ge2m/(m+1)$. Cut $\mathcal P$ into simplices with vertices $0,p_1,p_2,p_3$, where $p_m$ is the point nearest $0$ in the $m$-th member of a flag face, edge, vertex. Then $p_m\cdot p_k\ge|p_m|^2\ge2m/(m+1)$ for $k\ge m$, so for $0\le w\le t\le1$
$$|p_1+t(p_2-p_1)+w(p_3-p_2)|^2\ge F(t,w)^2:=1+\tfrac13t^2+\tfrac16w^2.\tag{6.2}$$
The unit ball covers at most the fraction $2\int_0^1\int_0^tF^{-3}dw\,dt=12\int_1^{\sqrt{3/2}}\frac{dx}{1+2x^2}=\varkappa$ of each simplex. As $\mathcal P$ contains the unit ball, $\nu(\mathcal P)\ge1/\varkappa$, so $\nu(D_i)\ge\lambda^3/\varkappa$. Let $\lambda\to1$. ∎

*The constant.* $\arctan\sqrt2=\frac\pi4+\arctan(3-2\sqrt2)$ gives $\varkappa=6\sqrt2(\frac\pi{12}-\arctan(3-2\sqrt2))$. V1 bounds this from above with integer brackets for $\pi$ (Machin), $\sqrt2$ and the alternating arctangent series. V2 evaluates (6.1) in Arb.

Let $C_i=\int z_i^{4/3}d\nu$ over $(D_i-X_i)/s_i$, and $C_i=0$ if $r_i=0$. Then $w_iC_i=\int_{D_i}h^{4/3}d\nu$, the cells are disjoint, and (3.2) gives $\langle\sum_iw_i(C_i-1)\rangle\le0$.

### 6.1 Radial weights and the monotonicity condition

Fix a row with $\varrho>0$ and weights $0\le m_{\rm out}\le m_{\rm in}\le1$. Let $M(v)=m_{\rm in}$ for $v\le r_{\rm cut}=\frac{27}{25}$ and $M(v)=m_{\rm out}$ beyond. Put $d=m_{\rm in}-m_{\rm out}$, and let $r_s=\frac{1224744872}{10^9}$, for which $r_s>0$ and $2r_s^2>3$. The enlarged cell lies in $v\le r_s\varrho$. All rows satisfy $r_s\varrho\le2$.

If $d=0$ or $r_s\varrho\le r_{\rm cut}$ the weight is constant on the cell. Set $B_c=m_{\rm in}/\kappa_{\rm cert}$. Otherwise the row is called *active*. Choose a level $1\le T_0\le r_{\rm cut}/\varrho$, a number $H_{\rm hi}\ge H(T_0)$ with
$$H(T)=2\int_0^1\int_0^t\Big(1-\frac{T^3}{F(t,w)^3}\Big)_+dw\,dt\in[0,1],\qquad B_c=\frac{m_{\rm in}-d\,H_{\rm hi}}{\kappa_{\rm cert}}.$$

**Lemma 6.** Suppose, on every active row,
$$
\boxed{\,B_c\ \ge\ (m_{\rm in}-m_{\rm out})\,T_0^3\,}\tag{6.3}
$$
Then $\int_{(D_i-X_i)/s_i}M(v)d\nu\ge\varrho^3B_c$.

*Proof.* For constant weight this is Lemma 5. Otherwise use distances in units of $r_i$. The weight is at least $m_{\rm in}-d\,1_{|y|>T_0}$. Take a simplex of $\mathcal P$ and let $R\ge F(t,w)\ge1$ be the length of its boundary vector at $(t,w)$. In the coordinates $s[p_1+t(p_2-p_1)+w(p_3-p_2)]$ the volume has density $3s^2ds$ in $s\in[0,1]$ times the uniform density $2$ on $0\le w\le t\le1$. So the weighted volume of the simplex minus $B_c$ times its part in the unit ball is at least its volume times the average of
$$\Theta(R)=m_{\rm in}-d\Big(1-\frac{T_0^3}{R^3}\Big)_+-\frac{B_c}{R^3}.$$
For $R\le T_0$ this is nondecreasing since $B_c\ge0$. For $R\ge T_0$ it is $m_{\rm out}-(B_c-dT_0^3)/R^3$, which is nondecreasing exactly when (6.3) holds. This hypothesis is separate from the monotonicity of the integrand of $H$. Hence the average of $\Theta(R)$ is at least that of $\Theta(F)$, which is at least $m_{\rm in}-dH_{\rm hi}-B_c\varkappa\ge0$. Sum over simplices. $\mathcal P$ contains the unit ball, and shrinking by $\lambda<1$ does not decrease the weight at corresponding points. So the cell has weighted volume at least $\lambda^3B_c$, and $\lambda\to1$. ∎

There are 140 active rows. (6.3) is checked on each. V1 uses $T_0=\lfloor1000\,r_{\rm cut}/\varrho\rfloor/1000$ and bounds $H$ by the upper right corners of a $256\times256$ triangular grid, which is valid because the integrand increases in $t$ and $w$. V2 uses $T_0=r_{\rm cut}/\varrho$ itself. It integrates over $w$ in closed form and uses right endpoints in $t$. The smallest value of $B_c-dT_0^3$ is above $0.815$ in both, on row 15.

The cell contains $B(0,\varrho)$ and lies in $v<r_s\varrho$. On the shell use $z^{4/3}\ge M-(M-z^{4/3})_+$ and integrate the loss over the full shell. Since $\varrho\le r_{\rm cut}$, the weighted mass of the inner ball is $m_{\rm in}\varrho^3$. Therefore
$$
C_i-1\ge\varrho^3-1+\varrho^3(B_c-m_{\rm in})+\int_{v<\varrho}(z^{4/3}-1)d\nu-\int_{\varrho<v<r_s\varrho}(M(v)-z^{4/3})_+d\nu.\tag{6.4}
$$
For $\varrho=0$ there is no cell and $C_i-1=-1$.

## 7. Overlap energy along rays

Drop the term with $b_0\ge0$ in $L$ and put $L_i=\frac16\int_{A_i^c}|\nabla\varphi_i|^2d\nu$. Let $e$ point from $X_i$ to a nearest particle, $\beta_i<\beta'<1$, $u=(y-X_i)/s_i$. If $u\cdot e\ge\beta'$, then $y$ is strictly closer to the neighbour. So either $y\notin A_i$ or $\varphi_i(y)=0$, and the gradient vanishes almost everywhere on the zero set. With $\varphi(u)=g(\int_{B(u,|u|)}z\,d\nu)/|u|$ this gives $s_iL_i\ge\frac16\int_{u\cdot e\ge\beta'}|\nabla\varphi|^2d\nu$. Along a ray $u=r\omega$ with $\xi=\omega\cdot e$, $\hat r\ge\beta'/\xi$, $\hat r<1$, Cauchy-Schwarz gives
$$
s_iL_i\ge\int\frac{d\omega}{4\pi}E_\omega,\qquad E_\omega=\frac12\int_{\hat r}^1(\partial_r\varphi)^2r^2dr\ge\frac{\hat r}{2(1-\hat r)}\big(\varphi(\hat r\omega)-\varphi(\omega)\big)_+^2.\tag{7.1}
$$

**Lemma 7.** Let $b_1=B(\hat r\omega,\hat r)\subset b_2=B(\omega,1)$, $N_0=1-\hat r^3$, $0<\epsilon<N_0$, $\phi=g(\hat r^3+\epsilon)/\hat r$, $S=f_0(\hat r^3+\epsilon)/\hat r$, $0\le\lambda\le1$, $\alpha=\lambda\frac{\hat r}{1-\hat r}\phi$. Then
$$E_\omega\ge\alpha\Big[\tfrac12\phi+S\epsilon-S\int_{b_1}\psi_+d\nu-\frac{g(\hat r^3)}{N_0}\int_{b_2\setminus b_1}\psi_-^2d\nu\Big].\tag{7.2}$$

*Proof.* Let $p=\int_{b_1}(z-1)d\nu$ and $c=\int_{b_2\setminus b_1}\psi_-d\nu\le N_0$. Then $\varphi(\hat r\omega)=g(\hat r^3+p)/\hat r$ and $\varphi(\omega)\le g(1+p-c)$. The difference $g(\hat r^3+p)/\hat r-g(1+p-c)$ is nonincreasing in $p$, because $f_0$ decreases and $\hat r^3+p\le1+p-c$. So $\varphi(\hat r\omega)-\varphi(\omega)\ge g(\hat r^3+p_+)/\hat r-g(1-c)$. By convexity $g(\hat r^3+p_+)/\hat r\ge\phi-S(p_+-\epsilon)$. With $\zeta=(1-c)^{1/3}$, $g(1-c)/c^2=\frac12(2+\zeta)/(1+\zeta+\zeta^2)^2$ increases with $c$, so $g(1-c)\le g(\hat r^3)c^2/N_0^2\le g(\hat r^3)N_0^{-1}\int_{b_2\setminus b_1}\psi_-^2d\nu$. Finally $x_+^2\ge2\phi x-\phi^2$ and $p_+\le\int_{b_1}\psi_+d\nu$, and $E_\omega\ge0$ allows the factor $\lambda$. ∎

**Rings.** Take $\beta'=r^0<r^1<\ldots<r^n=r_{\max}<1$ equally spaced. Use $\hat r=r^k$ for rays with $\xi\in\Xi_k=[\beta'/r^k,\beta'/r^{k-1}]$ and drop rays with $\xi<\beta'/r_{\max}$. The boundaries are the exact rationals, without shifts. The trial excess is $\epsilon_k=(1-(r^k)^3)(1-y_0-y_1k/n)$, and $0<1-y_0-y_1k/n<1$ is checked on every ring. The measure $d\omega/4\pi$ is $d\xi/2$ times the uniform measure of the azimuth, and $u\in B(\hat r\omega,\hat r)$ if and only if $\cos\angle(\omega,u)>v/(2\hat r)$. Let ${\rm sh}_k(C,u)$ be the average over $\Xi_k$ of the fraction of azimuths with $\cos\angle(\omega,u)>C$. Then
$$s_iL_i\ge E_0-\int K\psi_+d\nu-\int W\psi_-^2d\nu,\qquad E_0=\sum_k\alpha_k\big(\tfrac12\phi_k+S_k\epsilon_k\big),\tag{7.3}$$
$$K=\sum_k\alpha_kS_k\,{\rm sh}_k\Big(\frac v{2r^k}\Big),\quad W=\sum_k\frac{\alpha_kg((r^k)^3)}{1-(r^k)^3}\Big[{\rm sh}_k\Big(\frac v2\Big)-{\rm sh}_k\Big(\frac v{2r^k}\Big)\Big],\quad\alpha_k=\tfrac12|\Xi_k|\lambda\frac{r^k}{1-r^k}\phi_k.\tag{7.4}$$
Here $K=0$ for $v\ge2r_{\max}$ and $W=0$ for $v\ge2$.

## 8. One particle, densities without spikes

**Rows.** The half distance $\beta\in[0,\infty)$ (with $\beta=\infty$ allowed) is divided into 248 rows. Row 0 is $\beta\ge\frac{1903}{2000}$, with $\varrho=\frac{1903}{2000}$, and uses only $s_iL_i\ge0$. Row $k\ge1$ is $r_p\le\beta<b_p$ with $\varrho=r_p$ and $\beta'=b_p$, so $\beta<\beta'$ is strict. Consecutive rows share the endpoint exactly, and the last row has $r_p=0$.

Insert (7.3) and (6.4). Put ${\rm pack}=\mu[\varrho^3-1+\varrho^3(B_c-m_{\rm in})]$, or $-\mu$ if $\varrho=0$. If $z\le Z_0=5$, drop $\mathcal K\ge0$. Then
$$
J+s_iL_i+\mu(C_i-1)\ \ge\ \Phi_{\rm row}:=E_0+{\rm pack}-\int\max(G_+,G_-)\,d\nu(u),\tag{8.1}
$$
where $G_+=\sup_{1\le z\le5}[K(z-1)-T(v,z)-\mu1_{v<\varrho}(z^{4/3}-1)]\ge0$ and $G_-\ge0$ bounds the loss at $z<1$. From $1-(1-\psi)^{4/3}\le\frac43\psi-\frac29\psi^2$, with $q=c_--W+\frac29\mu$ and
$$G_0(q)=\sup_{0\le\psi\le1}\big(\tfrac43\mu\psi-q\psi^2\big)=\begin{cases}\frac43\mu-q,&2q\le\frac43\mu,\\(\frac43\mu)^2/(4q),&2q\ge\frac43\mu,\end{cases}\tag{8.2}$$
one may take

* $G_-=G_0(q)$ for $v<\varrho$;
* $G_-=\max(\mu(M(v)-1)+G_0(q),\,W-c_-,\,0)$ for $\varrho<v<r_s\varrho$;
* $G_-=(W-c_-)_+$ for $v>r_s\varrho$.

### 8.1 Cells

Use cells $[v_1,v_2]\times[c_1,c_2]$ of $v\in[0,2]$ and $c=\cos\angle(u,e)\in[-1,1]$, with exact volume $(v_2^3-v_1^3)(c_2-c_1)/2$. The radial knots include $\varrho$, $r_s\varrho$, $r_{\rm cut}$, $2r_{\max}$ and all $\rho_m,v_c\le2$. So each cell lies in one zone. No loss remains for $v>2$. On a cell:

* $c_-$ is bounded below by the terms with $\min(\rho,v_c)\ge v_2$, evaluated at $v_2$.
* $T(v,z)$ is bounded below by the sum over $\rho\ge v_2$ of $\frac{2c}{3v_2\rho^2}1_{\{z\ge(w/v_1)^3\}}[\min(z,(\rho/v_2)^3)-1]_+^2$. The switch is delayed, and the coefficient and cap are reduced. If $w\le v_1$ (in particular $w=0$) the switch is $z=1$. If $v_1=0<w$ it never opens.
* $[1,5]$ is split at every cap and switch. On $[a,b]$ only switches with value $\le a$ are used. Inside the ball use $z^{4/3}\ge(4uz-u^4)/3$, valid for any real $u$, with $u$ near $a^{1/3}$. The loss then has the form $\mathcal Nx-Ax^2-D$ with $x=z-1$, and its exact maximum on $[a-1,b-1]$ is at an endpoint or equals $\mathcal N^2/(4A)-D$.

### 8.2 Azimuth shares

At $\xi=\omega\cdot e$ the fraction of azimuths with $\cos\angle(\omega,u)>C$ is $\arccos(t)/\pi$ with $t$ clipped to $[-1,1]$, where
$$t=\frac{C-\xi c}{\sqrt{(1-\xi^2)(1-c^2)}}.$$
The average over a ring is bounded by the extreme values over the rectangle $\Xi_k\times[c_1,c_2]=[\xi_0,\xi_1]\times[c_1,c_2]$. For $0\le C<1$ and $\xi>0$, $\partial_ct$ has the sign of $cC-\xi$ and $\partial_\xi t$ the sign of $\xi C-c$. So each side has at most one stationary point and it is a minimum along that side. The maximum of $t$ is at a corner. An interior stationary point would need $c C=\xi$ and $\xi C=c$, which is impossible. On the side $\xi=\xi_0$ a stationary point has $t$ decreasing in $\xi$, and similarly on $c=c_1$. So the minimum of $t$ lies on $\xi=\xi_1$ or $c=c_2$:

* if $\xi_1\le c_2$: at $(\xi_1,c_2)$ while $Cc_2\le\xi_1$, then at $c=\xi_1/C$ with $t^2=\frac{C^2-\xi_1^2}{1-\xi_1^2}$, then at $(\xi_1,c_1)$ once $Cc_1\ge\xi_1$;
* if $c_2<\xi_1$: the same with the roles of $\xi$ and $c$ exchanged.

For $C\ge1$ the share is zero. At $\xi=1$ or $c=\pm1$ the quotient is replaced by its limit from the interior. If that limit is not certain the bound that covers all cases is used. Upper shares use $v_1$ and lower shares use $v_2$. In $W$ the lower share for $\frac v{2r^k}$ is subtracted from the upper share for $\frac v2$. Shares are at most one, so $W\le\sum_k\alpha_kg((r^k)^3)/(1-(r^k)^3)$. Where this already gives $G_-=0$ outside the ball, $W$ is not computed.

### 8.3 Result

For all 248 rows, $\Phi_{\rm row}\ge\delta$. The least certified values of $\Phi_{\rm row}-\delta$ are in Section 11.

## 9. Spikes and the reserve of a row

Now let $z$ be arbitrary. Put $\bar z=\min(z,Z_0)$, $\zeta=(z-Z_0)_+$, $\widehat K(v)=\sup_{|u|=v}K(u)$, and
$$K^s(v)=\big[\widehat K(v)-\tfrac43\mu Z_0^{1/3}1_{v<\varrho}\big]_+ .$$
Upper bounds for $\widehat K$ and $K^s$ are enough throughout. Let
$$j_+=\int T(v,\bar z)d\nu,\qquad j_{\rm ex}=\int\big[T(v,\bar z)-\widehat K(v)(\bar z-1)_+\big]_+d\nu,\qquad0\le j_{\rm ex}\le j_+.$$

**Fixed allowances.** In each row the number ${\rm pack}$ is one fixed lower bound for the packing term and is the same in Sections 8 and 9. Fix a number
$$n\ \ge\ \delta-{\rm pack}+\int G_-^0\,d\nu,\qquad0\le b\le\Phi_{\rm row}-\delta,\tag{9.1}$$
where $G_-^0$ is the bound of Section 8 with $W=0$, taken cell by cell. The programs use the rounded-up value of the right side as $n$ and the certified margin of (8.1) as $b$. No lower bound for a physical deficit is claimed or needed.

If $\theta^3Z_0\ge1$, $\gamma$ in Lemma 4 is unchanged when $z$ is replaced by $\bar z$, and $p\ge a^{-3}\int_{B(y,a\theta)}\zeta d\nu$. Let $\mathcal S(\zeta d\nu)$ be the integral of Lemma 4 with this smaller $p$. For fixed $\bar z$ it extends to finite positive measures, is concave and nondecreasing, and vanishes at zero, by the same properties of $\Psi$ in $p$. With $M=\int K^s\zeta d\nu$ and $\Phi=J+\mathcal K+s_iL_i+\mu(C_i-1)$,
$$\Phi\ge\delta+b+j_{\rm ex}+\mathcal S(\zeta d\nu)-M,\tag{9.2}$$
$$\Phi\ge\delta-n+j_++\mathcal S(\zeta d\nu).\tag{9.3}$$
For (9.2): $T$ is nondecreasing in $z$ and $z^{4/3}-\bar z^{4/3}\ge\frac43Z_0^{1/3}\zeta$. At a point with $\bar z\ge1$ the contribution is at least $-G_+$ and at least $T-\widehat K(\bar z-1)$, and $G_+\ge0$, so the positive part of the latter may be added to $-G_+$. For (9.3): drop $s_iL_i\ge0$, keep $T$ where $\bar z\ge1$, and use $G_-^0$ where $\bar z<1$.

**Point mass test.** If $n\le0$, (9.3) gives $\Phi\ge\delta$. Let $n>0$. It is enough that for every $\bar z$ with $j_+<n$ and every $u_0$ with $K^s(|u_0|)>0$
$$\mathcal S(P\delta_{u_0})+j_{\rm ex}\ge n,\qquad P=\frac{n+b}{K^s(|u_0|)}.\tag{9.4}$$

*Proof.* If $j_+\ge n$ use (9.3). If $M=0$ use (9.2). If $M>0$, $\pi(du_0)=K^s\zeta d\nu/M$ is a probability measure and $\zeta d\nu$ dominates the mixture under $\pi$ of the masses $\frac M{n+b}P\delta_{u_0}$. Jensen's inequality for $\Psi$, monotonicity, concavity and (9.4) give $\mathcal S(\zeta d\nu)\ge\min(1,\frac M{n+b})(n-j_{\rm ex})$. For $M\ge n+b$ use (9.3) and $j_{\rm ex}\le j_+$. For $\vartheta=\frac M{n+b}<1$ use (9.2): $\vartheta(n-j_{\rm ex})-(M-b-j_{\rm ex})=(1-\vartheta)(b+j_{\rm ex})\ge0$. ∎

**Checking (9.4).** $P$ may be decreased, so one value based on the largest $K^s$ on an interval of $|u_0|$ is enough. Divide $(\theta,a)$ into cells $(\theta_1,\theta_2]\times(a_1,a_2]$ covering $[\theta_0,\frac{19}{20}]\times[\frac15,\tau]$, $\theta_0=\frac{584804}{10^6}$, $5\theta_0^3\ge1$. Use a cell only if $|u_0|/\theta_1+a_2\le D_0$. Then centres $y$ with $u_0\in B(y,a\theta)$ satisfy $|y|\le D_0\theta$. On each used cell choose a constant $0\le k\le\min(1,P/a_2^3)$ in $\Psi\ge2k\gamma-k^2$, and put
$$A=D_0^{-3}\int_{\theta_1}^{\theta_2}\frac{d\theta}{\theta^5}\int_{a_1}^{a_2}\omega a^3da,\qquad\mathcal B=D_0^{-3}\int_{\theta_1}^{\theta_2}\frac{d\theta}{\theta^8}\int_{a_1}^{a_2}\omega da.$$
Two unit balls at distance $x$ overlap in normalized volume $O(x)=(2-x)_+^2(4+x)/16$, which is convex and decreasing. With $d=|u-u_0|$ and
$$F_*(z,d)=\sum_{\rm cells}2k\mathcal B\min(\theta_2^3z,1)\,O\Big(\frac d{a_2\theta_2}\Big),\tag{9.5}$$
integration in $y$ gives $\mathcal S(P\delta_{u_0})\ge\sum k(2-k)A-\int F_*(\bar z,d)d\nu$. Add $s(j_+-n)\le0$ for a number $s>0$. Then (9.4) follows from
$$
\sum_{\rm cells}k(2-k)A\ \ge\ (1+s)\,n+\int\sup_{0\le z\le5}\Big(F_*(z,d)-sT(v,z)-\big[T(v,z)-\widehat K(v)(z-1)_+\big]_+\Big)d\nu(u).\tag{9.6}
$$

*The integral.* Use $d$ and $x=\cos\angle(u-u_0,u_0)$ with weight $3d^2dd\,dx/2$, up to $d=2\cdot\frac{19}{20}\tau$, beyond which $F_*=0$. For $r=|u_0|$, $v^2=r^2+d^2+2rdx$. Its maximum over a box is at a corner with the upper $x$. Its minimum at the lower $x$ lies on one of the two lower faces, where the other variable is projected onto its interval. This gives $\ell\le v\le h$. For $T$ use only terms with $v_c\le\ell$, $\rho\ge h$, evaluated at $v=h$ and the left end of the $z$ interval. For $F_*$ and $(z-1)_+$ use the right end. For $\widehat K$ use the maximum over all radial bins that meet $[\ell,h]$. The first $z$ interval is $[0,z_1]$. There both debits are zero and $F_*$ is increasing, so its value at $z_1$ bounds the whole interval, and it also makes every maximum nonnegative. After these replacements the integrand is a maximum of convex functions of $d$, so the chord between its endpoint values bounds it.

**Boxes.** Radii are grouped in 200 bins of width $\frac1{100}$ on $[0,2]$. A box is an interval of bins with a mesh, a number $s$ and multipliers $k$ (constant, rank one, or a full table), which the programs reduce to $\min(1,P/a_2^3)$ where necessary. In each row with $n>0$ every bin with positive $K^s$ must be covered by a box that satisfies (9.6). Row 0 has $n<0$ and needs none.

The certificate supplies **3,872 boxes**. On a box where $K^s$ is zero throughout, nothing has to be proved, and it is called vacuous. V1 finds **3,855 active** and 17 vacuous boxes. The counts of V2 are in Section 11. They differ slightly because the kernel bounds of V2 are tighter at the edge of the support of $K$.

## 10. Conclusion

Sections 8 and 9 give $J+\mathcal K+s_iL_i+\mu(C_i-1)\ge\delta$ for every particle. Multiply by $w_i$, sum and take expectations. By (3.2) and Sections 5 and 6, $R+\langle L\rangle\ge\delta I$, which is (3.1). By (P1), $D-V_{ee}\le(\frac9{10}-\delta)I$, and (P4) extends this to all laws in the definition. With (2.1) this is the first inequality of (1.2). The second is $(\frac9{10}-\delta)^3\cdot\frac{4\pi}3<(1.450787406802)^3$, checked with an upper bound for $\pi$. ∎

## 11. What the programs check

| Stage | Hypothesis | `verify_v1.py` (integers) | `verify_v2_arb.py` (fmpq and Arb) |
|---|---|---|---|
| 1 | (6.1), $2r_s^2>3$, $r_s>0$, $5\theta_0^3\ge1$ | integer series | Arb functions |
| 2 | (4.2) on 957 pairs, (4.3) on 49 pieces | integer Bernstein subdivision | exact Sturm sequences |
| 3 | (5.1) for all 26 prefixes | exact fractions | exact rationals |
| 4 | rows cover $[0,\infty)$, 20,744 rings valid, (6.3) on 140 active rows | $256$-grid for $H$ | closed inner integral for $H$ |
| 5 | $\Phi_{\rm row}\ge\delta$ on 248 rows | cosine table, integers in units $2^{-60}$ | Arb arccos, 80-bit balls |
| 6 | (9.6) on every active box, coverage of positive bins | integer distances and sums | rational squared distances, `arb_mat` |
| 7 | second inequality of (1.2) | cube in integers | Arb cube root |

Certified margins:

| Quantity | V1 | V2 |
|---|---|---|
| least $\Phi_{\rm row}-\delta$ | $2.948980\cdot10^{-10}$ (row 55) | $6.219658\cdot10^{-10}$ (row 32) |
| least slack in (9.6), active boxes | $1.84337498\cdot10^{-8}$ (row 114) | $1.87596700\cdot10^{-8}$ (row 114) |
| boxes supplied / active / vacuous | 3,872 / 3,855 / 17 | 3,872 / 3,847 / 25 |
| positive radial bins covered | 31,640 | 31,586 |

V2 also evaluates (9.6) on the boxes it finds vacuous. It holds on all 25, so the payment inequality is certified by V2 on all 3,872 supplied boxes, including the 3,855 that are active in V1. The extra 8 vacuous boxes are at the edge of the support of $K$, where V2 obtains an exact zero and the outward rounding of V1 leaves a tiny positive bound.

**Arithmetic.** V1 uses integers and exact fractions only. Each cell is enlarged so that its corners lie on a fixed grid, branch decisions are then exact integer comparisons, and quotients and roots are rounded in the safe direction. V2 uses exact rationals and Arb. Arb is ball arithmetic: midpoints are floating-point numbers and each ball carries a proved error radius. V2 is therefore a rigorous enclosure check, and the label "zero float" applies to V1 only. The search that produced the certificate used ordinary floating point. Nothing in the proof relies on it.

**Input.** Both programs reject duplicate keys, non-integer numbers, booleans in integer fields, wrong shapes, nonpositive mesh sizes and malformed entries in boxes that turn out to be vacuous. They use no `assert`, so running with `-O` does not remove a check.

**Independence.** The programs share no code and no helper names. They do implement the same formulas from Sections 4 to 9, so their agreement does not test those formulas. They were written with the same AI model.

## 12. Prior and competing results (checked 27 December 2026)

* The [catalogue page](https://teorth.github.io/optimizationproblems/constants/116a.html), at repository commit [`cf8f9a1`](https://github.com/teorth/optimizationproblems/tree/cf8f9a10cc317af6b0da7387edc5b7a068c6388b), lists as its smallest upper bound the starred proposal [Col2026-116a], with decrement $3.210\cdot10^{-6}$ and endpoint $1.450787584121$. Theorem 1 improves that decrement by $1.10\cdot10^{-7}$.
* **A stronger bound has been proposed elsewhere.** Pull request [#384105](https://github.com/lefttosolve2/open-math-agents/pull/384105) by remuonageru in `lefttosolve2/open-math-agents`, opened 27 December 2026, claims decrement $5\cdot10^{-6}$ and $C_{\rm LO}\le1.450784698655052594297066577142$. It uses a different geometric argument, and its verification combines exact arithmetic with binary64 calculations and stated error bounds. At the time of checking it was open and had no posted review. We have not verified it. If it is correct, it is stronger than Theorem 1.

We therefore do not claim the best known bound. The claim is an improvement of the entry listed in the catalogue on that date.

## 13. Use of AI

The certificate search, the programs and this text were produced with Claude Opus 5.6 (Anthropic) under the direction of Ricardo Pinho. GPT-6.3 Astra (OpenAI) audited the certificate and an earlier draft that relied on the proof text and verifiers of [Col2026-116a]. It found no numerical contradiction in the certificate, and it rejected the draft. Its objections were the missing analytic reduction, the incomplete prefix condition (5.1), the unchecked condition (6.3), an unreliable sign test in an auxiliary script, the lack of an independent second full verifier, and the missing disclosure of #384105. This version addresses each of them. It has not been audited again. No human expert has reviewed the proof.

## References

* [Pal2026] G. K. Pálsson, *The Lieb-Oxford constant lies below the ion-sphere value*, [arXiv:2612.12980v1](https://arxiv.org/abs/2612.12980v1) (2026).
* [YongLi2026] Yong Li, *A quantitative improvement of the ion-sphere gap in the three-dimensional Lieb-Oxford inequality*, [Hexagon 2612.02335v1](https://hexagonmath.org/2612.02335v1) (2026), CC BY 4.0. Source of the variance argument, Lemmas 2 and 4, the use of pairs, the cells $D_i$ and the ray estimate.
* [Kol2026] M. Kolli, *A Lean proof of Yong Li's Lieb-Oxford bound and a numerical refinement*, [Hexagon 2612.05146v1](https://hexagonmath.org/2612.05146v1) (2026), CC BY 4.0. Used for Lemma 5.
* [Det2026] detochenko, [PR #370591, commit 9aca1a6](https://github.com/detochenko/open-math-agents/tree/9aca1a6f768a38a8cf5f688d4d7c19039bb0692c/evidence/physics/lieb-oxford-inequality-optimal-constant/detochenko-1), Apache-2.0.
* [Gre2026] green87945, [PR #372624, commit 880c9aa](https://github.com/green87945/open-math-agents/tree/880c9aa6c62e07cb88138eccf700271354c9d710/evidence/physics/lieb-oxford-inequality-optimal-constant/green87945-1), Apache-2.0.
* [But2026] n8butcher-debug, [PR #373642, commit 98de381](https://github.com/n8butcher-debug/open-math-agents/blob/98de38176a04a00749b0748857b4717bfb1276fa/evidence/physics/lieb-oxford-inequality-optimal-constant/n8butcher-debug-1/README.md), Sections 1 to 9, Apache-2.0. Sections 2 to 9 here follow it closely.
* [Col2026-116a] T. Coleman, [certificate and verifiers at commit 575054f](https://github.com/c1theo/c116a-lieb-oxford-certificate/tree/575054f844bccadb941b575032cf583f938b2230) (2026).
* C. A. Rogers, *The packing of equal spheres*, Proc. London Math. Soc. 8 (1958), 609.
