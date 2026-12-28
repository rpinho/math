# Proof that $C_{106a} < 11063/100000 = 0.11063$

## 1. Statement, inputs and status

For a synchronizing automaton $\mathcal A=(Q,\Sigma,\delta)$ with $n$ states, let $\mathrm{rt}(\mathcal A)$ be the length of a shortest reset word. Let $R_n$ be the maximum of $\mathrm{rt}(\mathcal A)$ over all $n$-state synchronizing automata over arbitrary finite alphabets, and let $C_{106a}=\limsup_n R_n/n^3$.

**Theorem 1.** $C_{106a} < \theta := 11063/100000$.

Put $\delta := 1/9-\theta = 433/900000$. The previous best bound is $5541/50000=0.11082$ by Coleman [Col2026-106a], which improved $111/1000$ by Wang and Dong [WD2026].

**What is taken as given.** The structural results of [WD2026] listed in Section 2 are used as stated there. That paper is a preprint, and its proofs are not repeated or refereed here. Everything else is proved below, except for a finite list of rational inequalities, which are checked by computer from `cert.json` (Section 8).

**What comes from [Col2026-106a].** Several steps are due to Coleman and are proved again here so that the text can be read on its own: the factor $(1-c^2)^{-1}$ in Lemma 2, the trapezoid term in Lemma 4, the reduction from $\alpha<m/3$ to $\alpha=m/3$ in Lemma 5, the monotone square-root closure threshold in Lemma 6, the coefficient $j-2$ in Lemma 7, the initial area $\ell R+\ell^2/2$ in Lemma 8, and the linear correction inside $V(D)$ in Lemma 9. The new steps are the middle-set degree bound (Lemma 3), the decreasing clique intersections (Lemma 7), the block contraction (Lemma 8), the use of the fourth-merger cap inside the doubling rows together with its row reduction (Lemmas 9 and 10), and the coupled ceiling and repeated rank refresh (Lemmas 4(d) and 11).

**Status.** Candidate result. It has had no human referee. Section 10 describes the AI assistance.

Notation: $x_+=\max(x,0)$. All theorem numbers for [WD2026] refer to version 2 of arXiv:2612.32328.

## 2. Setup and inputs from Wang and Dong

Suppose for contradiction that $C_{106a}\ge\theta$. By [WD2026, Lemma 2.1] there is a sequence of strongly connected synchronizing automata with $n\to\infty$ and $\mathrm{rt}(\mathcal A_n)/n^3\to C_{106a}$. We pass to subsequences freely. Only countably many limits are extracted, so one diagonal subsequence serves for all of them.

**Graphs.** $E_j$ is the graph on $Q$ of pairs merged by a word of length at most $j$, and $G_j$ is its complement. Pairs in $E_j$ are called fast and pairs in $G_j$ slow. $\tau(S)$ is the least length of a word $w$ with $|Sw|<|S|$. Thus $\tau(S)>j$ exactly when $S$ is a clique of $G_j$.

**Profiles** [WD2026, Section 2].

* $d(t)$ is the limit of the largest defect $n-|Qw|$ over $|w|\le tn^2$, divided by $n$. It is nondecreasing, and the limit holds at its continuity points, also when the length is changed by $o(n^2)$.
* $c=d(0+)$, $m=1-c$, and $A=Qv$ is a stable image with $|v|=o(n^2)$ and $|A|=(m+o(1))n$.
* $H_t=E_{\lfloor tn^2\rfloor}[A]$, and $f(t)=\lim\Delta(H_t)/n$ at continuity points. There every vertex of $A$ has degree $(f(t)+o(1))n$ in $H_t$, uniformly [WD2026, Lemma 2.2].
* $\alpha$ is the least limiting rank density reachable by words of length $o(n^3)$, attained by a word $V$. We have $0<\alpha\le m$. A subcubic word image is a set $Y=Qz\subseteq A$ with $|z|=o(n^3)$.
* $\kappa_j$ is the threshold time after which a positive proportion of the $j$-tuples of $A$ are merged by single words [WD2026, Section 5]. A time is regular if it is a continuity point of $d$, $f$ and all the tuple profiles. All but countably many times are regular.

Put
$$
k=\frac{c^2}{2},\quad L=\kappa_3,\quad a_*=\frac{\alpha}{m},\quad \rho=(3a_*-1)_+,\quad g=\frac12-\alpha-c\Bigl(\alpha-\frac c2\Bigr),
$$
$$
J(s)=\frac12-s,\qquad P_c(s)=J(s)-c\Bigl(s-\frac c2\Bigr)_+,\qquad g_0(c)=\frac{1+5c^2}{6}.
$$
A direct computation gives $P_c(m/3)=g_0(c)$.

**Inputs.**

* **(I1) Gap integration** [WD2026, Lemma 2.3 and the paragraph on subcubic rank]. There are step functions $\varphi_n:(0,1]\to[0,1/2]$, starting at the image $QV$, with $\int_0^1\varphi_n=\mathrm{rt}(\mathcal A_n)/n^3+o(1)$. On $((n-i-1)/n,(n-i)/n]$ the value is the normalized cost of going from defect $i$ to defect $i+1$, and it is at most $\tau(X)/n^2$ for a minimizing image $X$ of size $n-i$. For each fixed $s>\alpha$ the values $\varphi_n(s)$ tend to $0$.
* **(I2) Pointwise bounds** [WD2026, Lemmas 5.1 and 5.2]. For fixed $s$, $\limsup\varphi_n(s)\le\kappa_j$ if $js>m$. For $0<s\le m/2$, $\limsup\varphi_n(s)\le G_c(s)\le P_c(s)$, where $G_c$ is their compression profile. Also $\kappa_2\le k$. At a regular time $u$ with $f(u)<m$ one has $2u\le c+f(u)-c(m-f(u)-c)_+$.
* **(I3) Mixing** [WD2026, Theorem 4.1 and Corollary 4.2]. Let $t$ be a continuity point of $f$ with $f=f(t)>0$, let $U,V\subseteq A$ with $|U|/n\to x$ and $|V|/n\to y$, and let $0\le p\le\min(x,y,f)$. Then $\liminf e(U,V)/n^2\ge p(x+y+f-m-p)$, where $e$ counts ordered incidences in $H_t$ and $U,V$ may overlap. Taking $U=V$ with $|U|/n\to mb$ gives $\liminf\Delta(H_t[U])/(mn)\ge P_1(b,f/m)$, where
$$
P_1(b,F)=\max_{0\le p\le\min(b,F)}\frac{p(2b+F-1-p)}{b}.
$$
* **(I4) Pruning** [WD2026, Proposition 5.3]. Let $Y=Qz\subseteq A$ with $|z|/n^2\to\ell$, and let $h>0$ be regular with $\ell+h<\kappa_{j+1}-\kappa_j$. For fixed $\epsilon>0$ one can prepend at most $(\kappa_j+\epsilon)n^2$ letters to $z$ so that the new image is contained in $Y$, keeps a prescribed $y\in Y$, and keeps only $o(n)$ of its $H_h$-neighbours. With $D_*=\sup_j(\kappa_{j+1}-\kappa_j)$: if $\alpha>m/2$ then $D_*=\kappa_2$. If $\alpha\le m/2$ and $|Y|/n\to b<2\alpha$ then $D_*\le\ell+G_c(\alpha)$.
* **(I5) Linear length** [WD2026, Section 6]. Let $b_*$ be the infimum over fixed $i$ of the limiting minimum rank densities within $in$ letters, so $m\le b_*\le1$. If some regular $t$ has $0<f(t)<m$ then $2\alpha\le b_*$. Moreover $\kappa_2\le(1-b_*)^2/2$ if $b_*<2m$, and $\kappa_2\le1/2-m$ if $b_*\ge2m$.
* **(I6) Kernel averaging** [WD2026, Theorem 7.2 and Corollary 7.3]. Let $m/3<\alpha\le m/2$, so that $\rho=(3\alpha-m)/m$, and put $w=2\rho\in(0,1]$. Let $h$ be regular, $U\subseteq A$, $d_U(x)=|N_{H_h}(x)\cap U|/n$, and let $Y$ be a subcubic word image with $|Y|/n\to y$. Pass to a subsequence on which the empirical distributions of $d_U$ on $A$ and on $Y$ converge weakly. At every common continuity level $t$, with $x=\lim|\{p\in A:d_U(p)\le t\}|/n$,
$$
\lim\frac1n|\{p\in Y:d_U(p)>t\}|\ \ge\ w\Bigl(\frac m2-x\Bigr)_++(1-w)\Bigl(\frac m3-x\Bigr)_+ .
$$
In addition $\liminf\Delta(H_h[Y])/n\ge\rho f(h)^2/m$.
* **(I7) Threshold recursion** [WD2026, Section 8]. If $c/2<\alpha\le m/2$ then $G_c(\alpha)\le g$ and $\kappa_{j+1}\le2\kappa_j+g$ for each fixed $j\ge1$. Hence $L\le2k+g$ and $\kappa_4\le2L+g$.
* **(I8) Clique number** [WD2026, Section 9]. Let $\omega(t)$ be the limiting clique number of $G_{\lfloor tn^2\rfloor}$ on all of $Q$, divided by $n$. Then $\omega(t)\le(1/2-t)_+$ for almost every $t>k$.
* **(I9) Cliques in a minimum image** [WD2026, proof of Lemma 9.1]. This is stated in Section 6, where it is used. It is the proof of that lemma, not its statement, that is needed.

The closure threshold of [WD2026, Corollary 3.2] is, for $0\le h\le b$,
$$
q(b,h)=\sqrt{bh}\ \ (h\le b/16),\qquad q(b,h)=2h+b/8\ \ (h\ge b/16).
$$
It is continuous and nondecreasing in $h$, and $\sqrt{bh}\le2h+b/8$ always.

## 3. Range reduction

The constants in the certificate are
$$
c_{\rm cut}=\frac{47}{10000},\qquad c_{\max}=\frac{22}{100},\qquad \alpha_{\rm lb}=\frac{33033}{100000}.
$$

**Lemma 1.** Under the assumption $C_{106a}\ge\theta$:

1. some regular $t$ has $0<f(t)<m$;
2. $\alpha_{\rm lb}<\alpha\le m/2$, so $0\le\rho\le1/2$;
3. $0\le c\le c_{\max}$;
4. $0\le L<1/4$.

*Proof.* (1) If not, (I2) gives $f(t)=m$ at every regular $t>k$. Then, for any set of positive density, applying $v$ either compresses it or leaves a set containing an edge of $H_t$. All costs are therefore at most $k$, and the total is at most $mk=(1-c)c^2/2\le2/27<\theta$.

(2) Suppose $\alpha>m/2$. By (I4), $\kappa_j\le(j-1)\kappa_2\le(j-1)k$.

If $c<1/20$, use $J$ on $[0,m/4]$ and $\kappa_4\le3k$ above. The total is at most $m/8-m^2/32+3k\le3/32+3/800<\theta$.

Let $c\ge1/20$. If $b_*\ge2m$, the part up to $m/2$ is at most $m(2-m)/8$ and the part above is at most $(m/2)(1/2-m)$. The sum is $m/2-5m^2/8\le1/10<\theta$. If $b_*<2m$, then (I5) bounds the part above $m/2$ by
$$
\Bigl(\alpha-\frac m2\Bigr)\kappa_2\le\frac{(b_*-m)(1-b_*)^2}{4}\le\frac{c^3}{27}.
$$
On $(m/3,m/2)$ the cost is at most $\kappa_3\le2\kappa_2\le c^2$, and below $m/3$ it integrates to at most $\int_0^{m/3}J=1/9-c(1+c)/18$. The total is at most $1/9+p(c)/54$ with $p(c)=c(-3+6c-7c^2)$. Since $p'(c)=-3(1-2c)^2-9c^2<0$, it is at most $1/9+p(1/20)/54=46913/432000<\theta$.

All cases contradict $C_{106a}\ge\theta$, so $\alpha\le m/2$. Then $\theta\le\int_0^\alpha J=\alpha(1-\alpha)/2$. This function increases on $[0,1/2]$ and its value at $\alpha_{\rm lb}$ is below $\theta$. Hence $\alpha>\alpha_{\rm lb}$.

(3) Integrating $P_c$ up to $m/2$ gives $\theta\le(1-c^2-c(1-2c)_+^2)/8$. For $c\le1/2$ we have $c^2+c(1-2c)^2=c-3c^2+4c^3$, with derivative $12(c-1/4)^2+1/4>0$. At $c_{\max}$ the bound equals $0.110326<\theta$, and for $c\ge1/2$ it is at most $3/32<\theta$.

(4) Since $\alpha>\alpha_{\rm lb}>c_{\max}/2\ge c/2$, (I7) applies and $g\le1/2-\alpha$. So $L\le c^2+1/2-\alpha_{\rm lb}\le c_{\max}^2+1/2-\alpha_{\rm lb}<1/4$. $\square$

At every continuity point of $d$ we also have $d(t)\le1-\alpha$, because words of length $O(n^2)$ are subcubic.

## 4. Rank loss

For $j\ge1$ put
$$
F_j=\frac{2(L-(j+2)k)_+}{1-c^2}.
$$

**Lemma 2 (degree lift).** If $j\ge1$, $L>(j+2)k$ and $h_i\uparrow L-jk$ through regular times, then $\liminf_i f(h_i)/m\ge F_j$. Moreover $F_j\le1/2$.

*Proof.* Since $L\le1/4$ and $k=c^2/2$,
$$
F_j\le\frac{(1/2-(j+2)c^2)_+}{1-c^2}\le\frac{(1/2-3c^2)_+}{1-c^2}\le\frac12 .
$$
If $f(h_i)=m$ the ratio is $1$. If $1-2c<f(h_i)<m$, the ratio exceeds
$$
\frac{1-2c}{1-c}\ge\frac{1-2c_{\max}}{1-c_{\max}}>\frac{1/2}{1-c_{\max}^2}\ge\frac{1/2}{1-c^2}\ge F_j .
$$
If $f(h_i)\le1-2c=m-c$, the last bound in (I2) reads $2h_i\le2c^2+(1+c)f(h_i)$. Dividing by $1-c^2=m(1+c)$ gives $f(h_i)/m\ge2(h_i-c^2)/(1-c^2)$, which tends to $2(L-jk-2k)/(1-c^2)=F_j$. $\square$

For $0\le b\le1$ and $0\le F\le1$ define
$$
P_2(b,F)=\max_{0\le p\le\min(b,F,1/2)}2p\Bigl(b+F-\frac12-p\Bigr).
$$

**Lemma 3 (middle-set degree bound).** Let $m/3<\alpha\le m/2$, let $h$ be a regular time, and put $F=f(h)/m$. Let $Y\subseteq A$ be a subcubic word image with $|Y|/n\to mb$, $b>0$. Then
$$
\liminf_{n\to\infty}\frac{\Delta(H_h[Y])}{mn}\ge P_2(b,F).
$$

*Proof.* If $F=0$ then $p=0$ is the only admissible value and the right side is $0$. Let $F>0$. Choose a subsequence along which $\Delta(H_h[Y])/n$ tends to its lower limit $D_Y$. Then choose a further subsequence along which the empirical distributions of $d_Y$ on $A$ and on $Y$ converge weakly. Let $W$ be the $\lfloor mn/2\rfloor$ points of $A$ with the smallest $d_Y$. We claim that
$$
\limsup\frac{e(W,Y)}{n^2}\le\frac{mD_Y}{2}.\tag{1}
$$
If $D_Y=1$ this is immediate, since degrees are at most $n$. Otherwise let $t\in(D_Y,1)$ be a common continuity level. Eventually no point of $Y$ has $d_Y>t$, so the left side of the inequality in (I6), with $U=Y$, is $0$. Since $w=2\rho>0$, this forces $x\ge m/2$, where $x$ is the limiting density of $\{p\in A:d_Y(p)\le t\}$. So all but $o(n)$ points of $W$ have $d_Y\le t$, and $\limsup e(W,Y)/n^2\le mt/2$. Letting $t\downarrow D_Y$ through common continuity levels gives (1). One fixed level $t>D_Y$ would give only $mt/2$, so this last limit is needed.

Let $0\le p\le\min(b,F,1/2)$. Then $mp\le\min(m/2,mb,f(h))$, so (I3) applies to $(W,Y)$ with parameter $mp$ and gives
$$
\frac{mD_Y}{2}\ge mp\Bigl(\frac m2+mb+mF-m-mp\Bigr)=m^2p\Bigl(b+F-\frac12-p\Bigr).
$$
Divide by $m^2/2$ and maximize over $p$. $\square$

The hypothesis that $Y$ is a word image is essential: (I6) does not hold for arbitrary subsets of $A$ of the same size.

**Closed form for $F\le1/2$.** Let $0\le F\le1/2$ and $0\le b\le1$. Then
$$
P_2(b,F)=
\begin{cases}
0,& b\le\frac12-F,\\
\frac12\bigl(b+F-\frac12\bigr)^2,&\frac12-F\le b\le\frac12+F,\\
2F\bigl(b-\frac12\bigr),& b\ge\frac12+F.
\end{cases}\tag{2}
$$
To see this, put $\beta=b+F-1/2$. The constraint is $p\le\min(b,F)$ because $F\le1/2$. If $\beta\le0$ the maximum is at $p=0$. If $\beta>0$ the free maximizer is $\beta/2$. It satisfies $\beta/2\le b$ because $F-1/2\le0\le b$, and it satisfies $\beta/2\le F$ exactly when $b\le1/2+F$. In that range the value is $\beta^2/2$. For $b\ge1/2+F$ the maximizer is $p=F\le b$ and the value is $2F(b-1/2)$. For $F>0$ the bound is $0$ at $b=1/2-F$ and positive for every larger $b$.

Formula (2) is false for large $F$. At $b=F=1$ the middle line would give $9/8$, while the maximum is $1$. It is used only for $F\le1/2$, which Lemma 2 guarantees at every step. The verifiers check $F\le1/2$ before each use.

**The iteration.** Define $B_0=1$ and
$$
B_j=B_{j-1}-\lambda(B_{j-1},F_j),\qquad
\lambda(b,F)=
\begin{cases}
P_1(b,F),&\text{(basic)}\\
\max\{P_1(b,F),P_2(b,F),\rho_-F^2\},&\text{(strong, only if }\rho>0).
\end{cases}
$$
Here $\rho_-$ is any lower bound for $\rho$ with $\rho_-\ge0$. It is $0$ in Section 7.2.

*Monotonicity.* For $0\le F\le1/2$ the map $b\mapsto b-\lambda(b,F)$ is nondecreasing on $(0,1]$, and it is nonincreasing in $F$. It is enough to treat each term, since a minimum of nondecreasing functions is nondecreasing. From (I3), $P_1$ equals $0$, $(b-\frac{1-F}2)^2/b$, $F(2b-1)/b$ on the ranges $b\le\frac{1-F}2$, $\frac{1-F}2\le b\le\frac{1+F}2$, $b\ge\frac{1+F}2$. The derivatives of $b-P_1$ are $1$, $(1-F)^2/(4b^2)$ and $1-F/b^2$. The last is nonnegative because $b^2\ge(1+F)^2/4\ge F$. By (2) the derivatives of $b-P_2$ are $1$, $\frac32-b-F\ge0$ and $1-2F\ge0$. The third term is constant in $b$. For fixed $b$, increasing $F$ enlarges the admissible set of $p$ and increases both objectives, so $\lambda$ is nondecreasing in $F$.

*Weakening to a band.* Let $c\in[c_-,c_+]$ and $L\ge L_a$, and put $k_+=c_+^2/2$. Then $F_j\ge F_j^-:=2(L_a-(j+2)k_+)_+/(1-c_-^2)$. By monotonicity the iteration $\overline B_j(L_a)$ with $F_j^-$ in place of $F_j$, rounded upwards at each step, satisfies $\overline B_j(L_a)\ge B_j$. It is nonincreasing in $L_a$. Leaving the bound unchanged at a step is also allowed.

**Lemma 4.** Let $\overline B_j=\overline B_j(L_a)$ be the basic iteration, or the strong one when $\rho>0$. For every fixed $i\ge0$:

* **(a)** for every $\epsilon>0$ there are, along a subsequence, words of length at most $(ik+\epsilon)n^2$ and rank at most $(m\overline B_i+\epsilon)n$. In particular $\overline B_i\ge a_*$.
* **(b)** if $\overline B_i<2a_*$ then $\kappa_4\le L+ik+g$.
* **(c)** let $\rho>0$ and $z=L_a-(i+3)k_+>0$. Then
$$
\rho\le\overline\rho_i(L_a):=\frac{\overline B_i(L_a)-1/3}{\Lambda_i(L_a)},\qquad
\Lambda_i(L_a)=\frac{4}{(1-c_-^2)^2}\Bigl(\frac{z^3}{3k_+}+\frac{z^2}{2}\Bigr),
$$
and $\rho L\le\overline\rho_i(L_a)L_a$ for every admissible $L\ge L_a$.
* **(d)** if $t>ik$ is a continuity point of $d$, then $d(t)\ge1-m\overline B_i\ge1-(1-c_-)\overline B_i$.

*Proof.* (a) Follow [WD2026, Section 8]. Start with $Y_0=A$. At step $j$ with $F_j>0$ choose a regular $h_j<L-jk$ and a point of maximum degree in $H_{h_j}[Y_{j-1}]$. Apply (I4) for the gap $\kappa_3-\kappa_2$ to keep that point and remove all but $o(n)$ of its neighbours. By induction the word defining $Y_{j-1}$ has length at most $((j-1)(k+\epsilon')+o(1))n^2$. Its limiting cost plus $h_j$ is below $L-k\le\kappa_3-\kappa_2$ when $(j-1)\epsilon'<L-jk-h_j$, so (I4) applies. Every $Y_j$ is a word image inside $Y_{j-1}\subseteq A$ of length $O(n^2)$, hence a subcubic word image, and Lemma 3 applies to it.

For fixed regular times $h_j$, pass to a subsequence on which all the finitely many image densities converge, say $|Y_j|/n\to my_j$. By (I3), Lemma 3 and (I6),
$$
y_j\le y_{j-1}-\lambda\bigl(y_{j-1},f(h_j)/m\bigr),
$$
where Lemma 3 and (I6) are used only if $\rho>0$. Here $f(h_j)/m$ may exceed $1/2$. Since $\lambda$ is nondecreasing in $F$ on $[0,1]$, it can be replaced by any smaller value. Now let $h_j\uparrow L-jk$ and $\epsilon'\downarrow0$, and take limits of the densities again. This second limit is separate from the first: the degree bounds hold at fixed regular times, and Lemma 2 and the continuity of $\lambda$ are applied only in the lift. The result is $y_j\le y_{j-1}-\lambda(y_{j-1},F_j)$, and monotonicity gives $y_i\le B_i\le\overline B_i$. A diagonal choice gives the words. Since they are subcubic, $my_i\ge\alpha$, that is, $y_i\ge a_*$.

(b) If $\overline B_i<2a_*$, the images in (a) have density below $2\alpha$ once the slacks are small. By (I4), $D_*\le ik+\epsilon+G_c(\alpha)\le ik+\epsilon+g$. Let $\epsilon\downarrow0$ and use $\kappa_4\le\kappa_3+D_*$.

(c) By (I6) every step $j>i$ loses at least $\rho F_j^2\ge\rho(F_j^-)^2$. Running the construction for enough further steps gives
$$
\overline B_i-a_*\ge y_i-a_*\ge\rho\sum_{j>i}(F_j^-)^2=\frac{4\rho}{(1-c_-^2)^2}\sum_{j\ge i+1}\upsilon(j),\qquad \upsilon(x)=(L_a-(x+2)k_+)_+^2 .
$$
The function $\upsilon$ is convex and vanishes for large $x$, so on each unit interval the trapezoid is at least the integral. Summing, $\sum_{j\ge i+1}\upsilon(j)\ge\int_{i+1}^\infty\upsilon+\frac12\upsilon(i+1)=z^3/(3k_+)+z^2/2$. The sum is finite because $k_+>0$, so the case $k=0$ needs no separate treatment. Finally $a_*=(1+\rho)/3>1/3$.

For the last claim, apply the bound with $L$ in place of $L_a$. The numerator is nonincreasing in $L$. With $u=(i+3)k_+\ge0$ and $L>u$, both $L/(L-u)^3$ and $L/(L-u)^2$ are nonincreasing, so $L/\Lambda_i(L)$ is nonincreasing. Hence $\rho L\le\overline\rho_i(L)L\le\overline\rho_i(L_a)L_a$.

(d) Choose $\epsilon<t-ik$ in (a). Along the resulting subsequence there are words of length at most $tn^2$ with defect at least $(1-m\overline B_i-\epsilon)n$. The normalized defect at the continuity point $t$ converges along the whole sequence, so $d(t)\ge1-m\overline B_i-\epsilon$. Let $\epsilon\downarrow0$. Different $i$ or $t$ may use different subsequences, because each conclusion concerns the already existing limit $d(t)$. $\square$

## 5. Savings below $1/9$

Since $\int_0^{1/3}J=1/9$, define
$$
A(c)=\frac{c(1+c)}{18}+\frac c2\Bigl(\frac13-\frac{5c}6\Bigr)^2,\qquad
S(c,H)=\frac{1-c}2\Bigl(\bigl(\tfrac14-H\bigr)_+^2-\bigl(\tfrac16-H\bigr)_+^2\Bigr).
$$
The function $S$ is nonincreasing in $c$ and in $H$, because $S(c,H)=(1-c)\int_{1/4}^{1/3}(\frac12-y-H)_+\,dy$. For $c\in[c_-,c_+]\subseteq[0,2/5]$,
$$
A(c)\ge A_{\rm lb}(c_-,c_+):=\frac{c_-(1+c_-)}{18}+\frac{c_-(2-5c_+)^2}{72}.
$$

**Which cap applies where.** By (I2) with $j=4$ the bound $\kappa_4$ applies only to ranks $s>m/4$. On $[0,m/4]$ only $P_c$ is used, here and in Section 6.

**Lemma 5 (static inequality).** Let $H\ge g_0(c)$.

1. If $\rho>0$ and $\kappa_4\le H$, then
$$
A(c)+S(c,H)\le\delta+E,\qquad E=\frac{(1-c)\rho}3\min\Bigl\{L,\frac{1+5c^2-(1-c^2)\rho}6\Bigr\}.
$$
This part does not need $H\ge g_0(c)$.
2. If $\rho=0$, put $u=m/3-\alpha\ge0$. Then $g=g_0(c)+(1+c)u$. If $\kappa_4\le H+(1+c)u$, then
$$
\frac{1+11c^2}{12}u\le\delta-A(c)-S(c,H).
$$
Without any fourth cap, $g_0(c)u\le\delta-A(c)$.

*Proof.* (1) By (I1), (I2) and bounded reverse Fatou, $\theta\le\int_0^{\alpha}\limsup\varphi_n$. On $[0,m/3]$ use $P_c$, and also $H$ on $(m/4,m/3]$. We have $\int_0^{m/3}P_c=1/9-A(c)$. With $s=my$ and $y\in[1/4,1/3]$, $P_c(my)=\frac12+\frac{c^2}2-(1-c^2)y\ge\frac12-y$, so the cap saves at least $S(c,H)$ more. On $(m/3,\alpha)$, an interval of length $(1-c)\rho/3$, the cost is at most $\kappa_3=L$, and also at most the linear function $P_c$, whose mean there is $(1+5c^2-(1-c^2)\rho)/6$.

(2) The formula for $g$ is direct. Compare the envelope on $[0,\alpha]$ with the envelope on $[0,m/3]$ in which the cap is $H$. Since $\alpha>\alpha_{\rm lb}>1/4\ge m/4$, the cap acts on $(m/4,\alpha]$, whose length is at most $m/12$. Raising it from $H$ to $H+(1+c)u$ costs at most $\frac{1-c}{12}(1+c)u=\frac{1-c^2}{12}u$. Removing $[\alpha,m/3]$ saves at least $u\min(P_c(m/3),H)=g_0(c)u$, because $P_c$ is decreasing and $H\ge g_0(c)$. The net saving is at least
$$
\Bigl(g_0(c)-\frac{1-c^2}{12}\Bigr)u=\frac{1+11c^2}{12}u .
$$
Without a cap there is no perturbation cost and the net saving is $g_0(c)u$. $\square$

In this proof the removed interval is measured with the true value $g_0(c)$. In a band, the cap $H$ contains the larger number $g_0(c_+)$. These are different quantities: $H\ge g_0(c_+)\ge g_0(c)$ is the inequality that is needed, and $g_0(c_+)$ must not be used as a lower bound for $P_c(m/3)$.

**Caps in a band.** Let $c\in[c_-,c_+]$ and $L\in[L_a,L_b]$. For $\rho>0$, $g=g_0(c)-(1-c^2)\rho/3\le g_0(c_+)-\sigma\rho$ with $\sigma=(1-c_+^2)/3$. For $\rho=0$, $g=g_0(c)+(1+c)u\le g_0(c_+)+(1+c)u$. By (I7) and Lemma 4(b), $\kappa_4\le H$ (plus $(1+c)u$ if $\rho=0$) holds with
$$
H=2L_b+g_0(c_+),\qquad\text{or}\qquad H=L_b+n_Hk_++g_0(c_+)\ \text{ if }\ \overline B_{n_H}(L_a)<2\alpha_{\rm lb}.\tag{3}
$$
The second is allowed because $2\alpha_{\rm lb}<2\alpha\le2a_*$. The basic iteration is used in it, so that it covers both signs of $\rho$. If $H\ge1/4$ the cap is dropped.

## 6. Doubling the word length

Fix $\ell>0$ such that $\ell$ and $2\ell$ are continuity points of $d$. Put $D=d(\ell)$, $b=1-D$, $e=d(2\ell)-D$, and $r(t)=(\omega(t)-b/2)_+$. The function $r$ is nonincreasing.

**Lemma 6 (one time for the whole row).** Let $0<a<a'<1$, $0<\eta<1-a'$, $D\in[a,a']$ and $d(2\ell)\le a'$. Put $q_a=q(1-a,a'-a+\eta)$ and suppose $q_a<1-a$. Then $e+\eta<b$, $D+q(b,e+\eta)\le a+q_a$ and $q(b,e+\eta)<b$.

*Proof.* We have $e\le a'-D$, so $e+\eta\le a'+\eta-D<1-D=b$. Since $q$ is nondecreasing in its second argument, $D+q(b,e+\eta)\le\Psi(D):=D+q(1-D,a'+\eta-D)$. On the square-root branch,
$$
\Psi'(D)=1-\frac{(1-D)+(a'+\eta-D)}{2\sqrt{(1-D)(a'+\eta-D)}}<0
$$
by the strict inequality of the means, since $a'+\eta<1$. On the linear branch $\Psi'(D)=-9/8$. The branches agree where they meet, so $\Psi(D)\le\Psi(a)=a+q_a$. Finally $q(b,e+\eta)\le a+q_a-D<1-D$. $\square$

**Input (I9).** Suppose $0<\eta<b$, $e+\eta\le b$, $q(b,e+\eta)<b$ and
$$
T\ge\frac{(D+q(b,e+\eta))^2}2+2\ell.\tag{4}
$$
Let $X$ be an image of minimum rank within $\lfloor\ell n^2\rfloor$ letters, so $|X|/n\to b$. Let $t>T-\ell$ be such that $t$ and $t+\ell$ are continuity points of $\omega$, and let $r(t+\ell)>0$. The proof of [WD2026, Lemma 9.1] shows, with fast and slow taken at length $\lfloor tn^2\rfloor$:

* every point of $X$ has at least $(\eta-o(1))n$ fast neighbours in $X$, uniformly;
* there is a number $s_n$ with $s_n/n\to\omega(t+\ell)$ such that every $p\in X$ lies in a slow clique $K_p\subseteq X$ with $|K_p|=s_n$.

(In that proof one takes a maximum clique at length $\lfloor(t+\ell)n^2\rfloor+n$. The extra $n$ letters pay for routing a point of the clique to a preimage of $p$.)

For $0<\eta<b$ let $\psi_b(x)=x\bigl(1-\eta/(b-x)\bigr)$ for $0\le x<b$.

**Lemma 7 (clique intersections).** In the situation of (I9), let $r(t)\le M$, and put $\iota_1=b/2+M$. Assume
$$
0\le\iota_1<b\qquad\text{and}\qquad(b-\iota_1)^2\ge\eta b.\tag{5}
$$
Put $\iota_{i+1}=\psi_b(\iota_i)$. Then $0\le\iota_{i+1}\le\iota_i$, and for every integer $j\ge2$,
$$
r(t+\ell)\le\Bigl(1-\frac2j\Bigr)r(t)+\frac{\iota_j}j .
$$

*Proof.* We have $\psi_b'(x)=1-\eta b/(b-x)^2$. By (5), $b-x\ge b-\iota_1\ge\sqrt{\eta b}>0$ for $x\in[0,\iota_1]$, so $\psi_b$ is nondecreasing there. Also $\sqrt{\eta b}\ge\eta$, so $0\le1-\eta/(b-x)\le1$ and $0\le\psi_b(x)\le x$. Both parts of (5) are needed. The second alone also holds for $\iota_1\ge b+\sqrt{\eta b}$, and then the pole $x=b$ lies inside $[0,\iota_1]$.

If $r(t+\ell)=0$ the claim follows from $r(t)\ge0$ and $\iota_j\ge0$. Let $r(t+\ell)>0$. Choose cliques $K_1,\dots,K_j$ from (I9) one after another, and put $I_i=K_1\cap\dots\cap K_i$ and $U_i=K_1\cup\dots\cup K_i$. The number $j$ is fixed, so we may pass to a subsequence with $|I_i|/n\to x_i$ for all $i\le j$. The first clique is arbitrary, so $x_1=\omega(t+\ell)=b/2+r(t+\ell)\le b/2+r(t)\le\iota_1$.

Suppose $x_i\le\iota_i$. If $x_i=0$ then $x_{i+1}=0$ for any choice. Otherwise $I_i$ is a slow clique, so all fast neighbours in $X$ of its points lie in $X\setminus I_i$. There are at least $|I_i|(\eta-o(1))n$ such incidences and $|X\setminus I_i|=(b-x_i+o(1))n$, where $b-x_i\ge b-\iota_1>0$. So some $p\in X\setminus I_i$ has at least $\bigl(\eta x_i/(b-x_i)-o(1)\bigr)n$ fast neighbours in $I_i$. The slow clique $K_p$ contains $p$ and so avoids all of them. With $K_{i+1}=K_p$ we get $x_{i+1}\le\psi_b(x_i)\le\psi_b(\iota_i)=\iota_{i+1}$.

Next, $|I_2|+|U_2|=2s_n$. Let $w_n$ be the clique number of the slow graph on $Q$, so $w_n/n\to\omega(t)$. Adding a clique $K$ to a stage $(I,U)$ gives
$$
|I\cap K|+|U\cup K|=|I|+|U|+s_n-|I\setminus K|-|K\cap U|.
$$
Every point of $I$ lies in all previous cliques, so it is equal or slow-adjacent to every point of $U$. Hence $(I\setminus K)\cup(K\cap U)$ is a slow clique, and its two parts are disjoint. The sum therefore drops by at most $w_n-s_n$ at each of the $j-2$ additions. This is Hajnal's argument with no loss for the first pair. Since $U_j\subseteq X$, in the limit
$$
2\omega(t+\ell)-(j-2)\bigl(\omega(t)-\omega(t+\ell)\bigr)\le x_j+b\le\iota_j+b .
$$
Here $r(t)\ge r(t+\ell)>0$, so $\omega=b/2+r$ at both times. Substituting gives $jr(t+\ell)\le(j-2)r(t)+\iota_j$. $\square$

**Lemma 8 (block contraction).** Assume the hypotheses on $\eta$ and $q$ in (I9), (4), $T-\ell>k$ and $R=D/2-T>0$. Let $(B_1,j_1),\dots,(B_\mu,j_\mu)$ be integer pairs with $B_\beta\ge1$, $j_\beta\ge2$. Start with
$$
M=R+\ell,\qquad\Sigma=\ell R+\frac{\ell^2}2,\qquad\mathcal E=0 .
$$
For each block in turn let $\iota=\iota_{j_\beta}$ be the iterate of Lemma 7 started at $\iota_1=b/2+M$, where (5) is required for this $\iota_1$. Put $x=1-2/j_\beta$ and $G=\sum_{q=1}^{B_\beta}x^q=\frac{j_\beta-2}2(1-x^{B_\beta})$, and replace, simultaneously,
$$
\mathcal E\leftarrow\mathcal E+\Sigma G+\frac{\iota\ell}2(B_\beta-G),\quad
\Sigma\leftarrow x^{B_\beta}\Sigma+\frac{\iota\ell}2(1-x^{B_\beta}),\quad
M\leftarrow x^{B_\beta}M+\frac\iota2(1-x^{B_\beta}).
$$
With $N=\sum_\beta B_\beta$,
$$
\int_T^\infty r(t)\,dt\le\mathcal E+\frac12(R-N\ell)_+^2 .
$$

*Proof.* All suprema are essential suprema. By (I8) and $T-\ell>k$, $r(t)\le(D/2-t)_+$ for almost every $t>T-\ell$. Let $S_i$ be the integral of $r$ over $[T+(i-1)\ell,T+i\ell]$. Then $S_0\le\ell R+\ell^2/2$, and $r\le R+\ell$ almost everywhere on $[T-\ell,T]$.

For almost every $t$, all of the finitely many times $t+i\ell$, $0\le i\le N$, are continuity points of $\omega$. So Lemma 7 can be applied along the whole progression. Consider one block and suppose that $r\le M$ almost everywhere on the interval just before it, whose integral is at most $\Sigma$. Because $r$ is nonincreasing, $r\le M$ holds at all later times too. So the same $\iota$ is valid for every step of the block, even if the computed bound for $\sup r$ at the end of the block were larger than $M$. Integrating Lemma 7 over one interval gives $S_{i+1}\le xS_i+\iota\ell/j$, and $\iota\ell/j=(1-x)\iota\ell/2$. After $q$ steps the integral is at most $x^q\Sigma+(1-x^q)\iota\ell/2$. Summing over $q=1,\dots,B$ gives the increment of $\mathcal E$, and $q=B$ gives the new $\Sigma$. The same iteration without the factor $\ell$ gives the new $M$.

The first charged interval starts exactly at $T$ and the last ends at $T+N\ell$. After that use $r(t)\le(D/2-t)_+$, whose integral over $[T+N\ell,\infty)$ is $\frac12(R-N\ell)_+^2$. $\square$

**Lemma 9 (capped cost with excess).** Let $c\in[c_-,c_+]$ with $c_+>0$, and put $s_4=(1-c_-)/4$ and $s_1=(1-c_-)/3$. Let $T>0$, $c_+/2<b/2\le(1-c_+)/3$, and let $H$ be a cap as in (3), or absent. Define
$$
V(D)=\frac{c_-(1+c_-)}{18}+\int_0^{s_1}\max\Bigl\{c_-\bigl(s-\tfrac{c_+}2\bigr)_+,\ (J(s)-H)\mathbf 1_{s>s_4},\ (J(s)-T)\mathbf 1_{s>b/2}\Bigr\}ds,
$$
without the middle term if $H$ is absent. If $\rho=0$ assume also $T\ge1/12$. Then
$$
\theta\le\frac19-V(D)+\int_T^\infty r(t)\,dt+E^*,\qquad E^*=\begin{cases}\frac{(1-c)\rho}3L,&\rho>0,\\0,&\rho=0.\end{cases}
$$

*Proof.* *Excess above $T$.* On $(b/2,m/3]$ write $\varphi_n\le\min(\varphi_n,T)+(\varphi_n-T)_+$. Then
$$
\int_{b/2}^{m/3}(\varphi_n-T)_+ds=\int_T^{1/2}\bigl|\{s\in(b/2,m/3]:\varphi_n(s)>t\}\bigr|\,dt .
$$
If $\varphi_n(s)>t$, the minimizing image at the upper rank of that gap has at least $sn$ points and is not compressed by any word of length at most $tn^2$. So it is a clique of $G_{\lfloor tn^2\rfloor}$. Hence the measure of the set is at most the positive part of the normalized clique number minus $b/2$, and it has upper limit at most $r(t)$ at each continuity point of $\omega$. The integrand is bounded, so reverse Fatou bounds the upper limit of the excess by $\int_T^\infty r$. This is the layer-cake step in the proof of [WD2026, Corollary 9.2]. The hypothesis $T\ge1/6$ of that corollary is used there only to evaluate a triangular area. It is not used in the step above, and we replace the triangular area by the integral $V(D)$. So the argument is valid for every $T>0$. This matters: 261 rows of the certificate have $T<1/6$.

*Case $\rho>0$.* On $(0,m/3]$ the truncated costs have upper limit at most $\min\{P_c(s),\ H\text{ if }s>m/4,\ T\text{ if }s>b/2\}$, by (I2) and because all the bounds hold at the same time. Subtracting from $J$,
$$
\frac19-\int_0^{m/3}\min\{\cdots\}ds=\int_{m/3}^{1/3}J+\int_0^{m/3}\max\Bigl\{c\bigl(s-\tfrac c2\bigr)_+,(J-H)\mathbf 1_{s>m/4},(J-T)\mathbf 1_{s>b/2}\Bigr\}ds .
$$
Now weaken to the ends of the band. First, $c(s-c/2)_+\ge c_-(s-c_+/2)_+$. Second, $s_4\ge m/4$, so replacing $m/4$ by $s_4$ only delays the fourth cap. Third, on $[m/3,s_1]$ the integrand of $V$ is at most $J(s)$, since $H,T>0$ and $c_-(s-c_+/2)_+\le1/6\le J(s)$ for $s\le1/3$. So $V(D)$ is a lower bound for the right side, because $\int_{s_1}^{1/3}J=c_-(1+c_-)/18$. Finally the ranks in $(m/3,\alpha)$ cost at most $\kappa_3=L$ on a length $(1-c)\rho/3$. This residual is $E^*$ and it is not part of $V$.

*Case $\rho=0$.* Put $u=m/3-\alpha$. Work first at the true $c$. The cost lives on $[0,\alpha]$, and the fourth cap may be as large as $H+(1+c)u$. As in Lemma 5(2), lowering it to $H$ on $(m/4,\alpha]$ changes the integral by at most $\frac{1-c^2}{12}u$, also in the presence of the cap $T$. Extending the envelope with cap $H$ from $[0,\alpha]$ to $[0,m/3]$ adds at least $u\min\{T,g_0(c)\}$, because on $[\alpha,m/3]$ we have $P_c\ge P_c(m/3)=g_0(c)$ and $H\ge g_0(c_+)\ge g_0(c)$. Since $T\ge1/12$ and $g_0(c)\ge1/6$,
$$
\min\{T,g_0(c)\}\ge\frac1{12}\ge\frac{1-c^2}{12}.
$$
So the integral over $[0,\alpha]$ is at most the integral over $[0,m/3]$ of the envelope with cap $H$. If $H$ is absent, the perturbation cost is zero and the same conclusion holds. Now weaken to the band as in the case $\rho>0$. $\square$

**Rows.** A row consists of $a<a'$, $\eta$, blocks $(B_\beta,j_\beta)$ with $N=\sum B_\beta$, a lower time $\ell_{\min}>0$, and a flag that says whether $H$ is used. Put
$$
h=(1+10^{-9})\ell_{\min},\qquad T\ge\frac{(a+q_a)^2}2+2h,\qquad R_D=\frac D2-T .
$$
The number $T$ is computed once, from $a$ and $h$, and then stays fixed for all $D\in[a,a']$ and all $\ell\in(\ell_{\min},h)$. Let $\mathcal E_h(D)$ be the value of $\mathcal E$ from Lemma 8 computed with $\ell=h$, $b=1-D$ and $R=R_D$, and define
$$
\mathcal L(D)=V(D)-\mathcal E_h(D)-\frac12\bigl(R_D-N\ell_{\min}\bigr)_+^2 .
$$
The statement below is about $\mathcal L$, which is an explicit function. No monotonicity is claimed for the expression that contains the true integral $\int_T^\infty r$: an upper bound for that integral says nothing about its derivative in $D$.

**Lemma 10 (row reduction).** Let $b_a=1-a$, $b'=1-a'$ and let $G_\beta$ and $x_\beta$ be as in Lemma 8. Put
$$
c_1=\sum_\beta G_\beta\prod_{\gamma<\beta}x_\gamma^{B_\gamma},\qquad A_p=c_-\Bigl(p-\frac{c_+}2\Bigr)_+,\qquad D_c=1-2s_4=\frac{1+c_-}2 .
$$
Assume:

* (R1) $0<\eta<b'$, $b'>c_+$, $b_a/2\le(1-c_+)/3$, $q_a<b_a$, $R_a>0$ and $T-h>k_+$;
* (R2) for each block, the starting value $Z_a=b_a/2+M$ computed at $D=a$ satisfies $0\le Z_a<b'$ and $(b'-Z_a)^2\ge\eta b'$;
* (R3) $\min\{R_a,N\ell_{\min}\}-A_{b_a/2}\ge c_1h$;
* (R4) if $H$ is used and $a<D_c$, then $H-T\ge c_1h+\bigl(\frac12\min\{a',D_c\}-T-N\ell_{\min}\bigr)_+$.

Then condition (5) holds at every block for every $D\in[a,a']$ and every $\ell\in(\ell_{\min},h)$, and $\mathcal L(D)\ge\mathcal L(a)$ for every $D\in[a,a']$.

*Proof.* *Later blocks.* Let $Z=b/2+M$ be the value of $\iota_1$ at the start of a block. At the first block $Z=\frac{1-D}2+\frac D2-T+h=\frac12-T+h$, which does not depend on $D$. At the next block
$$
Z_{\rm next}=x^BZ+(1-x^B)\frac{b+\iota_j}2 .\tag{6}
$$
On the set $0\le z<b$, $(b-z)^2\ge\eta b$, the function $\psi_b(z)$ is nondecreasing in $z$, and $\partial_b\psi_b(z)=\eta z/(b-z)^2\ge0$. Also $(b-z)^2/b$ is increasing in $b>z$ and decreasing in $z$.

We show by induction over the blocks that $Z$ is nonincreasing in $D$ on $[a,a']$ and that (5) holds. At a given block suppose $Z(D)\le Z_a$. Since $b=1-D\ge b'>Z_a\ge Z(D)$, the monotonicity of $(b-z)^2/b$ and (R2) give $(b-Z(D))^2\ge\eta b$, so (5) holds. Nonnegativity of $Z(D)$ is clear from (6). When $D$ increases, $b$ and $Z$ do not increase, so no iterate $\iota_i$ increases. By (6), $Z_{\rm next}$ does not increase. This completes the induction and also shows that every $\iota_{j_\beta}$ is nonincreasing in $D$. If $\ell<h$ replaces $h$, then $M$, $Z$ and all $\iota$ do not increase, so (5) still holds.

*Slope of the subtracted terms.* The quantity $\mathcal E_h$ is affine in the initial value $\Sigma_0=hR_D+h^2/2$ with coefficient $c_1\ge0$, and it is nondecreasing in every $\iota_{j_\beta}$, since $0\le G_\beta\le B_\beta$. The $\iota$ do not increase with $D$ and $d\Sigma_0/dD=h/2$. So $\mathcal E_h'(D)\le c_1h/2$ wherever the derivative exists. All functions here are piecewise smooth and continuous. The derivative of $\frac12(R_D-N\ell_{\min})_+^2$ is $\frac12W$ with $W=(R_D-N\ell_{\min})_+$.

*Slope of $V$: the moving boundary.* Put $p=b/2=(1-D)/2$, so $dp/dD=-1/2$. By (R1), $c_+/2<p\le s_1$. The only dependence of $V$ on $D$ is the point $p$ where the cap $T$ starts. So $V'(D)$ is $\frac12$ times the jump of the integrand at $s=p$. We have $J(p)-T=D/2-T=R_D$. Just below $p$ the integrand is $A_p$, or $\max\{A_p,J(p)-H\}$ if $H$ is used and $p>s_4$. Hence
$$
2V'(D)=
\begin{cases}
(R_D-A_p)_+,&H\text{ not used, or }p<s_4,\\
\bigl(\min\{R_D-A_p,\ H-T\}\bigr)_+,&H\text{ used and }p>s_4 .
\end{cases}
$$
The condition $p>s_4$ is the same as $D<D_c$.

*Conclusion.* Since $R_D$ increases and $A_p$ does not increase in $D$, (R3) gives
$$
R_D-A_p-W=\min\{R_D,N\ell_{\min}\}-A_p\ge\min\{R_a,N\ell_{\min}\}-A_{b_a/2}\ge c_1h .
$$
If $H$ is used and $D<D_c$, then $W\le(\frac12\min\{a',D_c\}-T-N\ell_{\min})_+$, and (R4) gives $H-T-W\ge c_1h$. In both cases $2V'(D)\ge c_1h+W$, so $\mathcal L'(D)\ge0$ except at finitely many points. $\mathcal L$ is continuous, also at $D=D_c$ (499 rows of the certificate contain $D_c$ in their interior). Therefore $\mathcal L(D)\ge\mathcal L(a)$. $\square$

This argument is about exact expressions. The verifiers enclose $\mathcal L(a)$ and $c_1$ with outward rounding, and no rounded function is differentiated.

**Corollary (one doubling step).** Let $c\in[c_-,c_+]$, let $\ell\in(\ell_{\min},h)$ with $\ell,2\ell$ continuity points of $d$, and let $d(\ell)\ge a$. Assume (R1) to (R4), $T\ge1/12$ if $\rho=0$, and $\mathcal L(a)>\delta+\overline E$, where $\overline E\ge E^*$. Then $d(2\ell)>a'$.

*Proof.* If $d(\ell)>a'$ this follows from monotonicity of $d$. Otherwise $D=d(\ell)\in[a,a']$. Suppose $d(2\ell)\le a'$. By Lemma 6 and $\ell<h$, (4) holds for the fixed $T$. Also $T-\ell>T-h>k_+\ge k$ and $R_D\ge R_a>0$. By Lemma 10, condition (5) holds at each block, so Lemma 8 applies with the true $\ell$. Its value $\mathcal E$ is nondecreasing in $\ell$, because $M$, $\Sigma$, $\iota$ and $\iota\ell$ are, and $0\le G\le B$. The tail $\frac12(R_D-N\ell)_+^2$ is decreasing in $\ell$. So
$$
\int_T^\infty r\le\mathcal E_h(D)+\frac12(R_D-N\ell_{\min})_+^2 .
$$
Lemma 9 gives $\theta\le1/9-\mathcal L(D)+E^*$, that is, $\mathcal L(D)\le\delta+\overline E$. This contradicts $\mathcal L(D)\ge\mathcal L(a)$. $\square$

**Lemma 11 (ceiling).** Let $c\in[c_-,c_+]$ and let $t$ be a continuity point of $d$. If $\rho>0$ then $d(t)<(2+c_+)/3$. If $\rho=0$ then
$$
d(t)\le\frac{2+c_+}3+\overline u,\qquad
\overline u=\min\bigl\{6(\delta-A_{\rm lb}),\ 12(\delta-A_{\rm lb}-S(c_+,H))\bigr\}_+,
$$
where the second term is omitted if there is no cap $H$ as in (3).

*Proof.* We have $d(t)\le1-\alpha$. If $\rho>0$ then $\alpha>m/3\ge(1-c_+)/3$. If $\rho=0$ then $1-\alpha=1-m/3+u\le(2+c_+)/3+u$. Lemma 5(2) with $g_0(c)\ge1/6$ and $(1+11c^2)/12\ge1/12$ gives the two bounds for $u$. If one of them is negative, the case $\rho=0$ is impossible, and replacing it by $0$ is harmless. $\square$

## 7. Completion of the proof

By Lemma 1 it remains to exclude $c\in[0,c_{\max}]$, $\rho\in[0,1/2]$, $L\in[0,1/4)$.

### 7.1 The range $c_{\rm cut}\le c\le c_{\max}$

Here $A(c)>\delta$: on $[c_{\rm cut},1/50]$ because $A_{\rm lb}(c_{\rm cut},1/50)>\delta$, and for $c\ge1/50$ because $A(c)\ge c/18\ge1/900>\delta$. By Lemma 5(2) the case $\rho=0$ is impossible, so $\rho>0$. Then $a_*=(1+\rho)/3$ and $g=c^2+(1-c^2)(\frac12-a_*)$.

The verifiers bisect $[c_{\rm cut},c_{\max}]\times[0,1/2]\times[0,1/4]$ into boxes $[c_-,c_+]\times[\rho_-,\rho_+]\times[L_-,L_+]$. Put $k_+=c_+^2/2$, $a_-=(1+\rho_-)/3$ and $g_+=c_+^2+(1-c_-^2)(\frac12-a_-)$. Each final box is discarded for one of these reasons.

* **third:** $L_->2k_++g_+$, which contradicts (I7).
* **rank:** for some $i\le60$, $\overline B_i(L_-)<a_-+\rho_-\Lambda_i(L_-)$, where the second term is dropped if $L_-\le(i+3)k_+$. This contradicts Lemma 4(a) or (c). The strong iteration is used, with the term $\rho_-F^2$.
* **integral:** $A_{\rm lb}(c_-,c_+)+S(c_+,H)>\delta+\frac{(1-c_-)\rho_+}3\min\{L_+,\frac{1+5c_+^2-(1-c_+^2)\rho_+}6\}$, where $H$ is the minimum of $2L_++g_+$ and all $L_++ik_++g_+$ for which $\overline B_i(L_-)<2a_-$ was found. This contradicts Lemma 5(1). The right side bounds $\delta+E$ because $\rho(1+5c^2-(1-c^2)\rho)$ is nondecreasing in $c$ and in $\rho\in[0,1/2]$.

A box with $\rho_-=0$ only represents parameters with $\rho>0$. There are 2,037 final boxes: 216 third, 698 rank and 1,123 integral.

### 7.2 The range $0\le c\le c_{\rm cut}$

The certificate divides $[0,c_{\rm cut}]$ into 23 bands $[c_-,c_+]$ with $c_+>0$. In each band the interval $0\le L<1/4$ is covered by three kinds of pieces.

**Small $L$.** Let $0\le L\le L_1=1/40$ and $H_1=2L_1+g_0(c_+)$. For $\rho\ge0$ put
$$
\phi(\rho)=S(c_+,H_1-\sigma\rho)-\frac{1-c_-}3L_1\rho,\qquad\sigma=\frac{1-c_+^2}3 .
$$
The verifiers prove $A_{\rm lb}+\min_{[0,1/2]}\phi>\delta$. For $\rho>0$ this contradicts Lemma 5(1), with the caps of Section 5. For $\rho=0$ it contradicts Lemma 5(2), since $\min\phi\le\phi(0)=S(c_+,H_1)$. The function $\phi$ is convex and continuously differentiable, because $S(c_+,H)$ is $\frac{1-c_+}2$ times $w^2-(w-\frac1{12})_+^2$ with $w=\frac14-H\ge0$. So a tangent line gives a valid lower bound wherever the exact minimum is not computed.

**Bridges.** On $[L_a,L_b]$ the same test is made with $H=L_b+nk_++g_0(c_+)$, where $\overline B_n(L_a)<2\alpha_{\rm lb}$, with $L_b$ in place of $L_1$, and with $\rho$ limited to $[0,\min\{1/2,\overline\rho_i(L_a)\}]$ by Lemma 4(c). There are 76 bridges.

**Slices.** On $[L_a,L_b]$, or $[L_a,1/4)$ for the last slice of each band, one chain of rows is given for $\rho>0$ and one for $\rho=0$. The second may be missing only if $A_{\rm lb}>\delta$, when Lemma 5(2) excludes $\rho=0$. The cap $H$ is the smaller of the two in (3), and the last slice has none.

*Common continuity times.* For a chain with starting index $n_0\ge1$ and $\nu$ rows, choose one
$$
\ell_0\in\bigl(n_0k_+,\ (1+10^{-9})n_0k_+\bigr)
$$
such that $2^i\ell_0$ is a continuity point of $d$ for all $0\le i\le\nu$. This is possible because $k_+>0$ and only countably many values are excluded, namely the numbers $2^{-i}t$ with $t$ a discontinuity of $d$. The function $\omega$ needs no such choice, since Lemma 8 uses it only at almost every time. Row $i$ uses $\ell=2^i\ell_0$ and $\ell_{\min}=2^in_0k_+$.

*Refresh.* At each row, Lemma 4(d) with index $2^in_0$ gives $d(2^i\ell_0)\ge1-(1-c_-)\overline B_{2^in_0}(L_a)$, because $2^i\ell_0>2^in_0k_+\ge2^in_0k$. The strong iteration is used if $\rho>0$. The start $a$ of row $i$ is at most the larger of this number and the target $a'$ of row $i-1$. So $d(2^i\ell_0)\ge a$, and the corollary to Lemma 10 gives $d(2^{i+1}\ell_0)>a'$. For $\rho>0$, let $r = \texttt{chain.ri} \ge 0$ be the chain's fixed rank-loss index (independent of the row index $i$); then the residual is
$$
\overline E=\frac{1-c_-}3\,\overline\rho_r(L_a)L_a\ge\frac{(1-c)\rho}3L=E^*
$$
by Lemma 4(c). For $\rho=0$ it is $0$, and $T\ge1/12$ is checked.

*End of a chain.* The last target $a'$ exceeds the ceiling of Lemma 11. Since $d(2^\nu\ell_0)>a'$, this is a contradiction.

The pieces cover all $L\in[0,1/4)$ in all 23 bands, so every case is impossible. Hence $C_{106a}<\theta$. $\square$

## 8. The finite certificate

`cert.json` contains integers and pairs $[p,q]$ that stand for $p/q$. It has 23 bands, 76 bridges, 332 slices, 656 chains, 4,184 rows (2,063 for $\rho>0$ and 2,121 for $\rho=0$) and 61,371 blocks, which stand for 4,222,292 contraction steps. It was found by an untrusted floating-point search. Nothing in the proof depends on how it was found.

The inequalities to check are the numerical comparisons in Lemma 1, the box tests of Section 7.1, and for Section 7.2 the small-$L$ and bridge tests, the caps (3), conditions (R1) to (R4), $T\ge1/12$ for $\rho=0$, the row starts, $\mathcal L(a)>\delta+\overline E$ for each row, and the ceilings. The covers of the $c$ and $L$ ranges are checked exactly.

| | `verify_v1.py` | `verify_v2_arb.py` |
|---|---|---|
| Arithmetic | `Fraction` and `int`, outward rounding on the grid $2^{-80}$ | `python-flint` balls, 192 bits; exact `fmpq` for order and cover |
| Rank loss | constrained maximizer $p$ | differences of squared positive parts |
| Bridges | exact minimum of $\phi$, or tangent at $0$ | tangent at an approximate minimizer |
| $V(a)$ | split at the crossing of the affine pieces | closed integral of $(P_c-\text{cap})_+$ |
| Lemma 8 | closed geometric sums, binary powers | all 4,222,292 steps one at a time |
| Boxes | 216 + 698 + 1,123 = 2,037 | 216 + 698 + 1,123 = 2,037 |
| Smallest row margin | $1.02232730573\cdot10^{-7}$ | $1.022327305737046\cdot10^{-7}$ |
| Negative controls | 34 of 34 rejected | 32 of 32 rejected |

The margin is $\mathcal L(a)-\delta-\overline E$. The smallest one is in the fourth row of a $\rho=0$ chain with $c\in[0.0040,0.0041]$, $L\in[0.078771,0.079455]$ and $D\in[0.59187,0.62643]$.

A ball comparison $x>y$ in the second verifier is accepted only if the whole ball of $x$ lies above the whole ball of $y$. Neither verifier uses `assert`, so running with `-O` removes no check.

## 9. References

* [WD2026] Q. Wang and D. Dong, *An asymptotic bound of $0.111n^3$ for the reset thresholds of synchronizing automata*, [arXiv:2612.32328v2](https://arxiv.org/abs/2612.32328v2), 2026.
* [Col2026-106a] T. Coleman, *Exact upper bound $C_{106a}<5541/50000=0.11082$ for the Cerny reset threshold constant*, 2026, [proof and certificate](https://github.com/c1theo/c106a-cerny-threshold-certificate/tree/3cb6e8c4f4daa0dd1e67318350cf50c79f075d49), [table entry](https://github.com/teorth/optimizationproblems/pull/1535).
* A. Hajnal's clique lemma (1965) and A. Gu's closure construction (2026) enter through [WD2026].

## 10. AI assistance

This work was produced by AI systems under the direction of Ricardo Pinho. Claude Opus 5.6 (Anthropic) found the sharpenings and the certificate, and wrote this text and both verifiers. The two verifiers share no code or helper names and use different formulas, but the same model wrote both, so they are not independent in authorship.

GPT-6.3 Astra (OpenAI) refereed an earlier draft and wrote its own exact replay of the certificate, which passed. Its verdict on that draft was REJECT. It found no obstruction to the bound, and it asked for repairs to the written proof: the false unrestricted formula for $P_2$, the missing condition $\iota_1<b$, a monotonicity claim made for the wrong quantity, and gaps in the treatment of the caps. This text contains those repairs, several of them following the arguments in that report. The repaired text has not been refereed again.

No human has refereed the proof, and the results of [WD2026] were taken as stated.
