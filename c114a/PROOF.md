# Proof that C_114a <= 553/800 = 0.69125

**Theorem.** Let $Q$ be an open square. Let $\lambda_1<\lambda_2\le\cdots$ be its Dirichlet eigenvalues with multiplicity, let $u_n$ be any orthogonal basis of real eigenfunctions, and let $N(u_n)$ be the number of nodal domains of $u_n$. Then

$$\limsup_{n\to\infty}\frac{N(u_n)}{n}\le\frac{553}{800}=0.69125 .$$

The previous bound was $8645083/12500000=0.69160664$ [Col2026-114a]. Pleijel's bound [Ple1956] is $4/j_0^2=0.691660276\ldots$, where $j_0$ is the first positive zero of $J_0$. Bourgain [Bou2015] was the first to go below it.

**Status.** Candidate. No human referee has checked it. Section 9 says how AI systems were used. The analytic part is Sections 1 to 7. The finite part is the file `cert.json`, which two separately written programs check (Section 8).

**Idea.** Pleijel's argument applies Faber-Krahn to every nodal domain, as if all of them could be disks. Disks do not tile. Fejes Toth's moment theorem says that a packing forces a positive average distance from a disk, measured by area. Sections 2 to 6 turn that area distance into an eigenvalue gain. The new ingredient is kinetic: if a superlevel set is far from a disk at one level and close to one at the next, then the level sets move at uneven speed, and uneven speed also costs energy.

---

## 1. Setting and regularity

**Normalization.** Let $U$ be a real Dirichlet eigenfunction on $Q$ and $G$ one of its nodal domains, with $U>0$ on $G$ after a sign change. Rescale so that $|G|=\pi$ and write $\lambda=\lambda_1(G)=j_0^2 s$. Faber-Krahn gives $s\ge1$. For $r\in(0,1]$ let $E_r=\{U>u(r)\}\cap G$ be the superlevel set with area $\pi r^2$. Put

$$T=2\pi r,\quad L=|\partial E_r|,\quad \sigma=\frac LT-1\ge0,\quad f(r)=\int_0^r t\,u(t)\,dt .$$

**Regularity.** Each eigenspace of the square is finite dimensional and spanned by products of sines. So $U$ is a finite sum of such products and extends to a real-analytic function on the plane. Hence:

* Positive levels $\{U=t\}$ have area zero, and so does $\{\nabla U=0\}$. The area function $A(t)=|\{U>t\}\cap G|$ is continuous and strictly decreasing on the range of $U|_G$.
* Since $\{\nabla U=0\}$ is null, the coarea formula gives $A(t)=\int_t^\infty\int_{\{U=\tau\}\cap G}|\nabla U|^{-1}\,d\mathcal H^1\,d\tau$. So $A$ is absolutely continuous.
* By Sard's theorem almost every $t$ is a regular value. For such $t>0$ the set $\{U\ge t\}\cap \overline G$ is compact in $G$, and its boundary is a finite union of disjoint analytic Jordan curves.
* An absolutely continuous function maps null sets to null sets. So the critical values correspond to a null set of radii $r=\sqrt{A/\pi}$. Almost every $r$ is therefore regular.
* At regular values the isoperimetric inequality gives $-A'(t)=\int|\nabla U|^{-1}\ge 2\sqrt{\pi A(t)}/M$ with $M=\|\nabla U\|_\infty$. Thus $r(t)=\sqrt{A(t)/\pi}$ satisfies $-r'(t)\ge1/M$ almost everywhere. Since $r(t)$ is absolutely continuous, its inverse $u(r)$ is Lipschitz with constant $M$.

So $u$ is Lipschitz on $[0,1]$ with $u(1)=0$. Integration across critical levels is legitimate and $u'$ has no singular part.

**Speeds.** At a regular $r$ the outward normal speed of $\partial E_r$ in the parameter $r$ is $\widetilde V=-u'(r)/|\nabla U|>0$, and $\int_{\partial E_r}\widetilde V=T$. Put

$$\mathcal Q=\int_{\partial E_r}\frac1{\widetilde V},\qquad q=\frac{\mathcal Q}{T}-1 .$$

By Cauchy-Schwarz $\mathcal Q\,T\ge L^2\ge T^2$, so $q\ge0$. Write $F(z)=z/(1+z)$. This function is increasing and concave on $[0,\infty)$, with $F(0)=0$.

---

## 2. Lemma A: the weighted defect

### 2.1 An exact identity

Let $\varphi(r)=J_0(j_0r)$. Then

$$1-\frac1s=\frac{\int_0^1(-\varphi')\,f\,F(q)\,dr}{\int_0^1(-\varphi')\,f\,dr}. \tag{2.1}$$

*Proof.* At a regular level the divergence theorem gives $-u'\mathcal Q=\int_{\partial E_r}|\nabla U|=\lambda\int_{E_r}U=2\pi\lambda f$, so $-r u'=\lambda f/(1+q)$. Since $(r\varphi')'=-j_0^2r\varphi$, two integrations by parts give

$$j_0^2\int_0^1 r\varphi u\,dr=\int_0^1 r\varphi'u'\,dr=\lambda\int_0^1\frac{(-\varphi')f}{1+q}\,dr,\qquad \int_0^1 r\varphi u\,dr=\int_0^1\varphi f'\,dr=\int_0^1(-\varphi')f\,dr .$$

There are no boundary terms: at $0$ both $r\varphi'$ and $f$ are $O(r^2)$, and at $1$ we have $u=\varphi=0$. Now use $\lambda=j_0^2s$ and $1/(1+q)=1-F(q)$. QED

### 2.2 The cap comes first

The next step compares $f$ with a Bessel function and divides by it. That is false without a bound on $s$. For example, $\sin5\pi x\,\sin\pi y$ on the unit square has rectangular nodal domains with $s=5.2\pi/j_0^2>2.8$. There $\mu=j_0\sqrt s>4$ lies beyond the first positive zero of $J_1$, near $3.8317$, and the comparison breaks down. So the size of $s$ is settled before any comparison.

Fix a certificate row with threshold $a$ and terminal height $P(1)$. The row is meant to prove

$$1-\frac1s\ge P(1)\min(\alpha(1),a)^2, \tag{2.2}$$

where $\alpha$ is defined in Section 4. The verifiers check $P(1)a^2<1$ and choose a number $s_*$ with

$$\frac1{1-P(1)a^2}\le s_*\le\frac{21}{20}. \tag{2.3}$$

If $s\ge s_*$, then $1-1/s\ge P(1)a^2$ and (2.2) already holds. **From here to the end of Section 6 we assume $1\le s<s_*\le1.05$.** Put $\mu=j_0\sqrt s$ and $z=j_0\sqrt{s_*}$. The verifiers check $z^2<8$. For $0<x$ with $x^2<8$ the terms of the series of $J_1$ alternate and decrease in modulus, so

$$J_1(x)\ge\frac x2\Bigl(1-\frac{x^2}8\Bigr)>0 .$$

Consequently $J_1(\mu r)>0$ on $(0,1]$, and $J_0$ is strictly decreasing on $[0,\sqrt8\,]$. A single certified sign change of $J_0$ in that range therefore locates the first zero $j_0$.

### 2.3 Comparison

Let $m(r)=m_s(r)=rJ_1(\mu r)/\mu=\int_0^r tJ_0(\mu t)\,dt$. It is positive on $(0,1]$ by the cap. Let $W=(f'm-fm')/r=um-fJ_0(\mu r)$. Using $J_0'=-J_1$ and $-ru'=\lambda f/(1+q)$, $\lambda=\mu^2$,

$$W'=m\Bigl(u'+\frac{\lambda f}r\Bigr)=\frac{\lambda mf}r\,F(q)\ge0,\qquad W(0)=0,\qquad W(1)=-f(1)J_0(\mu)=f(1)\,|J_0(\mu)| .$$

The last equality uses $j_0\le\mu<\sqrt8$, where $J_0\le0$. Hence $0\le W\le W(1)$ and $(f/m)'=rW/m^2\ge0$. Integrating from $r$ to $1$,

$$\frac{f(1)}{m(1)}\bigl(1-e_s(r)\bigr)_+\le\frac{f(r)}{m(r)}\le\frac{f(1)}{m(1)},\qquad e_s(r)=m(1)\,|J_0(\mu)|\int_r^1\frac{t\,dt}{m(t)^2}. \tag{2.4}$$

### 2.4 The denominator

Integration by parts gives $\int_0^1(-\varphi')m\,dr=\int_0^1rJ_0(j_0r)J_0(\mu r)\,dr$. We have

$$I(x):=\int_0^1rJ_0(xr)^2dr=\tfrac12\bigl(J_0(x)^2+J_1(x)^2\bigr),\qquad I'(x)=-\frac{J_1(x)^2}x\le0 .$$

By Cauchy-Schwarz and $\mu\ge j_0$, the integral is at most $\sqrt{I(j_0)I(\mu)}\le I(j_0)=J_1(j_0)^2/2$.

Bounding the numerator of (2.1) below and the denominator above by (2.4) gives

$$1-\frac1s\ge\int_0^1w_s(r)F(q(r))\,dr,\qquad w_s(r)=\frac{2j_0J_1(j_0r)\,m_s(r)\,(1-e_s(r))_+}{J_1(j_0)^2}. \tag{2.5}$$

### 2.5 One weight for all $s$, on a whole cell

The verifiers need a lower bound for $w_s$ on a cell $[R_1,R_2]$ that holds for every $s\in[1,s_*]$.

* Since $J_0$ decreases on $[0,\sqrt8\,]$, $m_s(r)=\int_0^rtJ_0(\mu t)dt$ decreases in $s$. So $m_s\ge m_{s_*}$.
* Each of the three factors of $e_s$ is bounded separately: $m_s(1)\le m_1(1)=J_1(j_0)/j_0$, then $|J_0(\mu)|\le|J_0(z)|$, and $\int_r^1t/m_s^2\le\int_r^1t/m_{s_*}^2$. So
$$e_s(r)\le \bar e(r):=\frac{J_1(j_0)}{j_0}\,|J_0(z)|\int_r^1\frac{t\,dt}{m_{s_*}(t)^2}.$$
  This decreases in $r$, so on the cell it is at most $\bar e(R_1)$.
* What remains is $rJ_1(j_0r)J_1(zr)$ up to a constant. By the product $J_1(x)=\frac x2\prod_k(1-x^2/j_{1,k}^2)$ and $j_{1,1}>\sqrt8$, it is a product of positive log-concave functions of $r$. Hence its minimum on the cell is at an endpoint.

So, with $z=j_0\sqrt{s_*}$,

$$w_s(r)\ge W:=\frac{2j_0}{J_1(j_0)^2}\,\min_{r\in\{R_1,R_2\}}\frac{rJ_1(j_0r)J_1(zr)}z\,\bigl(1-\bar e(R_1)\bigr)\qquad(R_1\le r\le R_2). \tag{2.6}$$

The verifiers check $W>0$ on every cell. They bound the remaining integral in two different ways.

* *Verifier 1.* $t/m_{s_*}(t)^2=z^2/(tJ_1(zt)^2)$ is the reciprocal of a positive log-concave function. So it is log-convex, hence convex, and the trapezoid sum over the nodes is an upper bound. No $Y_1$ is needed.
* *Verifier 2.* The Wronskian $J_1Y_1'-J_1'Y_1=2/(\pi x)$ gives $\displaystyle\int_r^1\frac{t\,dt}{m_{s_*}^2}=\frac{\pi z^2}2\left[\frac{Y_1(zt)}{J_1(zt)}\right]_{t=r}^{t=1}$.

---

## 3. Lemma B: the static defect

Let $(1-g)r$ be the inradius of $E_r$, so $0\le g<1$.

**Lemma B.** At a regular $r$:

1. If no component of $E_r$ has a hole, then $\sigma\ge\dfrac{g^2}{2(1-g)}$ when $g\le\frac12$, and $\sigma\ge\frac14$ when $g>\frac12$.
2. If some component of $E_r$ has a hole, then $q\ge1/s$.

*Proof of 1.* Put $\rho=\max((1-g)r,\,r/2)$. This is at least the inradius of every component. Write the component areas as $\pi r_k^2$ with $r_1\ge r_2\ge\cdots$, so $\sum r_k^2=r^2$.

*Case $r_1>\rho$.* The largest component is simply connected with inradius $\rho_1\le\rho<r_1$. The Bonnesen-type inequality [Oss1978, Oss1979, SzN1959] gives $L_1\ge\pi(r_1^2/\rho_1+\rho_1)$. The right side decreases in $\rho_1$ on $(0,r_1]$, so $L_1\ge\pi(r_1^2/\rho+\rho)$. The other components contribute at least $2\pi\sum_{k\ge2}r_k\ge2\pi R$ with $R^2=r^2-r_1^2$. Since $R<r\le2\rho$, we have $2R\ge R^2/\rho$, and so $L\ge\pi(r^2/\rho+\rho)$.

*Case $r_1\le\rho$.* Then $r_k\ge r_k^2/\rho$, so $L\ge2\pi\sum r_k\ge2\pi r^2/\rho\ge\pi(r^2/\rho+\rho)$, because $\rho\le r$.

In both cases $\sigma\ge\frac12(r/\rho+\rho/r)-1$. For $\rho=(1-g)r$ this is $g^2/(2(1-g))$. For $\rho=r/2$ it is $\frac14$.

*Proof of 2.* Let $\Gamma$ be an inner boundary curve of a component $V$ of $E_r$, let $t=u(r)>0$ be the level, and let $H$ be the open interior of $\Gamma$. Here $H$ need not be disjoint from $E_r$: other components of $E_r$ may lie inside it. What is true is that, $t$ being a regular value, $U<t$ on a thin collar inside $H$ along $\Gamma$. Since $Q$ is simply connected, $H\subset Q$. If $U\ge0$ on all of $H$, then $-\Delta U=\lambda U\ge0$ there, and the minimum principle with boundary value $t$ would give $U\ge t$ in $H$, contradicting the collar. So $U<0$ somewhere in $H$. The negative nodal domain through that point cannot cross $\Gamma$, where $U=t>0$, so it lies in $H$. By Faber-Krahn its area is at least $\pi/s$ in the present scale. Hence the outer boundary curve of $V$ encloses area at least $\pi r_V^2+\pi/s$, where $|V|=\pi r_V^2$, and its length is at least $2\pi\sqrt{r_V^2+1/s}$. The outer boundaries of the other components are distinct curves, nested or not, with lengths at least $2\pi r_k$. Adding,

$$L\ge2\pi\sqrt{r_V^2+1/s}+2\pi\sum_{k\ne V}r_k\ge2\pi\sqrt{r^2+1/s}.$$

Therefore $q\ge(L/T)^2-1\ge1/(sr^2)\ge1/s$. QED

---

## 4. Lemma C: the kinetic defect

Define the area distance of $E_r$ from a disk of the same area, and its scaled versions:

$$\alpha(r)=\min_{c\in\mathbb R^2}\frac{|E_r\setminus B_r(c)|}\pi,\qquad y=\frac\alpha r,\qquad\beta=\frac\alpha{r^2}=\frac yr,\qquad p=y'(r).$$

The minimum exists because the objective is continuous in $c$ and equals $r^2$ for $|c|$ large.

**Static bound on $\beta$.** Test with the incenter $c'$ of $E_r$. The disk $B_{(1-g)r}(c')$ lies in both $E_r$ and $B_r(c')$, so

$$\beta\le1-(1-g)^2=2g-g^2 . \tag{4.1}$$

**Lemma C.** For almost every $r$ the following holds. Always $p\le2-\beta$. If $E_r$ has no holes, there is $\delta\in[-1,1]$ with

$$q\ge(1+\sigma)^2(1+4\delta^2)-1\ge2\sigma+4\delta^2,\qquad p\le2\delta+2\sigma+\beta\Bigl(\frac1{m^*}-1\Bigr), \tag{4.2}$$

where $m^*=\frac12$ is always allowed, and $m^*=1-g-\bar t$ is allowed whenever this is positive and $\bar tr$ bounds the distance between the incenter $c'$ and an optimal center $c$.

*Proof.*

**Step 1 (Lipschitz envelope).** For a fixed center put $F_c(r)=|E_r\setminus B_r(c)|/\pi$. For $r<R$ the nested families $E$ and $B(c)$ each gain area $\pi(R^2-r^2)$, so

$$|F_c(R)-F_c(r)|\le R^2-r^2\quad\text{for every }c .$$

An infimum of functions with a common modulus has the same modulus. So $\alpha=\min_cF_c$ is Lipschitz and $|\alpha'|\le2r$ almost everywhere. Since $p=\alpha'/r-\beta$, this gives $p\le2-\beta$. No measurable choice of optimal centers is needed anywhere: centers are never integrated or differentiated.

Take a regular $r$ where $\alpha$ is differentiable, and freeze one optimal center $c$ for that $r$. Suppose first that $\partial E_r$ and $\partial B_r(c)$ share no arc. Both are compact analytic curves, so they meet in finitely many points. Then $F_c$ is differentiable at $r$ and

$$\pi F_c'(r)=x-b,\qquad x=\int_{\partial E_r\setminus B_r(c)}\widetilde V,\qquad b=|\partial B_r(c)\cap E_r| .$$

Tangencies do no harm. Outside neighborhoods of the finitely many intersection points the two moving strips are separated. Inside those neighborhoods both strips have area at most $\varepsilon|\Delta r|$ once the neighborhoods are small enough. Now $F_c-\alpha\ge0$ with equality at $r$, so the derivatives agree there:

$$x=b+\pi\alpha'(r). \tag{4.3}$$

If the curves do share an arc, analyticity makes a whole component of $\partial E_r$ equal to the circle $\partial B_r(c)$. Without holes, that curve bounds a component of $E_r$ which is the full disk $B_r(c)$. It has area $\pi r^2$ and so exhausts $E_r$. Then $\alpha(r)=0$. This is a minimum of $\alpha\ge0$, so $\alpha'(r)=0$, and $p=\beta=0$. Take $\delta=0$, and (4.2) is trivial.

**Step 2 (two-piece Cauchy-Schwarz).** Let $\ell_o$ and $\ell_i$ be the lengths of $\partial E_r$ outside and inside $B_r(c)$, so $\ell_o+\ell_i=L$. If $0<x<T$, put $\delta=x/T-\ell_o/L\in[-1,1]$. Then

$$\mathcal Q\ge\frac{\ell_o^2}x+\frac{\ell_i^2}{T-x}=\frac{L^2}T+\frac{(T\ell_o-Lx)^2}{T\,x(T-x)}\ge\frac{L^2}T(1+4\delta^2),$$

because $x(T-x)\le T^2/4$. *Degenerate cases.* If $x=0$, then $\widetilde V>0$ forces $\ell_o=0$. If $x=T$, it forces $\ell_i=0$. In both cases $x/T=\ell_o/L$, so $\delta=0$, and ordinary Cauchy-Schwarz gives $\mathcal Q\ge L^2/T$. In every case $q=\mathcal Q/T-1\ge(1+\sigma)^2(1+4\delta^2)-1\ge2\sigma+4\delta^2$.

**Step 3 (calibration).** Let $N=B_r(c)\setminus E_r$, so $|N|=\pi\alpha$. Its boundary consists of the part of the circle outside $E_r$, of length $T-b$, and of $\partial E_r\cap B_r(c)$, of length $\ell_i$. We claim

$$\ell_i\ge T-b-\frac{\pi\alpha}{r\,m^*}. \tag{4.4}$$

*Main field.* Let $m^*=1-g-\bar t>0$. The field $(x-c)/|x-c|$ has norm one and divergence $1/|x-c|$. Its flux through the circular part is $T-b$, and through the other part at least $-\ell_i$. The singularity at $c$ is integrable, and removing a disk of radius $\varepsilon$ changes the flux by at most $2\pi\varepsilon$. So Gauss-Green, summed over all components of $N$, gives $T-b-\ell_i\le\int_N|x-c|^{-1}$. The set $N$ misses the inscribed disk, so $|x-c'|\ge(1-g)r$ on $N$ and $|x-c|\ge(1-g-\bar t)r=m^*r$. The integral is therefore at most $\pi\alpha/(rm^*)$.

*Fallback field.* The field $(x-c)/r$ has norm at most one in $B_r(c)$ and divergence $2/r$. The same flux computation gives $T-b-\ell_i\le2\pi\alpha/r$, which is (4.4) with $m^*=\frac12$. It uses no information about the distance between the centers. This is a bound on the flux deficit $T-b-\ell_i$, not on the integral of $|x-c|^{-1}$.

**Step 4 (combination).** From (4.3) and $p+\beta=\alpha'/r$ we get $x/T=b/T+(p+\beta)/2$. From (4.4) and $L\ge T$,

$$\frac{\ell_o}L\le\frac{\ell_o}T=\frac{L-\ell_i}T\le\sigma+\frac bT+\frac\beta{2m^*}.$$

Subtracting gives $\delta\ge\frac12(p+\beta)-\sigma-\beta/(2m^*)$, which is (4.2). In the degenerate cases of Step 2, $\delta=0$ equals $x/T-\ell_o/L$, so the same computation applies. QED

### 4.1 The distance between the centers

Scale to $r=1$ and write $\rho=1-g$ and $t=|c-c'|$. The inscribed disk lies in $E$, so

$$|B_\rho(c')\setminus B_1(c)|\le|E\setminus B_1(c)|=\pi\beta . \tag{4.5}$$

The area on the left is nondecreasing in $t$. To see this, slice both disks by lines parallel to $c'-c$. Each slice is a pair of intervals, whose overlap does not increase as their midpoints separate. The area is also nondecreasing in $\rho$. Therefore:

> **Crescent test.** If $0<\rho_0\le1-g$, $\beta\le\beta_0$, and $|B_{\rho_0}(t_0e_1)\setminus B_1(0)|>\pi\beta_0$, then $|c-c'|<t_0$.

One successful test is enough, so $\bar t=t_0$ is allowed. The verifiers evaluate the crescent differently.

* *Verifier 2* uses the exact area $\pi\rho^2-\bigl(\rho^2\arccos\frac{t^2+\rho^2-1}{2t\rho}+\arccos\frac{t^2+1-\rho^2}{2t}-\frac12\sqrt{(1+\rho-t)(t+\rho-1)(t+1-\rho)(t+\rho+1)}\bigr)$ for $1-\rho<t<1+\rho$.
* *Verifier 1* uses a lower bound. Put $k=\frac12(1-\rho^2+t^2)$ and suppose $0<k<t$. In polar coordinates $(R,\theta)$ around $c$, with $c'$ in direction $0$, a point lies in $B_\rho(c')$ exactly when $R^2-1\le2Rt\cos\theta-2k$. If $t\cos\theta>k$ and $1<R^2<1+2(t\cos\theta-k)$, this holds. Integrating $\frac12(R^2-1)$ over $|\theta|<\arccos(k/t)$,

$$|B_\rho(c')\setminus B_1(c)|\ge\int_{|\theta|<\arccos(k/t)}(t\cos\theta-k)\,d\theta=2\Bigl(\sqrt{t^2-k^2}-k\arccos\frac kt\Bigr). \tag{4.6}$$

---

## 5. Lemma D: the Riccati principle

A **certificate row** consists of rationals $0<a<1$, radii $R_0<R_1<\cdots<R_n=1$ with $a\le R_0$, and heights $0=P_0<P_1<\cdots<P_n$. Let $P$ be the piecewise linear function on $[R_0,1]$ with $P(R_i)=P_i$. Put $\hat y=\min(y,a)$.

**Lemma D.** Suppose that, for almost every $r\in[R_0,1]$ and every $s\in[1,s_*]$,

$$w_s(r)F(q(r))\ge\bigl(P\hat y^2\bigr)'(r). \tag{5.1}$$

Then $1-1/s\ge P(1)\min(\alpha(1),a)^2$.

*Proof.* If $s\ge s_*$ this is Section 2.2. Otherwise use (2.5). Its integrand is nonnegative, so the part on $(0,R_0)$ can be dropped. On $[R_0,1]$ the function $y=\alpha/r$ is Lipschitz, so $P\hat y^2$ is absolutely continuous. Integrate (5.1), and use $P(R_0)=0$ and $y(1)=\alpha(1)$. QED

---

## 6. Verification of (5.1) on a cell

Fix a cell $[R_1,R_2]$ of a row. **Both radial endpoints are needed**, in opposite directions:

$$b_-=\frac a{R_2}\ \text{(lower bounds on the defect)},\qquad b_+=\frac a{R_1}\le1\ \text{(upper bounds on the penalty)} .$$

An earlier draft used $a/R_1$ in both places, which skipped admissible values of $g$. That error was real: it accepted a cell in which the inequality fails, and the self-tests of both verifiers replay that cell. With $W$ from (2.6) put

$$H=\frac{P(R_2)\,a}W,\qquad D=\frac{P'a^2}W .$$

The verifiers check, with outward rounding,

$$0<H<\tfrac1{25},\quad D\ge0,\quad D+4H<\tfrac{20}{41},\quad D+\tfrac{13}2H<2,\quad D<\frac{b_-^2}{4+b_-^2}. \tag{6.1}$$

**6.1 Holes.** If $E_r$ has a hole, then $q\ge1/s$ and $F(q)\ge1/(1+s)\ge20/41$, since $s\le21/20$. If $y<a$, write $y=ha$ with $0\le h<1$. As $p\le2$, the right side of (5.1) divided by $W$ is at most $Dh^2+2Hhp^+\le D+4H$. If $y\ge a$ it is at most $D$, as in 6.2. So (6.1) suffices.

**6.2 Clipped region $y\ge a$, no holes.** Here $\hat y=a$. The derivative of the Lipschitz function $\hat y$ vanishes almost everywhere on $\{y\ge a\}$, including almost everywhere on $\{y=a\}$. So the right side of (5.1) is $P'a^2$. By (4.1), $2g\ge\beta=y/r\ge a/R_2=b_-$, so $g\ge b_-/2$. Lemma B gives $q\ge2\sigma\ge b_-^2/4$ in both of its cases, as $b_-\le1$. Thus $F(q)\ge b_-^2/(4+b_-^2)>D$.

**6.3 The case $y=0$.** Then $(P\hat y^2)'=P'y^2+2Pyp=0$ and (5.1) is trivial.

**6.4 Large $q$.** If $q\ge1$, then $F(q)\ge\frac12>D+4H$.

**6.5 Main case: no holes, $0<y<a$, $q<1$.** Put

$$h=\frac ya\in(0,1),\quad G=\frac gh,\quad d=\frac{|\delta|}h,\quad X=\frac1{m^*}-1\in[0,1].$$

Here $\beta=y/r\in[hb_-,hb_+]$. By (4.2), $p\le2hd+2\sigma+hb_+X$. This upper bound is nonnegative, so $P(r)$ may be replaced by $P(R_2)$ whatever the sign of $p$. It is enough that

$$F(2\sigma+4h^2d^2)\ge Dh^2+2Hh\,(2hd+2\sigma+hb_+X). \tag{6.2}$$

*Lowering $\sigma$.* Keep $X$ fixed. Since $2\sigma+4h^2d^2\le q<1$, the derivative of left minus right in $\sigma$ is at least $\frac24-4Hh>0$. So $\sigma$ may be replaced by any lower bound of the form $h^2S$ with $\sigma\ge h^2S$. (If (6.2) holds for the smaller value it holds for $\sigma$.)

*Scaling.* Divide by $h^2$. Concavity of $F$ and $F(0)=0$ give $F(h^2\zeta)\ge h^2F(\zeta)$ for $0\le h\le1$. If $h\le u$, it is therefore enough that

$$\Phi(d):=F(2S+4d^2)-4Hd-4HuS-D\ \ge\ 2Hb_+X\qquad\text{for }0\le d\le1, \tag{6.3}$$

together with the range $d>1$. *For $d>1$*: put $\zeta=2S+4d^2$. As $h^2\zeta<1$, $F(h^2\zeta)/h^2\ge\zeta/2\ge2d^2$. The right side is at most $D+4Hd+4HS+2H\le(D+\frac{13}2H)d$, using $S\le\frac18$. So (6.1) suffices.

*Which pairs $(h,G)$ occur.* This is not decided by scaling one admissible tuple down. Instead all pairs are covered. From (4.1), $hb_-\le\beta\le2g-g^2$, so $g\ge1-\sqrt{1-hb_-}$, that is

$$G\ge\frac{b_-}{1+\sqrt{1-hb_-}}, \tag{6.4}$$

which increases with $h$. Two ranges remain.

* **Tail, $G\ge\frac12$.** Then $\sigma\ge h^2/8$: for $g\le\frac12$ use $\sigma\ge g^2/2$, and for $g>\frac12$ use $\sigma\ge\frac14$. Take $S=\frac18$, $u=1$, $X\le1$, and check (6.3) once.
* **Boxes.** Cover the pairs with $h\in[l,u]$, $G\in[A,B]\subset[0,\frac12]$. Here $g=hG\le\frac12$, so $\sigma/h^2\ge G^2/(2(1-hG))\ge A^2/(2(1-lA))$. Take
$$S=\min\Bigl(\frac18,\ \frac{A^2}{2(1-lA)}\Bigr).$$
  If (6.3) holds with $X=1$, the box is done. Otherwise run the crescent test of Section 4.1 with $\rho_0=1-uB$ and $\beta_0=ub_+$ at some $t_0<1-uB$. When it succeeds,
$$X\le\frac1{1-uB-t_0}-1 ,$$
  and (6.3) is checked with this value. If that fails, the box is bisected. Reaching the depth limit is an error, never an acceptance.

The value $t_0$ is only a guess, and it is always rechecked with certified arithmetic. Verifier 1 cuts $h$ into 16 slices and bisects in $G$, starting from (6.4) at $h=l$. Verifier 2 bisects rectangles in $(h,G)$ and discards one only if (6.4) certifies it empty.

**6.6 The minimum over $d$.** Put $z=1+2S\le\frac54$.

* *Verifier 1.* We have $F(2S+4d^2)-F(2S)=\dfrac{4d^2}{z(z+4d^2)}$. For $0\le d\le\frac1{20}$ this is at least $4d^2/[z(z+\frac1{100})]$, and completing the square against $-4Hd$ gives
$$\Phi(d)\ge\frac{2S}z-H^2z\Bigl(z+\frac1{100}\Bigr)-4HuS-D . \tag{6.5}$$
  On $[\frac1{20},1]$ we have $\Phi'(d)=8d/(z+4d^2)^2-4H$. The first term rises and then falls, so its minimum is at an endpoint. For $z\le\frac54$ both endpoint values exceed $0.16>4H$. So $\Phi$ increases there and (6.5) holds on all of $[0,1]$.
* *Verifier 2.* $F$ is concave, so on each of $[0,\frac1{25}]$, $[\frac1{25},\frac15]$, $[\frac15,1]$ the function $F(2S+4d^2)$ lies above its chord in the variable $d^2$. What is left is a convex quadratic in $d$. Its minimum is taken at the left end when the vertex is certified to lie to the left, and the unconstrained minimum is used otherwise.

If all boxes of all cells pass, Lemma D gives (2.2) for the row.

---

## 7. Lemma E: packing and the dual bound

**Units.** Rescale the plane so that a disk with first eigenvalue $\lambda_n$ has radius one. Let $N=N(u_n)$ and define $v$ by $|Q|=\pi vN$. The nodal domain $G_i$ has area $\pi s_i$ with $s_i\ge1$. Let $\alpha_i=\alpha_i(1)\in[0,1]$ be its area distance in the scale of Section 1, so that $|G_i\setminus B_{\sqrt{s_i}}(c_i)|=\pi s_i\alpha_i$ for an optimal center $c_i$.

For $x>0$ let $H(x)$ be the fraction of the unit disk covered by a concentric regular hexagon of area $\pi x$.

**Moment theorem** (L. Fejes Toth; proof in [Gru]). *Let $f:[0,\infty)\to\mathbb R$ be nondecreasing and let $K$ be a convex polygon with 3, 4, 5 or 6 sides. For every set $\mathcal P$ of $N$ points in the plane,*
$$\int_K\min_{p\in\mathcal P}f(|x-p|)\,dx\ \ge\ N\int_{K_N}f(|x|)\,dx,$$
*where $K_N$ is the regular hexagon with center $0$ and area $|K|/N$.*

A square qualifies, and the points may lie anywhere in the plane. There is no boundary error term.

**Lemma E.** Let $\tau>0$ and $o_i=\max_c|G_i\cap B_{\sqrt\tau}(c)|/\pi$. Then

$$\sum_io_i\le N\tau H(v/\tau),\qquad o_i\ge\min(s_i,\tau)-s_i\alpha_i. \tag{7.1}$$

*Proof.* Let $c_i^*$ attain $o_i$. If some of these centers coincide, add arbitrary points to reach $N$ distinct ones. Apply the theorem to the nondecreasing function $f=1_{(\sqrt\tau,\infty)}$. The left side is the area of $Q$ not covered by the disks $B_{\sqrt\tau}$. Subtracting from $|Q|=N|K_N|$, the covered area is at most $N|K_N\cap B_{\sqrt\tau}(0)|=\pi N\tau H(v/\tau)$. The sets $G_i\cap B_{\sqrt\tau}(c_i^*)$ are disjoint, because the $G_i$ are, and they lie in the covered part.

For the second claim use the center $c_i$. Both differences between $G_i$ and $B_{\sqrt{s_i}}(c_i)$ have area $\pi s_i\alpha_i$. If $s_i\le\tau$, the larger disk keeps the overlap, so $o_i\ge s_i-s_i\alpha_i$. If $s_i>\tau$, then $B_{\sqrt\tau}(c_i)\setminus G_i\subset B_{\sqrt{s_i}}(c_i)\setminus G_i$, so the smaller disk loses at most $\pi s_i\alpha_i$ and $o_i\ge\tau-s_i\alpha_i$. QED

**The dual.** Let $0<\kappa\le1$. Then $1-\kappa\alpha_i\ge0$, so by (7.1) and any lower bound $S\le s_i$,

$$s_i+\kappa o_i\ge s_i(1-\kappa\alpha_i)+\kappa\min(s_i,\tau)\ge S(1-\kappa\alpha_i)+\kappa\min(S,\tau).$$

This step needs $\kappa\alpha_i\le1$, which is why $\kappa$ is restricted. Since $\sum s_i\le vN$,

$$\Psi(v):=v+\kappa\tau H(v/\tau)\ \ge\ \mathcal M:=\inf_{0\le\alpha\le1}\bigl\{S(\alpha)(1-\kappa\alpha)+\kappa\min(S(\alpha),\tau)\bigr\}. \tag{7.2}$$

**The function $S(\alpha)$.** Let the rows have thresholds $0=a_0<a_1<\cdots<a_K$ and terminal heights $P^{(k)}$. Add a dummy row $a_{K+1}=1$, $P^{(K+1)}=0$, which claims nothing. For $x\le\alpha\le y$ inside $[a_{k-1},a_k]$, the bound (2.2) for the rows gives

$$1-\frac1s\ge\mathcal G:=\max\Bigl(\max_{j<k}P^{(j)}a_j^2,\ P^{(k)}x^2\Bigr),\qquad s\ge S:=\frac1{1-\mathcal G}.$$

On this interval the quantity in (7.2) is at least $S(1-\kappa y)+\kappa\min(S,\tau)$. The verifiers cover all of $[0,1]$ by such intervals. This is a covering, not sampling.

**The target.** Take $C=\frac{553}{800}$, $\tau=\frac{2001}{2000}$, $\kappa=\frac{13}{500}$, $v_*=4/(j_0^2C)$. The hexagon of area $\pi v_*/\tau$ has apothem $\eta$ with $\eta^2=\pi v_*/(2\sqrt3\,\tau)$. The verifiers check $\frac34<\eta^2<1$. Then the unit disk sticks out of the hexagon in exactly six disjoint caps, and

$$H(v_*/\tau)=1-\frac6\pi\bigl(\arccos\eta-\eta\sqrt{1-\eta^2}\bigr).$$

Their certified lower bounds for the margin, listed in Section 8, both give

$$\mathcal M>\Psi(v_*)+2.5\cdot10^{-6}. \tag{7.3}$$

**Conclusion.** $H$ is nondecreasing, by inclusion of the hexagons, and continuous. So $\Psi$ is continuous and strictly increasing. By (7.2) and (7.3), $\Psi(v)>\Psi(v_*)+2.5\cdot10^{-6}$ for every eigenfunction, hence $v>v_*$. Undoing the scaling, $v=\lambda_n|Q|/(\pi j_0^2N(u_n))$, so

$$\frac{N(u_n)}n=\frac{\lambda_n|Q|}{\pi j_0^2\,v\,n}<\frac{\lambda_n|Q|}{4\pi n}\cdot\frac4{j_0^2v_*}=\frac{\lambda_n|Q|}{4\pi n}\cdot\frac{553}{800}.$$

Weyl's law gives $\lambda_n|Q|/(4\pi n)\to1$. This holds for every eigenbasis and proves the theorem. QED

**Remark.** In the reference case where all areas equal the hexagon area and $v=\tau=1$, the missing fraction is $1-H(1)=0.03723\ldots$. For general nodal domains the argument only gives the weighted statement (7.2), with $s_i\alpha_i$, $\min(s_i,\tau)$ and $H(v/\tau)$ kept. It does not say that the plain average of the $\alpha_i$ is at least $0.03723$.

---

## 8. The certificate and the two verifiers

`cert.json` holds the claim $553/800$, $\tau$, $\kappa$ and 22 rows with 131 nodes each. Every number is a string with an exact fraction in lowest terms. The rows were found by a floating-point search and then rounded to these fractions. How they were found has no bearing on the proof, because both programs recheck every inequality. The first draft had three more rows, with $a=0.016$, $0.021$ and $0.025$. The first two fail the repaired check of Section 6, and the dual needs none of the three, so they were removed.

| Step | `verify_v1.py` | `verify_v2_arb.py` |
| --- | --- | --- |
| Arithmetic | Python integers, 128 fractional bits, outward rounding | Arb balls, 160 bits (python-flint) |
| $J_0,J_1,\pi$, arccos | own alternating series, Machin formula, arctan halving | Arb functions |
| $j_0$ | fixed bracket, sign check | certified bisection |
| $\int t/m^2$ | trapezoid bound, no $Y_1$ | closed form with $Y_1/J_1$ |
| Crescent | lower bound (4.6) | exact two-disk area |
| Cover of $(h,G)$ | 16 slices, bisection in $G$ | rectangles, bisection in both |
| Minimum over $d$ | completed square (6.5) | chords of $F$ |
| Dual | 200 intervals per row | adaptive bisection |
| Cells | 2,860 | 2,860 |
| Boxes | 88,106 | 106,586 |
| Certified dual margin | $>2.6696\cdot10^{-6}$ | $>2.5033\cdot10^{-6}$ |

The margins differ because verifier 2 stops subdividing an interval once its margin exceeds $2.5\cdot10^{-6}$.

Both programs first validate the file: equal lengths of $R$ and $P$, strictly increasing radii and heights, $P_0=0$, last radius $1$, $0<a\le R_0$, increasing thresholds, $P(1)a^2<1$, the cap (2.3), $0<\kappa\le1$, and the exact claim. Every cell is checked, so the terminal height used in the dual is never an unchecked number. Failures raise explicit errors and do not depend on `assert`. Each program has a `--self-test` mode with 27 hostile inputs, all of which have to be rejected at the expected stage.

The two programs share the certificate and the inequalities of this document. They share no code. Agreement between them guards against programming errors, not against an error in Sections 1 to 7.

---

## 9. Provenance and AI assistance

This work was directed by Ricardo Pinho and produced with AI systems. The argument, the search for the certificate, the proof text and both verifiers were written by AI. A first version was reviewed adversarially by a model from another vendor (GPT-6.3 Astra), which rejected it. This text and the verifiers were then rewritten, with Claude (Opus 5.6), to repair the findings:

| Finding | Severity | Where it is repaired |
| --- | --- | --- |
| Wrong radial endpoint in the lower bound for $g$, with an explicit failing cell | critical | Section 6, $b_-=a/R_2$ and $b_+=a/R_1$, inequality (6.4) |
| Bessel comparison false for large $s$ | major | Section 2.2, cap before comparison |
| Scaling argument incomplete, clipped region missing | major | Sections 6.2 to 6.5, full cover of $(h,G)$ |
| Unchecked terminal heights and reversed intervals accepted | major | Section 8, validation and self-tests |
| Absolute continuity and uniform weight not justified | major | Sections 1 and 2.5 |
| Wording for nested holes | minor | Section 3, proof of part 2 |
| Degenerate Cauchy-Schwarz cases, calibration fallback, crescent estimate | minor | Section 4, Steps 2 and 3, Section 4.1 |
| Dual substitution needs $\kappa\le1$ | minor | Section 7 |
| Rounding of endpoints, undecided comparisons | minor | Section 8, exact input, certified comparisons only |
| Reading of $1-H(1)$ as an average asymmetry | minor | Section 7, remark |

The repaired version has not been reviewed again by a separate party, and no human referee has checked it. No claim of priority or optimality is made.

---

## References

* [Ple1956] A. Pleijel, *Remarks on Courant's nodal line theorem*, Comm. Pure Appl. Math. 9 (1956), 543-550.
* [Bou2015] J. Bourgain, *On Pleijel's nodal domain theorem*, Int. Math. Res. Not. IMRN 2015, no. 6, 1601-1612.
* [Col2026-114a] T. Coleman, *Certified upper bound for the Pleijel constant of the square*, 2026, https://github.com/c1theo/c114a-pleijel-certificate. The multi-component perimeter inequality and the hole argument in Section 3 follow Lemmas 1 and 2 there.
* [DLMF] NIST Digital Library of Mathematical Functions, https://dlmf.nist.gov/, 10.5 (Wronskians) and 10.21 (zeros and products).
* [FT] L. Fejes Toth, *Lagerungen in der Ebene, auf der Kugel und im Raum*, 2nd ed., Springer, 1972.
* [Gru] P. M. Gruber, *A short analytic proof of Fejes Toth's theorem on sums of moments*, https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf. The theorem is on page 1.
* [Oss1978] R. Osserman, *The isoperimetric inequality*, Bull. Amer. Math. Soc. 84 (1978), 1182-1238.
* [Oss1979] R. Osserman, *Bonnesen-style isoperimetric inequalities*, Amer. Math. Monthly 86 (1979), 1-29.
* [SzN1959] B. Sz.-Nagy, *Ueber Parallelmengen nichtkonvexer ebener Bereiche*, Acta Sci. Math. (Szeged) 20 (1959), 36-47.
