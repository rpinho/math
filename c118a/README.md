# Tao constant 118a | Weighted Hilbert inequality constant

Conditional on [LM2026], Theorem 1.1, the certificate proves $L<C_{118}<U$ with $U-L=10^{-260}$. That theorem is unrefereed and is marked `*` in [Tao's entry 118a](https://teorth.github.io/optimizationproblems/constants/118a.html); what is proved here unconditionally is the enclosure $L < \min_{t>0} \max\{\lambda_{\max}(H_{42}(t)), \lambda_{\max}(H_{43}(t))\} < U$. The adjacent 250-place table bounds are shown below. The lower one is also the value rounded to nearest at 250 decimal places.

**Lower bound and nearest value**

```text
3.1581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452793842278160486478798074029162797048155470709929219800001764414713290580679940071061229239834237417984309842251887693598298502269686946192328228087666
```

**Upper bound**

```text
3.1581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452793842278160486478798074029162797048155470709929219800001764414713290580679940071061229239834237417984309842251887693598298502269686946192328228087667
```

The exact endpoints in `certificate.json` both start with the displayed
lower bound. Appending `3751870315` gives $L$ and appending `3751870316`
gives $U$. Both verifiers check the width, the two adjacent decimal
bounds and the rounding interval using exact arithmetic.

## Reproduce the checks

Use Python 3.9 or later. Both programs use only the standard library.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

Each program reads the adjacent `certificate.json` by default and accepts
an optional certificate filename. A successful run ends with a PASS
report and exit code zero. All checks remain active under optimization.

## Mathematical input

The input is the minimax identity from [LM2026], Theorem 1.1, as given
in Tao's entry 118a. With $D_{jj}=1/j+1/(n+1-j)$, $K_{jj}=0$,
$K_{jk}=i/(j-k)$ for $j\ne k$, and $\mathbf 1$ the all-ones vector, it reads

$$
H_n(t)=tD+\frac{\mathbf 1\mathbf 1^*}{(n+1)t}+K,\qquad
C_{118}=\min_{t>0}\max_{n\in\{42,43\}}\lambda_{\max}(H_n(t)).
$$

Here $D$ is diagonal and indices start at one. The certificate takes
this identity as given. It needs no assumption about the location of
the optimizer or the multiplicity of any eigenvalue.

The decimal strings `t0`, `L` and `U` encode exact rationals with 280,
260 and 260 fractional digits. Each entry of `v_42` or `v_43` is a pair
of integer strings $[x_j,y_j]$ representing $x_j+i y_j$. To find these
data, a numerical Newton iteration located the simultaneous eigenvalue
crossing. With final coordinate fixed to one, the leading block of each
shifted matrix gave the remaining coordinates. The vectors were scaled
by $10^{155}$ and rounded to Gaussian integers. Only the stored rational
data enter the proofs.

## Primary proof

### Upper bound at one parameter

For each size the program encloses $M=UI-H_n(t_0)$ and eliminates one
Hermitian pivot at a time. With pivot $p=M_{kk}$ the trailing update is

$$
M_{ij}\gets M_{ij}-M_{ik}\overline{M_{jk}}/p.
$$

Real and imaginary intervals have integer endpoints in units of
$2^{-1280}$. Products take the extrema of all four endpoint products
at double scale. Division by a strictly positive pivot rounds outward
by integer floor and ceiling, restoring the original scale. Hermitian
symmetry keeps each exact diagonal real. Strict positivity of all
42 and 43 pivot lower endpoints proves both matrices positive definite
by $LDL^*$. Thus the maximum at this single $t_0$ is strictly below $U$.

### Global lower bound

For $v=x+i y$ and $N=v^*v>0$, the Rayleigh quotient is
$r(t)=at+b/t+c$, where

$$
a=\frac{v^*Dv}{N},\qquad
b=\frac{|\sum_j v_j|^2}{(n+1)N},\qquad
c=\frac{2}{N}\sum_{j>k}\frac{y_jx_k-x_jy_k}{j-k}.
$$

In general $b$ can vanish when the coordinates sum to zero. Both
stored witnesses give $b>0$ by exact calculation. In particular
$r'(t)=a-b/t^2$ is increasing.

Set $l=t_0-10^{-270}$ and $h=t_0+10^{-270}$. Rational comparisons give

$$
r_{42}'(l)>0,\quad r_{43}'(h)<0,\quad
L<r_{42}(l)<r_{43}(l),\quad L<r_{43}(h)<r_{42}(h).
$$

These inequalities isolate a unique crossing $s$ in $(l,h)$ of the two
witness quotients. It is the root there of the quadratic
$t(r_{42}(t)-r_{43}(t))$. For $0<t<s$, $r_{43}(t)>r_{43}(s)$.
For $t>s$, $r_{42}(t)>r_{42}(s)$. Thus their maximum has global minimum
$r_{42}(s)=r_{43}(s)>L$. Each largest eigenvalue dominates its own
quotient, proving the required uniform lower bound.

The six built-in negative controls require rejection of $L$ as the
upper bound for each size, $U$ as the lower bound, swapped slope roles,
a zero vector and a changed rounding digit.

## Independent proof

The second implementation uses interleaved real and imaginary
coordinates. It replaces each complex entry $x+i y$ by the real block
$\left(\begin{smallmatrix}x&-y\\y&x\end{smallmatrix}\right)$.
For $t=p/q$, $D_0=10^{260}$ and $m=\operatorname{lcm}(1,\ldots,n+1)$,
it builds the integer matrix representing
$pqD_0m(H_n(p/q)-zI)$ for an endpoint $z$.

For the upper bound, negate this matrix at $z=U$ and $t=t_0$ to get
$M$. A rounded Gram-Schmidt search proposes an integer triangular
matrix $R$. The program checks its diagonal is nonzero and independently
recomputes every entry of $G=RMR^T$ in integers. For every row in dimensions
84 and 86 it verifies

$$
G_{ii}>\sum_{j\ne i}|G_{ij}|.
$$

Symmetry and Gershgorin's theorem give positive definiteness, which
passes through the invertible congruence to $M$. No accuracy guarantee
for the basis search is needed.

For the lower bound the real forms at $t=1,2,3$ with $q=1$ and $z=L$
give, by exact interpolation, the quadratics

$$
P_n(t)=2D_0m N t(r_n(t)-L).
$$

The verifier chooses positive integer weights $w_{42}, w_{43}$ proportional to
$-P_{43}'(t_0)$ and $P_{42}'(t_0)$, respectively. Their weighted sum
$A t^2+B t+C$ has $A>0$ and $B^2-4AC<0$. For $t>0$,
dividing the weighted sum by $t$ gives
$At+B+C/t\ge 2\sqrt{AC}+B>0$. Dividing again by the positive constant
$\sum_n 2w_n D_0 m_n N_n$ gives a weighted average of $r_n(t)-L$
with a uniform positive lower bound. The larger quotient therefore
exceeds $L$ by at least that same bound. This proof uses no crossing
bracket or eigenvalue approximations.
