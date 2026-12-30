# C_80a | Zero-margin Ising perceptron

The scalar Krauth–Mézard / Gardner root satisfies
$A/10^{250}<\alpha_\star<(A+1)/10^{250}$.
Concatenate the five 50-digit lines below to obtain the integer $A$.

```text
83307859973957923368908689326696590805213275026266
44995121153545894613629680905334138135980275498722
41168879058498888771517195356754223052799861449306
45206720146338300248072522661700524024220582555138
03464851823794633250496308603026786962754463281388
```

The width is exactly $10^{-250}$, a factor of $10^{190}$ smaller than the
[NW2026-80a bracket](https://github.com/d3lefts/d3lefts/blob/c892a8869418dd07ad777283cf68a6488ec6858b/research/optimization-constants/2026-12-17/replays-e/80a.zip).
Both endpoints lie strictly inside the
[Tir2026-80a-v2 interval](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_80a_v2)
of width $10^{-100}$. These comparisons serve only as consistency checks.

**Scope.** The numerical proof concerns the scalar root. Its identification
with the specified Gardner branch uses [DS2025, Proposition 1.3 and (153)](https://arxiv.org/pdf/1809.07742).
Interpreting it as the random Ising perceptron capacity additionally inherits
[Shm2026, Theorem 1.1](https://arxiv.org/pdf/2607.11010), including that
work's computer-assisted hypotheses. This package does not replay the
high-dimensional capacity argument or its other numerical conditions.

## Replay

Use Python 3.10 or later. The primary checker loads the native FLINT 3 shared
library through `ctypes.util.find_library("flint")` on a 64-bit Unix system
with 64-bit C longs. For example, Homebrew provides it via `brew install flint`.
The independent checker needs only the standard library. Neither imports
the other or requires Python packages, precomputed nodes or network access.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

Each script reads the adjacent `certificate.json` by default and accepts an
optional certificate filename. A successful run prints `PASS` and exits
with status zero. All numerical inputs in the JSON are decimal strings.
Both scripts reject duplicate keys and perform their checks under optimization.
The primary checker also rejects ten mutated certificates, including false
sign-preserving bounds and a q interval cut short of its fixed point.

## Equations and witnesses

Write $Z\sim N(0,1)$, $\phi(t)=e^{-t^2/2}/\sqrt{2\pi}$,
$H(t)=\Phi(-t)=\operatorname{erfc}(t/\sqrt2)/2$ and $X=\phi/H$.
With $a=\sqrt{q/(1-q)}$, define

$$
f=\mathbb E X(aZ)^2,\qquad L=\mathbb E\log H(aZ),\qquad
R=\widehat q=\frac{\alpha f}{1-q},\qquad b=\sqrt R.
$$

$$
P(R)=\mathbb E\tanh^2(bZ),\qquad C(R)=\mathbb E\log(2\cosh(bZ)).
$$

$$
\Psi(\alpha,q)=P(R),\qquad F=\Psi-q,\qquad
G_{\rm ising}=C(R)+\alpha L-\tfrac12(1-q)R.
$$

Reflection of $Z$ replaces $H(aZ)$ by $\Phi(aZ)$ in both expectations.
The $\log 2$ term is included once in $C$. These are the zero-margin
specializations of [Ding and Sun, equations (2) to (4)](https://arxiv.org/pdf/1809.07742#page=2).

The arrays `q_L` and `q_U` enclose the fixed points at their respective
loads. Each has width $2\times10^{-255}$. The following strict bounds are
checked against the certificate by each program.

| Quantity | Lower bound | Upper bound |
| --- | ---: | ---: |
| $\partial_q\Psi$ on the rectangle below | 0.743523987986 | 0.743523987987 |
| $F$ at each left q endpoint | $2.56\times10^{-256}$ | $2.57\times10^{-256}$ |
| $F$ at each right q endpoint | $-2.57\times10^{-256}$ | $-2.56\times10^{-256}$ |
| $G(\alpha_L,q)$ throughout `q_L` | $2.88\times10^{-251}$ | $2.90\times10^{-251}$ |
| $G(\alpha_U,q)$ throughout `q_U` | $-8.00\times10^{-251}$ | $-7.96\times10^{-251}$ |

The rectangle runs from the lower load to
$\alpha_0=0.83307859973957923368908690$, and from the left edge of
`q_L` to $0.56394908008456163626046972395$. Both programs check
$\partial_\alpha\Psi>0$ there. They also verify the historical q bracket
$(0.56394908008456163626046972390,0.56394908008456163626046972395)$
at $\alpha_0$ from [Tir2026-80a](https://github.com/theslyprofessor/ising-perceptron-c80a-26digit/tree/9df68514a1d80d45316e531f91233f7b58242be4).
At the zero of $G$ the overlap instead begins
$0.563949080084561636260469718567\ldots$.

Indeed, for every load between the new endpoints, $F$ has opposite
signs at the outer q edges by load monotonicity. Since $F_q<0$, there
is a unique fixed point in that interval. It varies smoothly and increases
with load. This rectangle lies within (153) of DS2025.

Gaussian integration by parts and $X'(u)=X(u)(X(u)-u)$ give
$\mathbb E[ZX(aZ)]=a f/(1+a^2)$, whence $L_q=-f/[2(1-q)]$.
Likewise $C'(R)=(1-P(R))/2$. The polynomial bounds below justify
differentiation under the integrals. Consequently

$$
G_q=-F R_q/2,\qquad G_\alpha=L-F R_\alpha/2.
$$

On the fixed-point branch the total derivative of $G$ in load is $L$.
Jensen's inequality gives $L\le\log\mathbb E H(aZ)=-\log 2$.
Thus the sign change isolates a unique zero. Even half the load interval
decreases the entropy by at least $(\log 2)10^{-250}/2$, exceeding the
certified upper bound at the left. Hence $A/10^{250}$ is also the value
rounded to nearest at 250 decimal places.

## Analytic estimates

Here are the bounds used to turn finite sums into rigorous enclosures.
The proofs use exact real inequalities. Numerical evaluation of the sums
uses outward rounding throughout.

### A strip free of singularities

For $w=x+iy$, $|y|\le 3/4$, write
$M(w)=H(w)/\phi(w)=\int_0^\infty e^{-wt-t^2/2}\,dt$.
For $x\ge0$, the inequality $|e^{-iyt}-1|\le |y|t$ gives

$$
|M(w)-M(x)|\le |y|\sqrt{2/\pi}\,M(x).
$$

The mean of $t$ in the normalized integral decreases with $x$ since
its derivative is minus the variance. At zero it equals $\sqrt{2/\pi}$.
Integrating up to $1/(1+x)$ gives $M(x)\ge e^{-3/2}/(1+x)$.
Thus $|M(w)|\ge 0.4 M(x)$. For $x\le0$, $H(x)\ge1/2$ and vertical
integration gives $|H(w)-H(x)|\le (3/4)e^{9/32}/\sqrt{2\pi}<0.41$.
It follows that $H$ has no zeros here and
$|X(w)|\le20(1+|x|)$. Continue the real logarithm from zero.
Integrating $-X$ on a straight segment gives
$|\log H(w)|\le 22(1+|x|)^2$.

For $|y|\le0.85$, $|\cosh w|\ge\cos(0.85)\cosh x$ and
$|\sinh w|\le\cosh x$. Thus $|\tanh w|\le2$ and integration gives
$|\log(2\cosh w)|\le 3(1+|x|)$. All bounds hold with room to extend
analyticity past the contours used below.

### Primary proof with Gauss–Legendre quadrature

The primary program uses 1024-bit Arb balls, including FLINT enclosures
of the Gauss nodes and weights. It pairs $z$ and $-z$ on the positive
half-line. Besides $f,L,P,C$, it integrates the derivatives
$f_a$ and $P'(R)$. Their unpaired factors before multiplication by
$\phi(z)$ are

$$
2zX(az)^2(X(az)-az),\qquad
z\tanh(bz)(1-\tanh^2(bz))/b.
$$

The program checks $1<a<1.2$ and $1<b<1.7$. Each of the 19 panels
of length 2 covering $[0,38]$ uses order $n=704$ and Bernstein ellipse
parameter $\rho=1.6$. The semiminor axis is $0.4875$, so the strip
bounds apply to both scaled arguments. On the ellipses $|z|<40$,
$|\phi(z)|<1$ and $|X(\pm az)|<1000$. Substitution bounds all
six paired integrands by $B=10^{16}$, including the derivative terms.

On each panel the Chebyshev coefficients of degree $j$ have magnitude
at most $2B\rho^{-j}$, by the Laurent expansion under
$z=\mathrm{center}+(u+u^{-1})/2$ on $|u|=\rho$.
Truncating before degree $2n$ leaves a uniform error at most
$2B\rho^{-2n}/(1-\rho^{-1})$. Gaussian quadrature is exact on
the retained polynomial. Both integration and the positive weighted
sum have norm equal to panel length. The resulting total error is at most

$$
4\cdot38 B\rho^{-2n}/(1-\rho^{-1}).
$$

For real $z\ge38$ the same estimates with $|X(\pm az)|\le1000(z/38)$
give $B(z/38)^4 e^{-z^2/2}$ as a common majorant. Its logarithmic
derivative is at most $-37$, giving a tail at most $B e^{-722}/37$.
The sum of the two errors is checked below $10^{-266}$ and added to
each computed integral.

The program evaluates the full derivative rectangle and each left q edge.
It uses $R_q=\alpha(f+a f_a/(2q))/(1-q)^2$ and the mean value theorem
to transfer $F$ to the right edges and the historical test points.
The bound $|F R_q/2|<10^{-10}$ controls variation of $G$ across each
q interval.

### Independent proof with a transformed trapezoidal sum

The second program changes variables to the field $t=aZ$ or $t=bZ$.
The four functions $X(t)^2$, $\log H(t)$, $\tanh^2(t)$ and
$\log(2\cosh t)$ are now independent of the variance $v$.
Their Gaussian density is $p_v(t)=e^{-t^2/(2v)}/\sqrt{2\pi v}$.
Differentiating it multiplies by $(t^2-v)/(2v^2)$. Both $v=q/(1-q)$
and $v=R$ are checked in $[1,3]$.

For $t=x+iy$ with $|y|\le3/4$, every one of the four integrands and
its first variance derivative is bounded by

$$
D(x)=10^8(1+|x|)^4 e^{-x^2/6}.
$$

This follows from the strip estimates, $|p_v(t)|\le e^{-x^2/6}$ and
$|(t^2-v)/(2v^2)|\le 3(1+|x|)^2$. The full integral of $D$ is
below $10^{12}$ by $(1+|x|)^4\le8(1+x^4)$ and the fourth moment 27
at variance 3.

For mesh $h=1/144$, periodize each integrand with period $h$.
Its Fourier coefficients are $1/h$ times its Fourier transform at
frequencies $2\pi j/h$. Shifting the contour to height $\pm3/4$
in the decaying direction bounds each transform by
$10^{12}\exp(-2\pi |j|(3/4)/h)$. Gaussian decay makes the vertical
ends vanish and gives absolute convergence. Evaluating the periodization
at zero and summing nonzero modes bounds the infinite trapezoid error by

$$
2\cdot10^{12}/(\exp(2\pi(3/4)/h)-1).
$$

The grid keeps both endpoints at $\pm64$ with full weight. For $x\ge64$
the logarithmic derivative of $D$ is below $-20$, so omitted nodes on
both sides contribute at most $2D(64)/20$ by integral comparison.
The program checks that the total is below $10^{-278}$ and widens all
eight sums accordingly.

The second variance derivative multiplies the density by
$(z^4-6z^2+3)/(4v^2)$, where $z=t/\sqrt v$. Each real field function
is bounded by $2400(1+z^2)$ using the earlier inequalities.
The moments $1,1,3,15$ of orders $0,2,4,6$ then bound the absolute
second derivatives of the expectations by $10^6$.
The program integrates once at each reference variance determined by
the lower load and left q edge. For variance displacement $\delta$ it
widens the linear Taylor evaluation by $5\times10^5|\delta|^2$ and
the first derivative by $10^6|\delta|$. This directly encloses $G$
on each full q interval and $F$ at all four edges.

### Integer arithmetic and special functions

The independent implementation represents intervals by two integer
multiples of $2^{-1024}$. It uses floor and ceiling division, integer
square roots, and Machin's identity
$\pi=16\arctan(1/5)-4\arctan(1/239)$ with alternating-series bounds.
Exponential arguments used to start geometric progressions have magnitude
at most $1/64$. Degree 180 leaves error below $2\cdot64^{-181}$.
Logarithms use binary rescaling and seven square roots. For the resulting
argument $s$, the code checks $0\le u=(s-1)/(s+1)\le1/128$.
It sums $256\sum_{j=0}^{79}u^{2j+1}/(2j+1)$, with omitted error below
$512\cdot128^{-161}$. Each of these truncations costs at most one
additional unit of the integer scale.

To avoid subtracting nearly equal CDF values, the checker computes $M$
backwards. Integration by parts gives $x/(1+x^2)\le M(x)\le1/x$ at
$x=64$. For $x=kh$ the exact step is

$$
M(x)=h\int_0^1 e^{-h^2(kt+t^2/2)}\,dt
       +e^{-h^2(k+1/2)}M(x+h).
$$

The integrand has coefficients $c_{-1}=0,c_0=1$ and
$j c_j=-h^2(k c_{j-1}+c_{j-2})$. On $|t|=256$ its modulus is at most
$\exp(64h\cdot256+h^2 256^2/2)<2^{170}$.
The omitted terms from degree 160 sum in absolute value on $[0,1]$
to at most $2^{170}256^{-160}/(1-1/256)<2^{-1024}$.
All initial uncertainty and rounding propagate through the recurrence.
The checker tests $M(0)\phi(0)=1/2$ for inclusion.
For the paired logarithms it uses
$\log\phi(t)+\log(M(t)(1-\phi(t)M(t)))$ and
$2(t+\log(1+e^{-2t}))$ for $t\ge0$.
