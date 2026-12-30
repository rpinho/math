# C_22e · Least Möbius energy of a nontrivial knot

Let $E_* = 4 + \pi^2 \frac{15u^3 - u^2 + u + 1}{u\sqrt{1 + 2u - 15u^2}}$, where $u \in (0, 1/3)$ is the unique root of $-225u^5 + 45u^4 + 44u^3 + 28u^2 - 3u - 1 = 0$. The following strict bounds are adjacent at 250 places after the decimal point and hold unconditionally for $E_*$. Applying them as a two-sided enclosure of $C_{22e}$ is conditional on Theorem 1.1 of [Schoen2026-22e], an unverified preprint marked `*` in the [Tao constants entry for 22e](https://teorth.github.io/optimizationproblems/constants/22e.html) (while [KK1993-22e] gives only the torus-trefoil upper-bound family).

```text
74.4120428860043714387286749487128982087896326607100032021767504351804798938992341136952187307895728310679249601834291992734805643209003029349068044492976001951968572702024544843782612998247801425516622253857042980758086112376990668938213711962593198466 < E_*
E_* < 74.4120428860043714387286749487128982087896326607100032021767504351804798938992341136952187307895728310679249601834291992734805643209003029349068044492976001951968572702024544843782612998247801425516622253857042980758086112376990668938213711962593198467
```

All six values in `certificate.json` are exact decimal strings. A string with
$n$ fractional digits represents the integer obtained by removing the decimal
point, divided by $10^n$. The root endpoints `u_L` and `u_U` differ by
$10^{-280}$. The tighter energy endpoints satisfy

$$
\mathrm{lower}_{250} < L_{\rm rat} < C_{22e} < U_{\rm rat} < \mathrm{upper}_{250},
\qquad U_{\rm rat}-L_{\rm rat}=10^{-260}<10^{-252}.
$$

## Run both checks

Use Python 3.8 or newer. Both programs use only the standard library and read
the certificate beside the script.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

Each prints `PASS` on success and raises `RuntimeError` on a failed check.
The primary verifier also shifts each pair one unit in both directions and
requires all six altered certificates to fail.

## Mathematical input

The certificate takes the formula supplied from `constants/22e.md`
([Schoen2026-22e], [KK1993-22e]) as its premise. It certifies the numerical
evaluation. The geometric identification of the minimum is assumed.

$$
P(x)=-225x^5+45x^4+44x^3+28x^2-3x-1,\qquad P(u)=0,\quad 0<u<1/3,
$$

$$
C_{22e}=4+\pi^2\frac{15u^3-u^2+u+1}{u\sqrt{1+2u-15u^2}}.
$$

### Primary proof

The correct crossing is $P(u_L)<0<P(u_U)$. The verifier checks these signs
after clearing denominators. Since $P'(0)=-3$, the polynomial itself initially
decreases. On the full interval the sign-preserving quotient satisfies

$$
(P(x)/x^2)'=2/x^3+3/x^2+44+90x-675x^2>54+27+44-75=50.
$$

This proves uniqueness. Consecutive alternating sums bound each arctangent in
Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$. Rational interval
arithmetic bounds the numerator and radicand term by term. Integer square
roots, checked by squaring, bound the radical on a grid of spacing $10^{-300}$.

### Independent proof

With $x=t/(3(1+t))$, positive $t$ covers the root domain exactly once.
The transformed polynomial

$$
27(1+t)^5P(x)=64t^5+112t^4-136t^3-294t^2-162t-27
$$

has one sign change. Descartes' rule and opposite signs at 0 and 2 give
exactly one positive root. Bisection isolates it to width $2^{-1200}$ before
the verifier reads the certificate.

For $y(z)=2\arcsin^2(z/2)$, the equation $(4-z^2)y''-zy'=4$ with
$y(0)=y'(0)=0$ gives the series below by matching coefficients at zero
and evaluating at $z=1$.

$$
\pi^2=18\sum_{k=1}^{\infty}\frac{1}{k^2\binom{2k}{k}}.
$$

Term ratios are below $1/4$, so the tail after 640 terms is at most
$12/4^{640}$. The verifier accounts for every rounding at 1200 binary
fractional bits. It checks both energy intervals by cross multiplication
using the increasing positive numerator and denominator in

$$
(C_{22e}-4)^2=\pi^4\frac{(9+30t+32t^2+16t^3)^2}{3t^2(1+t)^2(3+8t)}.
$$
