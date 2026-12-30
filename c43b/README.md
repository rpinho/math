# C_43b | Dimension-free Euclidean Steiner ratio

The two endpoints in `certificate.json` satisfy the unconditional enclosure

$$
L < \frac{\sqrt{3}}{4-\sqrt{2}}
= \frac{4\sqrt{3}+\sqrt{6}}{14} < U,
\qquad U-L=10^{-250}.
$$

```text
L = 0.6698352123613348051647906743378129185526548925641566171897086060756208889351796553474602985809738955372213690634457858031956175599881119469194575714010552247815204053669213499656806704053750335654672408520256970333517135682310444792497257731630552924
U = 0.6698352123613348051647906743378129185526548925641566171897086060756208889351796553474602985809738955372213690634457858031956175599881119469194575714010552247815204053669213499656806704053750335654672408520256970333517135682310444792497257731630552925
```

Each endpoint is a string with exactly 250 decimal places. In the [Tao constants entry for 43b](https://teorth.github.io/optimizationproblems/constants/43b.html), the upper bound $C_{43b} \le \sqrt{3}/(4-\sqrt{2})$ is proved by Chung and Gilbert [CG1976], so $C_{43b} < U$ is unconditional. Equality $C_{43b} = \sqrt{3}/(4-\sqrt{2})$, and hence the lower bound $L < C_{43b}$, depends on the matching lower bounds in [Bar2026-43b] and [Eri2026-43b], which are unrefereed and marked `*` in the Tao entry. The checks below certify only the 250-decimal-digit enclosure of $\sqrt{3}/(4-\sqrt{2})$.

## Verification

Use Python 3.9 or later. The primary check uses only the standard library.
The independent check also requires mpmath. In an environment where it is
missing, install the tested version with `python3 -m pip install mpmath==1.4.1`.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

Both programs read the certificate beside the script by default and accept
an optional certificate filename. A failed check returns a nonzero exit code.

## Direct proof with integers

Write $D=10^{250}$, $S=10^{270}$, $L=\ell/D$ and $U=u/D$.
The primary verifier computes integer square roots $a$ and $c$ and checks

$$
a^2 < 2S^2 < (a+1)^2, \qquad c^2 < 3S^2 < (c+1)^2.
$$

Since $4S>a+1$, both denominators below are positive. Increasing either
radical increases the quotient. The outer comparisons follow by integer
cross multiplication.

$$
\frac{\ell}{D} < \frac{c}{4S-a}
< \frac{\sqrt{3}}{4-\sqrt{2}}
< \frac{c+1}{4S-a-1} < \frac{u}{D}.
$$

The verifier checks $u-\ell=1$. It also requires rejection of four
negative controls. Two shift the entire interval one unit in the last
place, one down and one up. The others double the width or reverse the endpoints.

## Independent proof with the quartic

For $P(x)=196x^4-108x^2+9$ and each endpoint $p/q$ with $q>0$, the
independent verifier evaluates the integer

$$
q^4 P(p/q)=196p^4-108p^2q^2+9q^4.
$$

The signs give $P(L)<0<P(U)$, so continuity places a root between the
endpoints. Both lie in $(0.6,0.7)$. Throughout this interval,
$P'(x)=x(784x^2-216)>0$ because $784\cdot 6^2>216\cdot 10^2$.
The root is therefore unique there.

To identify it, use $196P(x)=(196x^2-54)^2-1152$.
Here $196x^2-54>0$, so the root satisfies
$196x^2=54+24\sqrt{2}=(4\sqrt{3}+\sqrt{6})^2$.
Positivity of $x$ gives the stated radical.

Finally, `mpmath.iv` evaluates the original quotient at 1,200 bits.
The entire resulting interval must lie strictly above the upper end of
the interval for $L$ and strictly below the lower end of the interval for $U$.
