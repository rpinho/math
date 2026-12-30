# C_35a · Gradient Descent Exponent

The silver stepsize exponent satisfies

$$
L < p_{\mathrm{sil}} = \log_2(1+\sqrt{2}) < U,
\qquad U-L=10^{-250}.
$$

```text
L = 1.2715533031636119726436123698514642615725592372652078378963066288199917804478603033665997516619174977850649101555286196151748671147850288810586217878284316036849046118766591393239308941322746950022245147358881360892966392066465450808922360026597771188
U = 1.2715533031636119726436123698514642615725592372652078378963066288199917804478603033665997516619174977850649101555286196151748671147850288810586217878284316036849046118766591393239308941322746950022245147358881360892966392066465450808922360026597771189
```

Both endpoints are exact decimals. The exponent rounds to **1.2716** at four decimal places and **1.272** at three. The [Gradient Descent Exponent entry](https://teorth.github.io/optimizationproblems/constants/35a.html) raises a separate question about fixed horizons and a single infinite schedule. This certificate evaluates the silver exponent only. It leaves optimality for the schedule classes open.

## Verify

Both programs use only the Python 3 standard library (Python 3.8 or later). Each reads `certificate.json` beside the script by default, accepts an optional certificate filename, and exits with a nonzero status on failure.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

To reproduce the certificate byte for byte, run `python3 -O verify_primary.py --emit | cmp certificate.json -`. The primary verifier also runs five negative controls. It checks rejection of a bad digest, a changed logarithm numerator, a collapsed interval and shifts by one grid cell in either direction. The last four cases have recomputed hashes.

## Primary proof

For $z=(x-1)/(x+1)$ and $0<z<1$, the positive series for $2\operatorname{atanh}(z)$ gives

$$
0 < \ln x - 2\sum_{k=0}^{N-1}\frac{z^{2k+1}}{2k+1}
< \frac{2z^{2N+1}}{(2N+1)(1-z^2)}.
$$

Replacing every omitted denominator by the first omitted one gives the geometric upper bound. The two arguments are $1/3$ and $\sqrt{2}-1$. The verifier uses $N=400$ and units of $1/S$ with $S=10^{320}$. It brackets $S\sqrt{2}$ by consecutive integers using integer square root and checks both inequalities by squaring. It rounds powers, terms and the remainder outwards by integer division.

In `statement.logs`, each pair of integer strings `lower` and `upper` gives numerators over the common `denominator` $D=10^{300}$. Write $a_-,a_+$ for the numerators for $\ln(1+\sqrt{2})$ and $b_-,b_+$ for those for $\ln 2$. Both logarithms are positive, so exact cross multiplication proves

$$
L < \frac{a_-}{b_+} < p_{\mathrm{sil}} < \frac{a_+}{b_-} < U.
$$

## Independent proof

**Power comparison.** Put $q=10^{250}$, $p=qL$ and $r=qU=p+1$. The verifier proves

$$
2^p < (1+\sqrt{2})^q < 2^r
$$

directly, without logarithms. Reading the bits of $q$ from left to right, it tracks the two integer coefficients in $(1+\sqrt{2})^n=a+b\sqrt{2}$. Squaring maps $(a,b)$ to $(a^2+2b^2,2ab)$. A set bit then applies $(a,b)\mapsto(a+2b,a+b)$.

Both maps are increasing in each nonnegative input. The verifier keeps lower and upper coefficient pairs with a common factor $2^e$. After each step it discards low bits using floor for the lower pair and ceiling for the upper pair, adding the shift to the doubled exponent. This keeps about 2048 leading bits while enclosing the full integers. Cancelling $2^e$ leaves small shifts. Sign checks and integer squaring settle both strict comparisons.

**Logarithm check.** A separate computation brackets $y=x^{1/2^{1200}}$ by 1200 successive square roots with outward rounding on a $2^{-2560}$ grid. Integrating $1/t$ from $1$ to $y>1$ gives

$$
2^{1200}(1-1/y) < \ln x < 2^{1200}(y-1).
$$

The verifier requires each resulting interval to be narrower than $2^{-1100}$. It recovers both stored logarithm cells and checks that the resulting quotient interval lies strictly inside $(L,U)$.

## Integrity

The `sha256` object contains the SHA-256 digests of the ASCII endpoint strings without newlines and of the entire `statement` object encoded as compact, key-sorted ASCII JSON. The file itself uses sorted keys, two-space indentation and one final newline. Its SHA-256 is `090d79551327a5d62ffb96717077e73db7fa932c33187d658464b2ad5d1c7108`.
