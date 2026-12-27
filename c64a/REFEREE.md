# Referee report: c64a

**Scope.** This was a static audit. I had no execution tools, so I did not run either verifier or open arXiv:2308.14859v2.
- By hand, I confirmed the algebra, the verifier logic, the expected stage of every negative control, and the first 20 digits.
- Digits 21 to 250 depend on successful runs of both verifiers.
- The bundle credits Claude Opus 5.6, and I am the same model, so this review is not fully independent of its authorship.

## 1. PROOF.md

**Input theorem.** With X = t^2, the exponent theta\* in X becomes 2\*theta\* in t. The epsilon loss is absorbed because C_64 is an infimum. The equation agrees with my recollection of Li-Yang Definition 1.1, but I could not check it against the paper.

**Reduction.** With x = -t:
- A = 2 + 28t, B = 8t - 1, and Q = AB = 224t^2 - 12t - 2.
- A + 25B = 228t - 23.
- 200\*g(-t) = 64t - 200t + 51 - (228t - 23) + 10\*sqrt(Q) = 10\*sqrt(Q) - (364t - 74), as claimed.

**Branch condition.** At t = 3/10, A = 10.4, B = 1.4 and W = 35.2. All three functions are increasing, so they are positive on the whole interval and squaring is an equivalence.

**Quadratic.**
- W^2 = 132496t^2 - 53872t + 5476.
- Subtracting 100Q gives 110096t^2 - 52672t + 5676 = 4P, as claimed.

**Isolation.** 100\*P(3/10) = -5424 and 400\*P(7/20) = 72756. With a positive leading coefficient, exactly the larger root lies in the interval.

**Closed form.**
- The discriminant is 173396224 - 156226224 = 17170000 = 100^2 \* 1717.
- Dividing (13168 + 100\*sqrt(1717))/55048 by 4 and doubling gives (3292 + 25\*sqrt(1717))/6881.

**Monotonicity.**
- Q(3/10) = 14.56 > 14.44 = 3.8^2, and 5 \* 144.8 = 724.
- 724/3.8 < 191 < 364, so g is strictly increasing in x.

**Enclosure.** The equivalence with inequality (4) is valid. Positivity of the left term is required, stated, and checked by Verifier 2.

**Numerical check.** By hand, sqrt(1717) = 41.43669871020132318..., which gives 2\*theta\* = 0.62896635194812281347..., matching the first 20 digits.

No AGM, Bessel, singular-modulus or Taylor remainder bounds occur in this proof.

## 2. Verifier 1 (`verify_c64a_arb.py`)

- **Precision:** 1200 bits against about 831 bits for 10^-250 leaves roughly 370 guard bits. This is ample, since g' is close to 1.
- **Formulas:** `g` matches the equation. `g_prime` is correct: the derivative of the root difference is 20/second - 14/first.
- **Covering:** the 20 cells tile [-7/20, -3/10]. The ball radius 1/700 exceeds the half-width 1/800, and containment of both endpoints is certified. The rightmost ball reaches about -0.29982, where -1 - 8x is still about 1.3986, so no branch problem arises.
- **Positivity margin:** g' is about 1.018 at x = -3/10 and 1.035 at x = -7/20. The narrow balls should certify this easily.
- **Sign logic:** Arb comparisons are true only when certain, and indeterminate results are rejected. The directions g(x_lo) < 0 < g(x_hi) are correct.
- **Exactness:** there are no asserts, float literals or float calls. Every `/` has an Arb operand.
- **Controls:** there are 17, as claimed, and each reaches its stated code. Four of them exercise the ball-arithmetic sign tests in both directions.

## 3. Verifier 2 (`verify_c64a_intiv.py`)

- **Independence:** it uses exact integer algebra on the squared equation, with no ball arithmetic and no shared verification routine. The common elements are standard imports, an exception class name, and the necessary transcription of the Li-Yang equation.
- **Compatibility:** it imports only `ast`, `json`, `os` and `sys`, consistent with `-B -O -I -S`.
- **Audit:** I found no `ast.Assert`, `ast.Div`, float literal or `float` name node. The string "float" and the keyword `parse_float` do not trigger the audit.
- **Rounding:** no rounding occurs. Each `//` is either checked for exactness or used for an integer quotient in the gcd or digit conversion. Floor and ceiling directions are therefore not applicable.
- **Derivation:** `reduce_equation` gives w = [-74, 364] and the primitive polynomial [1419, -13168, 27524], matching the certificate.
- **`poly_at`:** it returns den^deg \* p(num/den), so the sign is preserved for the positive denominators enforced earlier.
- **Closed form:** the two cross-multiplied identities, together with c, d, e > 0, select the larger root.
- **Enclosure:** `left > 0`, `left^2 < target` and `target < right^2` are all strict and correctly oriented.
- **Controls:** there are 19, as claimed, and each reaches its stated stage. In particular, P(31/100) is about -18.0, giving `isolation`, and the interval ending at 1/3 passes every earlier step, giving `definition`.

## 4. Certificate and README

- N_lb has 250 digits, N_ub = N_lb + 1, and both decimal strings agree with the integers by inspection. Both verifiers enforce this.
- The N_lb printed in PROOF.md matches the JSON by inspection.
- The control counts, closed form and 240-digit extension are stated correctly.
- The bundle attributes the bound to Li and Yang and disclaims any improvement, so I found no overstatement.
- I found no em dashes.

## 5. Non-blocking remarks

1. The Verifier 1 docstring for `g_prime` uses A and B for the square roots, while PROOF.md uses them for the radicands. Renaming them would avoid confusion.
2. The Verifier 1 audit would miss an alias such as `f = float`. None is present, and the README describes the audit accurately.
3. The three equation controls in Verifier 1 test a comparison with fixed data, not the ball arithmetic. Verifier 2 covers the algebraic effect of the changed constant and multiplier.
4. No control reaches the `containment` stage in Verifier 2. That check is a redundant safeguard.
5. The descriptive `text` fields in the JSON are not machine-checked. They are correct by inspection.
6. A Python driver script follows the last bundle file in the submission. I treated it as outside the bundle and did not audit it.

## 6. Conclusion

I found no soundness flaws. Acceptance covers the mathematics and code as written. Before publication, both documented commands must be run on the final files and must end in `PASS` with exit status 0:

    python3 -O verify_c64a_arb.py
    python3 -B -O -I -S verify_c64a_intiv.py

VERDICT: ACCEPT
