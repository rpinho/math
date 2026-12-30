# Referee report: Tao constant 118a, 250-digit enclosure

I read only the four permitted files. The directory listing showed the names of `codex.log` and the referee reports, but I did not open them. I ran copies in a temp directory and changed nothing in the package.

## 1. Verifiers: sound, independent, and passing

**Primary, upper bound.** I checked these by hand, and all are correct:
- the entries of `UI - H_n(t0)`, including the sign of the imaginary part
- the Schur update `(x+iy)(u-iv)/p`
- the outward rounding in `product` and `divide`, including the choice of pivot endpoint by numerator sign

Strictly positive pivot lower endpoints therefore prove both matrices positive definite.

**Primary, lower bound.** The slope conditions make r_42 increasing on `t >= l` and r_43 decreasing on `t <= h`. Since `r_42(l) > L`, `r_43(h) > L` and `l < h`, every `t > 0` is covered, with a uniform margin above L. The crossing argument in the README is valid but not needed.

**Independent, upper bound.**
- The real embedding is correct, and all its integer divisions are exact.
- The basis search is untrusted: the full matrix `R M R^T` is recomputed exactly.
- A nonzero triangular diagonal plus strict diagonal dominance then gives positive definiteness.

**Independent, lower bound.** The interpolation does return `2 D0 m N t (r_n(t) - L)`. Positive weights, `A > 0` and a negative discriminant give a uniform bound for all `t > 0`.

| Check | Result |
|---|---|
| `ast.Assert` count | 0 and 0 |
| Floating-point constants | none in either file |
| `python3 -O` and plain `python3` (3.15.2) | both verifiers pass, exit code 0 |
| Shared code | none, apart from three standard-library imports and the `__main__`/`try` boilerplate |

The two proofs use different methods for both bounds. They do share the certificate data and the formula for `H_n`, so they do not independently test that formula against the literature.

**My own tests:**
- **Matrix and quotient code:** it matched a direct exact construction from the README definition for n = 2, 5, 42 and 43, at two values of t each.
- **Corrupted certificates:** I tried nine, and both verifiers rejected all of them.

## 2. Enclosure: confirmed

- `U - L` equals `10^-260` exactly, and L and U are the displayed lower bound followed by `3751870315` and `3751870316`.
- The 250-place bounds are adjacent and strictly contain `[L, U]`. The rounded value is correct.
- **Third check:** I wrote a separate 420-digit elimination from the README definition. At `t0`, both matrices have exactly one negative pivot at L and none at U.
- **Sharpness:** moving the enclosure by one unit of `10^-260` in either direction makes both verifiers fail.
- **Certificate-free search:** a floating-point search found the crossing at t ≈ 0.96449418 with value ≈ 3.15811335, which agrees.

## 3. README: accurate on scope

- It says `L < C_118 < U` is conditional on [LM2026] Theorem 1.1, and that this theorem is unrefereed and marked `*` in entry 118a.
- It says only the minimax enclosure is unconditional. That is the correct split.
- It contains no em dashes, no private paths and no non-ASCII characters. The other three files are also clean.
- Its descriptions of both proofs and the six negative controls match the code.

**Not checked:** because of the reading restriction, I did not open Tao's page or [LM2026]. I therefore have not confirmed the `*` marking, the theorem's refereeing status, or that `H_n(t)` is transcribed correctly from the source.

## Minor remarks (not blocking)

1. The verifiers only require a width below `10^-252`. The exact `10^-260` width is true, but neither program enforces it.
2. [LM2026] is never expanded into a full citation. Authors, title and a link should be added.
3. The README claims support for Python 3.9 or later. I tested only 3.15.2, though I saw nothing in the code that needs a newer version than 3.9.

I found no mathematical, computational or scope error.

VERDICT: ACCEPT
