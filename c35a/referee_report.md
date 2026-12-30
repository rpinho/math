# Referee report: C_35a, silver exponent log₂(1+√2)

I read all four files in full, ran both verifiers, and tested them with my own code. I did not use `codex.log` as evidence; I only counted lines containing private paths.

## 1. Soundness

**Primary verifier: sound.**
- **Arguments:** z = 1/3 and z = √2−1 are correct for x = 2 and x = 1+√2. The √2 bracket is checked by squaring.
- **Rounding:** every power, term and sum is rounded outwards on the 10⁻³²⁰ grid.
- **Tail:** after 400 terms the stored power bounds z⁸⁰¹. The remainder 2z⁸⁰¹/(801(1−z²)) is a valid upper bound because every later denominator is at least 801.
- **Strictness:** the positive tail makes the lower bound strict, and the grid-line test makes the upper bound strict. The final cross multiplications have the correct orientation.
- **My check:** an exact `Fraction` partial sum plus tail for ln 2 falls strictly inside the stored cell.

The primary uses integers only. `Fraction` appears only in the independent verifier, and there is no floating-point arithmetic in either.

**Independent verifier: sound.**
- **Pell recurrence:** (a,b) → (a²+2b², 2ab), then (a+2b, a+b) on a set bit, is correct. Both maps are monotone on nonnegative inputs, so floor and ceiling truncation preserves the enclosure.
- **Sign handling:** both cases are correct, including a negative left difference.
- **Precision:** the final coefficient interval has relative width about 2⁻¹²²⁷, far more than needed.
- **Repeated roots:** 1−1/y < ln y < y−1 is applied with the correct endpoints and outward rounding.
- **My checks:** the truncated enclosure had no violations against exact coefficients for q = 1 to 1499 at 12, 24 and 40 bits. `power_test` matched exact comparison in all 429 cases tried (143 correct accepts, 286 correct rejects).

## 2. Independence and asserts

- `ast.Assert` count is 0 in both files, and both pass with and without `-O`.
- Neither imports the other. The only identical nontrivial lines are the shebang, the `Path` import and the `__main__` guard.
- The methods differ: atanh series against Pell powers and repeated roots. Both use standard library facilities such as `isqrt`, `json` and `hashlib`. The Pell inequality needs neither `isqrt` nor logarithms.

## 3. Enclosure

- L < log₂(1+√2) < U holds strictly, and U−L is exactly 10⁻²⁵⁰.
- A third computation, using Python `decimal` at 700 digits, puts the value about 47% of the way across the cell. It also confirms both stored logarithm cells.
- I ran 22 altered certificates, with hashes recomputed where relevant. They included shifts by one cell, wrong widths, single-unit logarithm changes, metadata changes and encoding changes. Both verifiers rejected all 22.
- `--emit` reproduces `certificate.json` byte for byte.

## 4. README

- The endpoints, the file SHA-256, the rounded values, the tail formula and the descriptions of both algorithms and the negative controls are accurate.
- There are zero em dashes and zero private or local paths in the README, the certificate and both scripts.
- The scope statement matches the live 35a page. That page leaves open whether its definition means the fixed-horizon or the anytime setting. The README correctly claims only the numerical value of the silver exponent.
- Both programs ran on Python 3.9.6 and 3.15.2. For 3.8 I checked only the grammar, not execution.

## Minor remarks (non-blocking)

1. "Both maps are increasing" should read "nondecreasing", since 2ab is constant in a when b = 0. The proof needs only the weaker property.
2. The certificate labels log₂(1+√2) as `C_35a` without the README's caveat. Keep the two files together so the label is not read as settling the constant.
3. `codex.log` sits in the same directory and has 14 lines with local paths. Leave it out of any release. `referee_report.md` is currently empty, and I did not write to it.

No mathematical, numerical or documentation defect affects the certified claim. This acceptance covers the enclosure of log₂(1+√2), not the optimality of that exponent for C_35a.

VERDICT: ACCEPT
