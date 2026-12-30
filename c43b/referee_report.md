# Referee report: C_43b, 250-digit enclosure

I read only the four permitted files, plus the public Tao entry for 43b to check the README's attributions. I did not open `codex.log` or the earlier referee report. I did not read the primary papers behind the entry.

## 1. Verifier soundness and independence: pass

**`verify_primary.py`**
- It brackets sqrt(2) and sqrt(3) with strict integer square-root bounds at scale 10^270.
- The quotient increases in both radicals, and the code checks that the denominator is positive.
- Both cross-multiplications go in the right direction, so acceptance implies L < sqrt(3)/(4 - sqrt(2)) < U. No floating point is used.

**`verify_independent.py`**
- It checks exact signs of P(x) = 196x^4 - 108x^2 + 9 at both endpoints.
- I confirmed the algebra by hand:
  - 196P = (196x^2 - 54)^2 - 1152
  - (4 sqrt(3) + sqrt(6))^2 = 54 + 24 sqrt(2)
  - P' = x(784x^2 - 216) > 0 on (0.6, 0.7)
- The location check selects the correct root. A true bracket of the smaller positive root was rejected.
- The `mpmath.iv` check at 1,200 bits is a separate confirmation, and its separation test is strict and outward-rounded.

**Independence**
- `ast.Assert` count is 0 in both files, and both pass with and without `-O`.
- They share no functions and neither imports the other. The only identical lines are `try:` and the `__main__` guard.
- The methods differ: radical bracketing versus quartic root isolation. Both use Python's standard `json` module and integer arithmetic.

**Mutation tests**
- Both verifiers accepted the real certificate and cleanly rejected all 17 corrupted ones. These covered shifted, widened, reversed, equal, truncated, duplicate-key, wrong-type, non-ASCII and wrong-root cases.
- Called directly, the quartic and interval checks each rejected one-unit shifts in both directions.

## 2. Enclosure: pass

- A separate 400-digit computation gives L as the exact 250-place floor of the constant, and U = L + 10^-250.
- The constant sits about 0.634 of a unit above L, so both inequalities are strict.
- A third exact integer test, 196x^2 - 54 against 24 sqrt(2), also confirms L < sqrt(3)/(4 - sqrt(2)) < U.

## 3. README: pass

- **Upper bound:** C_43b < U is stated as unconditional, from [CG1976]. The Tao entry lists that bound without a marker.
- **Conditional claims:** equality and L < C_43b are stated to depend on [Bar2026-43b] and [Eri2026-43b], described as unrefereed and marked `*`. This matches the current entry.
- **Scope:** it says the checks certify only the enclosure of sqrt(3)/(4 - sqrt(2)).
- **Hygiene:** there are zero em dashes and no private paths in any of the four files. The README's L and U match the certificate exactly.

## Non-blocking notes

1. The default Python here has no mpmath, so `verify_independent.py` stops with an import traceback and exit code 1. It passed in a temporary environment with the README's pinned mpmath 1.4.1. The README documents this requirement.
2. I tested on Python 3.15.2 only, so the "Python 3.9 or later" claim is untested.
3. `codex.log` is in the same directory and was outside this audit. Leave it out of any public release unless it is checked separately.

No blocking defects found.

VERDICT: ACCEPT
