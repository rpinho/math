# C_64a: Gauss circle problem exponent, 250 certified digits

This bundle certifies the first 250 decimal digits of the Li-Yang upper bound for the Gauss circle problem exponent:

    C_64 <= 2*theta* = (3292 + 25*sqrt(1717))/6881 = 0.62896635194812281347...

The certificate gives integers N_lb and N_ub = N_lb + 1 with

    N_lb/10^250 < 2*theta* < N_ub/10^250.

The bound itself is a theorem of Li and Yang (arXiv:2308.14859v2, Definition 1.1 and Theorem 1.2). This bundle evaluates their constant exactly: it does not improve or reprove their theorem. It extends the recorded 10-digit value 0.6289663519... by 240 digits.

## Files

| File | Purpose |
|---|---|
| `cert_c64a_250d.json` | The enclosure, defining equation, quadratic and closed form |
| `verify_c64a_arb.py` | Verifier 1: 1200-bit ball arithmetic on the original equation |
| `verify_c64a_intiv.py` | Verifier 2: exact integer algebra, standard library only |
| `PROOF.md` | Complete derivation |

## Running the verifiers

Verifier 1 needs `python-flint`:

    python3 -m pip install python-flint
    python3 -O verify_c64a_arb.py

Verifier 2 needs only Python 3:

    python3 -B -O -I -S verify_c64a_intiv.py

A successful run ends with a line starting with `PASS` and exits with status 0. Any failure gives a nonzero exit status.

## What is checked

- **Verifier 1** evaluates the Li-Yang equation at both ends of the bracket, certifies a strict sign change, and certifies that the derivative is positive on all of [-7/20, -3/10]. It does not use the closed form.
- **Verifier 2** derives 27524\*theta^2 - 13168\*theta + 1419 = 0 from the equation, proves that exactly one root lies in [3/10, 7/20], matches it to the closed form, and checks the enclosure by comparing squares of integers.
- **Negative controls:** Verifier 1 plants 17 errors and Verifier 2 plants 19. Each must be rejected at the expected stage.
- **Self-audit:** both programs parse their own source and refuse to run if they find an `assert`, a float literal or a float call. Verifier 2 also forbids true division and any import outside `ast`, `json`, `os` and `sys`.

## Credit and license

Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).

Licensed under CC-BY-4.0.

## Reference

X. Li and X. Yang, *An improvement on Gauss's Circle Problem and Dirichlet's Divisor Problem*, arXiv:2308.14859v2.
