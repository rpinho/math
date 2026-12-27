# C_94a: 250-digit certificate for the online bin packing lower bound

This bundle certifies 250 decimal places of

    r* = (1363 - sqrt(1387369)) / 120 = 1.5427809064729661...

the lower bound of Balogh, Bekesi, Dosa, Epstein and Levin for the asymptotic competitive ratio of online bin packing. The number r* is the unique root in [1, 2] of 60 r^2 - 1363 r + 1960 = 0.

## Result

    N_lb/10^250 < r* < N_ub/10^250,   N_ub = N_lb + 1

Hence C_94a > N_lb/10^250, which exceeds the 10-digit printed value 1.5427809064 by about 7.296612e-11 and adds 240 certified digits. The exact bound r* is the published one. This bundle certifies its decimal expansion and does not introduce a new bin packing bound.

## Files

| File | Purpose |
| --- | --- |
| `cert_c94a_250d.json` | Endpoints, quadratic, closed form and baseline |
| `verify_c94a_arb.py` | Verifier 1: 1200-bit Arb ball arithmetic |
| `verify_c94a_intiv.py` | Verifier 2: exact integer arithmetic, standard library only |
| `PROOF.md` | Statement, proof and scope |

## Running the verifiers

Verifier 1 needs `python-flint`:

    python3 -m pip install python-flint
    python3 -O verify_c94a_arb.py

Verifier 2 needs only Python 3:

    python3 -B -O -I -S verify_c94a_intiv.py

On success, each program prints a final line beginning with `PASS` and exits with status 0.

## Checks

- Each verifier audits its own syntax tree. Both reject `assert`, float literals and `float(...)` calls, and Verifier 2 also rejects true division and any import outside `ast`, `json`, `os` and `sys`.
- Each verifier runs more than 12 planted-error controls. Every corrupted certificate has to be rejected with the expected error code.
- The verifiers share no code and use different main algorithms: ball evaluation of the polynomial and closed form in Verifier 1, and integer square comparison with an integer square root reconstruction in Verifier 2.

## Credit

Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).

The underlying theorem is due to J. Balogh, J. Bekesi, G. Dosa, L. Epstein and A. Levin, *A new lower bound for classic online bin packing*, Algorithmica 83 (2021), arXiv:1807.05554.

## License

CC-BY-4.0
