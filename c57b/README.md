# C_57b: Landau's constant, certified upper bound to 250 digits

Rademacher (1943) proved that Landau's constant is at most

    L_Rad = Gamma(1/3) * Gamma(5/6) / Gamma(1/6),

which the table records as approximately 0.5433. This bundle certifies an enclosure of L_Rad of width 10^-250, which gives

    C_57b < 0.5432589653429767069527282953006132311388632937583569889557325691004346870153078373128521271022597108575334379021993475715648418704494394205798589045525870208325160834193238861081894635845602380534892096024849231676032160504348214802013493657321240696

This is 4.1034657...e-5 below the rounded value 0.5433 and adds 246 decimal digits to it. The closed form is Rademacher's: the contribution here is the certified decimal enclosure, not a new theorem about Landau's constant.

## Files

| File | Contents |
|---|---|
| `cert_c57b_250d.json` | The bounds N_lb and N_ub, with the formulas and metadata |
| `verify_c57b_arb.py` | Verifier 1: Gamma values in 1200-bit Arb, with an AGM cross-check |
| `verify_c57b_intiv.py` | Verifier 2: AGM form in 1400-bit integer intervals, standard library only |
| `PROOF.md` | Proof of the AGM identity and of the correctness of both methods |

## Running the verifiers

Verifier 1 needs `python-flint`:

    python3 -m pip install python-flint
    python3 -O verify_c57b_arb.py

Verifier 2 needs only Python 3:

    python3 -B -O -I -S verify_c57b_intiv.py

Each script exits with status 0 only if all of the following hold:

- its audit of its own source finds no `assert`, float literal or `float(...)` call (Verifier 2 also rules out true division);
- the certificate passes, including N_lb/10^250 < L_Rad < N_ub/10^250 and N_ub/10^250 < 5433/10000;
- every planted error is rejected by the check meant to catch it (20 in Verifier 1, 22 in Verifier 2).

## The two methods

Verifier 1 evaluates the Gamma quotient directly. Verifier 2 never evaluates a Gamma function and uses

    L_Rad = 2^(1/3) * AGM(1, (sqrt(6)+sqrt(2))/4) / 3^(3/4),

which is proved in `PROOF.md`.

## Reference

H. Rademacher, On the Bloch-Landau constant, Amer. J. Math. 65 (1943), 387-390.

## Credit and license

Ricardo Pinho (ORCID [0009-0006-2744-2599](https://orcid.org/0009-0006-2744-2599)), with AI assistance (Claude Opus 5.6, Gemini).

License: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
