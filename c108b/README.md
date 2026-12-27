# C_108b: 250-digit certificate for the upper bound (1/2) exp(gamma)

Granville and Lumley [GL2023, Section 3.1] give the upper bound C_108b <= (1/2) exp(gamma) for the constant c_-, where gamma is the Euler-Mascheroni constant. The table lists its value as 0.8905362...

This bundle certifies the first 250 decimal places of that bound:

N_lb / 10^250 < (1/2) exp(gamma) < N_ub / 10^250, with N_ub = N_lb + 1.

So C_108b < N_ub / 10^250 = 0.8905362089950989...

This is a more precise evaluation of a known bound, with 243 more decimal places than the table entry. It is not a smaller bound, and the inequality from [GL2023] is cited, not reproved.

## Files

| File | Purpose |
|---|---|
| `cert_c108b_250d.json` | The integers N_lb and N_ub, their decimal strings, and metadata |
| `verify_c108b_arb.py` | Verifier 1: 1200-bit Arb balls, three routes to gamma |
| `verify_c108b_intiv.py` | Verifier 2: integer intervals scaled by 2^1400, standard library only |
| `PROOF.md` | The proof, including all truncation bounds |

## Running the verifiers

Verifier 1 needs `python-flint`:

```
python3 -m pip install python-flint
python3 -O verify_c108b_arb.py
```

Verifier 2 needs only Python 3:

```
python3 -B -O -I -S verify_c108b_intiv.py
```

On success, each script prints a final line starting with `PASS` and exits with status 0. Any failure gives a nonzero exit status.

## What is checked

- **Enclosure:** both strict inequalities, with rigorous rounding and truncation bounds.
- **Certificate:** key set, metadata, number format, interval width, and agreement between integers and decimal strings.
- **Negative controls:** 16 altered certificates in Verifier 1 and 17 in Verifier 2. Each must be rejected at the expected check.
- **Source audit:** each script parses its own source and stops if it finds an assert statement, a float literal, or a `float(...)` call. Verifier 2 also forbids true division and any import other than `ast`, `json`, `os` and `sys`.

The verifiers share no code. Both include a Brent-McMillan computation of gamma, and Verifier 1 adds a separate route through the digamma function. See Section 6 of `PROOF.md`.

## Credit and license

Ricardo Pinho (ORCID [0009-0006-2744-2599](https://orcid.org/0009-0006-2744-2599)), with AI assistance (Claude Opus 5.6, Gemini).

License: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
