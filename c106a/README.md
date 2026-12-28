# Upper bound $C_{106a} < 11063/100000 = 0.11063$ for the Černý reset threshold constant

Let $R_n$ be the largest length of a shortest reset word over all synchronizing automata with $n$ states, for any finite alphabet. This folder contains a proof and an exact certificate for

$$
C_{106a}=\limsup_{n\to\infty}\frac{R_n}{n^3}<\frac{11063}{100000}=0.11063 .
$$

**Status: candidate, unrefereed by humans.** The proof takes the structural results of Wang and Dong ([arXiv:2612.32328v2](https://arxiv.org/abs/2612.32328v2), a preprint) as given.

| Bound | Source | Margin below 1/9 |
|---|---|---|
| < 111/1000 = 0.111 | Wang and Dong, [arXiv:2612.32328v2](https://arxiv.org/abs/2612.32328v2) | 1/9000, about 0.000111 |
| < 5541/50000 = 0.11082 | [Col2026-106a], [PR #1535](https://github.com/teorth/optimizationproblems/pull/1535) | 131/450000, about 0.000291 |
| **< 11063/100000 = 0.11063** | this folder | **433/900000, about 0.000481** |

The bound is lower than [Col2026-106a] by 19/100000. The margin below 1/9 is about 1.65 times larger.

## What is new

The proof builds on Wang and Dong and on Coleman's [Col2026-106a]. The new steps are:

- a degree bound for word images that uses the half of the stable image with the lowest degrees (Lemma 3);
- clique intersections that start at their true size and shrink at each step (Lemma 7);
- a contraction inequality for large cliques, applied in many short blocks (Lemma 8);
- the cap from four-point mergers used inside the doubling rows (Lemmas 9 and 10);
- a sharper ceiling and a fresh rank bound at every doubling time (Lemmas 4 and 11).

[PROOF.md](PROOF.md) has the statements, the proofs and the exact list of results taken from Wang and Dong.

## Files

| File | Content |
|---|---|
| `PROOF.md` | the proof |
| `cert.json` | the certificate: integers and rational pairs only |
| `verify_v1.py` | exact verifier, Python standard library only, `Fraction` and `int`, no floats |
| `verify_v2_arb.py` | second verifier, ball arithmetic with `python-flint`, independent mathematical implementation |
| `SHA256SUMS.txt` | checksums |

## Reproduce

Run these commands in this folder. The first two need only Python 3. The last two need `python-flint` (`pip install python-flint`).

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B -O -I -S verify_v1.py cert.json
python3 -B -O -I -S verify_v1.py --self-test
python3 -B -O verify_v2_arb.py cert.json
python3 -B -O verify_v2_arb.py --self-test
```

Each command exits with status 0 on success and 1 on any failure. Each run uses up to 8 processes and takes seconds on a recent machine. Add `--jobs 1` for a single process. Tested with Python 3.15.2 for the first verifier, and Python 3.12.13 with python-flint 0.9.0 for the second.

## Verification results

| Check | `verify_v1.py` | `verify_v2_arb.py` |
|---|---:|---:|
| Result | PASS | PASS |
| Boxes for c in [0.0047, 0.22] (third + rank + integral) | 2,037 (216 + 698 + 1,123) | 2,037 (216 + 698 + 1,123) |
| Bands for c in [0, 0.0047] | 23 | 23 |
| Bridges | 76 | 76 |
| Slices | 332 | 332 |
| Chains | 656 | 656 |
| Doubling rows | 4,184 | 4,184 |
| Contraction blocks | 61,371 | 61,371 |
| Contraction steps done one at a time | closed form | 4,222,292 |
| Smallest row margin | 1.02232730573e-7 | 1.022327305737e-7 |
| Negative controls rejected | 34 of 34 | 32 of 32 |
| `assert` statements | 0 | 0 |

Most negative controls are copies of the certificate with one planted error, such as a changed target, a missing band, a boolean in place of an integer or a dropped block. Four in each file call a single check directly. Each one has to fail, and the edited copies have to fail for the expected reason.

## SHA-256

```text
fed60ab40e503bce1b5e881ddd6781a78fdbb8eb8618d875fa312297ac7a00f0  cert.json
81f81b61f7fef942074782e6a7f58aa6a2a82867d2a68845602154d31c2cf71b  PROOF.md
656cc5260015c0b81b64a8bc2450c2cdaf4a6a28c1291633cb3fd1b622926f2d  verify_v1.py
40fa26aec28e63042e42dc67a9eddbc79959aa2f20bf23662a2ebe0a075d0c32  verify_v2_arb.py
```

`SHA256SUMS.txt` also covers this file.

## AI assistance

AI systems did this work under the direction of Ricardo Pinho. Claude Opus 5.6 found the sharpenings and the certificate and wrote the proof and both verifiers. GPT-6.3 Astra refereed an earlier draft: it replayed the certificate with its own exact code, found no obstruction to the bound, and rejected the written proof until several errors were repaired. `PROOF.md` contains those repairs. The repaired version has not been refereed again, by a person or by another model. The same model wrote both verifiers.

## References

- [WD2026] Q. Wang and D. Dong, *An asymptotic bound of 0.111n³ for the reset thresholds of synchronizing automata*, [arXiv:2612.32328v2](https://arxiv.org/abs/2612.32328v2), 2026.
- [Col2026-106a] T. Coleman, *Exact upper bound C_106a < 5541/50000 = 0.11082 for the Cerny reset threshold constant*, 2026, [proof and certificate](https://github.com/c1theo/c106a-cerny-threshold-certificate/tree/3cb6e8c4f4daa0dd1e67318350cf50c79f075d49).
