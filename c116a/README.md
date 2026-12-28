# C_116a: an upper bound for the Lieb-Oxford constant

$$
C_{\rm LO}\ \le\ \Big(\frac{9}{10}-\frac{3320}{10^9}\Big)\Big(\frac{4\pi}{3}\Big)^{1/3}\ <\ 1.450787406802
$$

Here $C_{\rm LO}$ is the constant of the [catalogue page 116a](https://teorth.github.io/optimizationproblems/constants/116a.html): the least $C$ that works for every $N$ and every probability law of $N$ particles with marginal density in $L^1\cap L^{4/3}$.

**This is not the strongest bound that has been claimed.** See the next section.

## Where it stands (checked 27 December 2026)

| Source | Decrement below 9/10 | Upper bound | State |
|---|---:|---:|---|
| Catalogue entry [Col2026-116a] | 3.210e-6 | 1.450787584121 | starred, awaiting review |
| **This package** | **3.320e-6** | **1.450787406802** | conditional, unrefereed |
| [PR #384105](https://github.com/lefttosolve2/open-math-agents/pull/384105) by remuonageru | 5e-6 | 1.450784698656 | open, no posted review |

* The bound improves the smallest decrement in the [catalogue](https://github.com/teorth/optimizationproblems/tree/cf8f9a10cc317af6b0da7387edc5b7a068c6388b) by 1.10e-7.
* PR #384105 claims a stronger bound with a different geometric argument. Its checks mix exact arithmetic with binary64 and stated error bounds. I haven't verified it. If it is right, it beats this one.
* The proof is conditional on four results from Pálsson's preprint ([arXiv:2612.12980v1](https://arxiv.org/abs/2612.12980v1)): Lemmas S2, S3 and S4 and Theorem S17.
* No human expert has refereed it. The level is L0 in this repository's [verification levels](../VERIFICATION_LEVELS.md), because the prose and both checkers come from the same AI model.

The method is the one of Yong Li, Kolli, detochenko, green87945 and n8butcher-debug. What is new here is the certificate (48-bin variance table with cutoff 0.6034, re-optimised pair weights, 248 distance rows, new spike witnesses), two hypotheses that are now stated and checked in full, and the two verifiers. [PROOF.md](PROOF.md) has the complete argument and the references.

## Files

| File | Content |
|---|---|
| `cert.json` | all parameters, as integers and rational strings |
| `PROOF.md` | reduction, lemmas, and what each program stage checks |
| `verify_v1.py` | verifier 1: Python standard library, integers and fractions, no floats |
| `verify_v2_arb.py` | verifier 2: python-flint, exact rationals and Arb balls, no code shared with verifier 1 |
| `SHA256SUMS.txt` | hashes of the five files above |

## Reproduce

Run these in this directory. Verifier 1 needs only Python 3. Verifier 2 needs python-flint (0.9.0 was used).

```sh
shasum -a 256 -c SHA256SUMS.txt

python3 -B -O -I -S verify_v1.py cert.json
python3 -B -O -I -S verify_v1.py --self-test

python3 -m pip install python-flint==0.9.0
python3 -B -O verify_v2_arb.py cert.json
python3 -B -O verify_v2_arb.py --self-test
```

The full runs use about 400 CPU seconds (V1, Python 3.15.2) and 840 CPU seconds (V2, Python 3.12.13). With 16 worker processes on a busy 18-core Mac that was 45 to 65 seconds for V1 and 90 to 175 seconds for V2. The self-tests take about 5 to 10 seconds each. `verify_v1.py cert.json --serial` runs in one process.

## What was verified

| Stage | Check | V1 | V2 |
|---|---|---|---|
| 1 | Rogers constant 0.77963557004425293782545... < 7796356/10^7 | pass | pass |
| 2 | variance lemma, N = 48, cutoff 3017/5000: 957 distinct weight pairs, 49 polynomial pieces | pass, Bernstein | pass, Sturm |
| 3 | pair budget for all 26 inclusive radius prefixes | pass | pass |
| 4 | 248 rows cover every distance, 20,744 rings, packing monotonicity on 140 active rows | pass | pass |
| 5 | bounded densities, least margin over the target | 2.948e-10 (row 55) | 6.219e-10 (row 32) |
| 6 | spike boxes supplied / active / vacuous | 3,872 / 3,855 / 17 | 3,872 / 3,847 / 25 |
| 6 | least slack on an active box | 1.843e-8 (row 114) | 1.875e-8 (row 114) |
| 7 | final cube root below 1.450787406802 | pass | pass |
| | hostile controls rejected for the intended reason | 28 of 28 | 26 of 26 |

A box is vacuous when the kernel it should control is zero, so nothing has to be proved there. V2 has tighter kernel bounds and finds 8 more of these. It still evaluates the inequality on them, and it holds on all 3,872 boxes.

The hostile controls include 10,000 shares placed at radius 1.20001, the cutoff 0.6040 with the same variance table, a kernel pair that fails by only 2e-43, a broken packing monotonicity condition, a missing spike box, a zeroed multiplier and an endpoint rounded down.

Arb uses floating-point midpoints with rigorous error radii, so "no floats" applies to verifier 1 only. The search for the certificate used ordinary floating point, and the proof doesn't depend on it.

## SHA-256

```text
5c216c53ad694992d5201ed098a0f23dc66bce283355a70d66590dcaa2476b4c  cert.json
8a38b2fa82ded0bfd74947cc08e1cc0f1c7ab7ac0bcd569f198edbfd53991a84  PROOF.md
3f36cdddf6fd3d996a69e1bbae57f6f4b3179deed1d1cb6cd661055b5512d9f0  verify_v1.py
5a41736d60415a43422e261b9b53130d9045780f8bbe65b8832f33339a538b27  verify_v2_arb.py
```

`SHA256SUMS.txt` also has the hash of this README.

## AI assistance

The search, the programs and the text were made with Claude Opus 5.6, directed by Ricardo Pinho. GPT-6.3 Astra audited an earlier draft and rejected it. It found no numerical error in the certificate, but it found gaps in the proof text, the pair budget check, the packing hypothesis and the disclosure. This version addresses each point and has not been audited again.

Ricardo Pinho (ORCID `0009-0006-2744-2599`). The proof text and method adapt Apache-2.0 and CC BY 4.0 work credited in [PROOF.md](PROOF.md).
