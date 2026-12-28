# C_114a <= 553/800 = 0.69125 (Pleijel constant of the square)

For the Dirichlet Laplacian on a square, count the nodal domains N(u_n) of the n-th eigenfunction. The Pleijel constant is the largest possible limsup of N(u_n)/n. This folder has a proof and an exact certificate that it is at most

**553/800 = 0.69125.**

Status: candidate. It is written and checked by AI systems, and no human referee has read it. Under the levels in [VERIFICATION_LEVELS.md](../VERIFICATION_LEVELS.md) the whole bound is L0.

## Comparison

| Bound | Value | Gain below 4/j_0^2 | Source |
| --- | --- | --- | --- |
| 4/j_0^2 | 0.691660276... | 0 | Pleijel 1956 |
| 4/j_0^2 - 3e-9 | 0.691660273... | 3.0e-9 | Bourgain 2015 |
| 8645083/12500000 | 0.69160664 | 5.3636e-5 | [Col2026-114a], T. Coleman, [repository](https://github.com/c1theo/c114a-pleijel-certificate) |
| **553/800** | **0.69125** | **4.1027e-4** | this folder |

The gain below 4/j_0^2 is 7.6 times the gain in [Col2026-114a]. The bound itself moves down by 3.566e-4. I compared against the published values above. I don't claim priority or optimality.

## How it works

1. Nodal domains can't all be disks, because disks don't tile. The moment theorem of L. Fejes Toth (short proof by Gruber) turns this into a bound on the area distance from a disk. It applies to the square directly.
2. A nodal domain at area distance alpha from a disk has a larger first eigenvalue than the disk. The new part is kinetic. If the superlevel sets become round quickly, their boundaries move at uneven speed, and that costs energy too.
3. This gives one differential inequality per threshold. The certificate solves it for 22 thresholds.
4. A dual bound with tau = 2001/2000 and kappa = 13/500 combines the 22 rows with the packing bound.

The perimeter inequality and the hole argument follow [Col2026-114a]. The packing step and the eigenvalue gain are different.

## Files

| File | What it is |
| --- | --- |
| `cert.json` | 22 rows, 131 nodes each, all numbers are exact fractions stored as strings |
| `PROOF.md` | the full proof, with the list of review findings and where each one is fixed |
| `verify_v1.py` | verifier 1, Python standard library, integers only |
| `verify_v2_arb.py` | verifier 2, Arb ball arithmetic through python-flint |
| `SHA256SUMS.txt` | hashes of the five files above |

## Reproduce

Verifier 1 needs only Python 3. Verifier 2 needs `pip install python-flint`. Each command takes a few seconds.

```bash
shasum -a 256 -c SHA256SUMS.txt
python3 -B -O -I -S verify_v1.py cert.json
python3 -B -O -I -S verify_v1.py --self-test
python3 -B -O verify_v2_arb.py cert.json
python3 -B -O verify_v2_arb.py --self-test
```

## Verification

| Check | `verify_v1.py` | `verify_v2_arb.py` |
| --- | --- | --- |
| Result for 553/800 | PASS | PASS |
| Rows | 22 | 22 |
| Radial cells | 2,860 | 2,860 |
| Kinetic boxes | 88,106 | 106,586 |
| Dual intervals | 4,600 | 200 |
| Certified dual margin | > 2.6696e-6 | > 2.5033e-6 |
| Hostile controls rejected | 27 of 27 | 27 of 27 |
| `assert` statements | 0 | 0 |
| Floating point literals or calls | 0 | 0 |
| Shared function, class or global names | 0 | 0 |

Verifier 2 stops subdividing once a dual interval has margin 2.5e-6, so its margin is a little smaller.

The hostile controls include the two attacks from the review that broke the first verifier: rows with an unchecked terminal height, and a reversed radial interval. They also replay the cell where the first draft used the wrong radial endpoint, and an attempt at 0.691, which this certificate doesn't reach.

## What is not checked

- The verifiers check the finite inequalities. The analytic argument in Sections 1 to 7 of `PROOF.md` is prose and needs a mathematician.
- Both verifiers were written by the same AI agent, so they can share a misreading of the proof. They share no code.
- The proof relies on published theorems: Faber-Krahn, the Bonnesen-type inequality for simply connected domains, the moment theorem and Weyl's law.
- The rows are not tuned to the final inequalities. Several have slack, so a better constant with the same method looks possible. I haven't tried.

## AI assistance

AI systems wrote the argument, the certificate search, the proof text and the verifiers. A model from another vendor (GPT-6.3 Astra) reviewed the first version and rejected it, with one critical error and several major ones. The version here was rebuilt with Claude (Opus 5.6) to fix every finding. It has not had a second outside review.

## SHA-256

| File | SHA-256 |
| --- | --- |
| `cert.json` | `8ccc447bec807f29a588e01fd1133c7122613cb21d62674e2d8fe3b3797f8ecb` |
| `PROOF.md` | `071bfacefe9610e2e215348aecfdf8c6661a79de4a2d0196c117b6bb297ed784` |
| `verify_v1.py` | `2d77158d31430b6aabfcde0fc82aba4920a1b7e9774461cc6328dbdac17dc7c2` |
| `verify_v2_arb.py` | `4a6fdd18a28ae6f4948b75eb329a13b4ab64b24dad4986457db624e6afe737fb` |

The hash of this README is in `SHA256SUMS.txt`.
