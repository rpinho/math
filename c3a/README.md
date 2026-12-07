# Projected two-variable semigroup lower bound for $C_{3a}$

$C_{3a}$ is the Gyarmati–Hennecart–Ruzsa sum–difference constant: the supremum of all $\theta$ for which there exist arbitrarily large finite sets $A, B \subset \mathbb{Z}$ with $|A + B| \ll |A|$ and $|A - B| \gg |A + B|^\theta$. [Tao's definition and table](https://teorth.github.io/optimizationproblems/constants/3a.html)

The rigorous explicit finite lower bound **$C_{3a} > 1.214181425095$** (`1.214181425095*` pending independent third-party replay) is certified by two independent zero-dependency Python standard-library outward-rounded interval verifiers (`verify_c3a_independent.py` and `referee_check_c3a.py`), establishing
$$C_{3a} \ge 1.214181425095973710193189913094465\dots > 1.214181425095.$$

| Earlier construction | Published bound | Exact comparison | Increase |
| --- | ---: | ---: | ---: |
| [Carson Olafson, `[O2026]` (merged table row)](https://github.com/teorth/optimizationproblems/pull/148) | `1.21418` | 1D $\langle 4, 5 \rangle \cap [0, 80]$ at $N = 10^{13}$ | $+1.425096 \times 10^{-6}$ |
| 1D $\langle 4, 5 \rangle$ asymptotic ceiling | `1.21418121286...` | $2 - 1 / 1.2725580202134\dots$ | $+2.122 \times 10^{-7}$ |

## Construction summary

Using the projected two-variable semigroup alphabet $M = \{71s + 72t \le 13104 : s, t \in \langle 4, 5 \rangle\}$ ($|M| = 9762$, $|M + M| = 22866$, $|M - M| = 26209$) with digit costs $w(s, t) = 2215s + 2216t$ (the same alphabet family introduced for $C_{3e}$ in `[O2026b]`), block length $N = 10^{25}$, $n_0 = 367754137957285538018148$, cost budget $L = 169333710531632437801745855912$, difference tilt $x = 999907613277248 / 10^{15}$, and sum tilt $y = 999927400078566 / 10^{15}$, Bertrand cyclic compression and dilation $V = 2U$ yield a finite `[GHR2007]` seed certifying $C_{3a} > 1.214181425095$.

## Reproduction

Zero external dependencies (Python 3 standard library only):

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -O -I verify_c3a_independent.py c3a_certificate.json
python3 -B -O -I referee_check_c3a.py
```

- `verify_c3a_independent.py`: 100-digit outward-rounded `Decimal` interval arithmetic + Robbins' exact Stirling bounds; also runs `5/5` planted red controls.
- `referee_check_c3a.py`: clean-room 120-digit outward-rounded `Decimal` interval verifier with proved $\operatorname{atanh}$ Taylor-series remainder bounds for $\ln$ and alternating-series Machin bounds for $\pi$.

[Proof](PROOF_C3A.md) · [Certificate](c3a_certificate.json) · [Independent verifier](verify_c3a_independent.py) · [Clean-room referee checker](referee_check_c3a.py) · [Checksums](SHA256SUMS.txt)
