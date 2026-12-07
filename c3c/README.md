# Two-law 71+71 point base-71 entropy lower bound for $C_{3c}$

$C_{3c} = SD(\{0, 1, 2, \infty\}; -1)$ is the 4-slope Kakeya-type sum–difference constant: the least exponent such that $|A \stackrel{G}{-} B| \le \max(|A|, |B|, |A \stackrel{G}{+} B|, |A \stackrel{G}{+} 2B|)^{C_{3c}}$ for all finite $A, B \subset \mathbb{R}$ and $G \subset A \times B$, equivalently $C_{3c} = \sup_{(X, Y)} H(X - Y) / \max(H(X), H(Y), H(X + Y), H(X + 2Y))$ (`[GR2019]`). [Tao's definition and table](https://teorth.github.io/optimizationproblems/constants/3c.html)

The rigorous explicit entropy lower bound **$C_{3c} > 1.6748942113071162302168908054267773235$** (`1.6748942113071162302168908054267773235*` pending independent third-party replay) is certified by two independent zero-dependency Python standard-library verifiers (`verify_c3c_independent.py` in 120-digit outward-rounded `Decimal` and `referee_check_c3c.py` in pure `int`/`Fraction` scaled to $10^{160}$), establishing
$$C_{3c} \ge 1.674894211307116230216890805426777323505996016498685881136990\dots > 1.6748942113071162302168908054267773235.$$

| Earlier construction | Published bound | Exact replay | Increase |
| --- | ---: | ---: | ---: |
| [Manvir Jaswal, `[J2026]` (merged table row)](https://github.com/teorth/optimizationproblems/pull/221) | `1.674894211307116` | `1.67489421130711622876434373706...` (`[T2026b]`) | $+2.302 \times 10^{-16}$ vs published / $+1.4525 \times 10^{-18}$ vs exact replay |

## Construction summary

An explicit pair of integer-valued random variables $(\mathbf{X}, \mathbf{Y})$ is built from $n = 10^{40}$ independent base-$71$ digits: $n_A = 3904137276053282677990305980787737576279$ drawn from a centrally symmetric law $\mu_A$ on $71$ points of $(2\mathbb{Z}) \times \mathbb{Z}$ and $n_B = 6095862723946717322009694019212262423721$ from a centrally symmetric law $\mu_B$ on $71$ points, with exact rational weights (multiples of $10^{-70}$), $x - y$ strictly bijective onto $[-35, 35]$ on each support, and all five linear forms $x, y, x+y, x+2y, x-y$ bounded by $35$ in absolute value. Since $71 = 2 \cdot 35 + 1$, balanced base-$71$ encoding is carry-free and injective on all five linear forms, so the four denominator entropies agree to 41 decimal digits and the ratio certifies $C_{3c} > 1.6748942113071162302168908054267773235$.

## Reproduction

Zero external dependencies (Python 3 standard library only):

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -O -I verify_c3c_independent.py c3c_certificate.json --self-test
python3 -B -O -I referee_check_c3c.py
```

- `verify_c3c_independent.py`: 120-digit outward-rounded `Decimal` interval verifier with proved $\operatorname{atanh}$ Taylor-series remainder bounds for $\ln$; `--self-test` runs `6/6` planted adversarial negative controls.
- `referee_check_c3c.py`: clean-room pure `int`/`Fraction` verifier (zero `float`, zero `math.log`, zero `decimal`) with $10^{160}$-scaled rational $\ln$ enclosures (width $8.66 \times 10^{-158}$).

[Proof](PROOF_C3C.md) · [Certificate](c3c_certificate.json) · [Independent verifier](verify_c3c_independent.py) · [Clean-room referee checker](referee_check_c3c.py) · [Checksums](SHA256SUMS.txt)
