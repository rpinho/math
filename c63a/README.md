# 250-Decimal-Digit Certified Upper Bound for $C_{63a}$ (Dirichlet Divisor Problem Exponent)

Certifies the unconditional Li-Yang [LY2023] (arXiv:2308.14859v2, Definition 1.1 and Theorem 1.2) upper bound exponent $\theta^* = (3292 + 25\sqrt{1717})/13762$ for the Dirichlet divisor problem constant $C_{63a}$ to **250 decimal places** (width $10^{-250}$):

$$
C_{63a} < \theta_{\mathrm{ub}} = \frac{314483175974061406735807173941\ldots9470754092}{10^{250}}
$$

Strictly improves the 13-decimal-digit published value `0.3144831759741` of `[LY2023]` by `-3.859326419282...e-14` (`+237` additional certified decimal digits).

## Certified Enclosure

- $\theta_{\mathrm{lb}} = 0.3144831759740614067358071739415398029498857539677224445906062036641435318603732910972982121629737112430456633316021922911050291917753788130016542779901761728793250697740183411811385999913597549403780688860652541686724257028410990310373458239470754091$
- $\theta_{\mathrm{ub}} = \theta_{\mathrm{lb}} + 10^{-250}$
- Certificate: [`cert_c63a_250d.json`](cert_c63a_250d.json)
- Analytic proof: [`PROOF.md`](PROOF.md)

## Dual Zero-Shared-Code Verification

1. **Verifier 1 (`verify_c63a_arb.py`)**: `python-flint` 1200-bit Arb ball arithmetic directly evaluating Li-Yang Definition 1.1 on $[-0.35, -0.3]$, certifying IVT sign change at $-\theta_{\mathrm{ub}}, -\theta_{\mathrm{lb}}$ and strict monotonicity $g'(x) > 0$ on $[-0.35, -0.3]$, `ast.Assert == 0`, zero floats, `12/12` planted-error negative controls rejected:
   ```bash
   python3 -O verify_c63a_arb.py
   ```
2. **Verifier 2 (`verify_c63a_intiv.py`)**: Pure Python 3 stdlib under `-B -O -I -S`, `ast.Assert == 0`, `ast.Div == 0`, zero floats, exact integer algebra proving $\theta^* = (3292 + 25\sqrt{1717})/13762$ and $\theta_{\mathrm{lb}} < \theta^* < \theta_{\mathrm{ub}}$, `12/12` planted-error negative controls rejected:
   ```bash
   python3 -B -O -I -S verify_c63a_intiv.py
   ```
3. **Blind adversarial referee**: `CLEAN_ROOM` audit passed (`VERDICT: ACCEPT`, see [`REFEREE.md`](REFEREE.md)).

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance (Claude Opus 5.6, Gemini). License: CC-BY-4.0.
