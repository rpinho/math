# A 250-digit enclosure for the upper bound on C_108b

Author: Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).
License: CC-BY-4.0.

## 1. Statement

Let gamma be the Euler-Mascheroni constant and let U = (1/2) exp(gamma). Let N_lb and N_ub = N_lb + 1 be the 250-digit integers in `cert_c108b_250d.json`.

**Theorem.** N_lb / 10^250 < U < N_ub / 10^250.

Hence floor(10^250 U) = N_lb, so `lb_str` gives the first 250 decimal places of U exactly.

**Corollary.** Granville and Lumley [GL2023, Section 3.1] give C_108b <= U. Combined with the theorem,

C_108b < N_ub / 10^250 = 0.8905362089950989...

**Scope.** The inequality C_108b <= U is cited from [GL2023] and is not reproved here. This work evaluates that known bound to 250 decimal places, 243 more than the 7 places in the table entry 0.8905362... It does not lower the bound itself.

## 2. The Brent-McMillan identity

For x > 0, the standard expansion of the modified Bessel function K_0 is

K_0(x) = -(log(x/2) + gamma) I_0(x) + sum_(k>=0) H_k (x/2)^(2k) / (k!)^2,

where H_0 = 0 and H_k = 1 + 1/2 + ... + 1/k. Put x = 2n and define

- t_k = (n^k / k!)^2,
- I_0(2n) = sum_(k>=0) t_k,
- S_0(n) = sum_(k>=0) H_k t_k.

Dividing by I_0(2n) > 0 gives

gamma = S_0(n) / I_0(2n) - log(n) - K_0(2n) / I_0(2n).   (1)

## 3. Error bounds

**Lemma 1 (Bessel ratio).** For x >= 1, 0 < K_0(x) / I_0(x) < 4 exp(-2x).

*Proof.* Both functions are positive. Since cosh(t) >= 1 + t^2/2,

K_0(x) = int_0^inf exp(-x cosh t) dt <= exp(-x) sqrt(pi/(2x)).

Since cos(t) >= 1 - t^2/2,

I_0(x) = (1/pi) int_0^pi exp(x cos t) dt >= (exp(x)/pi) (sqrt(pi/(2x)) - T),

where T = int_pi^inf exp(-x t^2/2) dt <= exp(-x pi^2/2) / (pi x). Put d = T / sqrt(pi/(2x)). For x >= 1, d <= exp(-pi^2/2) sqrt(2/pi) / pi < 1/100. Therefore K_0(x)/I_0(x) <= pi exp(-2x) / (1 - d) < 4 exp(-2x). QED

For n = 256 we have x = 512. The integer verifier checks 1477 log(2) < 1024, which gives exp(1024) > 2^1477 and so 4 exp(-1024) < 2^(-1475).

**Lemma 2 (series tails).** Let M >= 2n. Then

sum_(k>M) t_k <= 2 t_(M+1), and sum_(k>M) H_k t_k <= 2 H_(M+1) t_(M+1).

*Proof.* For k > M, t_(k+1)/t_k = (n/(k+1))^2 <= 1/4. For k >= 1, H_(k+1)/H_k <= 2, so the terms H_k t_k have ratio at most 1/2. Compare each tail with a geometric series. QED

Both verifiers use M = 1500, with n = 256 or n = 300, so M >= 2n holds.

**Lemma 3 (log 2).** We have log(2) = 2 artanh(1/3) = 2 sum_(j>=0) 1 / ((2j+1) 3^(2j+1)). After the terms j = 0, ..., J-1, the tail is positive and at most 4 / ((2J+1) 3^(2J+1)).

*Proof.* Consecutive terms have ratio at most 1/9, so the tail is at most 9/8 of its first term, hence below twice that term. QED

For J = 500, 3^1001 > 2^1586, which is checked in integers.

**Lemma 4 (exponential).** For 0 < g < 1, 0 < exp(g) - sum_(k=0..250) g^k / k! < 3/251! < 2^(-1600).

*Proof.* The remainder is less than (1/251!) sum_(i>=0) 252^(-i) < 2/251!. The last inequality is checked in integers. QED

## 4. Verifier 2: integer intervals

`verify_c108b_intiv.py` represents a real y by integers (lo, hi) with lo <= 2^1400 y <= hi. All quantities multiplied or divided are nonnegative, so rounding lower ends down and upper ends up preserves enclosure. The steps are:

1. Enclose I_0(512) and S_0(256) by summing k = 0, ..., 1500 and adding the tails from Lemma 2 to the upper ends.
2. Enclose log(256) = 8 log(2) using Lemma 3.
3. Enclose gamma using (1) and Lemma 1, and check that the interval lies in (0, 1).
4. Enclose exp(gamma) using monotonicity and Lemma 4, then halve it to get U_lo <= 2^1400 U <= U_hi.
5. Check the exact integer inequalities

   N_lb 2^1400 < U_lo 10^250 and U_hi 10^250 < N_ub 2^1400.

Step 5 implies the theorem.

## 5. Verifier 1: Arb balls

`verify_c108b_arb.py` works with 1200-bit Arb balls and checks the enclosure by three routes:

- **Route A:** Arb's built-in value of gamma.
- **Route B:** identity (1) with n = 300, summed term by term with Lemmas 1 and 2.
- **Route C:** Gauss's multiplication formula psi(3z) = log(3) + (1/3)(psi(z) + psi(z+1/3) + psi(z+2/3)). At z = 1/3, with psi(1) = -gamma, it gives

  gamma = -(psi(1/3) + psi(2/3) + 3 log(3)) / 2.

## 6. Independence of the verifiers

The verifiers share no code. Verifier 2 uses no external library, only Python integers.

They do overlap in method. Route B and Verifier 2 both use identity (1), and FLINT documents its built-in Euler constant as a Brent-McMillan computation. Route C is the check that does not use (1): it evaluates the digamma function at 1/3 and 2/3.

## References

- [GL2023] A. Granville and A. Lumley, Primes in short intervals: heuristics and calculations, Experimental Mathematics, 2023.
- [BM1980] R. P. Brent and E. M. McMillan, Some new algorithms for high-precision computation of Euler's constant, Mathematics of Computation 34 (1980), 305-312.
- [Joh2017] F. Johansson, Arb: efficient arbitrary-precision midpoint-radius interval arithmetic, IEEE Transactions on Computers 66 (2017), 1281-1292.
