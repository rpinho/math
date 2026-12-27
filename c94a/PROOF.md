# A 250-digit certified enclosure for the C_94a lower bound

**Author:** Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).
**License:** CC-BY-4.0

## Statement

Let C_94a be the optimal asymptotic competitive ratio for online bin packing. Put T = 10^250 and

    r* = (1363 - sqrt(1387369)) / 120.

Let N_lb and N_ub = N_lb + 1 be the integers in `cert_c94a_250d.json`. Then

    N_lb/T < r* < N_ub/T,

and therefore

    C_94a >= r* > N_lb/T = 1.5427809064729661...

## Imported result

The inequality C_94a >= r* is a theorem of Balogh, Bekesi, Dosa, Epstein and Levin [BBDEL2021], proved with an adaptive adversary. It is used here as published and is not reproved. Everything below concerns the number r*.

## Step 1: the quadratic

Let P(r) = 60 r^2 - 1363 r + 1960. Its discriminant is

    1363^2 - 4*60*1960 = 1857769 - 470400 = 1387369,

so the roots of P are (1363 - sqrt(1387369))/120 and (1363 + sqrt(1387369))/120, and r* is the smaller one.

## Step 2: uniqueness in [1, 2]

We have P(1) = 657 > 0 and P(2) = -526 < 0, so P has a root in (1, 2). For r in [1, 2],

    P'(r) = 120 r - 1363 <= 240 - 1363 = -1123 < 0,

so P is strictly decreasing there and the root is unique. The larger root exceeds 1363/120 > 2, so the root in (1, 2) is r*.

## Step 3: two criteria for the enclosure

**Sign criterion.** Let x and y lie in [1, 2]. Since P is strictly decreasing on this interval, P(x) > 0 > P(y) holds if and only if x < r* < y.

**Square criterion.** Suppose 120 N_ub < 1363 T. Then 1363 T - 120 N is positive for N = N_lb and for N = N_ub. The inequality N_lb/T < r* is equivalent to 1363 T - 120 N_lb > T sqrt(1387369), and r* < N_ub/T is equivalent to 1363 T - 120 N_ub < T sqrt(1387369). Squaring positive quantities preserves order, so the enclosure is equivalent to

    (1363 T - 120 N_lb)^2 > 1387369 T^2 > (1363 T - 120 N_ub)^2.

This is a comparison of explicit integers.

## Step 4: direct reconstruction of N_lb

Let s = floor(T sqrt(1387369)) and A = 1363 T - s. Since 1177^2 = 1385329 < 1387369 < 1387684 = 1178^2, the number 1387369 is not a perfect square, so its square root is irrational and s < T sqrt(1387369) < s + 1. Hence

    (A - 1)/120 < T r* < A/120.

No multiple of 120 lies strictly between the consecutive integers A - 1 and A, so no integer lies strictly between the two bounds. It follows that

    floor(T r*) = floor((A - 1)/120).

The right side uses only integer arithmetic. The verifier computes it and checks that it equals N_lb.

## Step 5: comparison with the printed decimal

The 10-digit printed value is 1.5427809064 = 15427809064/10^10. The integer inequality

    N_lb * 10^10 > 15427809064 * 10^250

shows that N_lb/T is strictly larger. The difference is approximately 7.296612e-11, and the enclosure certifies 240 further decimal digits.

## Scope

The improvement is over the truncated decimal 1.5427809064. The exact bound r* is due to [BBDEL2021], and it is stronger than any truncation of it, including N_lb/T. This bundle certifies digits of a known closed form. It gives no new adversary construction.

## Verification

- `verify_c94a_arb.py` uses the sign criterion in 1200-bit Arb ball arithmetic, bounds P' on a ball containing [1, 2], and evaluates the closed form separately.
- `verify_c94a_intiv.py` uses the square criterion and the reconstruction in Step 4, in exact integer arithmetic. As a supplementary check it also evaluates the signs of the homogenized polynomial exactly.

The programs share no code. Both rely on the algebra in Steps 1 to 4 and on the imported theorem.

## Reference

[BBDEL2021] J. Balogh, J. Bekesi, G. Dosa, L. Epstein, A. Levin, *A new lower bound for classic online bin packing*, Algorithmica 83 (2021); preliminary version in WAOA 2019; arXiv:1807.05554.
