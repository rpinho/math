# A certified 250-digit upper bound for Landau's constant (C_57b)

Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).
License: CC-BY-4.0.

## 1. Statement

Let

    L_Rad = Gamma(1/3) * Gamma(5/6) / Gamma(1/6).

Rademacher [Rad1943] proved that Landau's constant satisfies C_57b <= L_Rad. That theorem is cited here, not reproved.

**Theorem.** With the 250-digit integers N_lb and N_ub = N_lb + 1 stored in `cert_c57b_250d.json`,

    N_lb/10^250 < L_Rad < N_ub/10^250 < 5433/10000.

Hence C_57b < N_ub/10^250 = 0.5432589653429767...

The bound is below the rounded table value 0.5433 by 4.1034657...e-5. The closed form is Rademacher's. What is added here is a certified decimal enclosure of it.

**Proposition (AGM form).** Let k = (sqrt(6)-sqrt(2))/4 = sin(pi/12) and k' = (sqrt(6)+sqrt(2))/4 = cos(pi/12). Then

    L_Rad = 2^(1/3) * AGM(1, k') / 3^(3/4).

## 2. Proof of the proposition

Write A = Gamma(1/3).

**Step 1: reduce L_Rad to A.** Euler reflection gives

    Gamma(1/6) * Gamma(5/6) = pi/sin(pi/6) = 2*pi,
    Gamma(2/3) = pi/(sin(pi/3)*A) = 2*pi/(sqrt(3)*A).

Legendre duplication, Gamma(z)*Gamma(z+1/2) = 2^(1-2z)*sqrt(pi)*Gamma(2z), at z = 1/6 gives

    Gamma(1/6) * Gamma(2/3) = 2^(2/3) * sqrt(pi) * A.

Therefore

    Gamma(1/6) = 2^(-1/3) * sqrt(3) * A^2 / sqrt(pi),                    (1)

    L_Rad = 2*pi*A / Gamma(1/6)^2 = 2^(5/3) * pi^2 / (3*A^3).            (2)

**Step 2: a Beta integral.** Let J be the integral of dt/sqrt(t^3-1) over (1, infinity). Substituting t = w^(-1/3),

    J = (1/3) * B(1/6, 1/2) = (1/3) * Gamma(1/6) * sqrt(pi) / Gamma(2/3).

Using (1) and the value of Gamma(2/3),

    J = A^3 / (2^(4/3) * pi).                                            (3)

**Step 3: the same integral as an elliptic integral.** Substitute t = 1 + sqrt(3)*s with s = tan(phi/2)^2 and 0 < phi < pi. Then

    t^3 - 1 = 3*sqrt(3)*s*(s^2 + sqrt(3)*s + 1),
    dt = sqrt(3)*sqrt(s)*(1+s) dphi.

Also s^2 + sqrt(3)*s + 1 = (1+s)^2 - (2-sqrt(3))*s, and s/(1+s)^2 = sin(phi)^2/4. Hence

    dt/sqrt(t^3-1) = 3^(-1/4) * dphi / sqrt(1 - k^2*sin(phi)^2),
    k^2 = (2-sqrt(3))/4.

Since ((sqrt(6)-sqrt(2))/4)^2 = (8-4*sqrt(3))/16 = (2-sqrt(3))/4, this k is the modulus in the proposition, and 1-k^2 = (2+sqrt(3))/4 = k'^2. Integrating over (0, pi) gives J = 2*3^(-1/4)*K(k), where K is the complete elliptic integral of the first kind. With (3),

    K(k) = 3^(1/4) * A^3 / (2^(7/3) * pi).                               (4)

**Step 4: Gauss's formula.** Gauss's theorem states AGM(1, k') = pi/(2*K(k)). By (4),

    AGM(1, k') = 2^(4/3) * pi^2 / (3^(1/4) * A^3).

Multiplying by 2^(1/3)/3^(3/4) gives 2^(5/3)*pi^2/(3*A^3), which equals L_Rad by (2). QED.

## 3. Verifier 1: Gamma values in ball arithmetic

`verify_c57b_arb.py` evaluates Gamma(1/3)*Gamma(5/6)/Gamma(1/6) in Arb at 1200 bits. An Arb comparison returns true only if it holds for every point of the balls involved, so a passing check of both strict inequalities proves the theorem, given the correctness of Arb. The script also evaluates the AGM form in Arb, checks that it lies in the same window, and checks that the two values differ by less than 10^-300.

## 4. Verifier 2: integer intervals

`verify_c57b_intiv.py` evaluates only the AGM form. A real x is enclosed by integers (lo, hi) with lo <= 2^1400 * x <= hi. Every lower endpoint is rounded down and every upper endpoint is rounded up.

1. **Roots.** Integer square and cube roots come from Newton iteration. Each result r is accepted only after checking r^2 <= X < (r+1)^2 or r^3 <= X < (r+1)^3. The final checks, not the convergence of Newton's method, establish correctness.
2. **AGM.** Put a_0 = 1, b_0 = k', a_(j+1) = (a_j+b_j)/2 and b_(j+1) = sqrt(a_j*b_j). Since b_0 <= a_0, the inequality of arithmetic and geometric means gives b_j <= b_(j+1) <= a_(j+1) <= a_j, so b_j <= AGM(1, k') <= a_j for every j. Both maps are increasing in each argument, so outward rounding of endpoints preserves enclosure. After 14 steps, the lower endpoint for b and the upper endpoint for a enclose the AGM.
3. **Convergence.** This affects only the width, not the validity. From a_(j+1)-b_(j+1) = (a_j-b_j)^2/(2*(sqrt(a_j)+sqrt(b_j))^2), the gap contracts quadratically. It starts below 0.035, so after 14 steps rounding error dominates.
4. **Constants.** 2^(1/3) comes from one integer cube root, and 3^(3/4) = sqrt(sqrt(27)) from two nested square roots.
5. **Combination.** If c, m and t denote the scaled enclosures of 2^(1/3), the AGM and 3^(3/4), then

       L_lo = floor(c_lo*m_lo/t_hi),   L_hi = ceil(c_hi*m_hi/t_lo)

   enclose 2^1400 * L_Rad, because all quantities are positive.

The script then checks the exact integer inequalities

    N_lb * 2^1400 < L_lo * 10^250,
    L_hi * 10^250 < N_ub * 2^1400,
    10000 * N_ub < 5433 * 10^250.

With the proposition, these imply the theorem.

## 5. What is assumed

- Rademacher's inequality C_57b <= L_Rad.
- Classical facts: Euler reflection, Legendre duplication, the Beta integral and Gauss's AGM formula.
- For Verifier 1, the correctness of Arb and python-flint. For Verifier 2, the correctness of Python integer arithmetic.

The two verifiers use different formulas and different arithmetic. They read the same certificate file.

## References

- [Rad1943] H. Rademacher, On the Bloch-Landau constant, Amer. J. Math. 65 (1943), 387-390.
- J. M. Borwein and P. B. Borwein, Pi and the AGM, Wiley, 1987.
- F. Johansson, Arb: efficient arbitrary-precision midpoint-radius interval arithmetic, IEEE Trans. Comput. 66 (2017), 1281-1292.
