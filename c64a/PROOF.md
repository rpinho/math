# A 250-digit certified enclosure for the Li-Yang bound on C_64a

**Author:** Ricardo Pinho (ORCID 0009-0006-2744-2599), with AI assistance (Claude Opus 5.6, Gemini).
**License:** CC-BY-4.0.

## 1. Setting

Let N(t) be the number of integer lattice points in the closed disc of radius t, and let C_64 be the infimum of the exponents c for which N(t) = pi\*t^2 + O(t^c). C_64a denotes the upper bound for C_64.

**Input theorem (Li and Yang [LY2023], Definition 1.1 and Theorem 1.2).** Let -theta\* be the unique solution in [-7/20, -3/10] of

    -(8/25)*x - (1/200)*(sqrt(2*(1 - 14*x)) - 5*sqrt(-1 - 8*x))^2 + 51/200 = -x.     (1)

Then the circle problem error term, as a function of the squared radius X, satisfies R(X) = O_eps(X^(theta\* + eps)) for every eps > 0.

Putting X = t^2 gives an error O_eps(t^(2\*theta\* + 2\*eps)), hence

    C_64 <= 2*theta*.

This note takes the input theorem as given. What is proved here is the exact value of 2\*theta\* and its first 250 decimal digits.

## 2. Result

**Theorem.** 2\*theta\* = (3292 + 25\*sqrt(1717))/6881, and with

    N_lb = 6289663519481228134716143478830796058997715079354448891812124073282870637207465821945964243259474224860913266632043845822100583835507576260033085559803523457586501395480366823622771999827195098807561377721305083373448514056821980620746916478941508182

and N_ub = N_lb + 1, we have

    N_lb/10^250 < 2*theta* < N_ub/10^250.

Consequently C_64 < N_ub/10^250, and N_lb gives the first 250 decimal digits of 2\*theta\*.

## 3. Reduction to a quadratic

Put x = -t with t in [3/10, 7/20], and define

    A(t) = 2 + 28t,    B(t) = 8t - 1,    Q(t) = A(t)*B(t) = 224t^2 - 12t - 2.

Let g(x) be the left side of (1) minus the right side. Since

    (sqrt(A) - 5*sqrt(B))^2 = A + 25B - 10*sqrt(Q) = 228t - 23 - 10*sqrt(Q),

multiplying by 200 gives

    200*g(-t) = 51 - 136t - (228t - 23) + 10*sqrt(Q)
              = 10*sqrt(Q(t)) - W(t),    W(t) = 364t - 74.                           (2)

On [3/10, 7/20] the linear functions A, B and W are positive, because they are positive at both endpoints. In particular W(3/10) = 35.2. Both sides of 10\*sqrt(Q) = W are therefore positive, and squaring is an equivalence:

    g(-t) = 0  <=>  W(t)^2 - 100*Q(t) = 0.

Expanding,

    W^2 - 100Q = 110096t^2 - 52672t + 5676 = 4*P(t),
    P(t) = 27524t^2 - 13168t + 1419.                                                 (3)

## 4. Uniqueness and closed form

At the endpoints,

    100*P(3/10) = -5424 < 0,    400*P(7/20) = 72756 > 0.

P has a positive leading coefficient, so 3/10 lies strictly between its two roots. The smaller root is below 3/10. The larger root is above 3/10, and it is below 7/20 because P(7/20) > 0. Hence P has exactly one root in the interval, the larger one.

The discriminant is

    13168^2 - 4*27524*1419 = 17170000 = 100^2 * 1717,

so

    theta* = (13168 + 100*sqrt(1717))/55048 = (3292 + 25*sqrt(1717))/13762,
    2*theta* = (3292 + 25*sqrt(1717))/6881.

**Uniqueness without squaring.** By (2), the t-derivative of 200\*g(-t) is

    5*(448t - 12)/sqrt(Q(t)) - 364.

On [3/10, 7/20], 0 < 448t - 12 <= 144.8. Q is increasing there, so Q(t) >= Q(3/10) = 14.56 > 3.8^2. The first term is then below 724/3.8 < 191, and the derivative is negative. Thus g is strictly increasing in x on [-7/20, -3/10]. Verifier 1 certifies this independently with ball arithmetic.

## 5. Enclosure

Let T = 10^250. The two claimed inequalities are equivalent to

    6881*N_lb - 3292*T < 25*sqrt(1717)*T < 6881*N_ub - 3292*T.

Once 6881\*N_lb > 3292\*T is known, all three quantities are positive, so they may be squared. The claim becomes a statement about integers:

    (6881*N_lb - 3292*T)^2 < 625*1717*T^2 < (6881*N_ub - 3292*T)^2.                 (4)

Verifier 2 checks the positivity condition and (4) in exact integer arithmetic. This completes the proof, given a successful run. QED

## 6. Two independent verifications

| | `verify_c64a_arb.py` | `verify_c64a_intiv.py` |
|---|---|---|
| Object checked | equation (1) as stated | quadratic (3) and inequalities (4) |
| Arithmetic | 1200-bit Arb balls | exact Python integers |
| Uniqueness | g' > 0 on 20 covering cells | endpoint signs of P |
| Enclosure | g(-N_ub/(2T)) < 0 < g(-N_lb/(2T)) | comparison of squares |
| Uses the closed form | no | yes, after deriving it |

In Verifier 1, the sign change and the intermediate value theorem place a zero of g strictly between the two points. Monotonicity shows that it is the only zero in the interval, so it equals -theta\*.

Each program also checks that planted errors in the certificate are rejected at the expected stage.

## 7. Scope

- The bound C_64 <= 2\*theta\* is due to Li and Yang. This note does not reprove or improve it.
- The contribution is the exact closed form and the certified expansion, which adds 240 digits to the recorded 10-digit value 0.6289663519...

## Reference

[LY2023] X. Li and X. Yang, *An improvement on Gauss's Circle Problem and Dirichlet's Divisor Problem*, arXiv:2308.14859v2.
