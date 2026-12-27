# Referee report: $C_{109a} > 80423/125000$, conditional on the upstream base

I found no soundness flaw, sign error, factor error or rounding-direction bug. I had no execution or network access, so three limits apply:

- **Verifiers not run:** I audited both by reading them and checked the key integral by hand.
- **Upstream not audited:** I did not check `[Gup2026-109a-lower]`, its commit, or that its cutoffs are $113/100$ and $12/5$ with $k\le4$ only.
- **What is accepted:** the implication "pinned base inequality ⇒ $C_{109a} > 0.643384$", not an unconditional record.

## 1. Mathematics

| Step | Finding |
|---|---|
| **Component-count formula** | Sound. The number of MST edges longer than $r$ is (components of $G_r$) − 1. Integrating over $r$ and normalising per point gives $\int \mathbb{E}^0[1/\lvert C_r(0)\rvert]\,dr$. Infinite components contribute 0. |
| **De-Poissonisation and boundary** | Sound, by citation to Steele and Avram–Bertsimas. The new term uses only bounded $r$ and finite $k$, so it is a local functional with vanishing boundary contribution. |
| **Weak duality** | Not used. The argument is direct, by positivity and disjointness. |
| **Disjointness** | Sound. $E_k(r)\subseteq\{\lvert C_r(0)\rvert=k\}$, so distinct $k\ge5$ are disjoint from each other and from $k\le4$. Both verifiers enforce `k_min >= 5` and `r_min >= 113/100`. |
| **Component-size lemma** | Sound. Points in the closed ball $\bar B(0,u)$ join to 0 because $u<r$. Outside points have norm $>r+u$ a.s., so they are more than $r$ from every cluster point. |
| **Palm/Mecke factor** | Sound. The outermost point is unique, so no extra symmetry factor arises. The other $k-2$ points give $(\pi u^2)^{k-2}/(k-2)!$. |
| **Exponent** | $\pi u^2+\pi((r+u)^2-u^2)=\pi(r+u)^2$. Correct. |
| **Weight $1/k$** | Correct, and applied exactly once. |
| **Truncation to $k\le20$, $r\le2$** | Drops only nonnegative terms, so the direction is safe. |

**Independent check of the integral.** I integrated over $r$ first, which gives error functions, and summed over $k$ in closed form. I then applied a trapezoid rule in $u$ with step $0.1$, treating the kink at $u=1.13$ separately. This non-rigorous estimate is $\approx 9.459\times10^{-7}$, against the claimed $9.45955\times10^{-7}$. The target needs only $8.56647\times10^{-7}$.

**Final arithmetic.**
- Verifier 1: $0.643383143353 + 0.000000899667 = 0.643384043020 > 0.643384$.
- Verifier 2: $0.643383143353 + 0.000000945955 \approx 0.643384089308 > 0.643384$.
- $80423/125000 = 0.643384$ exactly, which exceeds the previous $0.643383241450$.

## 2. Verifier 1 (integer intervals)

- **$\pi$:** the Machin signs, endpoint swaps and alternating remainder are correct.
- **`exp_neg_iv`:** sound lower bound.
  - Halving rounds up, so $2^k y_{hi}\ge x_{hi}$.
  - The Taylor sum stops at the odd index 47, after a negative term. Negative terms use `t_hi` and positive terms use `t_lo`.
  - The repeated squarings round down.
- **Cell bound:** the polynomial and prefactor are evaluated at $u_0$ and the exponential at $r_1+u_1$. Both are the correct monotone corners.
- **Domain:** $u\in[0,r_0]$ is a subset of $[0,r]$ throughout each $r$-cell, so the omitted sliver is nonnegative.
- **Rounding:** `dr_lo`, `du_lo`, `u0_lo` and `pi_lo` round down. `r1_hi`, `u1_hi` and `pi_hi` round up. All products round down.
- **Factorials:** `fact[k-2]` is $(k-2)!$.
- **Expected grid loss:** a first-order estimate gives about 4.9%, matching the reported gap between $8.99667\times10^{-7}$ and $9.45955\times10^{-7}$.
- **Final comparison:** lower total against upper target, which is correct.

## 3. Verifier 2 (Arb)

- **Rescaling:** for $u=rt$, the Jacobian $r$ is present in `two * pi * u * r`.
- **Coefficients:** the preloop builds $(k_{\min}-3)!$ and the main loop then yields $1/(k(k-2)!)$. Correct.
- **Ignoring the `analytic` flags:** valid, because the integrand is entire in both variables.
- **Nested integration:** valid. For a wide ball $r$, the inner integral encloses the value for every $r$ in that ball, and the result is holomorphic in $r$.
- **Tolerances:** they affect only the enclosure width, not its validity.
- **Final comparison:** `total.lower() > target.upper()` is correct.

## 4. Hygiene and negative controls

- **AST claims:** neither file contains an assert or a float literal. Verifier 1 has no true division. Verifier 2 uses `/` on Arb balls and paths, and does not claim otherwise.
- **`-O` flag:** harmless, since all checks raise explicitly.
- **Controls:** I traced all 13 in each file, and each is rejected for its intended reason. Verifier 2's `target_over_exact` ($0.6433841$) is a tight test, about $1.07\times10^{-8}$ above the certified value.

## 5. Non-blocking corrections

1. State that $B(0,u)$ is **closed**. With open balls, the outermost point would lie in the annulus required to be empty.
2. Replace "Certifies $\Delta_{k\ge5} = 9.4595\ldots$" with "$\Delta_{k\ge5}\ge$". The computed number is the truncated star integral, not the full tail.
3. The title says "All-$k\ge5$", but the certificate sums $k=5,\dots,20$.
4. `previous_record` is read from the witness and not pinned. This affects only the "improves" check, not the bound.
5. Verifier 1's displayed `upstream_base` should print as `0.643383143352`, because it is floored twice. The comparison is unaffected.
6. Verifier 1's comment "Target 1e-7 above certified value" is inaccurate. The gap is about $1.57\times10^{-7}$.
7. Clean up the unresolved "?" and "Careful:" comments in `exp_neg_iv`.

Before publication, run both verifiers and confirm that the upstream commit proves the base inequality exactly as stated in Section 1 of the README. Any public claim should keep the word "conditional".

VERDICT: ACCEPT