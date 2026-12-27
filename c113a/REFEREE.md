# Referee report: C_113a > 0.27370

**Scope:** I checked this by hand, from the text you pasted. I had no way to execute code here, so I did not run either verifier. "Sound" below means that if a script prints PASS, the inequality it certifies is true. The PASS outputs, the 12/12 control counts and the value `0.27382333` are your claims, not my observations.

I found no soundness flaw, sign error, factor error or wrong rounding direction.

## 1. Mathematics

**Lemma 1 (weak duality): correct.**
- At most one vertex v₀ is unmatched, which costs at most max p.
- Any S not containing v₀ has three matched vertices, so by parity it is crossed at least once.
- Disjointness means v₀ spoils at most one S, which costs at most max z.

**Vertex charge: correct.**
- h_x ≤ |x−y| − a·r_y and its mirror image sum to p_x + p_y ≤ |x−y|.
- r_y ≤ |x−y| gives h_x ≥ (1−a)r_x, so p_x ≥ r_x/2. Also p_x ≤ (1+a)r_x/2 ≤ r_x.

**Vertex integral: correct.** Write h₀ = (1−a)R + XR, so E⁰[p₀] = 1/4 + E[XR]/2.
- X > x holds exactly when r_z < c(s)R for every z at distance sR. For s > m this is automatic, because r_z ≤ |z|.
- The nearest neighbour y violates with probability e^{−R²B}.
- For another violator z, y must lie outside B(z, cR), which gives J(s).
- Since c ≥ b, z then lies outside B(y, bR), so z cannot rescue y. Hence P(y does not violate | z violates) ≤ 1 − e^{−R²B}, which justifies g₃(A) − g₃(A+B).
- With R-density 2πr·e^{−πr²}:
  - E[R·e^{−vR²}] = π^{3/2}/(2(π+v)^{3/2}) = g₁(v)
  - E[R³·e^{−vR²}] = 3π^{3/2}/(4(π+v)^{5/2}) = g₃(v)
- Dropping x > x_cut discards a nonnegative quantity.

**Lemma 2 (disjointness): correct.** Equal cardinality guarantees that v ∈ S₁∖S₂ exists, and the contradiction follows.

**Blossom feasibility: correct.**
- R(S) > D(S) forces each nearest neighbour to lie inside S.
- The a·r_u terms cancel, so the slack is at least ½((1−a)|u−w| − h_u^in) ≥ 2z_S when z_S > 0, and at least 0 otherwise.
- An edge joining two blossoms has slack ≥ 2·max(z₁, z₂) ≥ z₁ + z₂.
- An edge inside S crosses nothing.

**Boundary and de-Poissonisation: correct.**
- Potentials computed from the full process remain feasible when restricted to the window.
- R(S) > t with S ∋ 0 forces at most 3 points in B(0,t), so all moments are finite and both maxima are O(ℓ) in expectation.
- Adding or removing k points changes M by O(√(k+1)), which gives O(n^{1/4}).

**Mecke constant: correct.**

| Step | Factor |
|---|---|
| Unordered triples per unit area | 1/3! |
| Choice of longest edge | 3, giving 1/2 |
| Position of y | 2πs ds |
| Position of z | s² du dv |
| Reflections in u and v | 4 |
| Dual value | (1−a)s/4 · ∫_{t₀}^∞ P(R/s > t) dt |

- When t₀ = 1 > H̃/(1−a), the omitted boundary term is nonnegative, so the inequality points the right way.
- The union of the three balls lies in B(c, (t+r̃)s), which lower-bounds the void probability.
- ∫₀^∞ s⁴e^{−πρ²s²} ds = 3/(8π²ρ⁵), and integrating in t gives a further (t₀+r̃)^{−4}/4.
- The product is π(1−a) · 3/(8π²) · 1/4 = **3(1−a)/(32π)**, as stated.

## 2. Verifier 1 (integer intervals)

- **Primitives:** `cdiv`, `isqrt_floor` (starts above the root), `sqrt_iv`, `mul_nn` and `div_pp` all round outward. Machin's formula and its remainder are correct.
- **arcsin and arccos:** The coefficients are right. The tail bound 3x⁵⁷/57 is valid for x ≤ 3/4, and arguments never exceed about 0.7142. Interval endpoints are swapped correctly for the decreasing arccos.
- **`lens2_iv`:** The sign-dependent choice of denominator for c₂ is correct. The Heron term is subtracted with the correct opposite endpoints.
- **Main integral:** The integrand decreases in x, so right endpoints give a lower bound.
- **Inner integral:**
  - c is minimised at (x₁, s₀), and A increases in both c and s.
  - g₃(A) − g₃(A+B) decreases in A and increases in B.
  - J decreases in c. `U_hi` handles both signs of 1−c².
  - Cells cover [1, m(x₁)], and any excess is nonnegative.
- **Blossom sum:**
  - Only cells wholly inside the domain count, and widths are rounded down so no area is double counted.
  - H, t₀ and r_meb are rounded up. Circumradius ≥ r_meb always holds, and the Jung cap 1/√3 is valid for diameter 1.
- **Final comparison:** `tot_lo > t_hi` is strict and in the right direction.

## 3. Verifier 2 (Arb)

- `safe_sqrt_acb` requires Re z > 0, and `safe_acos_acb` requires Re(1−z²) > 0. These exclude the branch cuts, so the analytic flag is honoured.
- The x-cell monotonicity matches Verifier 1, with s integrated by rigorous quadrature. Non-convergence only widens the ball.
- `.lower()` and `.upper()` are used in the correct directions. A NaN makes the final comparison false, so the script fails closed.

## 4. Hygiene and controls

- Neither file contains an `assert` or a float literal, and Verifier 1 contains no `ast.Div`.
- Each script has 12 controls, and each expected substring matches the message raised on the relevant path.
- The certified inequality is valid for any admissible a, x_cut and grid, so a bad witness cannot produce a false bound.

## 5. Non-blocking findings

1. **Run Verifier 1 before relying on it.** My rough estimate of its s-grid error (about 1.5e-4, with perhaps 30% uncertainty) is close to the slack available at 0.27370. I cannot confirm by hand that it passes. A shortfall would raise an error, not certify something false, and raising `ns_intiv` would fix it.
2. **The README misattributes the gain.** I estimate the blossom term at only 4e-5 to 5.5e-5, so most of the +1.21e-4 must come from a better vertex evaluation. The target 0.27370 is also below your quoted vertex-only limit of 0.273812. Report the two contributions separately.
3. **The 0.273812 limit is not certified by this package.** Cite it or label it numerical.
4. **`previous_record` is read from the witness.** Hard-code it so that the "strict improvement" check cannot be weakened.
5. **The controls test input validation and targets only.** Add mutations of the formulas, such as a wrong prefactor or a flipped rounding, plus coarse `nu`/`nv` cases.
6. **Check that `0.27382333` is rounded down** from the Arb lower endpoint.

## Conclusion

Every mathematical step and both verifiers are sound as written. The numerical claim still depends on both scripts being run and printing PASS.

VERDICT: ACCEPT