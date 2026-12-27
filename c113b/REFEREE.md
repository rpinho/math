# Referee report: C_113b > 73403/250000

I found no soundness flaw, sign error, factor error or rounding-direction bug in the proof or in either verifier.

**I did not run anything.** I have no execution tools here, so this audit is by reading and hand derivation. The numerical inequality still depends on both programs printing PASS on your machine. I also did not check the cited `[Gup2026-3D]` figures or the current table entry.

## 1. Proof

| Step | Result |
|---|---|
| **Lemma 1** | Correct. At most one vertex is unmatched. Each odd S that avoids it is crossed by at least one edge with \|S∩e\| = 1. Disjointness means only one z_S is lost. |
| **Vertex feasibility** | Correct. h_x ≤ \|x−y\| − a r_y and its mirror sum to p_x + p_y ≤ \|x−y\|. The minimum is attained because \|x−y\| − a r_y ≥ (1−a)\|x−y\|. |
| **g_k(v)** | Correct. It equals E[R^k e^{−vR³}] for density 3Kr²e^{−Kr³}. |
| **Nearest-neighbour term** | Correct. h > (1−a+x)R needs r_{y₁} < bR, which has probability 1 − e^{−BR³}. |
| **Exclusion term** | Correct. A competitor at distance sR needs r_z ≥ c(s)R, and r_z ≤ sR gives s ≤ m(x). |
| **g₄(A) − g₄(A+B)** | Correct direction. \|E∪F\| ≤ A+B bounds the joint probability above. The point z cannot fill F, because \|z−y₁\| ≥ cR ≥ bR. |
| **J(s)** | Correct. It is P(\|z−y₁\| ≥ c) for y₁ uniform on the sphere, and \|s−1\| ≤ c ≤ s+1 holds throughout. |
| **Truncation at x_cut** | Correct. The discarded part is a non-negative probability integral. |
| **Lemma 2** | Correct. Equal cardinality guarantees that v ∈ S₁∖S₂ exists. |
| **Blossom feasibility** | Correct. Slack is at least 2z_S for each crossed blossom, so it is at least 2·max(z_S, z_S′) ≥ z_S + z_S′. This is why the factor is 1/4. |
| **Boundary terms** | Correct. p and S(Π) are computed from all of Π, and feasibility survives restriction to the box. Both maxima are O(ℓ^{3/2}). |
| **De-Poissonisation** | Correct order, O(n^{1/3}). The explicit constant 3 is asserted without proof, but only the order is used. |

**Blossom prefactor, rederived independently:**
- Mecke gives (1/3)(1/2!) = 1/6. Choosing the longest edge gives a factor 3, so the total is 1/2.
- The measure is 4πs² ds · s³ · 2 · 2πρ dρ du, where the 2 comes from reflection about u = 1/2.
- The expected dual is at least (s(1−a)/4) ∫_{t₀}^∞ e^{−Ks³(t+r)³} dt. The dropped boundary term at t = 1 is non-negative.
- ∫s⁶e^{−λs³} ds = Γ(7/3)λ^{−7/3}/3, and ∫_{t₀}^∞(t+r)^{−7} dt = (t₀+r)^{−6}/6.
- The product is π²(1−a)Γ(7/3)/(9K^{7/3}) = **4π²(1−a)Γ(4/3)/(27K^{7/3})**, as claimed.

The enclosing-ball inclusion bounds the void volume above, so it bounds the probability below, which is the required direction.

## 2. Verifier 1 (integer intervals)

- **Primitives:** floor and ceiling directions are correct in `q_iv`, `mul_nn`, `div_pp`, `sqrt_iv` and `cbrt_iv`. Both Newton roots start above the root and stop at the floor.
- **Constants:** the Machin, ln 2, atanh and exponential tails are valid.
- **Gamma:** the Stirling remainder lies in (0, 1/(1188z⁹)). The nine-factor reduction from Γ(31/3) to Γ(4/3) is correct.
- **Main integral:** the integrand decreases in x, so right endpoints give a lower bound.
- **Inner integral:**
  - A is minimised at (s₀, c_min) and B is maximised at x₀.
  - The sign split on 1 − c² in U is right.
  - Cells overlap outward, and extending to m(x₁) adds only non-negative terms.
- **Blossom cells:**
  - Only cells fully inside the domain are counted.
  - Distances take the correct corners.
  - r_meb ≤ min(1/√3, max(1/2, r_circ)) is valid for acute and obtuse triangles.

## 3. Verifier 2 (Arb)

- The power functions return NaN unless Re(s) > 0 when analyticity is requested. The remaining operations are polynomial or meromorphic.
- Non-convergence of `acb.integral` would widen the enclosure, not falsify it.
- Per-cell monotonicity matches Verifier 1. All `min`/`max` calls act on exact endpoints, so comparisons are decisive.

## 4. Hygiene and negative controls

- By reading, neither file contains an `assert` or a float literal, and Verifier 1 has no `ast.Div`.
- Every control reaches its expected message, provided the two or three "certified" controls fall above the computed totals.

## 5. Hand plausibility check

These are rough estimates, not certified values.

| Quantity | Estimate |
|---|---|
| Vertex formula at a = 3/4, x_cut = 0.294 | 0.29361, uncertain by several 10⁻⁶ |
| Exact blossom term | 3.5 × 10⁻⁵ |
| Verifier 1 total after grid losses | 0.293618 |
| Verifier 2 total after grid losses | 0.293623 |

Both totals exceed 0.293612, but by only about 10⁻⁵ or less, so the actual runs matter.

## 6. Non-soundness remarks to fix

1. **"Breaks the entire vertex-dual-only continuum barrier" is overstated.** The figure 0.293610 is the limit of a first-moment lower bound, not of E⁰[p₀] itself. Neither verifier certifies it either.
2. **`target_over_exact` is misnamed.** The value 0.293630 appears to lie below the exact analytic total of about 0.293645. It is rejected only because of grid loss, so a finer `nx_arb` could make this control fail.
3. **The independence claim is too strong.** The arithmetic back ends differ, but `parse_rat`, the control harness and the blossom cell scheme are essentially the same in both files.
4. **No control targets the blossom term.** Add one for a coarse `nu` or `nv`, and one showing that the target fails without the blossom contribution.
5. **State the improvement both ways.** It is 2.12 × 10⁻⁴ over the stated 0.2934, but only about 3.2 × 10⁻⁶ over the 0.2936088 attributed to program 2.

None of these affects the validity of the bound. My acceptance covers the mathematics and the verifier logic as written.

VERDICT: ACCEPT