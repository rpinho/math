# Referee report: C_22g folded trefoil

**Scope.** I read the four named files and `22g.md`, and did not open `codex.log`. I ran both verifiers, with and without `-O`. I also wrote a separate exact-rational checker that shares no code with either one. I did not open the external sources (Yoo, both Yaromych papers, the GitHub supplement), so (L1)-(L3) are judged as `22g.md` describes them.

## 1. Model compatibility: passes
My checker recomputed the following exactly:
- **Ribbon:** All nine panels are strictly convex and have width 1. Each fold is centred on the core and reflects the incoming tangent onto the outgoing one. The panel vertices match the certificate.
- **Closure:** `verify_independent.py` composes the nine reflections and gets the exact translation with a transverse flip. The strip is therefore a closed Möbius band, which `22g.md` allows.
- **Folds:** All 36 pairs of closed fold segments are disjoint, with no endpoint contact or collinear overlap.
- **Layers:** One global panel order gives a constant and transitive order on every overlap. In all 19 cases, the closed intermediate panel misses the entire closed fold segment. No nested collinear folds occur. The README's interval argument for points on folds is sound.

The separations are real but tiny, about 10⁻¹³ of the width. Only exact arithmetic can certify them, and both programs use it throughout.

## 2. Knot type: passes
- The core has four transverse crossings, with no triple points or vertex contacts. The signed cyclic word matches the README.
- `verify_primary.py` gets nine Fox 3-colorings and the braid word 1,2,1,2. The reduction (σ₁σ₂)² → 1121 → 1112 → 111 is correct, so the knot is a trefoil. This is stronger than showing it is nontrivial.
- `verify_independent.py` gets V(t) = t + t³ − t⁴, with the unknot normalised to 1.
- As a third check, I evaluated an Alexander determinant at t = 2, 3, 5 and 7. It equals t² − t + 1 each time, and the knot determinant is 3.

## 3. Length and family: passes
- The certificate length is exactly 6360981634608183957/1224171486349062160 ≈ 5.196152422712453. This is strictly below 16237976321/3125000000 = 5.19615242272, which is below 4√3.
- It is strictly **above** 3√3, with L² − 27 ≈ 6.05 × 10⁻¹¹. The certificate alone therefore proves the decimal bound, and the bound 3√3 needs the family.
- **The family proof is sound:**
  - The recurrence preserves q² − 4pq + p² = 1.
  - The strip identities, crossing criterion and length formula (3+18e)(a+c)/b → 3√3 all check.
  - The 144 gap polynomials, with 0 < e ≤ 1/16, give strict separation for every term. This is a uniform proof, not sampling.
- I also rebuilt terms 0 to 40 exactly. Every term passed the fold, layer and diagram tests, and term 10 is the certificate. The minimum fold clearance was at least 0.40e, consistent with the claimed e/5.
- `22g.md` defines the constant as an infimum, so 3√3 does not need to be attained.

## 4. Independence and README: passes, with a priority caveat
- The two programs share no functions. Their only common lines over 12 characters are two standard-library imports and the `__main__` guard. The methods also differ: planar vertices with a braid and Fox coloring, versus material creases with reflections and a Jones state sum.
- Both have zero `ast.Assert` nodes, no float literals and only standard-library imports.
- Both rejected all ten corrupted certificates I tried.
- The four files contain no em dashes and no local paths.
- The README agrees with `22g.md` that Yoo already reports 3√3 and that the open question was admissibility. It also credits Yaromych's displacement idea and layer permutation.

**"Genuine world record" is not established.** The result improves the 4√3 entry in the table, but it only matches Yoo's reported 3√3. The README says this and states that priority is unestablished.

The README also says Yaromych's supplement already contains a trefoil control, but gives no length for it. If that control is admissible and close to 3√3, it could pre-empt even the table improvement. Someone should check this before any announcement.

## Non-blocking recommendations
1. State the length and admissibility of the supplement's trefoil control in the README.
2. Describe the result publicly as "an explicit admissible certificate for 3√3 that improves the listed 4√3", not as a new numerical record.
3. Say in the README that the certificate length is slightly above 3√3.

I found no mathematical error. Acceptance covers the correctness and admissibility of the upper bound C_22g ≤ 3√3, not a claim of priority.

VERDICT: ACCEPT
