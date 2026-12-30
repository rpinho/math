# A rational folded trefoil for C_22g

Nine unit-width trapezoids form a flat Möbius band. Its centerline is a trefoil of exact length

$$
L=\frac{6360981634608183957}{1224171486349062160}
  <\frac{16237976321}{3125000000}
  =5.19615242272<4\sqrt3.
$$

This single example proves the strict bound without a limiting argument. The rational sequence below also proves **$C_{22g}\le 3\sqrt3$**. Every finite member has strictly separated closed folds. No claim of attainment is needed.

## Scope and prior work

The [constant entry](https://teorth.github.io/optimizationproblems/constants/22g.html) lists $4\sqrt3$ and asks about the admissibility of the triangular stacks in [Yoo, Corollary 9](https://arxiv.org/pdf/2601.10278v1#page=12). Yoo already reports $3\sqrt3$. [Yaromych's figure-eight paper, Lemma 2](https://hexagonmath.org/pdf/2612.10204v1) gives a way to displace triangular stacks. Its [supplement](https://github.com/makxs312/short-moebius-bands/tree/93fc3ca327273e93b17c56c4d55b6c72a33931fb/figure-eight/code) already includes a trefoil as a control. This construction uses the bottom-to-top permutation of the [trefoil entry](https://github.com/makxs312/short-moebius-bands/blob/93fc3ca327273e93b17c56c4d55b6c72a33931fb/figure-eight/code/examples.json), with different offsets giving four crossings and rational directions replacing the equilateral ones. The result improves the listed bound and matches the earlier reported limit. Priority for a new numerical record is unestablished.

## Reproduce

Run with Python 3.8 or later. Both programs use only the standard library. Neither imports the other or needs a network connection.

```sh
python3 -O verify_primary.py
python3 -O verify_independent.py
```

Each defaults to the adjacent `certificate.json` and accepts an optional certificate filename. An error gives a nonzero exit status. All geometric comparisons use exact integers or fractions. Rounding the coordinates to ordinary display precision can erase separations.

* `verify_primary.py` starts with the planar vertices. It checks both longitudinal boundaries, fold reflections, all 36 closed segment pairs, panel containment and edge intersections, the polar braid, a Fox coloring and the length. It runs negative controls for endpoint contact, collinear overlap, proper intersection, malformed geometry, incorrect layer orders, false crossing or length data and trivial coloring. It also checks the family coefficients below.
* `verify_independent.py` starts with the material crease stations and slopes. It composes affine reflections, checks closure of the entire frame and compares the resulting polygons and folds to the file. It tests separation by supporting lines, derives crossings by homogeneous line intersection, matches the signed cyclic diagram and computes the Jones polynomial using all 16 smoothing states.

## Reading the certificate

All indices are cyclic modulo nine. Rational scalars are strings. The panel and crossing indices are integers.

* `centerline[i]` is $C_i$, the midpoint of fold $i$. Panel $P_i$ runs from $C_{i-1}$ to $C_i$. Fold $i$ joins $P_i$ to $P_{i+1}$.
* `folds[i]` lists $C_i-H_i,C_i+H_i$ in that order. The four vertices of `panels[i]` are the previous fold's plus endpoint, the current minus and plus endpoints, then the previous minus endpoint.
* `strip.folds[i]` gives $(T_i,k_i)$ for the material line $x=T_i+k_i z$ with $|z|\le 1/2$. The initial center is $C_8$ at station zero. The initial tangent is `strip.initial_direction`, and the initial transverse vector is its left unit normal. The preceding seam has equation $x=-k_8 z$.
* `bottom_to_top` lists panel indices in increasing height. Each `crossings` row names the overpassing panel, underpassing panel and planar intersection point. Rows are sorted by the unordered panel pair, smaller index first for sorting.
* `length` is the exact period. The verifier requires it to be strictly smaller than `upper_bound`.

## Why the layering works

The order from bottom to top is

$$
(2,6,1,5,0,4,8,3,7).
$$

Every panel contains the origin in its interior. Restricting this single permutation to any subset gives a consistent transitive order throughout every overlap. For each fold, the verifiers check every panel whose rank is strictly between the two incident ranks. In all 19 cases even the closed panel misses the entire closed fold segment.

At a fold the two incident panel labels describe a single material point. Give that point the interval between their ranks and give each other material point its singleton rank. Distinct points with a common image have disjoint intervals by panel injectivity, fold separation and the intervening-panel check. Ordering these intervals gives a transitive comparison including at endpoints. Nearby material points can only lose incident labels, since the panels are closed and finite in number. The comparison is therefore locally constant on pairs of distinct points with the same image.

In [Yaromych, §5](https://hexagonmath.org/pdf/2612.10171v1), the overlap convention precedes L1, L1 specifies the pointwise total order, L2 excludes passage through a fold, and L3 handles overlapping collinear folds. Here L3 is vacuous. The closed-set checks also enforce the stronger endpoint convention in this problem.

## Identifying the knot

Name the four rows A through D. A capital denotes an overpass and a lowercase letter an underpass. Starting on panel zero gives the cyclic word

```text
A b c D B a d C
```

All four determinants of the over and under tangents, in that order, are negative. Numbering arcs from zero and advancing after each underpass gives the nonconstant Fox coloring $(0,1,2,1)$. Twice the over color equals the sum of the two under colors modulo three at each crossing. There are nine colorings, including the three constant ones. The normalized Jones polynomial is $t+t^3-t^4$ with $t=A^{-4}$ and a negative tangent determinant counted as a positive crossing.

For the precise knot type, each edge has $\det(C_{i-1},C_i)>0$, so polar angle about the origin increases strictly. The positive horizontal ray meets three strands. Sweeping counterclockwise encounters B, C, A, D. Their equal-radius pairs occupy slots $1,2,1,2$ respectively, numbered from the inside. The over strand always comes from the outside of that pair. This is the closure of $(\sigma_1\sigma_2)^2$. Replacing the last three letters by the braid relation gives $1121$. Cyclic permutation gives $1112$, and removing the third strand by one destabilization leaves the two-strand braid $111$, the trefoil. This identifies the knot independently of whether either invariant distinguishes it from all other knots.

## Rational family

Start with $(p,q)=(1,4)$ at index zero and iterate $(p,q)\mapsto(q,4q-p)$. The certificate is term 10. Set

$$
a=2pq,\quad b=q^2-p^2,\quad c=q^2+p^2,\quad e=1/(2a).
$$

The recurrence preserves $q^2-4pq+p^2=1$, so $c=2a+1$ and $a^2+b^2=c^2$. Since $q>p>0$ and the new $q$ exceeds $3q$, we have $0<e\le1/16$ and $e\to0$.

Use three periodic vectors and the following offsets.

$$
E_0=(a/b,0),\qquad E_1=(-a/(2b),1/2),\qquad E_2=-E_0-E_1,
$$

$$
s=(1,3,2,2,1,3,3,2,1),\quad r_i=1/3+e s_i,\quad
C_i=r_iE_i-r_{i-1}E_{i+1}.
$$

The half-fold vectors also repeat with period three.

$$
H_0=\frac{(c-a,b)}{2b},\qquad
H_1=\frac{(-c,0)}{2b},\qquad
H_2=\frac{(c-a,-b)}{2b}.
$$

### Strip geometry

Write $Q_i=r_i+r_{i-1}+r_{i-2}$. Subtraction gives $C_i-C_{i-1}=Q_i E_i$. Let $U_i=E_i/|E_i|$ and let $J$ rotate counterclockwise by a quarter turn. Direct substitution gives

$$
2H_i=m_i U_i+JU_i=m_i U_{i+1}-JU_{i+1},\qquad
(m_0,m_1,m_2)=((c-a)/b,a/b,(c-a)/b)
$$

with $m$ periodic. Thus the tangents reflect in the fold axis and the full transverse width is one. Put $T_{-1}=0$, $T_i=T_{i-1}+Q_i|E_i|$ and $k_i=(-1)^i m_i$. The panel isometry is

$$
(x,z)\longmapsto C_{i-1}+(x-T_{i-1})U_i+(-1)^i z JU_i.
$$

On crease $i$ both adjacent isometries give $C_i+2(-1)^i z H_i$. Each station increment is at least $(1+3e)a/b$, strictly larger than $\max m_i=(1+2e)a/b$. Hence both longitudinal edges are positive, the material creases are separated, and a transverse rectangular cut fits inside panel zero. The odd number of reflections reverses $z$ after one period, giving a Möbius band.

### Strict gaps for every term

Use coordinates in the positively oriented basis $(E_0,E_1)$. In this chart the $E$ vectors are $(1,0),(0,1),(-1,-1)$ and the $H$ vectors are $(1+e,1),(-1-e,0),(e,-1)$. For $i\ne j$ and $u=\pm1$ use the chart determinant

$$
G=3\det(H_i,C_j+uH_j-C_i)=g_0+g_1e+g_2e^2.
$$

The entries in the determinant are affine, so the following coefficient checks are finite rational arithmetic. The function `family` in the primary script enumerates all 144 cases. It uses $g_0=G(0)$, $g_1=(G(1)-G(-1))/2$ and $g_2=(G(1)+G(-1))/2-g_0$.

| Fold sides | Constant | Linear | Quadratic |
| --- | --- | --- | --- |
| Different residues modulo 3 | 0 or 6 | at least 3 | at least $-6$ |
| Same residue modulo 3 | 0 | absolute value at least 3 | absolute value at most 6 |

For different sides both endpoints have positive gap. For the same side the folds are parallel, so the two gaps coincide and are nonzero. This separates every pair of closed folds. For each intervening panel $P_k$ at fold $i$, take $j=k-1,k$. Whenever the residue is the same, the enumeration also checks $g_1>0$. All four vertices thus have positive gap, which suffices by convexity.

There is a quantitative clearance. In the cases above, $|G|\ge(3-6e)e\ge21e/8$. The Euclidean distance to the supporting line is $|G|a/(6b|H_i|)$. From $b^2=3a^2+4a+1$ and $a\ge8$ we get $a+1<b<2a$ and $|H_i|<1$. Thus every fold pair and every intervening panel and fold are separated by more than $e/5$. For the certificate this exceeds $4\times10^{-14}$ of the full width.

### Constant diagram and limiting length

In the basis $(E_j,E_{j+1})$ the incoming edge at $C_i$ and the outgoing edge at $C_k$, with $i\equiv k\equiv j\pmod3$, run right and up. Their endpoints at the folds have coordinates $(r_i,-r_{i-1})$ and $(r_k,-r_{k-1})$. For $i\ne k$ the edges cross exactly when $s_i>s_k$ and $s_{i-1}<s_{k-1}$. The two travel distances in these coordinates are $e(s_i-s_k)$ and $e(s_{k-1}-s_{i-1})$. Each is at most $2e$, while every edge spans more than one coordinate unit. Thus the two end regions on each edge stay disjoint. The offsets within each residue class are distinct, ruling out coincident parallels, vertex contacts and ties in crossing order. Every nonparallel pair occurs in this test in one order. The signed diagram is consequently constant throughout the sequence.

The sum of $Q_i$ over each residue class is $3+18e$. Since $b/a\to\sqrt3$ and $c/a\to2$, the lengths satisfy

$$
L=(3+18e)\frac{a+c}{b}\longrightarrow 3\sqrt3.
$$

Only the finite terms are used as admissible ribbons.
