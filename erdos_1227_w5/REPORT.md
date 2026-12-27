# Open Erdős Problems Wave 5: Explicit Machine-Verified Finite Witnesses for #576 ($Q_3$), #813, and #1206

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25700509.svg)](https://doi.org/10.5281/zenodo.25700509)

**Zenodo Archive:** [10.5281/zenodo.25700509](https://doi.org/10.5281/zenodo.25700509) (Concept DOI: [10.5281/zenodo.25700508](https://doi.org/10.5281/zenodo.25700508))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed as open in `teorth/erdosproblems` ([Erdős #576](https://www.erdosproblems.com/576), [Erdős #813](https://www.erdosproblems.com/813), and [Erdős #1206](https://www.erdosproblems.com/1206)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project code and distinct core algorithms.

**Scope note:** All three Erdős problems have `status.state == "open"` in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-27; for #813, note that a December 2026 upper-bound claim has been discussed in the literature/forum and is under review, not merged as resolved in the tracker). Each witness establishes an explicit finite constructive bound (lower bound for #576 and #1206; upper bound for #813) via exact integer verification; none of the witnesses are claimed to be extremal or optimal. Comparisons against OEIS exact cutoffs and elementary, greedy, or Ramsey baselines are provided for context; stronger published or unpublished finite constructions may exist outside the cited sources.

---

## 1. Erdős #576 ($k = 3$ Case): Turán Number $\mathrm{ex}(n; Q_3)$ for 3-Cube-Free Simple Graphs

- **Problem:** [Erdős Problem #576](https://www.erdosproblems.com/576) (Open; OEIS [A402951](https://oeis.org/A402951), accessed 2026-12-27)
- **Definition:** Let $Q_3$ be the 3-dimensional hypercube graph (8 vertices, 12 edges). Let $\mathrm{ex}(n; Q_3)$ be the maximum number of edges in a simple undirected graph on $n$ vertices containing no subgraph isomorphic to $Q_3$ (not necessarily induced). Erdős and Simonovits (1970) proved $(\tfrac{1}{2} + o(1)) n^{3/2} \le \mathrm{ex}(n; Q_3) \ll n^{8/5}$; determining the true asymptotic order of $\mathrm{ex}(n; Q_3)$ remains open.
- **Prior-art baselines:** OEIS A402951 (`b402951.txt`, accessed 2026-12-27) tabulates exact values through $n = 19$ ($\mathrm{ex}(19; Q_3) = 76$). Because $Q_3$ is 2-connected on 8 vertices, gluing $m = \lfloor (n - 19)/6 \rfloor$ copies of $K_7$ and one remainder clique $K_{r+1}$ (where $r = (n - 19) \bmod 6$) onto a single vertex of an extremal 19-vertex $Q_3$-free graph introduces no $Q_3$ subgraph, yielding the OEIS-glued baseline $b(n) = 76 + 21\lfloor (n - 19)/6 \rfloor + \binom{r+1}{2}$ for all $n \ge 19$. Across the reported finite range $20 \le n \le 36$, $b(n)$ dominates OEIS monotonicity ($\ge 76$), the standalone $K_7$-windmill $w(n) = 21\lfloor (n - 1)/6 \rfloor + \binom{((n - 1) \bmod 6) + 1}{2}$, the complete bipartite $Q_3$-free graph $K_{3, n-3}$ ($3(n-3)$ edges), and the $C_4$-free Erdős-Rényi polarity graph $ER(q)$ on $q^2 + q + 1 \le n$ vertices (for $n \le 36$, the largest prime-power instance is $q = 5$ giving 90 edges on 31 vertices vs. $b(31) = 118$; asymptotically $ER(q) \sim \tfrac{1}{2} n^{3/2}$ overtakes the linear $b(n)$ at $q = 7, n = 57$ with 224 edges vs. $b(57) = 205$).
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded bitmask local search solver (`solvers/solve_576.cpp`) found a 76-edge $Q_3$-free graph on $n = 19$ vertices in 0.01s, matching the exact OEIS endpoint $\mathrm{ex}(19; Q_3) = 76$ (heuristic lower bound only; this calibration graph is not included in `manifest.json`).

| Vertices ($n$) | $K_7$-Windmill $w(n)$ | OEIS-Glued Baseline $b(n)$ | **Verified $Q_3$-Free Edges $\lvert E \rvert$ ($\mathrm{ex}(n; Q_3) \ge \lvert E \rvert$)** | Gain vs. OEIS-Glued $b(n)$ | Gain vs. OEIS Monotonicity (76) | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **20** | 64 | 77 | **83** | **+6** | **+7** | `witnesses/e576_n20_e83.txt` | `210c44ffd1a3898f` |
| **24** | 78 | 91 | **109** | **+18** | **+33** | `witnesses/e576_n24_e109.txt` | `365178e4d7ecb253` |
| **28** | 90 | 103 | **138** | **+35** | **+62** | `witnesses/e576_n28_e138.txt` | `189ae36d7fbdf610` |
| **32** | 106 | 119 | **168** | **+49** | **+92** | `witnesses/e576_n32_e168.txt` | `f41b71b0c8d11fee` |
| **36** | 120 | 133 | **196** | **+63** | **+120** | `witnesses/e576_n36_e196.txt` | `453c468a10ff992c` |

---

## 2. Erdős #813: Minimum Clique Number $h(n)$ of Graphs Where Every 7 Vertices Contain a Triangle

- **Problem:** [Erdős Problem #813](https://www.erdosproblems.com/813) (Listed as `open` in `teorth/erdosproblems`, accessed 2026-12-27; recent December 2026 upper-bound progress has been announced and is under review; OEIS [A404139](https://oeis.org/A404139), accessed 2026-12-27)
- **Definition:** Let $h(n)$ be the largest integer $k$ such that every simple graph on $n$ vertices in which every 7-vertex subset contains a triangle ($K_3$) must contain a clique of size at least $k$ (equivalently, $h(n) = \min \{ \omega(G) : |V(G)| = n,\; \text{every 7-vertex subset of } G \text{ contains } K_3 \}$). Erdős and Hajnal proved $n^{1/3} \ll h(n) \ll n^{1/2}$, and Bucić and Sudakov (2023) improved the lower bound to $h(n) \gg n^{5/12 - o(1)}$. A single $n$-vertex simple graph $G$ with $\omega(G) \le k$ and zero triangle-free 7-vertex induced subgraphs constructively proves the finite upper bound $h(n) \le k$ (and by monotonicity $h(m) \le k$ for all $m \le n$).
- **Prior-art baselines:** OEIS A404139 (`b404139.txt`, accessed 2026-12-27) tabulates exact values through $n = 24$ ($h(17) = 4$, $h(18) = \dots = h(24) = 5$). Adding $k - 5$ universal vertices to an extremal 24-vertex graph with $\omega = 5$ increases both $n$ and $\omega$ by $k - 5$ while preserving the 7-vertex triangle property, giving the OEIS-apex baseline $n_{\text{OEIS}}(k) = 24 + (k - 5) = k + 19$. Independently, choosing a $(3, k + 1)$-Ramsey-critical graph $H$ on $R(3, k + 1) - 1$ vertices satisfying both $\alpha(H) \le 2$ and $\omega(H) \le k$, every 6 vertices of $H$ contain a triangle (since $R(3, 3) = 6$), so $G = H \sqcup \{v_0\}$ (adding one isolated vertex) has every 7 vertices containing a triangle and $\omega(G) = \omega(H) \le k$ on $R(3, k + 1)$ vertices. Using Radziszowski's Dynamic Survey values ($R(3, 7) = 23$, $R(3, 8) = 28$, $R(3, 9) = 36$, $40 \le R(3, 10) \le 41$, $47 \le R(3, 11) \le 50$), this classical Ramsey+1 construction achieves at most $n_{\text{Ramsey+1}}(k) \le R(3, k + 1)$ vertices for clique bound $k$.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded simulated annealing solver (`solvers/solve_813.cpp`) found valid witnesses for $n = 17, k = 4$ (matching the exact $k = 4$ OEIS transition $h(17) = 4, h(18) = 5$) in 1.04s and for $n = 22, k = 5$ (inside the OEIS $h = 5$ plateau) in 0.12s (these calibration graphs are not included in `manifest.json`).

| Clique Bound ($k$) | OEIS-Apex $n_{\text{OEIS}}(k)$ | Ramsey+1 Max $n \le R(3, k+1)$ | **Verified Witness $n$ ($h(n) \le k$)** | Edges $\lvert E \rvert$ | Gain vs. $\max(n_{\text{OEIS}}, R(3, k+1))$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **6** | 25 | 23 | **28** | 252 | **+3** (+5 vs. Ramsey+1) | `witnesses/e813_n28_k6.txt` | `5bd0e1793569c272` |
| **7** | 26 | 28 | **35** | 398 | **+7** | `witnesses/e813_n35_k7.txt` | `f80fa2c5f415de49` |
| **8** | 27 | 36 | **39** | 528 | **+3** | `witnesses/e813_n39_k8.txt` | `de04bddc0d318bf1` |
| **9** | 28 | $\le 41$ | **46** | 736 | **$\ge +5$** | `witnesses/e813_n46_k9.txt` | `28267260741ec6e0` |
| **10** | 29 | $\le 50$ | **51** | 951 | **$\ge +1$** | `witnesses/e813_n51_k10.txt` | `ae11e0075313e3e1` |

---

## 3. Erdős #1206: Largest Sidon Subset of the First $N$ Positive Cubes $\{1^3, 2^3, \dots, N^3\}$

- **Problem:** [Erdős Problem #1206](https://www.erdosproblems.com/1206) (Open; OEIS [A401479](https://oeis.org/A401479), accessed 2026-12-27)
- **Definition:** Let $a(N)$ be the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ such that $\{a^3 : a \in A\}$ is a Sidon ($B_2$) set, i.e., all $\binom{|A| + 1}{2}$ unordered pair sums $x^3 + y^3$ ($x, y \in A$, $x \le y$) are pairwise distinct. Whether $a(N) \gg N$ holds remains open.
- **Prior-art baselines:** OEIS A401479 (`b401479.txt`, accessed 2026-12-27) tabulates exact values through $N = 300$ ($a(300) = 244$), implying $a(N) \ge 244$ for all $N \ge 300$ by monotonicity. As explicit finite algorithmic baselines on $\{1^3, \dots, N^3\}$, we compute both the forward greedy Mian-Chowla-style Sidon subset (scanning $1 \to N$) and the reverse greedy Sidon subset (scanning $N \to 1$). Analytically, Gabdullin and Konyagin (2024, Theorem 1.2) prove that the explicit interval $\{n^3 : N \le n \le N + \sqrt{N/2}\}$ is a Sidon set (yielding at most $\lfloor \sqrt{N/2} \rfloor + 1 \le 28$ elements for $N \le 1500$), and Garaev, Garayev, and Konyagin (2026, Theorems 3 and 5) provide an explicit universal square-root interval construction together with an asymptotic $N^{4/7 - \varepsilon}$ interval bound for every $\varepsilon > 0$ and infinitely many $N$. Because OEIS monotonicity ($\ge 244$) and the forward/reverse greedy sets ($292$ to $989$) provide stronger explicit finite reference sizes at $N \in [400, 1500]$, we report those in the comparison table below.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded collision-hypergraph solver (`solvers/solve_1206.cpp`) found a 244-element Sidon subset of $\{1^3, \dots, 300^3\}$ in 0.28s, matching the exact OEIS endpoint $a(300) = 244$ (heuristic lower bound only; this calibration set is not included in `manifest.json`).

| $N$ | OEIS Monotonicity ($a(N) \ge 244$) | Best Greedy ($\max(\text{fwd}, \text{rev})$) | **Verified Witness $\lvert A \rvert$ ($a(N) \ge \lvert A \rvert$)** | Gain vs. Best Greedy | Distinct Pair Sums $\binom{\lvert A \rvert + 1}{2}$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **400** | $\ge 244$ | 292 (fwd 290, rev 292) | **323** | **+31** | 52,326 | `witnesses/e1206_n400_k323.txt` | `c0cde0f9dc13bbe2` |
| **500** | $\ge 244$ | 359 (fwd 359, rev 355) | **395** | **+36** | 78,210 | `witnesses/e1206_n500_k395.txt` | `b3bcd261382f0dec` |
| **750** | $\ge 244$ | 521 (fwd 521, rev 519) | **580** | **+59** | 168,490 | `witnesses/e1206_n750_k580.txt` | `d49713a6f99c3789` |
| **1,000** | $\ge 244$ | 673 (fwd 671, rev 673) | **759** | **+86** | 288,420 | `witnesses/e1206_n1000_k759.txt` | `f800dc63c80ccfa2` |
| **1,500** | $\ge 244$ | 989 (fwd 984, rev 989) | **1,119** | **+130** | 626,640 | `witnesses/e1206_n1500_k1119.txt` | `6481c31f8a2bfb62` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules and distinct core algorithms (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`; generated with Claude Opus 5.6 in separate sessions so independence is algorithmic and implementation-level rather than separate authorship) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject symlinks and path traversal, enforce the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites:

- **`verify_a.py` (Method A):** Enumerates all canonical 4-cycles and checks all 8 dihedral alignments across vertex-disjoint $C_4$ pairs for #576; uses adjacency-set backtracking for both $(k+1)$-cliques and triangle-free 7-vertex subsets for #813; enumerates all $\binom{K+1}{2}$ cube pair sums into a hash dictionary for #1206. Runs 154 negative controls and 23 positive controls.
- **`verify_b.py` (Method B):** Uses integer adjacency bitmasks and layered vertex-triple common-neighbor search for #576; uses integer bitmask clique recursion with `bit_count()` pruning and bitmask forbidden-vertex propagation for triangle-free 7-subsets for #813; sorts a flat list of all $\binom{K+1}{2}$ cube pair sums and checks strict monotonicity without hash tables for #1206. Runs 142 negative controls and 27 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w5/`:

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 296 adversarial negative controls (154 in `verify_a.py`, 142 in `verify_b.py`), and all 50 positive controls (23 in `verify_a.py`, 27 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`) and the two standalone Python verifiers (`verify_a.py`, `verify_b.py`) were developed with Claude Opus 5.6 under human direction, and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS cutoffs, and prior-art citations are drawn from external sources and are not checked by these scripts.
