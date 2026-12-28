# Open Erdős Problems Wave 6: Explicit Machine-Verified Finite Witnesses for #536, #600 ($r = 2$), and #788

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25701198.svg)](https://doi.org/10.5281/zenodo.25701198)

**Zenodo Archive:** [10.5281/zenodo.25701198](https://doi.org/10.5281/zenodo.25701198) (Concept DOI: [10.5281/zenodo.25701197](https://doi.org/10.5281/zenodo.25701197))

This packet contains 15 explicit, machine-verified finite combinatorial and number-theoretic witnesses across three Erdős problems listed with `status.state == "open"` in `teorth/erdosproblems` ([Erdős #536](https://www.erdosproblems.com/536), [Erdős #600](https://www.erdosproblems.com/600), and [Erdős #788](https://www.erdosproblems.com/788)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules and distinct core verification algorithms.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"` and `informal_status.state == "open"` in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-27). Outside the tracker, recent proof claims and preprints have been circulated for the asymptotic questions in #536 (positive-density / $f(N) = o(N)$ proof and Lean formalization activity) and #788 (Wang's manuscript addressing the $f(n) \le n^{1/2 + o(1)}$ exponent bound); these have not been merged as resolved in `teorth/erdosproblems` as of 2026-12-27, and we do not assert unqualifiedly that those asymptotic questions remain open. Regardless of asymptotic status, each witness here establishes an explicit finite constructive bound (lower bound for #536 and #600; upper bound for #788) via exact integer verification; none of the witnesses are claimed to be extremal or optimal (except where an independent upper bound matches, as at #600 $n = 27$). All reported gains are relative to the specific finite baselines tabulated below; stronger published or unpublished finite constructions may exist outside the selected baselines.

---

## 1. Erdős #536: Largest Subset of $\{1, \dots, N\}$ with No Equal-Pairwise-LCM Triple

- **Problem:** [Erdős Problem #536](https://www.erdosproblems.com/536) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-27; recent external proof/formalization claims for $f(N) = o(N)$ exist and are not yet merged in the tracker; OEIS [A401118](https://oeis.org/A401118), accessed 2026-12-27)
- **Definition:** Let $f(N)$ be the largest size of a subset $A \subseteq \{1, 2, \dots, N\}$ such that there are no three distinct elements $a, b, c \in A$ with $[a, b] = [b, c] = [a, c]$, where $[x, y] = \operatorname{lcm}(x, y)$. Abbott and Gardner (1967) proved $f(N) \ge (1 - o(1)) N \log\log N / \log N$, and Kitamura (2026) noted $f(N) \le N - \lfloor N/6 \rfloor$.
- **Selected baselines:** OEIS A401118 (`b401118.txt`, accessed 2026-12-27) tabulates exact values through $N = 656$ ($f(656) = 464$, computed with SCIP and HiGHS ILP solvers). Because any prime $p > N/2$ cannot participate in any equal-pairwise-LCM triple inside $\{1, \dots, N\}$ (any multiple $mp$ with $m \ge 2$ exceeds $N$), adding all primes $p \in (\max(656, \lfloor N/2 \rfloor), N]$ to an extremal $N = 656$ set yields the OEIS+large-primes baseline $464 + \pi(N) - \pi(\max(656, \lfloor N/2 \rfloor))$. As explicit finite algorithmic baselines on $\{1, \dots, N\}$, we also compute both the deterministic forward greedy ($1 \to N$) and reverse greedy ($N \to 1$) LCM-triangle-free subsets (accepting each element in scan order iff it forms no equal-pairwise-LCM triple with two already-accepted elements).
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_536.cpp` at $N = 656$ produced a valid 464-element subset matching the reported OEIS endpoint $f(656) = 464$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| $N$ | OEIS + Large Primes | Forward Greedy ($1 \to N$) | Reverse Greedy ($N \to 1$) | **Verified Witness $\lvert A \rvert$ ($f(N) \ge \lvert A \rvert$)** | Gain vs. Selected Baselines (Rev. Greedy) | Gain vs. OEIS+Primes | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **800** | 484 | 213 | 524 | **564** | **+40** | **+80** | `witnesses/e536_n800_k564.txt` | `aa32fef81837bc93` |
| **1,000** | 513 | 258 | 658 | **702** | **+44** | **+189** | `witnesses/e536_n1000_k702.txt` | `1e20cb15c48da19f` |
| **1,200** | 541 | 301 | 767 | **834** | **+67** | **+293** | `witnesses/e536_n1200_k834.txt` | `cfcbb7606f77a929` |
| **1,500** | 571 | 365 | 973 | **1,039** | **+66** | **+468** | `witnesses/e536_n1500_k1039.txt` | `1a5e95a65b071f02` |
| **2,000** | 599 | 462 | 1,284 | **1,381** | **+97** | **+782** | `witnesses/e536_n2000_k1381.txt` | `208cc9f34340a6bf` |

---

## 2. Erdős #600 ($r = 2$ Case): Linear $(6, 3)$ Triangle-Packing Lower Bounds on $e(n, 2)$

- **Problem:** [Erdős Problem #600](https://www.erdosproblems.com/600) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-27; OEIS [A400028](https://oeis.org/A400028), accessed 2026-12-27)
- **Definition:** Let $e(n, r)$ be minimal such that every simple graph on $n$ vertices with at least $e(n, r)$ edges, each edge contained in at least one triangle, must have an edge contained in at least $r$ triangles. For $r = 2$, $e(n, 2) = 3 a(n) + 1$ for $n \ge 3$, where $a(n)$ (OEIS A400028) is the maximum number of triangles in a simple graph on $n$ vertices in which every edge lies in **exactly one** triangle (equivalently, the maximum number of triples in a **linear** 3-uniform hypergraph on $n$ vertices whose triples form all triangles of its 2-shadow graph, the linear Ruzsa-Szemerédi $(6, 3)$ setting). Every witness graph $G$ on $n$ vertices with $T$ triangles ($|E| = 3T$ edges) where every edge has exactly one common neighbor constructively proves $a(n) \ge T$ and $e(n, 2) \ge 3T + 1$.
- **Selected baselines and classical context:** OEIS A400028 (`b400028.txt`, accessed 2026-12-27) tabulates exact values through $n = 25$ ($a(25) = 36$, $e(25, 2) = 109$). Gluing extremal OEIS graphs at a single shared vertex preserves the property that every edge lies in exactly one triangle, yielding the OEIS-glued baseline defined by $g_{\text{OEIS}}(0) = g_{\text{OEIS}}(1) = g_{\text{OEIS}}(2) = 0$, $g_{\text{OEIS}}(n) = a(n)$ for $3 \le n \le 25$, and $g_{\text{OEIS}}(n) = \max_{3 \le k \le 25} (a(k) + g_{\text{OEIS}}(n - k + 1))$ for $n > 25$ ($37, 38, 45, 61, 74$ at $n = 27, 30, 36, 45, 54$). As an algebraic tripartite baseline on $n = 3m$ vertices partitioned into $V_1 = V_2 = V_3 = \mathbb{Z}_m$, taking triangles $(x, x + d, x + 2d) \pmod m$ for $x \in \mathbb{Z}_m$ and $d \in S \subseteq \mathbb{Z}_m$ yields $m |S|$ valid triangles whenever $2d \pmod m$ are distinct for $d \in S$ and $d_1 + d_2 \equiv 2 d_3 \pmod m$ has no non-trivial solution in $S$; exhaustive search over $S \subseteq \mathbb{Z}_m$ gives maximum sizes $36, 40, 48, 60, 90$ at $m = 9, 10, 12, 15, 18$ ($n = 27, 30, 36, 45, 54$). Lexicographic greedy triangle packing yields $13, 14, 17, 22, 26$ triangles. Note that at $n = 27$, the classical generalized quadrangle $GQ(2, 4)$ already yields $45$ triangles on 27 vertices; combined with the OEIS upper bound $a(27) \le \lfloor 27 \lfloor 30 / 2 \rfloor / 9 \rfloor = 45$, our $n = 27$ witness attains the exact optimum $a(27) = 45$ ($e(27, 2) = 136$), and its $+8$ margin in the table is solely against the selected OEIS-glued and $\mathbb{Z}_m$-tripartite baselines.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_600.cpp` at $n = 25$ produced a valid 36-triangle (108-edge) graph matching the reported OEIS endpoint $a(25) = 36$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Vertices ($n$) | OEIS-Glued $T$ | $\mathbb{Z}_{n/3}$ 3-AP Tripartite $T$ | **Verified Triangles $T$ ($a(n) \ge T$)** | Verified Edges $\lvert E \rvert = 3T$ | Lower Bound $e(n, 2) \ge 3T + 1$ | Gain vs. Selected Baselines ($T$) | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **27** | 37 | 36 | **45** | 135 | **136** | **+8** (matches $GQ(2,4)$ & exact $a(27)=45$) | `witnesses/e600_n27_t45.txt` | `28be63433ad2a576` |
| **30** | 38 | 40 | **48** | 144 | **145** | **+8** | `witnesses/e600_n30_t48.txt` | `bcafd4c6772305f5` |
| **36** | 45 | 48 | **69** | 207 | **208** | **+21** | `witnesses/e600_n36_t69.txt` | `5c9ba42dbd9650aa` |
| **45** | 61 | 60 | **100** | 300 | **301** | **+39** | `witnesses/e600_n45_t100.txt` | `591aa3351442952b` |
| **54** | 74 | 90 | **132** | 396 | **397** | **+42** | `witnesses/e600_n54_t132.txt` | `cc5c4e5055e934bb` |

---

## 3. Erdős #788: Choi's Sum-Avoidance Function $f(n)$

- **Problem:** [Erdős Problem #788](https://www.erdosproblems.com/788) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-27; Wang's external manuscript addressing the $f(n) \le n^{1/2 + o(1)}$ exponent bound is not yet merged in the tracker; OEIS [A401830](https://oeis.org/A401830), accessed 2026-12-27)
- **Definition:** Let $f(n)$ be maximal such that for every $B \subset (2n, 4n) \cap \mathbb{N}$ there exists $C \subset (n, 2n) \cap \mathbb{N}$ with $c_1 + c_2 \notin B$ for all distinct $c_1, c_2 \in C$ and $|C| + |B| \ge f(n)$. Equivalently, letting $G_B$ be the simple graph on $V = \{n + 1, \dots, 2n - 1\}$ with edge $\{x, y\}$ ($x \neq y$) iff $x + y \in B$, we have $f(n) = \min_{B \subseteq \{2n+1, \dots, 4n-1\}} (|B| + \alpha(G_B))$, where $\alpha(G_B)$ is the independence number of $G_B$. Exhibiting a specific set $B \subseteq \{2n + 1, \dots, 4n - 1\}$ together with an exact computation of $\alpha(G_B)$ constructively proves the finite upper bound $f(n) \le |B| + \alpha(G_B)$. Choi proved $f(n) \ll n^{3/4}$, and Baltz, Schoen, and Srivastav proved $f(n) \ll (n \log n)^{2/3}$.
- **Selected baselines:** OEIS A401830 (`b401830.txt`, accessed 2026-12-27) tabulates exact values through $n = 40$ ($f(40) = 18$; external OEIS source, not checked by our verifiers). We compare against four explicit finite baselines:
  1. **OEIS-lifted shift ($n - 22$):** Shifting an extremal $n = 40$ set $B_{40} \subseteq (80, 160)$ by $b \mapsto b + 2(n - 40)$ covers $\{n+1, \dots, n+39\}$ identically while leaving at most $n - 40$ uncovered vertices, giving $f(n) \le 18 + (n - 40) = n - 22$.
  2. **Centered calibration translation ($B'_n = \{b + 3(n - 40) : b \in B_{40}\}$):** Applying the centered shift to our $n = 40$ calibration set $B_{40} = \{104, 116, 118, 120, 126, 148\}$ yields the much stronger elementary upper bounds $20, 22, 24, 26, 28$ at $n = 44, 48, 52, 56, 60$.
  3. **Central-interval / ascending-tie-break greedy ($\lfloor n/2 \rfloor + 1$):** Taking the central sum $B = \{3n\}$ gives $\lfloor n/2 \rfloor + 1$ ($23, 25, 27, 29, 31$). The same values are attained by deterministic min-$\alpha$ greedy search over candidate sums $s \in [2n+3, 4n-3]$ for $k = 1, \dots, 20$ steps, adding at each step the unused $s$ minimizing $\alpha(G_{B \cup \{s\}})$ with **smallest-$s$ (ascending) tie-breaking** and taking $\min_{1 \le k \le 20} (k + \alpha(G_{B_k}))$. (Note: greedy performance is sensitive to tie-breaking; alternative tie-breaking orders can reach 20 at $n = 44$.)
  4. **Best single residue class ($\bmod m$):** Exhaustive search over $B = \{b \in [2n+3, 4n-3] : b \equiv r \pmod m\}$ for $2 \le m \le 40$, $0 \le r < m$ yields $24, 26, 28, 30, 32$.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_788.cpp` at $n = 40$ produced $B_{40} = \{104, 116, 118, 120, 126, 148\}$ ($|B_{40}| = 6$, exact $\alpha(G_{B_{40}}) = 12$, giving $f(40) \le 18$, matching the reported OEIS endpoint; not included in `manifest.json`).

| $n$ | OEIS-Lifted ($n - 22$) | Central / Asc.-Greedy ($\lfloor n/2 \rfloor + 1$) | Centered Translation ($B'_n$) | **Verified Witness $f(n) \le \lvert B \rvert + \alpha(G_B)$** | $\lvert B \rvert$ | Exact $\alpha(G_B)$ | Gain vs. Centered Translation | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **44** | 22 | 23 | 20 | **20** | 7 | 13 | **0** (-2 vs. OEIS-lifted) | `witnesses/e788_n44_b7_c13_f20.txt` | `473bfaa8a5439c63` |
| **48** | 26 | 25 | 22 | **21** | 7 | 14 | **-1** (-4 vs. Central) | `witnesses/e788_n48_b7_c14_f21.txt` | `178512ef1fa693b7` |
| **52** | 30 | 27 | 24 | **23** | 8 | 15 | **-1** (-4 vs. Central) | `witnesses/e788_n52_b8_c15_f23.txt` | `0bb9520f9cf7fac5` |
| **56** | 34 | 29 | 26 | **24** | 8 | 16 | **-2** (-5 vs. Central) | `witnesses/e788_n56_b8_c16_f24.txt` | `a75660a8fca459d5` |
| **60** | 38 | 31 | 28 | **25** | 9 | 16 | **-3** (-6 vs. Central) | `witnesses/e788_n60_b9_c16_f25.txt` | `e2e0c447e49864ee` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules and distinct core mathematical algorithms (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject symlinks, absolute paths, and `..` traversal in manifest witness paths, enforce the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the supplied manifest path):

- **`verify_a.py` (Method A):** Groups pairs $(a, b)$ by exact integer $\operatorname{lcm}(a, b)$ in a hash dictionary and checks every LCM-graph $G_L$ for triangles for #536; builds Python adjacency sets and verifies $|N(u) \cap N(v)| = 1$ for every edge plus explicit triangle enumeration for #600; runs exact maximum-clique branch-and-bound on the complement graph $G_B^c$ using degree reductions, greedy coloring upper bounds, overflow branching, and inclusion/exclusion to compute $\alpha(G_B)$ for #788. Runs 140 negative controls and 35 positive controls.
- **`verify_b.py` (Method B):** Sorts a flat list of $(L, a, b)$ tuples without hash grouping and checks contiguous equal-$L$ runs with local vertex bitmasks for #536; uses integer adjacency bitmasks and `(adj[u] & adj[v]).bit_count() == 1` with unique-triangle reconstruction for #600; uses integer bitmask branch-and-bound with a greedy clique-partition upper bound on $G_B$ plus explicit verification of an attained maximum independent set $C^*$ for #788. Runs 178 negative controls and 32 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w6/` in a standard environment with a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 318 adversarial negative controls (140 in `verify_a.py`, 178 in `verify_b.py`), and all 67 positive controls (35 in `verify_a.py`, 32 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`) and the two standalone Python verifiers (`verify_a.py`, `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
