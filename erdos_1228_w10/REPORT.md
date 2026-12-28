# Open Erdős Problems Wave 10: Explicit Machine-Verified Finite Witnesses for #155, #552, and #165

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25705143.svg)](https://doi.org/10.5281/zenodo.25705143)

**Zenodo Archive:** [10.5281/zenodo.25705143](https://doi.org/10.5281/zenodo.25705143) (Concept DOI: [10.5281/zenodo.25705142](https://doi.org/10.5281/zenodo.25705142))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed with `status.state == "open"`, `informal_status.state == "open"`, and zero recorded proof claims in `teorth/erdosproblems` ([Erdős #155](https://www.erdosproblems.com/155), [Erdős #552](https://www.erdosproblems.com/552), and [Erdős #165](https://www.erdosproblems.com/165)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and no recorded proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-28). Each witness establishes an explicit finite constructive lower bound ($F(N) \ge k$ for Sidon subsets of $\{1, \dots, N\}$ in #155; $R(C_4, S_n) \ge M + 1$ for cycle-star Ramsey numbers in #552; $R(3, k) \ge N + 1$ for off-diagonal triangle Ramsey numbers in #165) via exact integer verification; none of the witnesses are claimed to improve on all published records or to resolve the underlying asymptotic open problems. All reported gains are strictly relative to the explicit deterministic baselines tabulated below; stronger or matching published finite constructions exist outside these baselines:
- For **#155**, all five witnesses are algebraic Sidon sets whose spans (`623, 747, 784, 938, 1005`) match the best published Golomb ruler sizes at those intervals in the [cube20 Golomb ruler table](http://cube20.org/golomb/) (2015), where achieving $k + 1$ elements requires $N$ of at least `681, 785, 860, 988, 1100` in that table; our witnesses beat elementary greedy, Erdős-Turán, and OGR-28 lifted baselines while tying the full-strength Singer/Bose-Chowla/Ruzsa algebraic baseline.
- For **#552**, Parsons (1975) proved the upper bound $R(C_4, S_n) \le n + \lceil \sqrt{n} \rceil + 1$ (so $M \le 46, 47, 48, 49, 50$ for $n = 39, 40, 41, 42, 43$), and exact values near prime-power squares have been studied by Parsons (1975), Wu, Sun, Zhang, and Radziszowski (2015), Zhang, Chen, and Cheng (2017), and Boza (2024, arXiv:2409.12770, Section 3). While OEIS A006672 tabulates exact values only through $n = 38$, Radziszowski's Dynamic Survey (*Small Ramsey Numbers*, revision 18, Table IVa, April 24, 2026) and Boza (2024) distinguish our five targets as follows:
  - $n = 39$: survey lists $46 \le R(C_4, S_{39}) \le 47$ (our $M = 45$ witness matches the survey lower bound $46$; separate unrefereed public computational claims report $46$).
  - $n = 40$: exact value $R(C_4, S_{40}) = 47$ is established in the survey and Boza (2024), so our $M = 46$ witness ($R(C_4, S_{40}) \ge 47$) is optimal and no $M = 47$ graph exists.
  - $n = 41$: exact value $R(C_4, S_{41}) = 49$ is established in the survey and Boza (2024), so our $M = 47$ witness ($R(C_4, S_{41}) \ge 48$) is 1 vertex short of the known optimum.
  - $n = 42$: outside Table IVa of revision 18 (OEIS A006672 stops at $n = 38$; Parsons' upper bound is $50$, and our witness gives $R(C_4, S_{42}) \ge 49$).
  - $n = 43$: our $M = 50$, 7-regular witness is the classical Hoffman-Singleton graph, which meets Parsons' upper bound ($R(C_4, S_{43}) = 51$).
- For **#165**, revision 18 of Radziszowski's Dynamic Survey of Small Ramsey Numbers (*Electronic Journal of Combinatorics*, DS1, Table Ia, April 24, 2026) records the published lower bounds $R(3, 10) \ge 40$, $R(3, 11) \ge 47$, $R(3, 12) \ge 53$, $R(3, 13) \ge 61$, and $R(3, 14) \ge 67$. Our witnesses match $R(3, 10) \ge 40$ and fall 1 to 2 vertices below these survey lower bounds for $k = 11, 12, 13, 14$, while beating all elementary baselines and beating the exact optimal triangle-free circulant at 4 of 5 targets.

---

## 1. Erdős #155: Sidon Subsets of $\{1, \dots, N\}$

- **Problem:** [Erdős Problem #155](https://www.erdosproblems.com/155) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A143824](https://oeis.org/A143824) and [A003022](https://oeis.org/A003022), accessed 2026-12-28)
- **Definition:** Let $F(N)$ be the maximum cardinality $|S|$ of a Sidon subset $S \subseteq \{1, 2, \dots, N\}$, meaning all $\binom{|S|}{2}$ pairwise differences $|x_j - x_i|$ ($i < j$) are distinct (equivalently, all $\binom{|S|+1}{2}$ pairwise sums $x_i + x_j$ with $i \le j$ are distinct). Exhibiting an explicit Sidon subset $S \subseteq \{1, \dots, N\}$ constructively proves $F(N) \ge |S|$.
- **Selected baselines:** OEIS A143824 (`b143824.txt`, accessed 2026-12-28) tabulates exact values through $N = 586$ ($F(585) = 27$, $F(586) = 28$, corresponding to the optimal 28-mark Golomb ruler OGR-28 of length 585 in OEIS A003022). At $N = 650, 750, 850, 950, 1050$, we compare the achieved size $k = |S|$ against four deterministic baselines:
  1. **Mian-Chowla lexicographic greedy Sidon set in $\{1, \dots, N\}$:** yields `22, 23, 25, 26, 28`.
  2. **Optimal Erdős-Turán modular parabola Sidon set in $\{1, \dots, N\}$:** yields `18, 19, 19, 22, 23`.
  3. **OEIS-lifted greedy extension from OGR-28 ($N = 586, k = 28$):** greedily appending elements in $\{587, \dots, N\}$ yields `28, 28, 29, 29, 30`.
  4. **Full-strength algebraic family (Singer / Bose-Chowla over prime powers $3 \le q \le 64$ and Ruzsa over primes $3 \le p \le 64$, across all multipliers and shifts truncated to $\{1, \dots, N\}$):** yields `29, 31, 32, 34, 36`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_155.cpp` at $N = 586$ produced a valid Sidon set of size $k = 28$ (span 585, from a $q = 27$ Singer construction), matching the exact OEIS endpoint $F(586) = 28$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Target $N$ | Mian-Chowla Greedy | Erdős-Turán Parabola | OGR-28 Lifted | Full Algebraic ($q \le 64$) | **Verified Size $k$ ($F(N) \ge k$)** | Gain vs. Elementary Baselines / Algebraic | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **650** | 22 | 18 | 28 | 29 | **29** | **+1** vs. OGR-28 Lifted (0 vs. Algebraic) | `witnesses/e155_n650_k29.txt` | `580617626a9ab907` |
| **750** | 23 | 19 | 28 | 31 | **31** | **+3** vs. OGR-28 Lifted (0 vs. Algebraic) | `witnesses/e155_n750_k31.txt` | `c5aae32e78438bc4` |
| **850** | 25 | 19 | 29 | 32 | **32** | **+3** vs. OGR-28 Lifted (0 vs. Algebraic) | `witnesses/e155_n850_k32.txt` | `cb5862ea3ee1e6d9` |
| **950** | 26 | 22 | 29 | 34 | **34** | **+5** vs. OGR-28 Lifted (0 vs. Algebraic) | `witnesses/e155_n950_k34.txt` | `e5d83fc00f240044` |
| **1050** | 28 | 23 | 30 | 36 | **36** | **+6** vs. OGR-28 Lifted (0 vs. Algebraic) | `witnesses/e155_n1050_k36.txt` | `780fa43352c1bb86` |

---

## 2. Erdős #552: Cycle-Star Ramsey Numbers $R(C_4, S_n)$

- **Problem:** [Erdős Problem #552](https://www.erdosproblems.com/552) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A006672](https://oeis.org/A006672), accessed 2026-12-28)
- **Definition:** Let $R(C_4, S_n)$ be the least integer $m$ such that every red-blue edge-coloring of $K_m$ contains either a red 4-cycle $C_4$ or a blue star $S_n = K_{1, n}$ on $n + 1$ vertices. Identifying red edges with a simple graph $G$ on $M$ vertices, $\overline{G}$ is $K_{1, n}$-free if and only if $\Delta(\overline{G}) \le n - 1$, equivalently $\delta(G) \ge (M - 1) - (n - 1) = M - n$. Exhibiting an explicit $C_4$-free simple graph $G$ on $M$ vertices with $\delta(G) \ge M - n$ constructively proves $R(C_4, S_n) \ge M + 1$.
- **Selected baselines:** OEIS A006672 (`b006672.txt`, accessed 2026-12-28) tabulates exact values through $n = 38$ ($R(C_4, S_{38}) = 45$, corresponding to $M = 44$ vertices with $\delta(G) \ge 6$). At $n = 39, 40, 41, 42, 43$, we compare the achieved vertex count $M$ against four deterministic baselines:
  1. **Lexicographic greedy $C_4$-free graph:** maximum $M$ attaining $\delta(G) \ge M - n$ gives `41, 41, 43, 43, 45`.
  2. **Exact optimal $C_4$-free circulant on $\mathbb{Z}_M$:** any symmetric connection set of degree at least 3 contains two distinct nonzero elements $a, b \in \mathbb{Z}_M$ with $a \ne -b$ (since at most one nonzero element, $M/2$ for even $M$, equals its own inverse), so $0, a, a + b, b$ are four distinct vertices forming a 4-cycle; hence every $C_4$-free circulant has degree at most 2, giving `41, 42, 43, 44, 45`.
  3. **Erdős-Rényi polarity graph of $PG(2, 5)$:** fixed $C_4$-free graph on $M = 31$ vertices with $\delta = 5$ gives `31, 31, 31, 31, 31`.
  4. **OEIS-lifted direct reuse of the $n = 38$ witness ($M = 44, \delta = 6$):** satisfies $\delta(G) \ge 6 \ge 44 - n$ for all $n \ge 38$, giving `44, 44, 44, 44, 44`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_552.cpp` at $n = 38$ produced a valid $C_4$-free graph on $M = 44$ vertices with $\delta(G) = 6$ in under 1 s, matching the exact OEIS endpoint $R(C_4, S_{38}) = 45$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Our five witnesses strictly beat all four deterministic baselines by `+1, +2, +3, +4, +5`, and at $n = 43$ the 50-vertex 7-regular Hoffman-Singleton graph meets Parsons' upper bound $R(C_4, S_{43}) \le 51$.

| Star $n$ | Lex. Greedy $M$ | Opt. Circulant $M$ | $PG(2, 5)$ Polarity $M$ | $n = 38$ Reuse $M$ | **Verified $M$ ($E$ edges, $\delta$)** | Constructive Lower Bound | Gain vs. Best Baseline | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| **39** | 41 | 41 | 31 | 44 | **45** (138, $\delta = 6$) | **$R(C_4, S_{39}) \ge 46$** | **+1** | `witnesses/e552_n39_v45.txt` | `3fdf93179e85de79` |
| **40** | 41 | 42 | 31 | 44 | **46** (139, $\delta = 6$) | **$R(C_4, S_{40}) \ge 47$** | **+2** | `witnesses/e552_n40_v46.txt` | `be1a891d7f1a79e0` |
| **41** | 43 | 43 | 31 | 44 | **47** (143, $\delta = 6$) | **$R(C_4, S_{41}) \ge 48$** | **+3** | `witnesses/e552_n41_v47.txt` | `0a1b06ba08bf4ad7` |
| **42** | 43 | 44 | 31 | 44 | **48** (162, $\delta = 6$) | **$R(C_4, S_{42}) \ge 49$** | **+4** | `witnesses/e552_n42_v48.txt` | `75c42fda3d6c1111` |
| **43** | 45 | 45 | 31 | 44 | **50** (175, $\delta = 7$) | **$R(C_4, S_{43}) \ge 51$** | **+5** | `witnesses/e552_n43_v50.txt` | `968b1413d7297fcf` |

---

## 3. Erdős #165: Off-Diagonal Ramsey Numbers $R(3, k)$

- **Problem:** [Erdős Problem #165](https://www.erdosproblems.com/165) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A000791](https://oeis.org/A000791), accessed 2026-12-28)
- **Definition:** Let $R(3, k)$ be the least integer $m$ such that every simple graph on $m$ vertices contains either a triangle $K_3$ or an independent set of size $k$. Exhibiting an explicit triangle-free simple graph $G$ on $N$ vertices and certifying its exact independence number $\alpha(G) = k - 1$ constructively proves $R(3, k) \ge N + 1$.
- **Selected baselines:** OEIS A000791 (`b000791.txt`, accessed 2026-12-28) tabulates exact values through $k = 9$ ($R(3, 9) = 36$, corresponding to $N = 35, \alpha = 8$). For each target $\alpha \in \{9, 10, 11, 12, 13\}$ ($k = \alpha + 1 \in \{10, 11, 12, 13, 14\}$), we compare the achieved vertex count $N$ against four deterministic baselines:
  1. **Balanced complete bipartite $K_{\alpha, \alpha}$:** triangle-free with $\alpha(G) = \alpha$ on $N = 2\alpha$ vertices (`18, 20, 22, 24, 26`).
  2. **OEIS-lifted shift ($35 + (\alpha - 8)$):** adding $\alpha - 8$ isolated vertices to an extremal $N = 35, \alpha = 8$ witness yields `36, 37, 38, 39, 40`.
  3. **Lexicographic greedy triangle-free graph:** collapses to the star $K_{1, N - 1}$ with $\alpha = N - 1$, reaching $N = \alpha + 1$ (`10, 11, 12, 13, 14`).
  4. **Exact optimal triangle-free circulant on $\mathbb{Z}_N$:** exhaustive search over all triangle-free circulants yields maximum vertex counts `38, 45, 48, 57, 63`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_165.cpp` at $k = 9$ ($\alpha = 8$) produced a valid triangle-free graph on $N = 35$ vertices with exact $\alpha(G) = 8$, matching the exact OEIS endpoint $R(3, 9) = 36$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Our cyclic-block annealing search beats all elementary baselines across all 5 targets and strictly beats the exact optimal triangle-free circulant at 4 of 5 targets ($\alpha = 9, 11, 12, 13$), while using the optimal circulant at $\alpha = 10$ ($N = 45$).

| Target $k$ ($\alpha = k - 1$) | $K_{\alpha, \alpha}$ $N$ | OEIS-Lifted $N$ | Lex. Greedy $N$ | Exact Opt. Circulant $N$ | **Verified $N$ ($M$ edges)** | Constructive Lower Bound | Gain vs. Circulant / OEIS-Lifted | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| **10** ($\alpha = 9$) | 18 | 36 | 10 | 38 | **39** (173) | **$R(3, 10) \ge 40$** | **+1** vs. Circulant (+3 vs. Lifted) | `witnesses/e165_n39_a9.txt` | `3bcd3138b11f4e23` |
| **11** ($\alpha = 10$) | 20 | 37 | 11 | 45 | **45** (225) | **$R(3, 11) \ge 46$** | **+8** vs. Lifted (0 vs. Circulant) | `witnesses/e165_n45_a10.txt` | `fbf8adaa927ad246` |
| **12** ($\alpha = 11$) | 22 | 38 | 12 | 48 | **51** (275) | **$R(3, 12) \ge 52$** | **+3** vs. Circulant (+13 vs. Lifted) | `witnesses/e165_n51_a11.txt` | `3143b4145beba285` |
| **13** ($\alpha = 12$) | 24 | 39 | 13 | 57 | **58** (348) | **$R(3, 13) \ge 59$** | **+1** vs. Circulant (+19 vs. Lifted) | `witnesses/e165_n58_a12.txt` | `9a1fb7ed6efc176f` |
| **14** ($\alpha = 13$) | 26 | 40 | 14 | 63 | **64** (414) | **$R(3, 14) \ge 65$** | **+1** vs. Circulant (+24 vs. Lifted) | `witnesses/e165_n64_a13.txt` | `d2e11d23c7e2d87f` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject duplicate JSON keys (including unicode-escaped duplicates), symlinks (manifest, intermediate directory components relative to the manifest directory, and witness files), directories, FIFOs, absolute paths, backslashes, null bytes, and `.`/`..` traversal in manifest witness paths, enforce canonical integer formatting, size boundaries, and the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the supplied manifest path):

- **`verify_a.py` (Method A):** Uses `set[int]` pairwise difference uniqueness for #155; `list[set[int]]` adjacency sets with `len(adj[u] & adj[v]) <= 1` for $C_4$-freeness and minimum-degree check for #552; and `adj[u].isdisjoint(adj[v])` for triangle-freeness plus Tomita-style complement maximum-clique branch-and-bound with greedy sequential coloring upper bounds and explicit attained independent-set verification for #165. Pins filenames, parameters, byte lengths, and SHA-256 digests (64 KiB witness ceiling; standard RFC-8259 JSON without duplicate keys). Runs 1,701 distinct negative controls (1,171 self-contained + 530 live-witness mutations) and 114 distinct positive controls (98 self-contained + 16 live) in ~4.0 s under `python3 -O`.
- **`verify_b.py` (Method B):** Uses pure integer bitmask shift sum-uniqueness (`elem_mask` and `sum_mask` checking pairwise sums $x_i + x_j$, $i \le j$) for #155; integer bitmasks (`mask[v].bit_count() >= M - n` and `(mask[u] & mask[v]).bit_count() <= 1`) for #552; and `(mask[u] & mask[v]) == 0` for triangle-freeness plus direct memoized inclusion-exclusion branching on $G$ with degree-0/degree-1 reductions (no complement coloring bound) and explicit attained independent-set verification for #165. Anchors both manifest and witness reads to a single OS-resolved parent directory descriptor (`O_NOFOLLOW`), pins filenames and parameters in order while checking manifest-declared byte lengths and SHA-256 digests against disk (1 MiB witness ceiling; strict ASCII JSON rejecting escapes, tabs, and CRLF). Runs 9,328 distinct negative controls (9,173 self-contained + 155 live-witness mutations) and 207 distinct positive controls (192 self-contained + 15 live) in ~2.6 s under `python3 -O`.

### Reproduce Verification

Run from inside `erdos_1228_w10/` on a POSIX system with Python 3.10+ and a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 11,029 adversarial negative controls (1,701 in `verify_a.py`, 9,328 in `verify_b.py`), and all 321 positive controls (114 in `verify_a.py`, 207 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search programs (`solvers/`) and the two standalone Python verifiers (`verify_a.py` and `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 and Claude Fable 5.2 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
