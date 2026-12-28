# Open Erdős Problems Wave 8: Explicit Machine-Verified Finite Witnesses for #714 ($r = 3$), #712 ($r = 3, k = 5$), and #159

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25702787.svg)](https://doi.org/10.5281/zenodo.25702787)

**Zenodo Archive:** [10.5281/zenodo.25702787](https://doi.org/10.5281/zenodo.25702787) (Concept DOI: [10.5281/zenodo.25702786](https://doi.org/10.5281/zenodo.25702786))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed with `status.state == "open"`, `informal_status.state == "open"`, and zero recorded proof claims in `teorth/erdosproblems` ([Erdős #714](https://www.erdosproblems.com/714), [Erdős #712](https://www.erdosproblems.com/712), and [Erdős #159](https://www.erdosproblems.com/159)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and no recorded proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-28). Each witness establishes an explicit finite constructive bound (lower bound on $\mathrm{ex}(n; K_{3,3})$ for #714; lower bound on $\mathrm{ex}_3(n, K_5^3)$ and upper bound on $T(n, 5, 3) = \binom{n}{3} - \mathrm{ex}_3(n, K_5^3)$ for #712; lower bound on $R(C_4, K_k)$ via a $C_4$-free graph with exact independence number $\alpha(G) = k - 1$ for #159) via exact integer verification; none of the witnesses are claimed to be extremal or optimal. All reported gains are relative to the specific finite baselines tabulated below; stronger published or unpublished finite constructions exist outside the selected baselines (in particular, for #712, Bluskov, de Heer, and Sidorenko (2023, Corollary 4) construct $T(n, 5, 3)$ coverings from graphs without induced 5-cycles achieving $T(n, 5, 3) \le 200, 280, 380, 500, 645$ at $n = 19, 21, 23, 25, 27$, matching our $n = 19, 23$ missing-triple counts and improving on our $n = 21, 25, 27$ counts; for #159, Radziszowski's Dynamic Survey of Small Ramsey Numbers, Revision 18, Table Vb records tighter published lower bounds for $R(C_4, K_k)$ through $k = 12$, and stronger published or unpublished constructions may likewise exist for $k = 13, 14, 15$).

---

## 1. Erdős #714 ($r = 3$ Case): Turán Number $\mathrm{ex}(n; K_{3,3})$

- **Problem:** [Erdős Problem #714](https://www.erdosproblems.com/714) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A400308](https://oeis.org/A400308), accessed 2026-12-28)
- **Definition:** Let $\mathrm{ex}(n; K_{3,3})$ be the maximum number of edges in a simple graph on $n$ vertices containing no subgraph isomorphic to the complete bipartite graph $K_{3,3}$. Equivalently, a simple graph $G$ is $K_{3,3}$-free iff for every triple of distinct vertices $\{u, v, w\}$, the common neighborhood satisfies $|N(u) \cap N(v) \cap N(w)| \le 2$. Exhibiting an explicit $K_{3,3}$-free simple graph on $n$ vertices with $m$ edges constructively proves $\mathrm{ex}(n; K_{3,3}) \ge m$.
- **Selected baselines:** OEIS A400308 (`b400308.txt`, accessed 2026-12-28) tabulates exact values through $n = 20$ ($\mathrm{ex}(20; K_{3,3}) = 90$). We compare against four explicit finite baselines:
  1. **OEIS disjoint-union DP:** Taking vertex-disjoint unions of extremal OEIS graphs ($1 \le k \le 20$) preserves the $K_{3,3}$-free property, giving `91, 96, 102, 109, 120` edges at $n = 22, 24, 26, 28, 30$.
  2. **Lexicographic greedy:** Scanning pairs $(u, v)$ in lexicographic order and adding each edge iff the graph remains $K_{3,3}$-free yields `60, 66, 73, 78, 84` edges.
  3. **Exact optimal circulant on $\mathbb{Z}_n$:** Exhaustive search over all difference sets $S \subseteq \{1, \dots, \lfloor n/2 \rfloor\}$ producing $K_{3,3}$-free circulant graphs on $\mathbb{Z}_n$ yields `88, 96, 104, 140, 150` edges.
  4. **Brown (1966) unit-sphere graph on $\mathbb{F}_3^3$ ($n = 27, \alpha = 1$, $m = 81$) with greedy completion:** Taking the optimal induced $n$-vertex subgraph (for $n < 27$) or extending by $n - 27$ vertices (for $n > 27$) followed by the best of 2,000 randomized greedy $K_{3,3}$-free edge completions yields `92, 105, 118, 132, 146` edges.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_714.cpp` at $n = 20$ produced a valid 90-edge $K_{3,3}$-free graph in 0.07s, matching the reported OEIS endpoint $\mathrm{ex}(20; K_{3,3}) = 90$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Vertices ($n$) | OEIS Disjoint-Union | Lex. Greedy | Exact Opt. Circulant | Brown ($\mathbb{F}_3^3$) + Completion | **Verified Edges $m$ ($\mathrm{ex}(n; K_{3,3}) \ge m$)** | Gain vs. Best Baseline | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **22** | 91 | 60 | 88 | 92 | **105** | **+13** (vs. Brown) | `witnesses/e714_n22_m105.txt` | `27d806b07982d566` |
| **24** | 96 | 66 | 96 | 105 | **120** | **+15** (vs. Brown) | `witnesses/e714_n24_m120.txt` | `1258e1a27b1fbe5c` |
| **26** | 102 | 73 | 104 | 118 | **131** | **+13** (vs. Brown) | `witnesses/e714_n26_m131.txt` | `6c08b0f492723371` |
| **28** | 109 | 78 | 140 | 132 | **148** | **+8** (vs. Circulant) | `witnesses/e714_n28_m148.txt` | `9d14abdf670c67b2` |
| **30** | 120 | 84 | 150 | 146 | **168** | **+18** (vs. Circulant) | `witnesses/e714_n30_m168.txt` | `f6337141a8b2332f` |

---

## 2. Erdős #712 ($r = 3, k = 5$ Case): Hypergraph Turán Number $\mathrm{ex}_3(n, K_5^3)$

- **Problem:** [Erdős Problem #712](https://www.erdosproblems.com/712) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A403844](https://oeis.org/A403844) and complement [A403853](https://oeis.org/A403853), accessed 2026-12-28)
- **Definition:** Let $\mathrm{ex}_3(n, K_5^3)$ be the maximum number of 3-edges in a 3-uniform hypergraph on $n$ vertices containing no $K_5^3$ (no 5-vertex subset having all $\binom{5}{3} = 10$ of its 3-subsets as edges). Equivalently, $T(n, 5, 3) = \binom{n}{3} - \mathrm{ex}_3(n, K_5^3)$ is the minimum number of missing triples hitting every 5-subset of $\{0, \dots, n - 1\}$. Exhibiting an explicit $K_5^3$-free 3-uniform hypergraph on $n$ vertices with $m$ edges constructively proves $\mathrm{ex}_3(n, K_5^3) \ge m$ and $T(n, 5, 3) \le \binom{n}{3} - m$.
- **Selected baselines:** OEIS A403844 (`b403844.txt`, accessed 2026-12-28) tabulates exact values through $n = 17$ ($\mathrm{ex}_3(17, K_5^3) = 544$, $T(17, 5, 3) = 136$). We compare against three explicit finite baselines on odd $n = 19, 21, 23, 25, 27$:
  1. **Turán 2-part complement:** Partitioning the $n$ vertices into two parts of sizes $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$ and forbidding all triples lying entirely inside either part leaves $\binom{n}{3} - \binom{\lfloor n/2 \rfloor}{3} - \binom{\lceil n/2 \rceil}{3}$ edges (`765, 1045, 1386, 1794, 2275`, i.e., `204, 285, 385, 506, 650` missing triples).
  2. **Best balanced $p$-part blowup ($p \in \{2, 3, 4, 5\}$):** Exhaustively optimizing balanced $p$-part blowup patterns (`solve_712 --baselines`) attains `765, 1045, 1386, 1794, 2275` edges (matching the 2-part and 4-part optima; 3-part gives `714, 931, 1260, 1656, 2025` and 5-part gives `749, 1026, 1365, 1725, 2250`).
  3. **Lexicographic greedy:** Scanning triples $(a, b, c)$ in lexicographic order and adding each triple iff no $K_5^3$ is formed yields `289, 361, 441, 529, 625` edges.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_712.cpp` at $n = 17$ produced a valid 544-edge $K_5^3$-free 3-uniform hypergraph (`missing = 136`) in 0.71s, matching the reported OEIS endpoint $\mathrm{ex}_3(17, K_5^3) = 544$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Note that Bluskov, de Heer, and Sidorenko (2023, Corollary 4), using graphs without induced 5-cycles, already obtain $T(n, 5, 3) \le 200, 280, 380, 500, 645$ at $n = 19, 21, 23, 25, 27$, matching our $n = 19, 23$ missing-triple counts and improving on our $n = 21, 25, 27$ counts; our tabulated gains are strictly relative to the elementary Turán 2-part, balanced $p$-part blowup ($p \le 5$), and lexicographic greedy baselines.

| Vertices ($n$) | $\binom{n}{3}$ | Lex. Greedy | Turán 2-Part / Best $p$-Part Blowup ($p \le 5$) | **Verified Edges $m$ ($\mathrm{ex}_3(n, K_5^3) \ge m$)** | Upper Bound $T(n, 5, 3) \le \binom{n}{3} - m$ | Gain vs. Turán 2-Part / Blowups | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **19** | 969 | 289 | 765 (missing 204) | **769** | **200** | **+4** | `witnesses/e712_n19_m769.txt` | `b1d05e1989cd1420` |
| **21** | 1,330 | 361 | 1,045 (missing 285) | **1,048** | **282** | **+3** | `witnesses/e712_n21_m1048.txt` | `edc6e196cfdce3e9` |
| **23** | 1,771 | 441 | 1,386 (missing 385) | **1,391** | **380** | **+5** | `witnesses/e712_n23_m1391.txt` | `ce02b730c901cceb` |
| **25** | 2,300 | 529 | 1,794 (missing 506) | **1,798** | **502** | **+4** | `witnesses/e712_n25_m1798.txt` | `54212c0dcbe87814` |
| **27** | 2,925 | 625 | 2,275 (missing 650) | **2,277** | **648** | **+2** | `witnesses/e712_n27_m2277.txt` | `2f26165ce5371c0d` |

---

## 3. Erdős #159: Cycle-Complete Ramsey Numbers $R(C_4, K_k)$

- **Problem:** [Erdős Problem #159](https://www.erdosproblems.com/159) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A403258](https://oeis.org/A403258), accessed 2026-12-28)
- **Definition:** Let $R(C_4, K_k)$ be the least integer $N$ such that every simple graph on $N$ vertices contains either a 4-cycle $C_4$ as a subgraph or an independent set of size $k$. Exhibiting an explicit $C_4$-free simple graph $G$ on $n$ vertices and certifying its exact independence number $\alpha(G) = k - 1$ constructively proves $R(C_4, K_k) \ge n + 1$.
- **Selected baselines:** OEIS A403258 (`b403258.txt`, accessed 2026-12-28) tabulates exact values through $k = 10$ ($R(C_4, K_{10}) = 36$, corresponding to $n = 35, \alpha = 9$). At $n = 37, 40, 44, 47, 51$, we compare the achieved exact $\alpha(G)$ (lower is better) against four deterministic finite baselines:
  1. **Lexicographic greedy $C_4$-free graph:** Scanning pairs $(u, v)$ in lexicographic order and adding each edge iff the graph remains $C_4$-free gives exact $\alpha = 18, 20, 22, 23, 25$.
  2. **Best $C_4$-free circulant on $\mathbb{Z}_n$:** Because any circulant on $\mathbb{Z}_n$ with two distinct non-involutive differences creates a $C_4$, exact enumeration of all maximal $C_4$-free circulants on $\mathbb{Z}_n$ gives minimum $\alpha = 18, 16, 20, 23, 17$.
  3. **OEIS-lifted shift ($9 + (n - 35)$):** Adding $n - 35$ isolated vertices to an extremal $n = 35, \alpha = 9$ graph preserves $C_4$-freeness and increases $\alpha$ by $n - 35$, giving $\alpha = 11, 14, 18, 21, 25$.
  4. **Canonical Erdős-Rényi polarity graph $\mathrm{ER}(7)$ prefix induced subgraph:** Ordering the 57 points of $PG(2, 7)$ canonically and taking the induced subgraph on the first $n$ vertices (full $\mathrm{ER}(7)$ has $N = 57, m = 224, \alpha = 15$) yields exact $\alpha = 13, 14, 14, 14, 15$. (Note: randomized 20-trial vertex subsampling of $\mathrm{ER}(7)$ reaches $\alpha = 12, 13, 13, 14, 14$, matching our $n = 51$ bound while remaining strictly weaker at $n = 37, 40, 44, 47$; Radziszowski's Dynamic Survey, Revision 18, Table Vb records tighter published lower bounds for $R(C_4, K_k)$ through $k = 12$, and stronger published or unpublished constructions may likewise exist for $k = 13, 14, 15$.)
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_159.cpp` at $n = 35$ with target $\alpha \le 9$ produced a valid $C_4$-free graph ($m = 105$) with exact $\alpha(G) = 9$, constructively proving $R(C_4, K_{10}) \ge 36$ and matching the reported OEIS endpoint $R(C_4, K_{10}) = 36$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Vertices ($n$) | Edges ($m$) | Lex. Greedy $\alpha$ | Best Circulant $\alpha$ | OEIS-Lifted ($n - 26$) | Canonical $\mathrm{ER}(7)$ Prefix $\alpha$ | **Verified Exact $\alpha(G)$** | Constructive Lower Bound | Gain vs. Best Deterministic Baseline | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| **37** | 113 | 18 | 18 | 11 | 13 | **10** | **$R(C_4, K_{11}) \ge 38$** | **-1** (vs. OEIS-Lifted; -3 vs. $\mathrm{ER}(7)$) | `witnesses/e159_n37_a10.txt` | `561b6e56816ff2fa` |
| **40** | 125 | 20 | 16 | 14 | 14 | **11** | **$R(C_4, K_{12}) \ge 41$** | **-3** | `witnesses/e159_n40_a11.txt` | `abf271d8880533e8` |
| **44** | 133 | 22 | 20 | 18 | 14 | **12** | **$R(C_4, K_{13}) \ge 45$** | **-2** | `witnesses/e159_n44_a12.txt` | `b5c0726dcc5663ec` |
| **47** | 151 | 23 | 23 | 21 | 14 | **13** | **$R(C_4, K_{14}) \ge 48$** | **-1** | `witnesses/e159_n47_a13.txt` | `e3fd0106197d9866` |
| **51** | 168 | 25 | 17 | 25 | 15 | **14** | **$R(C_4, K_{15}) \ge 52$** | **-1** | `witnesses/e159_n51_a14.txt` | `ea74565f77f7bc7d` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject symlinks (including intermediate directory components relative to the manifest directory), absolute paths, backslashes, null bytes, and `..` traversal in manifest witness paths, enforce the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the supplied manifest path):

- **`verify_a.py` (Method A):** Uses adjacency sets (`set[int]`) checking $|N(u) \cap N(v) \cap N(w)| \le 2$ over all vertex triples for #714; an edge `set` of 3-tuples checking every 5-subset via `itertools.combinations(range(n), 5)` for #712; and adjacency sets for $C_4$-freeness plus complement-graph maximum-clique branch-and-bound with greedy coloring upper bounds (Tomita-style) and explicit attained independent-set verification for #159. Runs 247 negative controls and 47 positive controls (0.63s under `python3 -O`).
- **`verify_b.py` (Method B):** Uses integer bitmask adjacency with pair-pruned triple intersection (`(adj[u] & adj[v]).bit_count() >= 3` gate) for #714; a complement 2D bitmask table `miss[a][b]` of missing triples verifying via nested 5-subset loops and bitmask OR that every 5-subset contains at least one missing triple for #712; and integer bitmasks for $C_4$-freeness plus direct memoized inclusion/exclusion branching with degree-0/degree-1 reductions on $G$ (no complement coloring bound) and explicit attained independent-set verification for #159. Runs 310 negative controls and 53 positive controls (0.37s under `python3 -O`).

### Reproduce Verification

Run from inside `erdos_1227_w8/` in a standard environment with a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 557 adversarial negative controls (247 in `verify_a.py`, 310 in `verify_b.py`), and all 100 positive controls (47 in `verify_a.py`, 53 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search programs (`solvers/`) and the two standalone Python verifiers (`verify_a.py` and `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 and Claude Fable 5.2 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
