# Open Erdős Problems Wave 9: Explicit Machine-Verified Finite Witnesses for #112 ($m = 3$), #791, and #170

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25703783.svg)](https://doi.org/10.5281/zenodo.25703783)

**Zenodo Archive:** [10.5281/zenodo.25703783](https://doi.org/10.5281/zenodo.25703783) (Concept DOI: [10.5281/zenodo.25703782](https://doi.org/10.5281/zenodo.25703782))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed with `status.state == "open"`, `informal_status.state == "open"`, and zero recorded proof claims in `teorth/erdosproblems` ([Erdős #112](https://www.erdosproblems.com/112), [Erdős #791](https://www.erdosproblems.com/791), and [Erdős #170](https://www.erdosproblems.com/170)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and no recorded proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-28). Each witness establishes an explicit finite constructive bound (lower bound on the oriented Ramsey number $k(n, 3)$ for #112; upper bound on the minimum finite additive 2-basis size $g(n)$ for #791; upper bound on the minimum sparse ruler mark count $F(N)$ for #170) via exact integer verification; none of the witnesses are claimed to improve on all published records or to be optimal unless separately cited from external literature. All reported gains are strictly relative to the explicit deterministic baselines tabulated below; stronger published or unpublished finite constructions exist outside these baselines (in particular, for #112, OEIS A403296 notes a known lower bound $k(6, 3) \ge 30$ whereas our $\alpha = 5$ witness gives $k(6, 3) \ge 29$, and published or unpublished constructions may likewise exceed our $k(9, 3) \ge 61$ and $k(10, 3) \ge 68$ bounds; for #791, Challis and Robinson (2010, with 2013 addendum) and Kohonen and Corander (2014) via OEIS A001212 establish the exact unrestricted optima `17, 21, 25` at $n = 100, 150, 200$, while Kohonen (2014, arXiv:1403.5945, Table 3) and OEIS A006638 match our `28, 31` restricted-basis sizes at $n = 250, 300$, where stronger unrestricted bases may exist; for #170, the classical minor Wichmann ruler $w(4, 8)$ already achieves `27` at $N = 250$, major Wichmann extensions already achieve `32, 35, 38` at $N = 350, 400, 450$, and Pegg's published sparse-ruler table (`OEIS A326499`, `a326499_2.txt`) already supplies `27, 31, 32, 35, 37` marks at $N = 250, 300, 350, 400, 450$, matching our `31` at $N = 300$ and strictly improving on our `38` with `37` at $N = 450$).

---

## 1. Erdős #112 ($m = 3$ Case): Oriented Ramsey Number $k(n, 3)$

- **Problem:** [Erdős Problem #112](https://www.erdosproblems.com/112) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A403296](https://oeis.org/A403296), accessed 2026-12-28)
- **Definition:** Let $k(n, 3)$ be the least integer $k$ such that every oriented graph (simple directed graph with no self-loops and at most one directed arc between any pair of distinct vertices) on $k$ vertices contains either an independent set of size $n$ (in the underlying undirected graph) or a transitive triangle $TT_3$ (three vertices $u, v, w$ with arcs $u \to v$, $v \to w$, and $u \to w$). Exhibiting an explicit $TT_3$-free oriented graph $D$ on $N$ vertices and certifying its exact independence number $\alpha(D) = n - 1$ constructively proves $k(n, 3) \ge N + 1$.
- **Selected baselines:** OEIS A403296 (`b403296.txt`, accessed 2026-12-28) tabulates exact values through $n = 5$ ($1, 4, 9, 15, 23$, corresponding to $N = 22, \alpha = 4$ at $n = 5$). For each target independence number $\alpha \in \{5, 6, 7, 8, 9\}$ (i.e., $n = \alpha + 1 \in \{6, 7, 8, 9, 10\}$), we compare the largest vertex count $N$ achieved against four deterministic baselines:
  1. **Balanced $C_3$-blowup:** Replacing each vertex of a directed 3-cycle by an independent set of size $\alpha$ yields a $TT_3$-free oriented graph with exact independence number $\alpha$ on $N = 3\alpha$ vertices (`15, 18, 21, 24, 27`).
  2. **OEIS-lifted shift ($22 + (\alpha - 4)$):** Adding $\alpha - 4$ isolated vertices to an extremal $N = 22, \alpha = 4$ witness yields $N = 23, 24, 25, 26, 27$.
  3. **Lexicographic greedy $TT_3$-free oriented graph:** Scanning ordered pairs lexicographically collapses to a star-like orientation with $\alpha = N - 1$, reaching only $N = \alpha + 1$ (`6, 7, 8, 9, 10`).
  4. **Exact optimal $TT_3$-free oriented circulant on $\mathbb{Z}_N$:** Exhaustive search over all $TT_3$-free oriented circulant graphs (scanned through $N = 92$, bounded above by $k(n, 3) \le n^2 - n + 3$) yields maximum vertex counts `28, 36, 45, 60, 67`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_112.cpp` at $n = 5$ produced a valid $TT_3$-free oriented graph on $N = 22$ vertices ($M = 88$ arcs) with exact $\alpha(D) = 4$ in under 1 ms, matching the reported OEIS endpoint $k(5, 3) = 23$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Note that our simulated-annealing search strictly beats the exact optimal circulant baseline at $\alpha = 6$ ($N = 38$ vs. $36$, matching the OEIS-listed lower bound $k(7, 3) \ge 39$) and $\alpha = 7$ ($N = 46$ vs. $45$, matching the OEIS-listed lower bound $k(8, 3) \ge 47$), ties the optimal circulant at $\alpha = 5$ ($N = 28$; one vertex below the OEIS-listed $k(6, 3) \ge 30$) and $\alpha = 8$ ($N = 60$), and uses the optimal circulant itself at $\alpha = 9$ ($N = 67$).

| Target $n$ ($\alpha = n - 1$) | $C_3$-Blowup $N$ | OEIS-Lifted $N$ | Lex. Greedy $N$ | Exact Opt. Circulant $N$ | **Verified $N$ ($M$ arcs)** | Constructive Lower Bound | Gain vs. Elementary Baselines / Circulant | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| **6** ($\alpha = 5$) | 15 | 23 | 6 | 28 | **28** (140) | **$k(6, 3) \ge 29$** | **+5** vs. OEIS-Lifted (0 vs. Circulant) | `witnesses/e112_n28_a5.txt` | `48e5ea9ccf9fcb2b` |
| **7** ($\alpha = 6$) | 18 | 24 | 7 | 36 | **38** (228) | **$k(7, 3) \ge 39$** | **+2** vs. Circulant (+14 vs. OEIS-Lifted) | `witnesses/e112_n38_a6.txt` | `251bce79ccd6cb69` |
| **8** ($\alpha = 7$) | 21 | 25 | 8 | 45 | **46** (322) | **$k(8, 3) \ge 47$** | **+1** vs. Circulant (+21 vs. OEIS-Lifted) | `witnesses/e112_n46_a7.txt` | `c4fa9e77227ac887` |
| **9** ($\alpha = 8$) | 24 | 26 | 9 | 60 | **60** (480) | **$k(9, 3) \ge 61$** | **+34** vs. OEIS-Lifted (0 vs. Circulant) | `witnesses/e112_n60_a8.txt` | `9c6ba1d22bb2e179` |
| **10** ($\alpha = 9$) | 27 | 27 | 10 | 67 | **67** (603) | **$k(10, 3) \ge 68$** | **+40** vs. OEIS-Lifted (0 vs. Circulant) | `witnesses/e112_n67_a9.txt` | `9e5a42a490998cbd` |

---

## 2. Erdős #791: Finite Additive 2-Bases of $\{0, 1, \dots, n\}$

- **Problem:** [Erdős Problem #791](https://www.erdosproblems.com/791) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A066063](https://oeis.org/A066063), accessed 2026-12-28)
- **Definition:** Let $g(n)$ be the minimum cardinality $|S|$ of a subset $S \subseteq \{0, 1, \dots, n\}$ such that $S + S = \{a + b : a, b \in S\} \supseteq \{0, 1, \dots, n\}$ (allowing $a = b$). Exhibiting an explicit subset $S \subseteq \{0, 1, \dots, n\}$ covering $\{0, 1, \dots, n\}$ constructively proves $g(n) \le |S|$.
- **Selected baselines:** OEIS A066063 (`b066063.txt`, accessed 2026-12-28) tabulates exact values through $n = 65$ ($g(64) = 13, g(65) = 14$). At $n = 100, 150, 200, 250, 300$, we compare the achieved basis size $k = |S|$ (lower is better) against four deterministic baselines:
  1. **Optimal base-$b$ two-block basis:** $\min_b |\{0, \dots, b - 1\} \cup \{b, 2b, \dots, \lfloor n/b \rfloor b\}|$ gives `20, 24, 28, 31, 34`.
  2. **Symmetric Rohrbach / half-range block basis:** Optimizing block size and midpoint near $n/2$ gives `19, 24, 28, 31, 34`.
  3. **Lexicographic greedy additive 2-basis:** Starting from $\{0\}$ and repeatedly adding the smallest element in $\{1, \dots, n\}$ maximizing newly covered sums yields `20, 25, 30, 33, 37`.
  4. **OEIS-lifted shift from $n = 64$ ($k = 13$):** Extending the unique mirror-symmetric 13-element basis for $n = 64$ by shifted blocks yields `22, 26, 30, 37, 39` raw (`18, 24, 27, 32, 35` after pruning redundant elements).
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_791.cpp` at $n = 64$ and $n = 65$ produced valid additive 2-bases of sizes $k = 13$ (0.092 s) and $k = 14$ (0.018 s), matching the reported OEIS endpoints $g(64) = 13$ and $g(65) = 14$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). External literature context: per the unrestricted two-stamp postage computations of Challis and Robinson (2010, with 2013 addendum, *J. Integer Seq.*) and Kohonen and Corander (2014, *J. Integer Seq.*), tabulated in OEIS A001212, our sizes `17, 21, 25` at $n = 100, 150, 200$ match the exact unrestricted optima $g(100) = 17$, $g(150) = 21$, and $g(200) = 25$. At $n = 250, 300$, our sizes `28, 31` match the restricted-basis optima in Kohonen (2014, arXiv:1403.5945, Table 3) and OEIS A006638 (where smaller unrestricted bases remain possible; asymptotically Mrose (1979) proves $\limsup g(n)/\sqrt{n} \le \sqrt{7/2} \approx 1.8708$).

| Target $n$ | Base-$b$ Two-Block | Symmetric Rohrbach | Lex. Greedy | OEIS-Lifted (Pruned) | **Verified Size $k$ ($g(n) \le k$)** | $k / \sqrt{n}$ | Gain vs. Best Baseline | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **100** | 20 | 19 | 20 | 18 | **17** | 1.7000 | **-1** (vs. Pruned Lifted; -2 vs. Rohrbach) | `witnesses/e791_n100_k17.txt` | `3fdad32bec68bb7b` |
| **150** | 24 | 24 | 25 | 24 | **21** | 1.7146 | **-3** | `witnesses/e791_n150_k21.txt` | `46e363b8e0f73859` |
| **200** | 28 | 28 | 30 | 27 | **25** | 1.7678 | **-2** (vs. Pruned Lifted; -3 vs. Base-$b$) | `witnesses/e791_n200_k25.txt` | `b35ac486bbb36068` |
| **250** | 31 | 31 | 33 | 32 | **28** | 1.7709 | **-3** | `witnesses/e791_n250_k28.txt` | `783f3fdd526ef197` |
| **300** | 34 | 34 | 37 | 35 | **31** | 1.7898 | **-3** | `witnesses/e791_n300_k31.txt` | `472766b07650785e` |

---

## 3. Erdős #170: Sparse Rulers (Restricted Difference Bases) of $\{0, 1, \dots, N\}$

- **Problem:** [Erdős Problem #170](https://www.erdosproblems.com/170) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A046693](https://oeis.org/A046693), accessed 2026-12-28)
- **Definition:** Let $F(N)$ be the minimum cardinality $|A|$ of a subset $A \subseteq \{0, 1, \dots, N\}$ such that $\{a - b : a, b \in A, a > b\} = \{1, 2, \dots, N\}$ (equivalently $\{|a - b| : a, b \in A\} = \{0, 1, \dots, N\}$). Exhibiting an explicit ruler $A \subseteq \{0, 1, \dots, N\}$ with $0, N \in A$ covering every integer distance $1, \dots, N$ constructively proves $F(N) \le |A|$.
- **Selected baselines:** OEIS A046693 (`b046693.txt`, accessed 2026-12-28) tabulates exact values through $N = 213$ ($F(212) = 25, F(213) = 25$). At $N = 250, 300, 350, 400, 450$, we compare the achieved mark count $k = |A|$ (lower is better) against four deterministic baselines:
  1. **Optimal base-$b$ two-block ruler:** $\min_b |\{0, \dots, b - 1\} \cup \{N - j b : 0 \le j \le \lfloor N/b \rfloor\}|$ gives `31, 34, 37, 40, 42`.
  2. **Lexicographic greedy difference-cover ruler:** Starting from $\{0, N\}$ and repeatedly adding the smallest mark in $\{1, \dots, N - 1\}$ maximizing newly covered differences yields `34, 37, 40, 43, 47`.
  3. **OEIS-lifted extension from $N = 213$ ($k = 25$):** Extending the 25-mark Wichmann ruler $W(4, 6)$ of length 213 by greedy difference-cover completion yields `33, 38, 40, 44, 46` (block extension yields `33, 43, 53, 63, 73`).
  4. **Wichmann (1963) construction:** Major Wichmann rulers $W(r, s)$ extended or clipped to $N$ give `28, 32, 32, 35, 38`, while a generalized-multiplicity Wichmann pattern of exact length $N$ gives `27, 33, 32, 37, 41` (best of both variants: `27, 32, 32, 35, 38`). Note that our $N = 250$ witness (`k = 27`) is exactly the classical minor Wichmann ruler $w(4, 8)$, and our $N = 400$ (`35`) and $N = 450$ (`38`) witnesses are extensions of major Wichmann rulers.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_170.cpp` at $N = 213$ from random simulated-annealing starts produced a valid 25-mark sparse ruler in 1.89 s wall time (matching both the OEIS endpoint $F(213) = 25$ and the Wichmann ruler $W(4, 6)$ of exact length 213; not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Our search strictly beats two-block, lexicographic greedy, and OEIS-lifted baselines at all five lengths by 3 to 9 marks, strictly beats the major-and-generalized Wichmann baselines at $N = 300$ (`31` vs. `32`) and the major Wichmann pattern $W(r, s)$ at $N = 250$ (`27` vs. `28`), and matches the Wichmann-family baseline at $N = 250, 350, 400, 450$. External literature context: asymptotically for restricted difference bases (sparse rulers), Leech (1956) established the **lower bound** $\liminf_{N \to \infty} F(N)/\sqrt{N} \ge \sqrt{2 - 2\inf_{\theta \ne 0}(\sin\theta/\theta)} \approx 1.5603$ (see also Bernshteyn and Tait, Theorem 1.2), while Wichmann (1963) established the **upper bound** $\limsup_{N \to \infty} F(N)/\sqrt{N} \le \sqrt{3} \approx 1.7321$ (Golay 1972 improved the upper bound for *unrestricted* difference bases, not restricted sparse rulers). At our five finite lengths $N = 250, 300, 350, 400, 450$, Pegg's published sparse-ruler table (`OEIS A326499`, `a326499_2.txt`) already supplies valid rulers of `27, 31, 32, 35, 37` marks, matching our `31` at $N = 300$ and strictly improving on our `38` with `37` at $N = 450$.

| Length ($N$) | Base-$b$ Two-Block | Lex. Greedy | OEIS-Lifted ($213 \to N$) | Major / Best Wichmann | **Verified Marks $k$ ($F(N) \le k$)** | $k / \sqrt{N}$ | Gain vs. Elementary Baselines / Wichmann | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **250** | 31 | 34 | 33 | 28 / 27 | **27** | 1.7076 | **-4** vs. Two-Block (-1 vs. Major Wichmann, 0 vs. Minor $w(4,8)$) | `witnesses/e170_n250_k27.txt` | `46cf2df918ed8489` |
| **300** | 34 | 37 | 38 | 32 / 32 | **31** | 1.7898 | **-1** vs. Best Wichmann (-3 vs. Two-Block) | `witnesses/e170_n300_k31.txt` | `0eb4d765debc8e0c` |
| **350** | 37 | 40 | 40 | 32 / 32 | **32** | 1.7105 | **-5** vs. Two-Block (0 vs. Wichmann) | `witnesses/e170_n350_k32.txt` | `b255cd0b4a698dea` |
| **400** | 40 | 43 | 44 | 35 / 35 | **35** | 1.7500 | **-5** vs. Two-Block (0 vs. Wichmann) | `witnesses/e170_n400_k35.txt` | `399532c095e4fd16` |
| **450** | 42 | 47 | 46 | 38 / 38 | **38** | 1.7913 | **-4** vs. Two-Block (0 vs. Wichmann) | `witnesses/e170_n450_k38.txt` | `dfbffcfec74c7d35` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject duplicate JSON keys, symlinks (including intermediate directory components relative to the manifest directory), directories, FIFOs, absolute paths, backslashes, null bytes, and `.`/`..` traversal in manifest witness paths, enforce the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the supplied manifest path):

- **`verify_a.py` (Method A):** Uses adjacency sets (`set[int]`) checking `out_adj[u].isdisjoint(out_adj[v])` for $TT_3$-freeness plus Tomita-style complement maximum-clique branch-and-bound with greedy sequential coloring upper bounds and explicit attained independent-set verification for #112; `set[int]` pairwise sum coverage for #791; and `set[int]` pairwise difference coverage for #170. Runs 552 distinct negative controls and 58 distinct positive controls (0.76 s under `python3 -O`).
- **`verify_b.py` (Method B):** Uses integer bitmasks (`out_mask`, `in_mask`) checking `(out_mask[u] & in_mask[u]) == 0` and `(out_mask[u] & out_mask[v]) == 0` for $TT_3$-freeness plus direct memoized inclusion/exclusion branching with degree-0/degree-1 reductions on $G$ (no complement coloring bound) and explicit attained independent-set verification for #112; integer bitmask left-shift sum coverage (`covered |= mask << x`) for #791; and integer bitmask right-shift difference coverage (`diffs |= mask >> x`) for #170. Runs 2,153 distinct negative controls and 166 distinct positive controls (11.8 s total under `python3 -O`; 0.25 s for all 15 witnesses).

### Reproduce Verification

Run from inside `erdos_1227_w9/` in a standard environment with a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 2,705 adversarial negative controls (552 in `verify_a.py`, 2,153 in `verify_b.py`), and all 224 positive controls (58 in `verify_a.py`, 166 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search programs (`solvers/`) and the two standalone Python verifiers (`verify_a.py` and `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 and Claude Fable 5.2 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
