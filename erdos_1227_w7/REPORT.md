# Open Erdős Problems Wave 7: Explicit Machine-Verified Finite Witnesses for #614 ($k = 3$), #787, and #1109

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25701947.svg)](https://doi.org/10.5281/zenodo.25701947)

**Zenodo Archive:** [10.5281/zenodo.25701947](https://doi.org/10.5281/zenodo.25701947) (Concept DOI: [10.5281/zenodo.25701946](https://doi.org/10.5281/zenodo.25701946))

This packet contains 15 explicit, machine-verified finite combinatorial and number-theoretic witnesses across three Erdős problems listed with `status.state == "open"` and `informal_status.state == "open"` (with zero recorded proof claims in `data/problems.yaml`) in `teorth/erdosproblems` ([Erdős #614](https://www.erdosproblems.com/614), [Erdős #787](https://www.erdosproblems.com/787), and [Erdős #1109](https://www.erdosproblems.com/1109)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and no recorded proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-28). Each witness establishes an explicit finite constructive bound (upper bound on $f(n, 3)$ and lower bound on $a(n) = \binom{n}{2} - f(n, 3)$ for #614; upper bound on $g(n)$ for #787; lower bound on $f(N)$ for #1109) via exact integer verification; none of the witnesses are claimed to be extremal or optimal. All reported gains are relative to the specific finite baselines tabulated below; stronger published or unpublished finite constructions may exist outside the selected baselines.

---

## 1. Erdős #614 ($k = 3$ Case): Graphs Where Every 5-Subset Has Maximum Degree $\ge 3$

- **Problem:** [Erdős Problem #614](https://www.erdosproblems.com/614) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A400627](https://oeis.org/A400627) and [A400628](https://oeis.org/A400628), accessed 2026-12-28)
- **Definition:** Let $f(n, k)$ be minimal such that there exists a simple graph $G$ on $n$ vertices with $f(n, k)$ edges in which every induced subgraph on $k + 2$ vertices has maximum degree at least $k$. For $k = 3$, passing to the complement $H = \overline{G}$ yields $f(n, 3) = \binom{n}{2} - a(n)$, where $a(n)$ (OEIS A400628) is the maximum number of edges in a simple graph $H$ on $n$ vertices containing no $C_5$, no $K_{2,3}$, and no butterfly graph (two triangles sharing a single vertex) as a subgraph. Exhibiting an explicit valid graph $H$ on $n$ vertices with $m$ edges constructively proves $a(n) \ge m$ and $f(n, 3) \le \binom{n}{2} - m$.
- **Selected baselines:** OEIS A400628 (`b400628.txt`, accessed 2026-12-28) tabulates exact values through $n = 31$ ($a(31) = 90$, $f(31, 3) = 375$). We compare against three explicit finite baselines:
  1. **OEIS disjoint-union DP:** Taking vertex-disjoint unions of extremal OEIS graphs ($1 \le k \le 31$) preserves the $\{C_5, K_{2,3}, \text{butterfly}\}$-free property, giving $100, 104, 108, 140, 146$ edges at $n = 38, 40, 42, 52, 54$.
  2. **Lexicographic greedy:** Scanning pairs $(u, v)$ in lexicographic order and adding each edge iff it creates no $C_5$, $K_{2,3}$, or butterfly yields $40, 42, 44, 54, 56$ edges.
  3. **Exact optimal cyclic bounded-difference bipartite circulant:** On $n = 2m$ vertices partitioned into $V_1 = V_2 = \mathbb{Z}_m$, connecting $x \in V_1$ to $x + d \pmod m \in V_2$ for $d \in S \subseteq \mathbb{Z}_m$ is automatically bipartite (hence $C_5$-free and butterfly-free) and is $K_{2,3}$-free iff every nonzero ordered difference $d_1 - d_2 \pmod m$ ($d_1, d_2 \in S$, $d_1 \neq d_2$) occurs at most twice. Exhaustive backtracking over all $S \subseteq \mathbb{Z}_m$ gives exact maximum sizes $|S| = 6, 6, 6, 7, 7$ at $m = 19, 20, 21, 26, 27$, yielding $114, 120, 126, 182, 189$ edges.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_614.cpp` at $n = 31$ produced a valid 90-edge graph matching the reported OEIS endpoint $a(31) = 90$ ($f(31, 3) = 375$; not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Vertices ($n$) | OEIS Disjoint-Union | Lex. Greedy | Exact Max Cyclic-Diff Circulant | **Verified Edges $m$ ($a(n) \ge m$)** | Upper Bound $f(n, 3) \le \binom{n}{2} - m$ | Gain vs. Cyclic-Diff Circulant | Gain vs. OEIS-Disjoint | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **38** | 100 | 40 | 114 | **118** | **585** | **+4** | **+18** | `witnesses/e614_n38_m118.txt` | `2bcf237536f8ca2d` |
| **40** | 104 | 42 | 120 | **127** | **653** | **+7** | **+23** | `witnesses/e614_n40_m127.txt` | `17d91b8dfa3e358d` |
| **42** | 108 | 44 | 126 | **136** | **725** | **+10** | **+28** | `witnesses/e614_n42_m136.txt` | `67a802cd044fe35e` |
| **52** | 140 | 54 | 182 | **190** | **1,136** | **+8** | **+50** | `witnesses/e614_n52_m190.txt` | `f531041948c43c2f` |
| **54** | 146 | 56 | 189 | **198** | **1,233** | **+9** | **+52** | `witnesses/e614_n54_m198.txt` | `02798d91e77f6481` |

---

## 2. Erdős #787: Sum-Avoidance Function $g(n)$ on Real Sets

- **Problem:** [Erdős Problem #787](https://www.erdosproblems.com/787) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A403678](https://oeis.org/A403678), accessed 2026-12-28)
- **Definition:** Let $g(n)$ be maximal such that every set $A \subset \mathbb{R}$ of size $|A| = n$ contains a subset $B \subseteq A$ with $|B| \ge g(n)$ such that $b_1 + b_2 \notin A$ for all distinct $b_1, b_2 \in B$. Equivalently, for an explicit set $A \subset \mathbb{Z}$ of $n$ distinct integers, define the simple graph $G_A$ on vertex set $A$ with edge $\{x, y\}$ ($x \neq y$) iff $x + y \in A$. Computing the exact independence number $\alpha(G_A)$ constructively proves $g(n) \le \alpha(G_A)$.
- **Selected baselines:** OEIS A403678 (`b403678.txt`, accessed 2026-12-28) tabulates exact values through $n = 59$ ($g(58) = g(59) = 7$, which is the first break below $\operatorname{round}(\sqrt{n - 1})$). We compare against four explicit finite constructive baselines (plus the reference value $\operatorname{round}(\sqrt{n - 1})$):
  1. **Positive interval $\{1, \dots, n\}$:** Exact $\alpha = \lfloor n / 2 \rfloor + 1$ ($33, 38, 42, 51, 57$; attained by $\{\lceil n / 2 \rceil, \dots, n\}$ for both even and odd $n$, and matched by pairing distinct complementary elements $\{i, n - i\}$ for $1 \le i < n / 2$).
  2. **Symmetric interval $\{-\lfloor n/2 \rfloor, \dots, \lceil n/2 \rceil - 1\}$:** Exact $\alpha = 17, 19, 21, 26, 29$.
  3. **OEIS-lifted shift ($g(59) + (n - 59) = n - 52$):** Adding $n - 59$ fresh elements to an extremal $n = 59$ set preserves all existing sum edges and increases $\alpha$ by at most $n - 59$, giving $12, 23, 30, 48, 60$.
  4. **OEIS dilated-union doubling ($g(\lfloor n/2 \rfloor) + g(\lceil n/2 \rceil) + 1$):** For $m_1 = \lfloor n/2 \rfloor$ and $m_2 = \lceil n/2 \rceil$ ($m_1 + m_2 = n$), let $A_1, A_2 \subset \mathbb{R}$ be extremal sets with $|A_i| = m_i$ and $\alpha(G_{A_i}) = g(m_i)$. Choose $\lambda > 0$ avoiding the finitely many ratios $a / c$ ($a \in A_1, c \in A_2 \setminus \{0\}$) so that $A_1 \cap \lambda A_2 \subseteq \{0\}$, and set $S = A_1 \cup \lambda A_2$. Because $A_1 \subseteq S$ and $\lambda A_2 \subseteq S$, every edge of $G_{A_1}$ and $G_{\lambda A_2}$ remains an edge of $G_S$, so any independent set $I$ in $G_S$ restricts to independent sets in $G_{A_1}$ and $G_{\lambda A_2}$, giving $\alpha(G_S) \le g(m_1) + g(m_2)$. If $|S| = n$, this already yields $g(n) \le g(m_1) + g(m_2)$; if $|S| = n - 1$ (when $0 \in A_1 \cap A_2$), adjoining one arbitrary element $z \in \mathbb{R} \setminus S$ preserves all edges of $G_S$ and increases $\alpha$ by at most $1$, giving $g(n) \le g(m_1) + g(m_2) + 1$ unconditionally ($13, 13, 13, 15, 15$ at $n = 64, 75, 82, 100, 112$).
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_787.cpp` at $n = 58$ produced a 58-integer set with exact $\alpha(G_A) = 7$, matching the reported OEIS endpoint $g(58) = 7 < \operatorname{round}(\sqrt{57}) = 8$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). Notably, our $n = 75$ witness attains $\alpha(G_A) = 8 < \operatorname{round}(\sqrt{74}) = 9$. Note also that an existing doubling construction reviewed on [Erdős Problem a Day (#787)](https://erdosproblemaday.com/day/787-skaya-exact-values-of-g-to-59-checked) already matches $8, 8, 9, 10$ at $n = 64, 75, 82, 100$ and reaches $10$ at $n = 112$; our reported gains in the table below are strictly against the four selected elementary and OEIS-derived baselines.

| Size ($n$) | Pos. Interval ($\lfloor n/2 \rfloor + 1$) | Sym. Interval | OEIS-Lifted ($n - 52$) | OEIS Dilated-Doubling | $\operatorname{round}(\sqrt{n-1})$ (ref.) | **Verified Witness $g(n) \le \alpha(G_A)$** | Gain vs. Dilated-Doubling | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **64** | 33 | 17 | 12 | 13 | 8 | **8** | **-5** (-4 vs. OEIS-Lifted) | `witnesses/e787_n64_a8.txt` | `074b58e0229bbf2b` |
| **75** | 38 | 19 | 23 | 13 | 9 | **8** | **-5** (also $-1$ vs. $\operatorname{round}(\sqrt{n-1})$) | `witnesses/e787_n75_a8.txt` | `6f6cad738fe28192` |
| **82** | 42 | 21 | 30 | 13 | 9 | **9** | **-4** | `witnesses/e787_n82_a9.txt` | `f4fa592a9246dadb` |
| **100** | 51 | 26 | 48 | 15 | 10 | **10** | **-5** | `witnesses/e787_n100_a10.txt` | `cdaeafa9c37438c6` |
| **112** | 57 | 29 | 60 | 15 | 11 | **11** | **-4** | `witnesses/e787_n112_a11.txt` | `19042579d2a8bb57` |

---

## 3. Erdős #1109: Largest Subset of $\{1, \dots, N\}$ with Squarefree Sumset $A + A$

- **Problem:** [Erdős Problem #1109](https://www.erdosproblems.com/1109) (`status.state == "open"` in `teorth/erdosproblems` as of 2026-12-28; OEIS [A392164](https://oeis.org/A392164), accessed 2026-12-28)
- **Definition:** Let $f(N)$ be the largest size of a subset $A \subseteq \{1, 2, \dots, N\}$ such that every element of $A + A = \{a + b : a, b \in A\}$ (including $a + a = 2a$) is squarefree. Every valid $A$ consists of odd squarefree integers in a single residue class modulo $4$ ($a \equiv 1 \pmod 4$ or $a \equiv 3 \pmod 4$). Erdős and Sárközy (1987) proved $\log N \ll f(N) \ll N^{3/4} \log N$, and Konyagin improved the bounds to $(\log N)^2 \log\log N \ll f(N) \ll N^{11/15 + o(1)}$. Every valid witness $A \subseteq \{1, \dots, N\}$ constructively proves $f(N) \ge |A|$.
- **Selected baselines:** OEIS A392164 (`b392164.txt`, accessed 2026-12-28) tabulates exact values through $N = 3,065$ ($f(3,065) = 66$). As explicit finite algorithmic baselines on $\{1, \dots, N\}$, we compute deterministic forward greedy ($1 \to N$) and reverse greedy ($N \to 1$) on both $r \equiv 1 \pmod 4$ and $r \equiv 3 \pmod 4$ squarefree candidates, taking the best of the four deterministic greedy runs (`57, 70, 98, 124, 147` at $N = 5000, 10000, 20000, 40000, 60000$).
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_1109.cpp` at $N = 3,065$ produced a valid 66-element subset (in $r \equiv 1 \pmod 4$) matching the reported OEIS endpoint $f(3,065) = 66$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| $N$ | OEIS Endpoint ($N = 3,065$) | Best Forward Greedy ($\bmod 4$) | Best Reverse Greedy ($\bmod 4$) | **Verified Witness $\lvert A \rvert$ ($f(N) \ge \lvert A \rvert$)** | Gain vs. Best Greedy | Gain vs. OEIS Endpoint | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **5,000** | 66 | 50 | 57 | **83** | **+26** | **+17** | `witnesses/e1109_n5000_k83.txt` | `55c786401e67092e` |
| **10,000** | 66 | 70 | 69 | **117** | **+47** | **+51** | `witnesses/e1109_n10000_k117.txt` | `dbc5a3f2460bacf3` |
| **20,000** | 66 | 96 | 98 | **159** | **+61** | **+93** | `witnesses/e1109_n20000_k159.txt` | `4ad43e6d8672a4c6` |
| **40,000** | 66 | 124 | 119 | **222** | **+98** | **+156** | `witnesses/e1109_n40000_k222.txt` | `cf87753c668cb61d` |
| **60,000** | 66 | 147 | 138 | **258** | **+111** | **+192** | `witnesses/e1109_n60000_k258.txt` | `53fc4016feec064a` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject symlinks, absolute paths, and `..` traversal in manifest witness paths, enforce the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the supplied manifest path):

- **`verify_a.py` (Method A):** Uses adjacency sets with triangle-enumeration butterfly detection, common-neighbor $K_{2,3}$ counting, and edge-closing 4-path $C_5$ checking for #614; complement-graph adjacency-set exact maximum-clique branch-and-bound with greedy vertex-coloring upper bounds and explicit attained independent-set verification for #787; and exact integer trial division (no sieve) over every pair $a_i + a_j$ ($i \le j$) for #1109. Runs 186 negative controls and 42 positive controls.
- **`verify_b.py` (Method B):** Uses integer adjacency bitmasks with induced-neighborhood matching-of-size-2 butterfly detection (distinct from triangle enumeration), bitmask common-neighbor $K_{2,3}$ counting, and bitmask edge-closing 4-path $C_5$ checking for #614; memoized exact inclusion/exclusion branching with degree-0/degree-1 reductions directly on $G_A$ (built via `bisect` binary search, with no coloring or clique-partition bound) and explicit attained independent-set verification for #787; and an exact smallest-prime-factor (SPF) integer sieve up to $2N$ checking distinct prime exponents for every $a_i + a_j$ ($i \le j$) for #1109. Runs 193 negative controls and 42 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w7/` in a standard environment with a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 379 adversarial negative controls (186 in `verify_a.py`, 193 in `verify_b.py`), and all 84 positive controls (42 in `verify_a.py`, 42 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`) and the two standalone Python verifiers (`verify_a.py`, `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
