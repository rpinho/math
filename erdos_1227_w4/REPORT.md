# Open Erdős Problems Wave 4: Explicit Machine-Verified Finite Witnesses for #241, #572 ($k = 3$), and #819

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25699999.svg)](https://doi.org/10.5281/zenodo.25699999)

**Zenodo Archive:** [10.5281/zenodo.25699999](https://doi.org/10.5281/zenodo.25699999) (Concept DOI: [10.5281/zenodo.25699998](https://doi.org/10.5281/zenodo.25699998))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three strictly open Erdős problems ([Erdős #241](https://www.erdosproblems.com/241), [Erdős #572](https://www.erdosproblems.com/572), and [Erdős #819](https://www.erdosproblems.com/819)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project code and distinct core algorithms.

**Scope note:** All three Erdős problems remain open in `teorth/erdosproblems` (for #572, the general question $\mathrm{ex}(n; C_{2k}) \gg n^{1+1/k}$ for all $k \ge 3$ is open, while the $k = 3$ asymptotic order $\mathrm{ex}(n; C_6) \asymp n^{4/3}$ was settled by Benson in 1966; our #572 witnesses give explicit finite lower bounds beyond the OEIS A402872 exact table). Each witness establishes a finite constructive lower bound via exact integer verification; none of the witnesses are claimed to be extremal or optimal. Comparisons against OEIS cutoffs and elementary/algebraic constructions are provided for context; stronger published or unpublished finite constructions may exist outside the cited sources.

---

## 1. Erdős #241: Maximum $B_3$ (3-Fold Sidon) Subset of $\{1, \dots, N\}$

- **Problem:** [Erdős Problem #241](https://www.erdosproblems.com/241) (Open, \$100 prize; OEIS [A387704](https://oeis.org/A387704), accessed 2026-12-27)
- **Definition:** Let $f(N)$ be the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ such that all $\binom{|A|+2}{3}$ unordered triple sums $a + b + c$ ($a, b, c \in A$, $a \le b \le c$) are pairwise distinct.
- **Prior-art baseline:** OEIS A387704 (`b387704.txt`, accessed 2026-12-27) tabulates exact values through $N = 309$ ($f(309) = 9$), which implies $f(N) \ge 9$ for all $N \ge 309$ by monotonicity. Algebraically, Bose and Chowla (1962) give two classical constructions for every prime power $q$: a $B_3$ set of size $q$ modulo $q^3 - 1$, and a stronger projective $B_3$ set of size $q + 1$ modulo $(q^4 - 1)/(q - 1) = q^3 + q^2 + q + 1$ (lifting to $\{1, \dots, q^3 + q^2 + q + 1\}$). Thus the stronger Bose-Chowla family gives $f(N) \ge \max\{q + 1 : q \text{ prime power},\; q^3 + q^2 + q + 1 \le N\}$.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded local search solver (`solvers/solve_241.cpp`) found a 9-element valid $B_3$ set for $N = 309$, matching the OEIS endpoint $f(309) = 9$ (the heuristic establishes $f(309) \ge 9$ and does not prove optimality; this calibration set is not included in `manifest.json`).

| $N$ | OEIS Monotonicity ($f(N) \ge 9$) | Bose-Chowla $q + 1$ ($q^3 + q^2 + q + 1 \le N$) | **Verified Witness $\lvert A \rvert$ ($f(N) \ge \lvert A \rvert$)** | Gain vs. $\max(\text{OEIS}, \text{BC})$ | Distinct Triple Sums $\binom{\lvert A \rvert + 2}{3}$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **500** | $\ge 9$ | 8 ($q=7$, mod 400) | **10** | **+1** | 220 | `witnesses/e241_n500_k10.txt` | `9162e01d0a194d1b` |
| **1,000** | $\ge 9$ | 10 ($q=9$, mod 820) | **12** | **+2** | 364 | `witnesses/e241_n1000_k12.txt` | `1f4a4b23d560f9ab` |
| **1,500** | $\ge 9$ | 12 ($q=11$, mod 1,464) | **13** | **+1** | 455 | `witnesses/e241_n1500_k13.txt` | `2ca6065258b2258d` |
| **2,500** | $\ge 9$ | 14 ($q=13$, mod 2,380) | **15** | **+1** | 680 | `witnesses/e241_n2500_k15.txt` | `20263e07373efda5` |
| **4,000** | $\ge 9$ | 14 ($q=13$, mod 2,380) | **17** | **+3** | 969 | `witnesses/e241_n4000_k17.txt` | `84dec8e382dd61af` |

---

## 2. Erdős #572 (Finite $k = 3$ Case): Turán Number $\mathrm{ex}(n; C_6)$ for $C_6$-Free Simple Graphs

- **Problem:** [Erdős Problem #572](https://www.erdosproblems.com/572) (Open for general $k \ge 3$: show $\mathrm{ex}(n; C_{2k}) \gg n^{1 + 1/k}$; the $k = 3$ asymptotic order $\mathrm{ex}(n; C_6) \asymp n^{4/3}$ was settled by Benson in 1966, while exact finite values are tabulated in OEIS [A402872](https://oeis.org/A402872), accessed 2026-12-27)
- **Definition:** Let $\mathrm{ex}(n; C_6)$ be the maximum number of edges in a simple undirected graph on $n$ vertices containing no 6-cycle $C_6$ (not necessarily induced).
- **Prior-art baseline:** OEIS A402872 (`b402872.txt`, accessed 2026-12-27) tabulates exact values through $n = 37$ ($\mathrm{ex}(37; C_6) = 95$). Gluing $m = \lfloor (n - 37)/4 \rfloor$ copies of $K_5$ and one remainder clique $K_{r+1}$ (where $r = (n - 37) \bmod 4$) onto a single vertex of an extremal 37-vertex $C_6$-free graph creates no new 6-cycles (every added 2-connected block has at most 5 vertices), yielding the OEIS-glued baseline $b(n) = 95 + 10\lfloor (n - 37)/4 \rfloor + \binom{r+1}{2}$ for all $n \ge 37$ (which dominates both OEIS monotonicity $\ge 95$ and the standalone $K_5$-windmill $w(n) = 10\lfloor (n-1)/4 \rfloor + \binom{((n-1)\bmod 4)+1}{2}$).
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded bitmask local search solver (`solvers/solve_572.cpp`) found a 95-edge $C_6$-free graph on $n = 37$ vertices, matching the OEIS endpoint $\mathrm{ex}(37; C_6) = 95$ (this calibration graph is not included in `manifest.json`).

| Vertices ($n$) | $K_5$-Windmill $w(n)$ | OEIS-Glued Baseline $b(n)$ | **Verified $C_6$-Free Edges $\lvert E \rvert$ ($\mathrm{ex}(n; C_6) \ge \lvert E \rvert$)** | Gain vs. OEIS-Glued $b(n)$ | Gain vs. OEIS Monotonicity (95) | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **40** | 96 | 101 | **105** | **+4** | **+10** | `witnesses/e572_n40_e105.txt` | `3891c2170045ea6c` |
| **45** | 110 | 115 | **122** | **+7** | **+27** | `witnesses/e572_n45_e122.txt` | `54cc441e75d6db5d` |
| **50** | 121 | 126 | **138** | **+12** | **+43** | `witnesses/e572_n50_e138.txt` | `aba0a0c6381f9c79` |
| **55** | 133 | 138 | **155** | **+17** | **+60** | `witnesses/e572_n55_e155.txt` | `cc13720a4aa2a1cd` |
| **60** | 146 | 151 | **171** | **+20** | **+76** | `witnesses/e572_n60_e171.txt` | `ac2db9e8f351c5f3` |

---

## 3. Erdős #819: Maximum Restricted Sumset $\lvert (A + A) \cap \{1, \dots, N\} \rvert$ for $\lvert A \rvert = \lfloor \sqrt{N} \rfloor$

- **Problem:** [Erdős Problem #819](https://www.erdosproblems.com/819) (Open; OEIS [A400702](https://oeis.org/A400702), accessed 2026-12-27)
- **Definition:** Let $f(N)$ be the maximum cardinality of $(A + A) \cap \{1, 2, \dots, N\}$ over all subsets $A \subseteq \{1, 2, \dots, N\}$ of exact cardinality $K = \lfloor \sqrt{N} \rfloor$, where $A + A = \{a + b : a, b \in A\}$ (with $a = b$ allowed).
- **Prior-art baseline:** OEIS A400702 (`b400702.txt`, accessed 2026-12-27) tabulates exact values through $N = 150$ ($f(144) = f(150) = 75$), which implies $f(N) \ge 75$ for all $N \ge 150$ by monotonicity. For every $N$, the trivial upper bound is $f(N) \le \binom{K + 1}{2}$, the maximum possible number of distinct unordered pair sums from $K$ elements.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded simulated annealing solver (`solvers/solve_819.cpp`) found a 12-element subset of $\{1, \dots, 144\}$ achieving 75 distinct sums in $\{1, \dots, 144\}$, matching the OEIS endpoint $f(144) = 75$ (this calibration set is not included in `manifest.json`).

| $N$ | $K = \lfloor \sqrt{N} \rfloor$ | OEIS Monotonicity ($f(N) \ge 75$) | Trivial Upper Bound $\binom{K+1}{2}$ | **Verified Distinct Sums ($f(N) \ge s$)** | Gain vs. OEIS Monotonicity | Gap to $\binom{K+1}{2}$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **169** | 13 | $\ge 75$ | 91 | **87** | **+12** | 4 | `witnesses/e819_n169_s87.txt` | `4cb548c9d1440766` |
| **196** | 14 | $\ge 75$ | 105 | **101** | **+26** | 4 | `witnesses/e819_n196_s101.txt` | `62fcd310e422e78b` |
| **225** | 15 | $\ge 75$ | 120 | **116** | **+41** | 4 | `witnesses/e819_n225_s116.txt` | `b3a4b449ae407ff1` |
| **256** | 16 | $\ge 75$ | 136 | **130** | **+55** | 6 | `witnesses/e819_n256_s130.txt` | `684dfba9927d996e` |
| **400** | 20 | $\ge 75$ | 210 | **202** | **+127** | 8 | `witnesses/e819_n400_s202.txt` | `63618faf392a52eb` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared modules and distinct core algorithms (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`; both generated with Claude Opus 5.6 in separate sessions so independence is algorithmic and implementation-level rather than separate authorship) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, enforce the exact pinned 15-witness filename and parameter catalog (`EXPECTED_CATALOG` and `EXPECTED_PARAMS`), and run built-in adversarial negative and positive control suites:

- **`verify_a.py` (Method A):** Enumerates all $\binom{K+2}{3}$ unordered triple sums in a dictionary for #241, performs backtracking DFS from every start vertex for simple 6-cycles for #572, and uses hash-set enumeration with `math.isqrt(N)` for #819. Runs 75 negative controls and 11 positive controls.
- **`verify_b.py` (Method B):** Sorts all $\binom{K+2}{3}$ triple sums to check strict monotonicity without hash sets and cross-checks a dense `bytearray(3*N + 1)` frequency table for #241; uses integer adjacency bitmasks and Hall's Marriage Theorem across all $\binom{n}{3}$ vertex triples (also exhaustively cross-checked against all $2^{15} = 32,768$ labeled 6-vertex graphs) for #572; allocates a dense `bytearray(N + 1)` table over ordered pairs and checks $K^2 \le N < (K+1)^2$ via pure integer inequalities for #819. Runs 95 negative controls (on POSIX; 94 without symlink test) and 13 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w4/`:

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses and all 170 adversarial negative controls (75 in `verify_a.py`, 95 in `verify_b.py` on POSIX) plus 24 positive controls pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`), the two standalone Python verifiers (`verify_a.py`, `verify_b.py`), and this report were developed with Claude Opus 5.6 under human direction. All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS cutoffs, and prior-art citations are drawn from external sources and are not checked by these scripts.
