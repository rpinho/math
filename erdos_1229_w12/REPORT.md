# Open Erdős Problems Wave 12: Explicit Machine-Verified Finite Witnesses and Exhaustive Exact Extensions for #585, #642, and #201

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25774620.svg)](https://doi.org/10.5281/zenodo.25774620)

**Zenodo Archive:** [10.5281/zenodo.25774620](https://doi.org/10.5281/zenodo.25774620) (Concept DOI: [10.5281/zenodo.25774619](https://doi.org/10.5281/zenodo.25774619))

This packet contains 16 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed with `status.state == "open"`, `informal_status.state == "open"`, and zero forum proof claims in `teorth/erdosproblems` ([Erdős #585](https://www.erdosproblems.com/585), [Erdős #642](https://www.erdosproblems.com/642), and [Erdős #201](https://www.erdosproblems.com/201)), together with C++17 search and exhaustive upper-bound programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python 3.10+ verifiers (`verify_a.py` and `verify_b.py`) with zero shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and `0` recorded forum proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-30). Each witness establishes an explicit finite constructive lower bound via deterministic integer verification, and for `#585` and `#642` the accompanying C++17 exhaustive search programs additionally compute exact upper bounds beyond the current OEIS endpoints:
- For **#585** (OEIS [A402994](https://oeis.org/A402994), exact values tabulated through $n = 14$ with $a(14) = 44$): our 6 explicit witnesses for $n = 15, 16, 17, 18, 19, 20$ achieve `48, 53, 58, 62, 66, 71` edges. All 6 match the constructive lower bounds posted in Alp Albayrak's repository (`alpalbayrak91-boop/erdos-kucuk-degerler`), which also states $48 \le a(15) \le 49$ and tests the same 6,006 degree-5 extensions. No new lower-bound construction record is claimed; our contribution is (a) independent machine-verified witnesses with dual zero-shared-code verification, strictly beating the $K_2 + (\text{girth} \ge 5)$ baseline `2n - 3 + A006856(n - 2)` on $n = 16, 17, 18$ (`+1` each), and (b) an exhaustive C++17 upper-bound computation (`solvers/e585/bound15.cpp`, `ladder.cpp`) excluding 49 edges at minimum degree 6 for $n = 15$ and closing $n = 16$, establishing two exact values beyond the OEIS A402994 endpoint: **$a(15) = 48$** and **$a(16) = 53$** (awaiting independent external review of the C++17 upper-bound proof).
- For **#642** (OEIS [A400041](https://oeis.org/A400041), offset `0`, exact values tabulated through $n = 18$ with $a(18) = 47$): **important status disclosure:** although `teorth/erdosproblems` (`data/problems.yaml`) lists #642 as `open` with `0` forum proof claims, the #642 problem page ("Recent developments") links a public claimed disproof ($f(n)/n \to \infty$) formalized in Lean 4 (`shubhamphal/erdos-642`), and the Zenodo record cited in `solvers/e642/PROOF.md` (`10.5281/zenodo.25121116`) notes this earlier negative answer. That asymptotic claim does not conflict with finite extremal values. Building on Jamar Johnson's longest-cycle and incidence-lemma framework (which established $a(14) \dots a(18)$ in OEIS A400041), our 5 explicit witnesses for $n = 19, 20, 21, 22, 23$ realize $K_{1,2,n-3}$ with `50, 53, 56, 59, 62` edges ($3n - 7$), and our exhaustive C++17 circumference-bounded search (`solvers/e642/bounds.cpp`, `solvers/e642/run_bounds.py`, `solvers/e642/PROOF.md`, with graph lists in `solvers/e642/references/graphs/`) establishes **five exact values beyond the OEIS A400041 endpoint**: **$a(19) = 50, a(20) = 53, a(21) = 56, a(22) = 59, a(23) = 62$** across 120 circumference cases (11,013,104 prefixes, 964,001 leaves, 0 unresolved, 21.96 s, with identical enumeration counts under Apple Clang and GNU GCC; awaiting independent external review of the C++17 upper-bound proof).
- For **#201** (OEIS [A003003](https://oeis.org/A003003), exact values tabulated through $N = 142$ with $r_4(142) = 58$): our 5 explicit witnesses for $N = 160, 180, 200, 220, 250$ achieve `64, 69, 75, 80, 91` elements, strictly beating the lexicographic greedy (A005839 shifted), base-11 digit, and OEIS-lifted ($N = 142$) baselines on all five targets, and strictly beating the exhaustive modular-product baseline over moduli $2 \dots 43$ on four of five targets (`+3, +5, +3, 0, +7`). In particular, the $N = 250, k = 91$ witness admits the compact algebraic description $S = \{x \in \{1, \dots, 250\} : x \equiv 28 + 4t^3 \pmod{97} \text{ for some } t \in \mathbb{Z}\}$. Global optimality and world-record status beyond OEIS A003003 are not claimed.

---

## 1. Erdős #585: Maximum Edges Without Two Edge-Disjoint Cycles on the Same Vertex Set

- **Problem:** [Erdős Problem #585](https://www.erdosproblems.com/585) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-30; OEIS [A402994](https://oeis.org/A402994))
- **Definition:** Let $a(n)$ be the maximum number of edges in a simple graph $G$ on $n$ vertices containing no two edge-disjoint cycles on the exact same vertex set (equivalently, no subset $U \subseteq V(G)$ with $|U| \ge 5$ spans two edge-disjoint Hamiltonian cycles). Exhibiting such a graph with $m$ edges constructively proves $a(n) \ge m$.
- **Baseline & calibration:** OEIS A402994 tabulates exact values through $n = 14$ ($a(14) = 44$). For $3 \le n \le 13$, $a(n) = 2n - 3 + \mathrm{A006856}(n - 2)$ (join of $K_2$ with an extremal girth $\ge 5$ graph on $n - 2$ vertices), which equals `43, 48, 52, 57, 61, 66, 71` for $n = 14 \dots 20$. At $n = 14$, our solver calibrated to $m = 44$ and reproduced the exact OEIS extremal isomorphism counts (`1` at $n = 12$, `164` at $n = 13$, `3` at $n = 14$).

| Target $n$ | $K_2 + \text{girth} \ge 5$ Baseline | **Verified Edges $m$ ($a(n) \ge m$)** | Gain vs. Baseline | Status | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---|---|---|
| **15** | 48 | **48** | 0 | **Exact** (C++17 exhaustive) | `witnesses/e585_n15_m48.txt` | `b5b94913ad1f9a0d` |
| **16** | 52 | **53** | **+1** | **Exact** (C++17 exhaustive) | `witnesses/e585_n16_m53.txt` | `f00522b9c405fc54` |
| **17** | 57 | **58** | **+1** | Lower bound | `witnesses/e585_n17_m58.txt` | `9937196d4d2f4f62` |
| **18** | 61 | **62** | **+1** | Lower bound | `witnesses/e585_n18_m62.txt` | `4fd4e056923ad13b` |
| **19** | 66 | **66** | 0 | Lower bound | `witnesses/e585_n19_m66.txt` | `93e3f697ddd0721e` |
| **20** | 71 | **71** | 0 | Lower bound | `witnesses/e585_n20_m71.txt` | `796d124053e10e17` |

---

## 2. Erdős #642: Maximum Edges Where Every Cycle Has More Vertices Than Chords

- **Problem:** [Erdős Problem #642](https://www.erdosproblems.com/642) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-30; note the linked claimed asymptotic disproof in `shubhamphal/erdos-642`; OEIS [A400041](https://oeis.org/A400041), offset `0`)
- **Definition:** Let $f(n)$ be the maximum number of edges in a simple graph $G$ on $n$ vertices such that every cycle $C$ in $G$ has strictly more vertices than chords ($|V(C)| > |\text{chords}(C)|$, equivalently $|E(G[V(C)])| \le 2|V(C)| - 1$).
- **Baseline & exact extension:** OEIS A400041 (offset `0`) tabulates exact values through $n = 18$ ($a(18) = 47 = 3 \cdot 18 - 7$), matching $K_{1,2,n-3}$ for $6 \le n \le 18$, with $a(14) \dots a(18)$ established by Jamar Johnson. Building on Johnson's longest-cycle and incidence-lemma approach, our C++17 circumference-bounded exhaustive solver (`solvers/e642/bounds.cpp`, `solvers/e642/run_bounds.py`, `solvers/e642/PROOF.md`) extends the exact values through $n = 23$ across 120 cases (11,013,104 prefixes, 964,001 leaves, 0 unresolved, 21.96 s, verified with identical counts under both Apple Clang and GNU GCC).

| Target $n$ | $K_{3,n-3}$ ($3n - 9$) | **Verified Edges $m$ ($f(n) = m$)** | Simple Cycles Checked | Status | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---|---|---|
| **19** | 48 | **50** | 4,248 | **Exact** (C++17 exhaustive) | `witnesses/e642_n19_m50.txt` | `77cf27ab6dec987e` |
| **20** | 51 | **53** | 5,083 | **Exact** (C++17 exhaustive) | `witnesses/e642_n20_m53.txt` | `b79f1684230d1344` |
| **21** | 54 | **56** | 6,021 | **Exact** (C++17 exhaustive) | `witnesses/e642_n21_m56.txt` | `bba03734a7037d35` |
| **22** | 57 | **59** | 7,068 | **Exact** (C++17 exhaustive) | `witnesses/e642_n22_m59.txt` | `7eac741eadf39c1a` |
| **23** | 60 | **62** | 8,230 | **Exact** (C++17 exhaustive) | `witnesses/e642_n23_m62.txt` | `c5986762e2e90543` |

---

## 3. Erdős #201: 4-AP-Free Subsets of $\{1, \dots, N\}$ ($r_4(N)$)

- **Problem:** [Erdős Problem #201](https://www.erdosproblems.com/201) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-30; OEIS [A003003](https://oeis.org/A003003))
- **Definition:** Let $r_4(N)$ be the maximum cardinality $|S|$ of a subset $S \subseteq \{1, 2, \dots, N\}$ containing no non-trivial 4-term arithmetic progression ($a, a+d, a+2d, a+3d \in S$ with $d \ge 1$). Exhibiting such a subset constructively proves $r_4(N) \ge |S|$.
- **Baselines & calibration:** OEIS A003003 tabulates exact values through $N = 142$ ($r_4(72) = 34$, independently re-proved exact in 24.91 s by `solvers/e201/exact72.cpp`; $r_4(142) = 58$). At $N = 160, 180, 200, 220, 250$, we compare against four deterministic baselines:
  1. **Lexicographic greedy** (OEIS A005839 shifted by $+1$): `52, 60, 65, 70, 73`.
  2. **OEIS-lifted greedy from $N = 142$ ($k = 58$, listed orientation):** `58, 58, 61, 68, 80` (lifting the reflected witness yields `59, 61, 62, 69, 81`; all reported gains over the best baseline are unchanged).
  3. **Base-11 digit construction** (digits of $x - 1$ in $\{0,1,2,4,5,7\}$): `54, 63, 68, 72, 78`.
  4. **Best modular product over all moduli $2 \dots 43$** (`./modular 43`, with optimal 4-AP-free quotient columns): `61, 64, 72, 80, 84`.

| Target $N$ | Lex. Greedy | OEIS-Lifted ($N = 142$) | Best Modular ($m \le 43$) | **Verified Size $k$ ($r_4(N) \ge k$)** | Gain vs. Best Baseline | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **160** | 52 | 58 | 61 | **64** | **+3** | `witnesses/e201_n160_k64.txt` | `34cf0e65d3749e36` |
| **180** | 60 | 58 | 64 | **69** | **+5** | `witnesses/e201_n180_k69.txt` | `6e639424d50491a8` |
| **200** | 65 | 61 | 72 | **75** | **+3** | `witnesses/e201_n200_k75.txt` | `c5b79771a17d13e5` |
| **220** | 70 | 68 | 80 | **80** | 0 (+10 vs. greedy) | `witnesses/e201_n220_k80.txt` | `a7c00710331200a5` |
| **250** | 73 | 80 | 84 | **91** | **+7** | `witnesses/e201_n250_k91.txt` | `c31f20bf0a1f6e26` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with zero shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently verify all 16 witnesses from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject duplicate JSON keys, symlinks, path traversal, and malformed inputs, and run built-in adversarial negative and positive control suites:

- **`verify_a.py` (Method A):** 4-core peeling + subset enumeration + hub-removal edge-count pruning + Held-Karp bitmask DP for `#585`; canonical simple-cycle DFS for `#642`; pairwise `set[int]` 4-AP lookup for `#201`. Runs 31 negative controls and 10 positive controls alongside all 16 witnesses in ~0.30 s under `python3 -O`.
- **`verify_b.py` (Method B):** `O_NOFOLLOW` descriptor-safe file reads; pure bitmask 4-core + hub/forced-edge pruning + bitmask DFS complement-cycle search (no DP table) for `#585`; bitmask visited-set cycle enumeration with popcount induced-edge check for `#642`; pure integer bitmask shift intersection `(M & (M >> d) & (M >> (2 * d)) & (M >> (3 * d))) == 0` for `#201`. Runs 32 negative controls and 10 positive controls alongside all 16 witnesses in ~46.6 s under `python3 -O`.

### Reproduce Verification

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

---

## AI Tooling Disclosure

The C++17 search and exhaustive upper-bound programs (`solvers/`), `verify_a.py`, and `verify_b.py` were developed with AI assistance (`GPT-6.3 Astra` via `codex exec` for the C++17 solvers and `verify_a.py`; `Claude` via `claude -p` in a separate independent session for `verify_b.py`, plus cross-lab adversarial refereeing under human direction). All 16 finite witness properties, byte sizes, pinned parameters, and SHA-256 hashes are deterministically verified by both `verify_a.py` and `verify_b.py`. The C++17 exhaustive upper-bound proofs for `#585` ($a(15) = 48, a(16) = 53$) and `#642` ($a(19) \dots a(23)$) are reproducible from `solvers/` and are not checked by `verify_a.py`/`verify_b.py`.
