# Open Erdős Problems Wave 2: Explicit Machine-Verified Finite Witnesses for #160, #864, and #357

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25698850.svg)](https://doi.org/10.5281/zenodo.25698850)

**Zenodo Archive:** [10.5281/zenodo.25698850](https://doi.org/10.5281/zenodo.25698850) (Concept DOI: [10.5281/zenodo.25698849](https://doi.org/10.5281/zenodo.25698849))

This packet contains 13 explicit, machine-verified finite combinatorial witnesses across three open Erdős problems ([Erdős #160](https://www.erdosproblems.com/160), [Erdős #864](https://www.erdosproblems.com/864), and [Erdős #357](https://www.erdosproblems.com/357)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two independently written, zero-shared-code pure-integer Python verifiers (`verify_a.py` and `verify_b.py`).

**Scope note:** All three asymptotic Erdős problems remain open. Each witness establishes a finite constructive bound via exact integer verification. Comparisons against OEIS cutoffs and general analytic constructions are provided for context; stronger published or unpublished finite constructions may exist outside the cited sources.

---

## 1. Erdős #160: Coloring $\{1, \dots, N\}$ so Every 4-Term AP Has at Least 3 Distinct Colors

- **Problem:** [Erdős Problem #160](https://www.erdosproblems.com/160) (Open; OEIS [A402186](https://oeis.org/A402186), accessed 2026-12-27)
- **Definition:** Let $h(N)$ be the smallest $k$ such that $\{1, \dots, N\}$ can be $k$-colored so that every 4-term arithmetic progression $(a, a+d, a+2d, a+3d)$ ($d \ge 1$) contains at least 3 distinct colors. Equivalently, let $M(k) = \max \{N : h(N) \le k\}$.
- **Prior-art baseline:** OEIS A402186 (accessed 2026-12-27) tabulates exact values through $N = 53$ ($h(53) = 6$, with $M(3) = 12$, $M(4) = 22$, $M(5) = 35$, and $M(6) \ge 53$). Secondary computational summaries on `erdosproblemaday.com` (accessed 2026-12-27) report finite lower bounds $M(9) \ge 130$, $M(10) \ge 155$, $M(11) \ge 186$, and $M(12) \ge 224$; because those summaries are secondary, we report our verified witnesses below without a formal gain column against them.
- **Calibration:** Our multi-threaded focused-conflict local search solver (`solvers/solve_160.cpp`) found a valid 6-coloring of $\{1, \dots, 53\}$ ($h(53) \le 6$) in 0.114 s before extending $k = 9, 10, 11, 12$.

| Colors ($k$) | **Verified Witness $N$ ($M(k) \ge N$, $h(N) \le k$)** | Total 4-APs Checked | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---|---|
| **9** | **132** | 2,838 | `witnesses/e160_k9_n132.txt` | `4199d6f1edef5f31` |
| **10** | **164** | 4,401 | `witnesses/e160_k10_n164.txt` | `fe1bd7ff55b4bbc4` |
| **11** | **204** | 6,834 | `witnesses/e160_k11_n204.txt` | `d8eebc1ae9b5479d` |
| **12** | **248** | 10,127 | `witnesses/e160_k12_n248.txt` | `b0756bb0d6b565e9` |

---

## 2. Erdős #864: Subsets of $\{1, \dots, N\}$ with at Most One Repeated Pairwise Sum

- **Problem:** [Erdős Problem #864](https://www.erdosproblems.com/864) (Open; OEIS [A389182](https://oeis.org/A389182), accessed 2026-12-27)
- **Definition:** Let $F(N)$ be the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ such that at most one integer $s$ has more than one representation $s = a + b$ with $a \le b$ and $a, b \in A$.
- **Prior-art baseline:** OEIS A389182 (accessed 2026-12-27) tabulates exact values through $N = 158$ ($F(158) = 20$). Erdős and Freud (1991) constructed $A = B \cup (N - B)$ from a Sidon set $B \subseteq \{1, \dots, \lfloor N/3 \rfloor\}$, yielding asymptotically $(2/\sqrt{3} + o(1))\sqrt{N}$ and finitely $2 g(\lfloor N/3 \rfloor)$ where $g(M)$ is the maximum Sidon subset of $\{1, \dots, M\}$ (from optimal Golomb ruler lengths in OEIS [A003022](https://oeis.org/A003022): $g(66) = 10$, $g(100) = 12$, $g(166) = 15$, $g(333) = 20$).
- **Calibration:** Our solver (`solvers/solve_864.cpp`) found a 20-element valid set for $N = 158$ in 3.34 s, matching the OEIS value $F(158) = 20$ (the search heuristic establishes $F(158) \ge 20$ and does not prove optimality).

| $N$ | $\frac{2}{\sqrt{3}}\sqrt{N}$ (Asymptotic Leading Term) | Exact Erdős-Freud $2 g(\lfloor N/3 \rfloor)$ | **Verified Witness $\lvert A \rvert$ ($F(N) \ge \lvert A \rvert$)** | Gain vs. $2 g(\lfloor N/3 \rfloor)$ | Unique Exception Sum (Mult.) | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---|---|---|
| **200** | 16.33 | 20 | **22** | **+2** | 201 (x11) | `witnesses/e864_n200_s22.txt` | `5c52926bbb4f8fb7` |
| **300** | 20.00 | 24 | **25** | **+1** | 300 (x13) | `witnesses/e864_n300_s25.txt` | `fd8028282ee833ca` |
| **500** | 25.82 | 30 | **31** | **+1** | 498 (x16) | `witnesses/e864_n500_s31.txt` | `dd781bfd1b667abc` |
| **1,000** | 36.51 | 40 | **42** | **+2** | 1013 (x21) | `witnesses/e864_n1000_s42.txt` | `638b584745ff4b44` |

---

## 3. Erdős #357: Strictly Increasing Sequences with Distinct Consecutive-Segment Sums

- **Problem:** [Erdős Problem #357](https://www.erdosproblems.com/357) (Open; OEIS [A364132](https://oeis.org/A364132), accessed 2026-12-27)
- **Definition:** Let $f(N)$ be the maximum $k$ such that there exists a strictly increasing sequence $1 \le a_1 < a_2 < \dots < a_k \le N$ for which all $\binom{k+1}{2} = k(k+1)/2$ consecutive-segment sums $\sum_{u \le i \le v} a_i$ ($1 \le u \le v \le k$) are pairwise distinct. Equivalently, let $a(k) = \min \{N : f(N) \ge k\}$ (OEIS A364132).
- **Prior-art baseline:** OEIS A364132 (accessed 2026-12-27) tabulates exact values through $k = 29$ ($a(29) = 79$), which implies $f(N) \ge 29$ for every $N \ge 79$ by monotonicity. The general asymptotic lower bound noted on Erdős #357 (via Erdős #874) is $f(N) \ge (2 + o(1))\sqrt{N}$.
- **Method and scope:** Conflict-focused tabu and simulated annealing (`solvers/solve_357_v2.cpp`) targeting colliding segment sums directly. The values of $N$ below are constructive upper bounds on $a(k)$ (equivalently lower bounds $f(N) \ge k$) and are not claimed to be minimal. No calibration run matching the exact OEIS endpoint $a(29) = 79$ is reported for #357.

| Length ($k$) | Distinct Segment Sums $\binom{k+1}{2}$ | **Verified Max Element $N$ ($a(k) \le N$, $f(N) \ge k$)** | OEIS Monotonicity ($f(N) \ge 29$) | $2\sqrt{N}$ (Asymptotic Leading Term, Not a Finite Bound) | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---|---|
| **30** | 465 | **89** | $\ge 29$ (+1) | 18.87 | `witnesses/e357_k30_n89.txt` | `054fe0e8295e0b42` |
| **32** | 528 | **100** | $\ge 29$ (+3) | 20.00 | `witnesses/e357_k32_n100.txt` | `e81e43c23e5db33f` |
| **35** | 630 | **119** | $\ge 29$ (+6) | 21.82 | `witnesses/e357_k35_n119.txt` | `ee1c4d6c236aea2e` |
| **40** | 820 | **166** | $\ge 29$ (+11) | 25.77 | `witnesses/e357_k40_n166.txt` | `0086069674fda028` |
| **45** | 1,035 | **224** | $\ge 29$ (+16) | 29.93 | `witnesses/e357_k45_n224.txt` | `194451db541b82f5` |

---

## Independent Dual Verification

Two standalone, independently written, zero-shared-code Python 3.10+ verifiers (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`) independently check every witness file from disk, enforce exact byte lengths and SHA-256 digests against `manifest.json`, enforce the exact 13-witness catalog, and run adversarial negative controls:

- **`verify_a.py`:** Exhaustively iterates over all $(a, d)$ 4-APs for #160, counts all unordered pairwise sums $a_i + a_j$ ($i \le j$) in a dictionary for #864, and enumerates all $k(k+1)/2$ consecutive slices for #357. Runs 30 negative controls and 6 positive controls.
- **`verify_b.py`:** Partitions #160 into color classes and verifies every 1-color and 2-color union is 4-AP-free; allocates a dense integer frequency array `freq[0..2N]` for #864; verifies strict convexity of prefix sums $P_0, \dots, P_k$ and strict monotonicity of sorted pairwise prefix differences $P_v - P_u$ for #357. Runs 27 negative controls and 6 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w2/`:

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 13 witnesses and all 57 adversarial negative controls (30 in `verify_a.py`, 27 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`), independently written Python verifiers (`verify_a.py`, `verify_b.py`), and this report were developed with Claude Opus 5.6 under human direction. All 13 finite witness properties, file sizes, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS cutoffs, and secondary computational summaries are cited from external sources and are not checked by these scripts.
