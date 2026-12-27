# Open Erdős Problems Wave 3: Explicit Machine-Verified Finite Witnesses for #773, #425, and #176

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25699701.svg)](https://doi.org/10.5281/zenodo.25699701)

**Zenodo Archive:** [10.5281/zenodo.25699701](https://doi.org/10.5281/zenodo.25699701) (Concept DOI: [10.5281/zenodo.25699700](https://doi.org/10.5281/zenodo.25699700))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three open Erdős problems ([Erdős #773](https://www.erdosproblems.com/773), [Erdős #425](https://www.erdosproblems.com/425), and [Erdős #176](https://www.erdosproblems.com/176)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two separate, zero-shared-code pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) implementing distinct algorithms.

**Scope note:** All three asymptotic Erdős problems remain open. Each witness establishes a finite constructive lower bound via exact integer verification; none of the witnesses are claimed to be extremal or optimal. Comparisons against OEIS cutoffs and elementary extensions are provided for context; stronger published or unpublished finite constructions may exist outside the cited sources.

---

## 1. Erdős #773: Largest Sidon Subset of the First $N$ Positive Perfect Squares

- **Problem:** [Erdős Problem #773](https://www.erdosproblems.com/773) (Open; OEIS [A390813](https://oeis.org/A390813), accessed 2026-12-27)
- **Definition:** Let $a(N)$ be the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ such that $\{x^2 : x \in A\}$ is an additive Sidon set, meaning all $\binom{|A|+1}{2}$ pairwise sums $x^2 + y^2$ ($x, y \in A$, $x \le y$) are pairwise distinct.
- **Prior-art baseline:** OEIS A390813 (accessed 2026-12-27) tabulates exact values through $N = 68$ ($a(68) = 32$), which implies $a(N) \ge 32$ for all $N \ge 68$ by monotonicity. Asymptotically, Erdős asked whether $a(N) = N^{1 - o(1)}$; Alon and Erdős (1985) proved $a(N) \ge N^{2/3 - o(1)}$, improved to $a(N) \gg N^{2/3}$ by Lefmann and Thiele (1995) (asymptotic order, not a sharp finite constant).
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded conflict-focused local search solver (`solvers/solve_773.cpp`) found a 32-element valid set for $N = 68$, matching the OEIS endpoint $a(68) = 32$ (the heuristic establishes $a(68) \ge 32$ and does not prove optimality; this calibration set is not included in `manifest.json`).

| $N$ | OEIS Monotonicity ($a(N) \ge 32$) | $N^{2/3}$ (Scale Reference, Not a Finite Bound) | **Verified Witness $\lvert A \rvert$ ($a(N) \ge \lvert A \rvert$)** | Gain vs. OEIS Monotonicity | Distinct Square Sums $\binom{\lvert A \rvert + 1}{2}$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **100** | $\ge 32$ | 21.54 | **42** | **+10** | 903 | `witnesses/e773_n100_k42.txt` | `a94ab2eaf901800e` |
| **150** | $\ge 32$ | 28.23 | **56** | **+24** | 1,596 | `witnesses/e773_n150_k56.txt` | `5ef1097d3207f2b0` |
| **200** | $\ge 32$ | 34.20 | **68** | **+36** | 2,346 | `witnesses/e773_n200_k68.txt` | `d8eee4ecdd2ff60c` |
| **300** | $\ge 32$ | 44.81 | **90** | **+58** | 4,095 | `witnesses/e773_n300_k90.txt` | `21915643e3c011e6` |
| **500** | $\ge 32$ | 63.00 | **126** | **+94** | 8,001 | `witnesses/e773_n500_k126.txt` | `242348fbd2614959` |

---

## 2. Erdős #425: Largest Multiplicative Sidon Subset of $\{1, \dots, N\}$

- **Problem:** [Erdős Problem #425](https://www.erdosproblems.com/425) (Open; OEIS [A400464](https://oeis.org/A400464), accessed 2026-12-27)
- **Definition:** Let $F(N)$ be the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ such that all $\binom{|A|}{2}$ products $ab$ of two distinct elements $a, b \in A$ ($a < b$) are pairwise distinct.
- **Prior-art baseline:** OEIS A400464 (accessed 2026-12-27) tabulates exact values through $N = 64$ ($F(64) = 31$, with $\pi(64) = 18$). Starting from a valid subset of $\{1, \dots, 64\}$ and adjoining the primes $p \in (64, N]$ one at a time in increasing order cannot create a product collision: at each step the new prime $p$ divides no element already present, so every newly formed product $p \cdot x$ is divisible by $p$ whereas all earlier products are not, and $p \cdot x$ uniquely determines $x$. Thus the OEIS endpoint implies the finite prime-extension lower bound $F(N) \ge F(64) + (\pi(N) - \pi(64)) = 31 + (\pi(N) - 18)$ for all $N \ge 64$.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded conflict-focused local search solver (`solvers/solve_425.cpp`) found a 31-element valid set for $N = 64$, matching the OEIS endpoint $F(64) = 31$ (this calibration set is not included in `manifest.json`).

| $N$ | $\pi(N)$ | Prime-Extension from $F(64)=31$: $31 + (\pi(N) - 18)$ | **Verified Witness $\lvert A \rvert$ ($F(N) \ge \lvert A \rvert$)** | Gain vs. Prime-Extension | Distinct Products $\binom{\lvert A \rvert}{2}$ | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **100** | 25 | 38 | **44** | **+6** | 946 | `witnesses/e425_n100_k44.txt` | `af45c19de01c3134` |
| **150** | 35 | 48 | **61** | **+13** | 1,830 | `witnesses/e425_n150_k61.txt` | `8710679519813efe` |
| **200** | 46 | 59 | **78** | **+19** | 3,003 | `witnesses/e425_n200_k78.txt` | `fa40af2edc5210af` |
| **300** | 62 | 75 | **106** | **+31** | 5,565 | `witnesses/e425_n300_k106.txt` | `8b74226283e54833` |
| **500** | 95 | 108 | **158** | **+50** | 12,403 | `witnesses/e425_n500_k158.txt` | `14e03c66bdafb27f` |

---

## 3. Erdős #176: Discrepancy Threshold $N(k, 2)$ for Odd $k$-Term Arithmetic Progressions

- **Problem:** [Erdős Problem #176](https://www.erdosproblems.com/176) (Open; OEIS [A398541](https://oeis.org/A398541), accessed 2026-12-27)
- **Definition:** Let $N(k, 2)$ be the least positive integer $M$ such that every coloring $f : \{1, \dots, M\} \to \{-1, +1\}$ contains a $k$-term arithmetic progression $P = (a, a+d, \dots, a+(k-1)d)$ ($d \ge 1$) with $\left\lvert \sum_{x \in P} f(x) \right\rvert \ge 2$. Equivalently, an explicit coloring of $\{1, \dots, N\}$ in which every $k$-term AP has $\left\lvert \sum_{x \in P} f(x) \right\rvert \le 1$ proves $N(k, 2) \ge N + 1$.
- **Prior-art baseline:** For even $k = 2^t m$ ($m$ odd, $t \ge 1$), every $k$-term AP has an even signed sum, so $|\sum| \ge 1 \iff |\sum| \ge 2$ and $N(k, 2) = N(k, 1)$; Spencer (1973, *Canad. Math. Bull.* 16, p. 464) established the exact parity formula $N(2^t m, 2) = 2^t (2^t m - 1) + 1$. For odd $k$, OEIS A398541 (accessed 2026-12-27; M. J. Goss, Jr. 2026 and T. A. Lystad 2026) tabulates exact values through $k = 17$ ($N(15, 2) = 225$, $N(17, 2) = 274$). Elementary periodic baselines for odd $k$ are:
  - For prime $p$, any strictly period-$p$ coloring with period sum $\pm 1$ is valid on $\{1, \dots, p(p-1)\}$, giving $N(p, 2) \ge p(p-1) + 1 = p^2 - p + 1$ (since $d = p$ first fits at $N = p^2 - p + 1$).
  - For any odd $k$, letting $2^t$ be the exact power of 2 dividing $k - 1$ ($t \ge 1$), the antiperiodic coloring of period $2^t$ with $f(x + 2^{t-1}) = -f(x)$ makes every $(k-1)$-term AP with $d < 2^t$ sum to $0$, so every $k$-term AP with $d < 2^t$ sums to $\pm 1$; the first bad step $d = 2^t$ fits at $N = 2^t(k-1) + 1$, giving $N(k, 2) \ge 2^t(k-1) + 1$ (specifically $\ge 81$ for $k = 21$ with $2^t = 4$, and $\ge 193$ for $k = 25$ with $2^t = 8$).
  Our witnesses for primes $k = 19, 23, 29$ break strict periodicity to reach $N = p^2 - p + 1$, establishing $N(p, 2) \ge p^2 - p + 2$, and we also report explicit lower bounds for the odd composites $k = 21$ and $k = 25$, which lie beyond the OEIS table and improve the elementary antiperiodic baselines 81 and 193 by +64 and +26 respectively.
- **Calibration (outside the 15-witness verified manifest):** Our multi-threaded WalkSAT/PAWS-style local search solver (`solvers/solve_176.cpp`) reproduced valid colorings at $k = 15, N = 224$ ($N(15, 2) \ge 225$) and $k = 17, N = 273$ ($N(17, 2) \ge 274$), matching the OEIS exact endpoints (the heuristic establishes lower bounds and does not prove UNSAT at $N + 1$; these calibration colorings are not included in `manifest.json`).

| AP Length ($k$, odd) | Elementary Periodic/Antiperiodic Baseline | **Verified Coloring Length $N$** | **Implied Bound $N(k, 2) \ge N + 1$** | Gain vs. Elementary Baseline | Total $k$-APs Checked | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **19** (prime) | 343 ($19 \cdot 18 + 1$) | **343** | **$\ge 344$** | **+1** | 3,097 | `witnesses/e176_k19_n343.txt` | `674d3805317c4130` |
| **21** (composite) | 81 ($4 \cdot 20 + 1$) | **144** | **$\ge 145$** | **+64** | 448 | `witnesses/e176_k21_n144.txt` | `a6d5add6da53e78b` |
| **23** (prime) | 507 ($23 \cdot 22 + 1$) | **507** | **$\ge 508$** | **+1** | 5,589 | `witnesses/e176_k23_n507.txt` | `5ac82561e4b2f3ac` |
| **25** (composite) | 193 ($8 \cdot 24 + 1$) | **218** | **$\ge 219$** | **+26** | 882 | `witnesses/e176_k25_n218.txt` | `882fd225c4ed4eda` |
| **29** (prime) | 813 ($29 \cdot 28 + 1$) | **813** | **$\ge 814$** | **+1** | 11,397 | `witnesses/e176_k29_n813.txt` | `6c4d219982be66b9` |

---

## Independent Dual Verification

Two standalone, separate, zero-shared-code Python 3.10+ verifiers implementing distinct algorithms (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`; both generated with Claude Opus 5.6 in separate sessions so independence is algorithmic and implementation-level rather than separate authorship) independently check every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, enforce the exact 15-witness catalog, and run built-in adversarial negative and positive control suites:

- **`verify_a.py` (Method A):** Enumerates all $\binom{|A|+1}{2}$ unordered square sums $a_i^2 + a_j^2$ ($i \le j$) in a hash dictionary for #773, all $\binom{|A|}{2}$ strict pairwise products $a_i a_j$ ($i < j$) in a hash dictionary for #425, and exhaustively iterates over all $(a, d)$ $k$-term APs for #176. Runs 40 negative controls and 3 positive controls.
- **`verify_b.py` (Method B):** Sorts all positive pairwise square differences $a_j^2 - a_i^2$ ($i < j$) and all square sums $a_i^2 + a_j^2$ ($i \le j$) to check strict monotonicity without hash sets for #773; allocates a dense `bytearray(N*N + 1)` frequency table for #425; computes exact integer prefix sums along every stride-$d$ residue class and cross-checks total AP count against the closed-form sum $\sum_{d=1}^{\lfloor (N-1)/(k-1) \rfloor} (N - (k-1)d)$ for #176. Runs 46 negative controls and 3 positive controls.

### Reproduce Verification

Run from inside `erdos_1227_w3/`:

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses and all 86 adversarial negative controls (40 in `verify_a.py`, 46 in `verify_b.py`) pass cleanly.

---

## AI Tooling Disclosure

The C++17 search heuristics (`solvers/`), the two separate zero-shared-code Python verifiers (`verify_a.py`, `verify_b.py`), and this report were developed with Claude Opus 5.6 under human direction. All 15 finite witness properties, file sizes, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS cutoffs, and prior-art citations are drawn from external sources and are not checked by these scripts.
