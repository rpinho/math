# Erdős #86: Explicit Finite Lower Bounds for $C_4$-Free Subgraphs of $Q_{10}$, $Q_{11}$, $Q_{12}$, and $Q_{13}$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25698850.svg)](https://doi.org/10.5281/zenodo.25698850)

**Problem:** [Erdős Problem #86](https://www.erdosproblems.com/86) (Open; OEIS [A245762](https://oeis.org/A245762))  
**Zenodo Archive:** [10.5281/zenodo.25698850](https://doi.org/10.5281/zenodo.25698850) (Concept DOI: [10.5281/zenodo.25698849](https://doi.org/10.5281/zenodo.25698849))  
**Definition:** Let $Q_n$ be the $n$-dimensional hypercube graph on $2^n$ vertices and $n 2^{n-1}$ edges. Define $f(n) = \mathrm{ex}(Q_n, C_4)$ as the maximum number of edges in a subgraph of $Q_n$ containing no 4-cycle ($C_4$).  
**Scope:** This packet provides four explicit, machine-verified $C_4$-free subgraphs of $Q_{10}$, $Q_{11}$, $Q_{12}$, and $Q_{13}$ establishing finite constructive lower bounds above the general Brass-Harborth-Nienborg (1995) lower bound and above parity-doubling from prior dimensions. This comparison covers the cited published baselines; stronger published or unpublished constructions may exist, and the asymptotic conjecture of Erdős #86 remains open.

---

## Summary of Verified Witnesses

Let $L(n-1)$ denote the preceding lower bound ($L(9) = 1{,}532$ from Marinari, Parisi, and Ritort 1995, and our own verified witnesses for $n = 11, 12, 13$). Parity-doubling takes two copies of a $C_4$-free subgraph of $Q_{n-1}$ and adds matching edges across the $n$-th coordinate only at even-parity vertices ($2^{n-2}$ edges); because no two even-parity vertices are adjacent in $Q_{n-1}$, no crossing $C_4$ can form, yielding $f(n) \ge 2 L(n-1) + 2^{n-2}$.

| Dimension | Vertices ($2^n$) | Total $Q_n$ Edges | BHN (1995) General Bound $\lceil \frac{1}{2}(n + 0.9\sqrt{n})2^{n-1} \rceil$ | Parity-Doubling $2 L(n-1) + 2^{n-2}$ | **Verified $C_4$-Free Edges** | Gain vs. BHN (1995) | Spin-Glass Ceiling | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **$Q_{10}$** | 1,024 | 5,120 | 3,289 | 3,320 (from $L(9) = 1{,}532$) | **3,324** | **+35** | 3,328 | `witnesses/q10_e3324.txt` | `ad77c5082fa4f36b` |
| **$Q_{11}$** | 2,048 | 11,264 | 7,161 | 7,160 (from $L(10) = 3{,}324$) | **7,245** | **+84** | 7,296 | `witnesses/q11_e7245.txt` | `045b7ccb12c15a5f` |
| **$Q_{12}$** | 4,096 | 24,576 | 15,481 | 15,514 (from $L(11) = 7{,}245$) | **15,646** | **+165** | 15,701 | `witnesses/q12_e15646.txt` | `41c545846b297ae4` |
| **$Q_{13}$** | 8,192 | 53,248 | 33,270 | 33,340 (from $L(12) = 15{,}646$) | **33,598** | **+328** | 33,792 | `witnesses/q13_e33598.txt` | `0c470c951638ad52` |

### Prior-Art Context and Calibration

1. **Small dimensions:** Exact values $f(1\dots 7) = 1, 3, 9, 24, 56, 132, 304$ are cataloged in OEIS A245762 (Harborth and Nienborg). For $n = 8$, OEIS A245762 lists $a(8) \ge 680$, while the fully frustrated hypercube ground state of Marinari, Parisi, and Ritort (*J. Phys. A* 28, 327, 1995 / `cond-mat/9410089`, Section 3) achieves $f(8) \ge 682$ (saturating the spin-glass ceiling 682) and $f(9) \ge 1{,}532$.
2. **Energy normalization note:** In our edge-sum convention $E = \sum_{\{x,y\} \in E(Q_n)} \sigma_{xy} s_x s_y$, a subgraph with $m$ satisfied edges out of $M = n 2^{n-1}$ satisfies $m = (M + E)/2$, so $Q_9$ with $m = 1{,}532$ out of $M = 2{,}304$ has $E = 2(1{,}532) - 2{,}304 = 760$. Marinari, Parisi, and Ritort (`cond-mat/9410089`, p. 6) report $-380$ using the half-scaled Hamiltonian $H = -\frac{1}{2} E = -760/2 = -380$.
3. **Calibration controls:** Running our linear-cooling simulated annealing solver (`ffq.cpp`) reproduced $Q_7 = 304$, $Q_8 = 682$, and $Q_9 = 1{,}532$. Witness `q12_e15646.txt` was produced by `ffq.cpp`; witnesses `q10_e3324.txt`, `q11_e7245.txt`, and `q13_e33598.txt` were produced by `ffq2.cpp` (exponential cooling plus zero-temperature greedy quench). Both source files are included in this folder.
4. **Dimensions $n \ge 10$:** Brass, Harborth, and Nienborg (*J. Graph Theory* 19, 17-23, 1995) established the general lower bound $f(n) \ge \frac{1}{2}(n + 0.9\sqrt{n})2^{n-1}$ for all $n \ge 9$ (and $\frac{1}{2}(n + \sqrt{n})2^{n-1}$ for $n = 4^r$). Marinari, Parisi, and Ritort (`cond-mat/9410089`, p. 6) explicitly reported that for $D \ge 10$ their simulations did not converge to the ground state.

---

## Method

We assign edge signs $\sigma(x, x \oplus e_i) = (-1)^{\sum_{j < i} x_j}$ on $Q_n$ so that every 2-dimensional face (4-cycle) has sign product $-1$ (the fully frustrated hypercube Ising model). For any spin assignment $s : \{0, 1\}^n \to \{-1, +1\}$, keeping all edges satisfying $\sigma(x, y) s_x s_y = +1$ selects either 1 or 3 edges from every 2-face, guaranteeing a $C_4$-free subgraph of $Q_n$ by construction. Multi-threaded simulated annealing (`ffq.cpp` and `ffq2.cpp`) maximizes $E = \sum \sigma_{xy} s_x s_y$, yielding $m = (n 2^{n-1} + E)/2$ edges. A final greedy pass over all non-edges checks whether any edge can be added outside the spin-glass class without creating a $C_4$; for all four reported witnesses, this greedy pass added 0 edges (consistent with the exact 2-path counts predicted by $A^2 = n I$: 18,396; 44,290; 104,522; and 243,432).

Within the fully frustrated spin-glass class, the signed adjacency matrix satisfies $A^2 = n I$. Putting $l_x = s_x h_x$, we have $\frac{1}{2^n} \sum_x l_x^2 = n$ and $l_x \equiv n \pmod 2$. For any integer $a \ge 0$ with $a \equiv n \pmod 2$, the inequality $(l_x - a)(l_x - a - 2) \ge 0$ bounds the mean of $l_x$ by $(n + a(a+2))/(2a+2)$, giving the integer upper ceiling
$$\left\lfloor \min_{\substack{a \ge 0 \\ a \equiv n \pmod 2}} \frac{2^n}{4} \cdot \frac{n(2a+2) + n + a(a+2)}{2a+2} \right\rfloor$$
listed in the table above. This ceiling bounds only subgraphs in the fully frustrated spin-glass class, not general $C_4$-free subgraphs of $Q_n$. Our $Q_{10}$ witness (3,324) lies within 4 edges of the spin-glass ceiling (3,328). (Note also that averaging the BHN $n = 16$ bound over $Q_{13}$ subcubes gives $f(13) \ge 0.625 \times 53{,}248 = 33{,}280$, which is still strictly below both parity-doubling $33{,}340$ and our witness $33{,}598$.)

---

## Independent Dual Verification

Two standalone, zero-shared-code Python verifiers (standard library only, pure integer arithmetic, `ast.Assert == 0`, safe under `python3 -O`, Python >= 3.10) independently check every witness from raw disk files and run 14 adversarial negative controls each (12 graph-level + 2 manifest/hash-level):

- **`verify_a.py` (Face Enumeration):** Enforces exact dimension set $\{10, 11, 12, 13\}$, exact file byte lengths and SHA-256 digests, edge format, $0 \le u < v < 2^n$, Hamming distance 1 via power-of-two bit check, zero duplicates, and exhaustively inspects all $\binom{n}{2} 2^{n-2}$ 2-faces of $Q_n$.
- **`verify_b.py` (General-Graph Adjacency Codegree):** Independently enforces exact dimension set $\{10, 11, 12, 13\}$, exact file byte lengths and SHA-256 digests, builds explicit adjacency sets, verifies `popcount(u ^ v) == 1`, checks degree-sum invariants, and verifies for every 2-path $v - u - w$ that $N(v) \cap N(w) = \{u\}$, proving general-graph $C_4$-freeness without assuming hypercube face geometry.

### Reproduce Verification

Run from inside the `erdos_1227/` directory (witness paths in `manifest.json` are relative to this folder):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All four witnesses (`Q_10 = 3,324`, `Q_11 = 7,245`, `Q_12 = 15,646`, `Q_13 = 33,598`) and all 28 negative controls (14 per verifier) pass cleanly.

---

## AI Tooling Disclosure

The search heuristics, C++17 solvers, verification scripts, and documentation were developed with AI coding and research assistants (Claude Opus 5.6) under human direction. The edge counts, $Q_n$-subgraph validity, $C_4$-freeness, and file hashes of the four witnesses are deterministically verified by two standalone scripts (`verify_a.py` and `verify_b.py`). The comparison bounds, the spin-glass ceiling, and the literature claims are not checked by these scripts.
