# Open Erdős Problems Wave 11: Explicit Machine-Verified Finite Witnesses for #142, #272, and #555

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25706699.svg)](https://doi.org/10.5281/zenodo.25706699)

**Zenodo Archive:** [10.5281/zenodo.25706699](https://doi.org/10.5281/zenodo.25706699) (Concept DOI: [10.5281/zenodo.25706698](https://doi.org/10.5281/zenodo.25706698))

This packet contains 15 explicit, machine-verified finite combinatorial witnesses across three Erdős problems listed with `status.state == "open"`, `informal_status.state == "open"`, and zero forum proof claims in `teorth/erdosproblems` ([Erdős #142](https://www.erdosproblems.com/142), [Erdős #272](https://www.erdosproblems.com/272), and [Erdős #555](https://www.erdosproblems.com/555)), together with the C++17 search programs (`solvers/`), a SHA-256 manifest (`manifest.json`), and two standalone pure-integer Python verifiers (`verify_a.py` and `verify_b.py`) with no shared project modules.

**Scope and literature-status note:** All three Erdős problems have `status.state == "open"`, `informal_status.state == "open"`, and `0` recorded forum proof claims in `teorth/erdosproblems` (`data/problems.yaml`, accessed 2026-12-28). Each witness establishes an explicit finite constructive lower bound ($r_3(N) \ge k$ for 3-term arithmetic-progression-free subsets of $\{1, \dots, N\}$ in #142; $f(N) \ge t$ for set families in $\{1, \dots, N\}$ whose pairwise intersections are non-empty arithmetic progressions in #272; $R_k(C_4) \ge M + 1$ for $k$-color 4-cycle Ramsey numbers in #555) via exact integer verification. None of the 15 witnesses are claimed to break published records or to resolve the underlying open asymptotic or exact problems. All reported margins are strictly relative to the explicit deterministic baselines tabulated below; matching published finite constructions exist outside these baselines:
- For **#142**, all five witnesses (`48, 56, 63, 67, 74` at $N = 250, 300, 350, 400, 450$) tie the published lower-bound sizes in Jarosław Wróblewski's online record table (circa 2008; exact values in OEIS A003002 currently stop at $N = 211$ with $r_3(211) = 43$, extending Dybizbański 2012). They strictly beat the Stanley, implemented Behrend sphere, and OEIS-lifted greedy baselines across all five targets, while tying (not improving upon) Wróblewski's published sizes.
- For **#272**, all five witnesses (`124, 141, 158, 176, 195` at $N = 16, 17, 18, 19, 20$) realize Szabó's (1999) explicit construction of size $\binom{N}{2} + 1 + \lfloor (N - 1)/4 \rfloor$. Two recent preprints address optimality: Yang (arXiv:2607.23004, Theorem 1.4, partly computer-assisted) proves that this formula is optimal among families sharing a common element and conjectures optimality overall; subsequently, Devin O'Keefe posted a December 14, 2026 preprint ([10.5281/zenodo.25211062](https://doi.org/10.5281/zenodo.25211062), highlighted on the Erdős Problem #272 page even though `data/problems.yaml` remains `open` with a `0` forum proof-claims counter) claiming the unrestricted exact formula $f(N) = 1 + \binom{N}{2} + \lfloor (N - 1)/4 \rfloor$. Neither preprint has been independently checked or endorsed here. Our witnesses strictly beat the interval and $\binom{N}{2} + 1$ baselines on all five targets, and strictly beat the greedy lift of the $N = 15$ witness on $N = 17, 18, 19, 20$ while tying it at $N = 16$ (`124` vs `124`, because $\lfloor (15 - 1)/4 \rfloor = \lfloor (16 - 1)/4 \rfloor = 3$).
- For **#555**, our five witnesses (`M = 26, 36, 50, 65, 82` for $k = 5, 6, 7, 8, 9$, proving $R_k(C_4) \ge 27, 37, 51, 66, 83$) strictly beat all three deterministic baselines (lexicographic greedy, optimal $C_4$-free circulant, and the Chung-Graham prime-power bound $q^2 + q + 1$ for $q \le k - 1$) across all five targets, and tie the best known public lower bounds for every $k$:
  - $k = 5, 7, 8, 9$: algebraic constructions over $\mathbb{F}_k$ matching the $R_k(C_4) \ge k^2 + 2$ ($M = k^2 + 1$) prime-power lower bound (proved for odd prime powers $k = 5, 7, 9$ by Lazebnik and Woldar, 2000, and extended to all prime powers including even $k = 8$ by Ling, 2001, and Lazebnik and Mubayi, 2002), inside the published ranges in Radziszowski's Dynamic Survey (*Small Ramsey Numbers*, revision 18, April 2026): $27 \le R_5(C_4) \le 29$, $51 \le R_7(C_4) \le 57$, $66 \le R_8(C_4) \le 71$, $83 \le R_9(C_4) \le 91$.
  - $k = 6$: our $M = 36$ coloring ($R_6(C_4) \ge 37$) uses the same $\mathbb{Z}_{36}$ Sidon-sum partition idea posted by Daniel Kirtchakov on Zenodo on 9 December 2026 ([10.5281/zenodo.24992468](https://doi.org/10.5281/zenodo.24992468)), which already established $37 \le R_6(C_4) \le 38$ (improving on the earlier $34 \le R_6(C_4) \le 38$ survey entry). Our search found a non-isomorphic 6-color Sidon partition independently of the posted partition file (verified by comparing the multiset of 4-cycle counts in the 15 unions of two color classes: `1,582..1,822` vs `1,543..1,813`); credit for the $R_6(C_4) \ge 37$ bound belongs to Kirtchakov.

---

## 1. Erdős #142: 3-AP-Free Subsets of $\{1, \dots, N\}$ ($r_3(N)$)

- **Problem:** [Erdős Problem #142](https://www.erdosproblems.com/142) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-28; OEIS [A003002](https://oeis.org/A003002), accessed 2026-12-28)
- **Definition:** Let $r_3(N)$ be the maximum cardinality $|S|$ of a subset $S \subseteq \{1, 2, \dots, N\}$ containing no non-trivial 3-term arithmetic progression, meaning no $a < b < c$ in $S$ satisfy $a + c = 2b$. Exhibiting an explicit 3-AP-free subset $S \subseteq \{1, \dots, N\}$ constructively proves $r_3(N) \ge |S|$.
- **Selected baselines:** OEIS A003002 (`b003002.txt`, accessed 2026-12-28) tabulates exact values through $N = 211$ ($r_3(208) = 42$, $r_3(209) = r_3(210) = r_3(211) = 43$). At $N = 250, 300, 350, 400, 450$, we compare the achieved size $k = |S|$ against three deterministic baselines:
  1. **Stanley / lexicographic greedy 3-AP-free sequence in $\{1, \dots, N\}$** (1-indexed integers whose $(x - 1)$ base-3 expansion uses only digits $\{0, 1\}$): yields `36, 48, 56, 64, 64`.
  2. **Implemented Behrend-style sphere baseline in $\{1, \dots, N\}$** (bounded-dimension, origin-centered squared-norm sphere search implemented in `solvers/solve_142.cpp`, not claimed optimal over all Behrend parameterizations): yields `15, 17, 20, 20, 20`.
  3. **OEIS-lifted greedy extension from the $N = 211, k = 43$ calibration witness:** yields `43, 44, 46, 46, 55`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_142.cpp` at $N = 211$ produced a valid 3-AP-free subset of size $k = 43$, matching the exact OEIS endpoint $r_3(211) = 43$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Target $N$ | Stanley Greedy | Implemented Behrend Sphere | OEIS-Lifted ($N = 211$) | **Verified Size $k$ ($r_3(N) \ge k$)** | Gain vs. Best Baseline | Wróblewski Table | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| **250** | 36 | 15 | 43 | **48** | **+5** | 48 | `witnesses/e142_n250_k48.txt` | `79f5b78ed8fcf7f0` |
| **300** | 48 | 17 | 44 | **56** | **+8** | 56 | `witnesses/e142_n300_k56.txt` | `9e8c5fcfe859e9a6` |
| **350** | 56 | 20 | 46 | **63** | **+7** | 63 | `witnesses/e142_n350_k63.txt` | `235d8baa1cbfcac6` |
| **400** | 64 | 20 | 46 | **67** | **+3** | 67 | `witnesses/e142_n400_k67.txt` | `a7976aebbda662d5` |
| **450** | 64 | 20 | 55 | **74** | **+10** | 74 | `witnesses/e142_n450_k74.txt` | `fac47e052317de0f` |

---

## 2. Erdős #272: Set Families with Arithmetic-Progression Pairwise Intersections

- **Problem:** [Erdős Problem #272](https://www.erdosproblems.com/272) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-28; note O'Keefe's December 14, 2026 preprint claim cited above; OEIS [A401861](https://oeis.org/A401861), accessed 2026-12-28)
- **Definition:** For $N \ge 1$, let $f(N)$ be the maximum size $t$ of a family of distinct subsets $A_1, \dots, A_t \subseteq \{1, 2, \dots, N\}$ such that for every $i \ne j$, the intersection $A_i \cap A_j$ is a non-empty arithmetic progression (where 1-element and 2-element sets count as arithmetic progressions, matching the OEIS A401861 convention). Exhibiting such a family constructively proves $f(N) \ge t$.
- **Selected baselines:** OEIS A401861 (accessed 2026-12-28) tabulates exact values through $N = 15$ ($f(15) = 109$). At $N = 16, 17, 18, 19, 20$, we compare the achieved family size $t$ against three deterministic baselines:
  1. **All intervals $[a, b] \subseteq \{1, \dots, N\}$ containing $m = \lfloor (N + 1)/2 \rfloor$** (size $m(N - m + 1)$): yields `72, 81, 90, 100, 110`.
  2. **All subsets of size $\le 3$ containing a fixed element** (size $\binom{N}{2} + 1$): yields `121, 137, 154, 172, 191`.
  3. **OEIS-lifted greedy extension from the $N = 15, t = 109$ calibration witness:** yields `124, 140, 157, 175, 194`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_272.cpp` at $N = 15$ reached $t = 109$ both by blind search from an empty family and by Szabó's (1999) construction, matching the exact OEIS endpoint $f(15) = 109$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`). All five witnesses attain Szabó's formula $t = \binom{N}{2} + 1 + \lfloor (N - 1)/4 \rfloor$.

| Target $N$ | Intervals Baseline | $\binom{N}{2} + 1$ Baseline | OEIS-Lifted ($N = 15$) | **Verified Size $t$ ($f(N) \ge t$)** | Gain vs. $\binom{N}{2} + 1$ / Lifted | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---:|---|---|
| **16** | 72 | 121 | 124 | **124** | **+3** vs. $\binom{N}{2} + 1$ (0 vs. Lifted) | `witnesses/e272_n16_t124.txt` | `23f714e954b5d540` |
| **17** | 81 | 137 | 140 | **141** | **+4** vs. $\binom{N}{2} + 1$ (+1 vs. Lifted) | `witnesses/e272_n17_t141.txt` | `98e8cf8c4655a98c` |
| **18** | 90 | 154 | 157 | **158** | **+4** vs. $\binom{N}{2} + 1$ (+1 vs. Lifted) | `witnesses/e272_n18_t158.txt` | `08fa724cd9ae2ab9` |
| **19** | 100 | 172 | 175 | **176** | **+4** vs. $\binom{N}{2} + 1$ (+1 vs. Lifted) | `witnesses/e272_n19_t176.txt` | `3caceb2061414682` |
| **20** | 110 | 191 | 194 | **195** | **+4** vs. $\binom{N}{2} + 1$ (+1 vs. Lifted) | `witnesses/e272_n20_t195.txt` | `cd36757b36f492ce` |

---

## 3. Erdős #555: Multicolor Cycle Ramsey Numbers $R_k(C_4)$

- **Problem:** [Erdős Problem #555](https://www.erdosproblems.com/555) (`status.state == "open"`, `informal_status.state == "open"`, 0 forum proof claims in `teorth/erdosproblems` as of 2026-12-28)
- **Definition:** Let $R_k(C_4)$ be the least integer $m$ such that every $k$-edge-coloring of the complete graph $K_m$ contains a monochromatic 4-cycle $C_4$. Exhibiting an explicit $k$-edge-coloring of $K_M$ in which every color class is $C_4$-free (equivalently, every pair of distinct vertices has at most 1 common neighbor in each color class) constructively proves $R_k(C_4) \ge M + 1$.
- **Selected baselines:** The exact value $R_4(C_4) = 18$ ($M = 17$) is the largest completely resolved multicolor case (Radziszowski, *Small Ramsey Numbers*, rev. 18). At $k = 5, 6, 7, 8, 9$, we compare the achieved vertex count $M$ against three deterministic baselines:
  1. **Lexicographic greedy $k$-coloring of $K_M$ avoiding monochromatic $C_4$:** yields `9, 11, 14, 16, 17`.
  2. **Optimal $C_4$-free $k$-color circulant on $\mathbb{Z}_M$** (every $C_4$-free circulant color class has degree at most 2, so $M \le 2k + 1$): yields `11, 13, 15, 17, 19`.
  3. **Chung-Graham (1975) prime-power baseline $M = q^2 + q + 1$ for the largest prime power $q \le k - 1$** ($q = 4, 5, 5, 7, 8$): yields `21, 31, 31, 57, 73`.
- **Calibration (external context, outside `manifest.json`):** Running `solvers/solve_555.cpp` at $k = 4$ produced a valid 4-edge-coloring of $K_{17}$ with zero monochromatic $C_4$, matching the exact published endpoint $R_4(C_4) = 18$ (not included in `manifest.json` or checked by `verify_a.py`/`verify_b.py`).

| Colors $k$ | Greedy $M$ | Opt. Circulant $M$ | Chung-Graham $q^2 + q + 1$ | **Verified $M$ ($E$ edges)** | Constructive Lower Bound | Gain vs. Best Baseline | Best Known Range | Witness File | SHA-256 (prefix) |
|---:|---:|---:|---:|---:|---|---:|---|---|---|
| **5** | 9 | 11 | 21 | **26** (325) | **$R_5(C_4) \ge 27$** | **+5** | $27 \le R_5 \le 29$ | `witnesses/e555_k5_v26.txt` | `14bcab7c9f5abb24` |
| **6** | 11 | 13 | 31 | **36** (630) | **$R_6(C_4) \ge 37$** | **+5** | $37 \le R_6 \le 38$ | `witnesses/e555_k6_v36.txt` | `8fdecd4925457184` |
| **7** | 14 | 15 | 31 | **50** (1,225) | **$R_7(C_4) \ge 51$** | **+19** | $51 \le R_7 \le 57$ | `witnesses/e555_k7_v50.txt` | `d6c747acccc13304` |
| **8** | 16 | 17 | 57 | **65** (2,080) | **$R_8(C_4) \ge 66$** | **+8** | $66 \le R_8 \le 71$ | `witnesses/e555_k8_v65.txt` | `6d18e82850225b8b` |
| **9** | 17 | 19 | 73 | **82** (3,321) | **$R_9(C_4) \ge 83$** | **+9** | $83 \le R_9 \le 91$ | `witnesses/e555_k9_v82.txt` | `ce8a2466b5bae8da` |

---

## Independent Dual Verification

Two standalone Python 3.10+ verifiers with no shared project modules (standard library only, pure integer arithmetic, `ast.Assert == 0`, zero floating-point constants or divisions, safe under `python3 -O`) independently verify every witness file from raw disk bytes, enforce exact byte lengths and SHA-256 digests against `manifest.json`, reject duplicate JSON keys and all JSON backslash escapes, reject symlinks (manifest, intermediate directory components relative to the manifest directory, and witness files), directories, FIFOs, devices, absolute paths, backslashes, null bytes, and `.`/`..` traversal in manifest witness paths, enforce canonical integer formatting, size boundaries, oversized-integer rejection, and the exact pinned 15-witness filename and parameter catalog, and execute built-in adversarial negative and positive control suites (note: filesystem checks are non-atomic against concurrent directory replacement and do not inspect ancestor symlinks above the manifest parent directory):

- **`verify_a.py` (Method A):** Uses `set[int]` pairwise 3-AP lookup (`2 * S[j] - S[i] not in S_set`) for #142; sorted list intersection checking non-empty constant-difference progressions for #272; and direct disjoint-edge-pair 4-cycle detection (enumerating every vertex-disjoint pair of edges `(a, b)` and `(p, q)` in each color class and checking the two closing edge pairs in a 0/1 adjacency table, with no common-neighbor intersection step) for #555. Pins filenames, parameters, byte lengths, and SHA-256 digests (64 KiB manifest and witness ceilings; strict unescaped ASCII JSON rejecting all backslash escapes and duplicate keys). Runs 2,486 distinct negative controls and 113 distinct positive controls in ~2.1 s under `python3 -O`, with control suites independent of manifest formatting.
- **`verify_b.py` (Method B):** Uses pure integer bitmask shifts (`(((M_S >> b) & (M_R >> (N - b))) >> 1) == 0`) for #142; integer subset bitmasks with closed-form geometric-series bitmask verification (`inter == (((1 << (c * d)) - 1) // ((1 << d) - 1)) << p0`) for #272; and per-color integer bitmask adjacency rows (`(adj[c][u] & adj[c][v]).bit_count() <= 1`) plus coverage bitmasks for #555. Anchors both manifest and witness reads to a single OS-resolved parent directory descriptor (`O_NOFOLLOW`, normalizing redundant separators and trailing `/.` so symlinked immediate parents are rejected consistently), pins filenames and parameters in order while checking manifest-declared byte lengths and SHA-256 digests against disk (256 KiB manifest ceiling, 1 MiB witness ceiling; strict unescaped ASCII JSON rejecting escapes, tabs, and CRLF). Runs 7,987 distinct negative controls and 1,829 distinct positive controls in ~2.7 s under `python3 -O`, with structural control mutations independent of manifest formatting.

### Reproduce Verification

Run from inside `erdos_1228_w11/` on a POSIX system with Python 3.10+ and a writable temporary directory (required for the built-in filesystem-tampering controls):

```bash
python3 -O verify_a.py manifest.json
python3 -O verify_b.py manifest.json
```

All 15 witnesses, all 10,473 adversarial negative controls (2,486 in `verify_a.py`, 7,987 in `verify_b.py`), and all 1,942 positive controls (113 in `verify_a.py`, 1,829 in `verify_b.py`) pass cleanly under standard macOS/Linux temporary-directory paths (if `TMPDIR` is so long that POSIX `AF_UNIX` socket binding cannot create a test socket path, the optional socket-file negative controls are skipped and reported in the verifier summary).

---

## AI Tooling Disclosure

The C++17 search programs (`solvers/`) and the two standalone Python verifiers (`verify_a.py` and `verify_b.py`) were developed with AI assistance (Claude Opus 5.6 and Claude Fable 5.2 under human direction, with the two verifiers generated in separate sessions for algorithmic and implementation diversity rather than independent human authorship), and the release packet underwent cross-lab adversarial refereeing with GPT-6.3 Astra (`codex exec`). All 15 finite witness properties, file sizes, pinned parameters, and SHA-256 hashes are deterministically verified by `verify_a.py` and `verify_b.py`. Literature baselines, OEIS endpoints, calibration runs, and external provenance statements are provided for context and are not checked by these scripts.
