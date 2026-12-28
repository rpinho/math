// solve_159.cpp -- Erdos Problem #159 / OEIS A403258
//
// Search for C_4-free simple graphs on N <= 64 vertices with independence
// number alpha(G) <= k-1.  Such a graph proves R(C_4, K_k) >= N+1.
//
// Build:  g++ -O3 -march=native -std=c++17 -o solve_159 solve_159.cpp
// Usage:  ./solve_159 <N> <target_alpha> <seconds> <seed> <out_file>
//         ./solve_159 --baselines <N>
//
// Search mode
//   Phase 1: simulated annealing over maximal C_4-free graphs.  Energy is
//            (alpha - target - 1) * A + log2(1 + #maximum independent sets),
//            with alpha and the count computed exactly (count capped).
//            A cheap tabu lower bound on alpha rejects most bad moves before
//            the exact solver runs, and the exact solver aborts as soon as it
//            exceeds the largest alpha the Metropolis test could accept.
//   Phase 2: once alpha <= target, the remaining time maximises the number of
//            edges subject to alpha <= target (exactly verified every step).
//   The output file is written only after an independent re-verification
//   (symmetry, C_4-freeness over all pairs, exact alpha).
//   Exit code 0: alpha <= target reached.  Exit code 2: not reached; the best
//   graph found is still written, with its true alpha on the first line.
//
// Output file: first line "N m alpha", then m lines "u v" (0-indexed, u < v,
// lexicographically sorted).
//
// Note on the circulant baseline: two generators a != +-b of a circulant
// always close the 4-cycle 0, a, a+b, b, so every C_4-free circulant on Z_N
// has degree <= 2 (a union of cycles, or a perfect matching).  The baseline
// is enumerated exactly anyway, but it is weak by construction.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

typedef uint64_t u64;

static int N = 0;
static u64 FULL = 0;

static inline int ctz64(u64 x) { return __builtin_ctzll(x); }
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline u64 bit(int v) { return 1ULL << v; }

// ---------------------------------------------------------------- RNG
struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL) {}
    u64 next() {
        u64 z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    uint32_t below(uint32_t n) { return (uint32_t)(((next() >> 32) * (u64)n) >> 32); }
    double uni() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

static inline int randomBit(u64 m, Rng &rng) {
    int k = (int)rng.below((uint32_t)popc(m));
    while (k--) m &= m - 1;
    return ctz64(m);
}

// ---------------------------------------------------------------- graph
struct Graph {
    u64 adj[64];
    int m;
    void clear() { memset(adj, 0, sizeof(adj)); m = 0; }
    bool has(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    void add(int u, int v) { adj[u] |= bit(v); adj[v] |= bit(u); ++m; }
    void del(int u, int v) { adj[u] &= ~bit(v); adj[v] &= ~bit(u); --m; }
};

// Adding the non-edge (u,v) closes a C_4 iff there is a path u - x - y - v,
// i.e. some x in N(u) has a neighbour y in N(v).  (y != x because the graph
// is loopless; y != u is masked out; x != v and y != u hold anyway because
// u,v are non-adjacent.  A common neighbour w of u and v is harmless on its
// own: it only makes a triangle.)
static inline bool canAdd(const Graph &g, int u, int v) {
    u64 nv = g.adj[v] & ~bit(u);
    u64 xs = g.adj[u] & ~bit(v);
    while (xs) {
        int x = ctz64(xs);
        xs &= xs - 1;
        if (g.adj[x] & nv) return false;
    }
    return true;
}

// Full check: every pair has at most one common neighbour.
static bool isC4Free(const Graph &g) {
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v)
            if (popc(g.adj[u] & g.adj[v]) > 1) return false;
    return true;
}

static bool isSimple(const Graph &g) {
    int deg = 0;
    for (int u = 0; u < N; ++u) {
        if (g.adj[u] & bit(u)) return false;
        if (g.adj[u] & ~FULL) return false;
        for (int v = 0; v < N; ++v)
            if (g.has(u, v) != g.has(v, u)) return false;
        deg += popc(g.adj[u]);
    }
    return deg == 2 * g.m;
}

// ---------------------------------------------------------------- exact alpha
// Maximum clique in the complement graph, Tomita-style branch and bound with
// a greedy sequential colouring bound, on bitsets.  A colour class of the
// complement is a clique of G.
struct Exact {
    u64 comp[64];
    const u64 *adj;
    int best;
    long long cnt, cap;
    bool counting, aborted;
    int limit;
    u64 wit;
    long long nodes;

    void expand(u64 P, int size, u64 cur) {
        ++nodes;
        if (!P) {
            if (size > best) {
                best = size; cnt = 1; wit = cur;
                if (best > limit) aborted = true;
            } else if (counting && size == best) {
                if (cnt == 0) wit = cur;
                if (++cnt >= cap) counting = false;
            }
            return;
        }
        unsigned char ord[64], bnd[64];
        int n = 0, k = 0;
        u64 U = P;
        while (U) {
            ++k;
            u64 Q = U;
            while (Q) {
                int v = ctz64(Q);
                Q &= adj[v];          // keep only G-neighbours: class is a G-clique
                U &= ~bit(v);
                ord[n] = (unsigned char)v;
                bnd[n] = (unsigned char)k;
                ++n;
            }
        }
        for (int i = n - 1; i >= 0; --i) {
            int need = counting ? best : best + 1;
            if (size + bnd[i] < need) return;
            int v = ord[i];
            expand(P & comp[v], size + 1, cur | bit(v));
            if (aborted) return;
            P &= ~bit(v);
        }
    }

    // seedLB: size of a known independent set (0 if none).
    // limit : abort as soon as an independent set larger than this is found.
    // count : also count the maximum independent sets (capped at cap_).
    // Returns false if aborted (then alpha > limit).
    bool run(const Graph &g, bool count, int seedLB, int limit_, long long cap_, u64 seedWit = 0) {
        adj = g.adj;
        for (int v = 0; v < N; ++v) comp[v] = ~g.adj[v] & ~bit(v) & FULL;
        counting = count;
        cap = cap_;
        limit = limit_;
        aborted = false;
        cnt = 0;
        nodes = 0;
        wit = seedWit;
        best = count ? seedLB : seedLB - 1;
        if (best < 0) best = 0;
        if (seedLB > limit) { aborted = true; return false; }
        expand(FULL, 0, 0);
        return !aborted;
    }
};

static int exactAlpha(const Graph &g, u64 *wit = nullptr) {
    Exact ex;
    ex.run(g, false, 0, 1000, 0);
    if (wit) *wit = ex.wit;
    return ex.best;
}

// ---------------------------------------------------------------- heuristic alpha
// Tabu search lower bound on alpha(G): repair the seed set, then alternate
// free additions and (1,1)-swaps with a short tabu tenure.
static int heurAlpha(const Graph &g, u64 seed, Rng &rng, u64 *out, int steps) {
    u64 S = seed & FULL;
    u64 t = S;
    while (t) {
        int v = ctz64(t);
        t &= t - 1;
        if ((S & bit(v)) && (g.adj[v] & S)) S &= ~bit(v);
    }
    int tabu[64];
    memset(tabu, 0, sizeof(tabu));
    u64 bestS = S;
    int bestSz = popc(S), sz = bestSz;
    for (int step = 1; step <= steps; ++step) {
        u64 freeM = 0, oneM = 0;
        u64 o = FULL & ~S;
        while (o) {
            int v = ctz64(o);
            o &= o - 1;
            u64 c = g.adj[v] & S;
            if (!c) freeM |= bit(v);
            else if (!(c & (c - 1)) && tabu[v] < step) oneM |= bit(v);
        }
        if (freeM) {
            // prefer the free vertex with fewest free neighbours
            int bv = -1, bd = 1000;
            u64 f = freeM;
            while (f) {
                int v = ctz64(f);
                f &= f - 1;
                int d = popc(g.adj[v] & freeM) * 4 + (int)rng.below(4);
                if (d < bd) { bd = d; bv = v; }
            }
            S |= bit(bv);
            ++sz;
            if (sz > bestSz) { bestSz = sz; bestS = S; }
            continue;
        }
        if (!oneM) break;
        int v = randomBit(oneM, rng);
        int w = ctz64(g.adj[v] & S);
        S ^= bit(v) | bit(w);
        tabu[w] = step + 2 + (int)rng.below(5);
    }
    if (out) *out = bestS;
    return bestSz;
}

// ---------------------------------------------------------------- moves
static std::vector<std::pair<int, int>> PAIRS;

static void initPairs() {
    PAIRS.clear();
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v) PAIRS.push_back({u, v});
}

// Add every addable edge, visiting pairs in a pseudo-random order.  One pass
// yields a maximal C_4-free graph: adding edges never unblocks a pair.
static void refill(Graph &g, Rng &rng) {
    size_t P = PAIRS.size();
    if (!P) return;
    size_t start = rng.below((uint32_t)P), stride;
    do { stride = 1 + rng.below((uint32_t)P); } while (std::gcd(stride, P) != 1);
    size_t idx = start;
    for (size_t i = 0; i < P; ++i) {
        int u = PAIRS[idx].first, v = PAIRS[idx].second;
        if (!g.has(u, v) && canAdd(g, u, v)) g.add(u, v);
        idx += stride;
        if (idx >= P) idx -= P;
    }
}

// Deterministic lexicographic fill.
static void lexFill(Graph &g) {
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v)
            if (!g.has(u, v) && canAdd(g, u, v)) g.add(u, v);
}

// Insert the non-edge (u,v), deleting one random edge of every path
// u - x - y - v that would close a C_4.
static void forceAdd(Graph &g, int u, int v, Rng &rng) {
    for (;;) {
        u64 nv = g.adj[v] & ~bit(u);
        u64 xs = g.adj[u] & ~bit(v);
        bool conflict = false;
        while (xs) {
            int x = ctz64(xs);
            xs &= xs - 1;
            u64 ys = g.adj[x] & nv;
            if (ys) {
                int y = randomBit(ys, rng);
                switch (rng.below(3)) {
                    case 0: g.del(u, x); break;
                    case 1: g.del(x, y); break;
                    default: g.del(y, v); break;
                }
                conflict = true;
                break;
            }
        }
        if (!conflict) break;
    }
    g.add(u, v);
}

static void rewireVertex(Graph &g, int w) {
    u64 nb = g.adj[w];
    while (nb) {
        int x = ctz64(nb);
        nb &= nb - 1;
        g.del(w, x);
    }
}

static void mutate(Graph &g, u64 wit, Rng &rng) {
    uint32_t r = rng.below(100);
    if (r < 75 && popc(wit) >= 2) {
        int u = randomBit(wit, rng);
        int v = randomBit(wit & ~bit(u), rng);
        if (!g.has(u, v)) forceAdd(g, u, v, rng);
        if (r < 10 && popc(wit) >= 4) {
            u64 rest = wit & ~bit(u) & ~bit(v);
            int a = randomBit(rest, rng);
            int b = randomBit(rest & ~bit(a), rng);
            if (!g.has(a, b)) forceAdd(g, a, b, rng);
        }
    } else if (r < 95) {
        for (int tries = 0; tries < 50; ++tries) {
            int u = (int)rng.below((uint32_t)N), v = (int)rng.below((uint32_t)N);
            if (u != v && !g.has(u, v)) { forceAdd(g, u, v, rng); break; }
        }
    } else {
        rewireVertex(g, (int)rng.below((uint32_t)N));
    }
    refill(g, rng);
}

// ---------------------------------------------------------------- circulants
static inline u64 rotN(u64 c, int v) { // rotate left by v inside N bits, 1 <= v < N
    return ((c << v) | (c >> (N - v))) & FULL;
}

// Circulant with symmetric connection set C is C_4-free iff vertex 0 has at
// most one common neighbour with every other vertex (vertex-transitivity).
static inline bool circC4Free(u64 C) {
    for (int v = 1; v <= N / 2; ++v)
        if (popc(C & rotN(C, v)) > 1) return false;
    return true;
}

static void circGraph(u64 C, Graph &g) {
    g.clear();
    for (int u = 0; u < N; ++u) {
        u64 a = (u == 0) ? C : rotN(C, u);
        g.adj[u] = a;
    }
    int deg = 0;
    for (int u = 0; u < N; ++u) deg += popc(g.adj[u]);
    g.m = deg / 2;
}

struct CircSearch {
    int bestAlpha = 1000, bestEdges = -1;
    u64 bestC = 0;
    long long maximalCount = 0, classCount = 0;
    std::vector<int> units;

    bool canonical(u64 C) const {
        for (int u : units) {
            u64 D = 0, t = C;
            while (t) {
                int s = ctz64(t);
                t &= t - 1;
                D |= bit((int)(((long long)s * u) % N));
            }
            if (D < C) return false;
        }
        return true;
    }

    void leaf(u64 C) {
        for (int e = 1; e <= N / 2; ++e) {
            if (C & bit(e)) continue;
            if (circC4Free(C | bit(e) | bit(N - e))) return; // not maximal
        }
        ++maximalCount;
        if (!canonical(C)) return;
        ++classCount;
        Graph g;
        circGraph(C, g);
        Exact ex;
        if (!ex.run(g, false, 0, bestAlpha, 0)) return;
        if (ex.best < bestAlpha || (ex.best == bestAlpha && g.m > bestEdges)) {
            bestAlpha = ex.best;
            bestEdges = g.m;
            bestC = C;
        }
    }

    void dfs(int d, u64 C) {
        if (d > N / 2) { leaf(C); return; }
        u64 C2 = C | bit(d) | bit(N - d);
        if (circC4Free(C2)) dfs(d + 1, C2);
        dfs(d + 1, C);
    }

    void run() {
        units.clear();
        for (int u = 2; u < N; ++u)
            if (std::gcd(u, N) == 1) units.push_back(u);
        if (N == 1) { bestAlpha = 1; bestEdges = 0; bestC = 0; return; }
        dfs(1, 0);
    }
};

// ---------------------------------------------------------------- output
static bool writeGraph(const Graph &g, const char *path, int *alphaOut) {
    if (!isSimple(g) || !isC4Free(g)) {
        fprintf(stderr, "INTERNAL ERROR: graph failed simple/C4-free verification; not written\n");
        return false;
    }
    int a = exactAlpha(g);
    if (alphaOut) *alphaOut = a;
    FILE *f = fopen(path, "w");
    if (!f) { fprintf(stderr, "cannot open %s for writing\n", path); return false; }
    fprintf(f, "%d %d %d\n", N, g.m, a);
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v)
            if (g.has(u, v)) fprintf(f, "%d %d\n", u, v);
    fclose(f);
    return true;
}

static void setN(int n) {
    N = n;
    FULL = (n == 64) ? ~0ULL : (bit(n) - 1);
    initPairs();
}

// ---------------------------------------------------------------- baselines
static int runBaselines(int n) {
    setN(n);
    Graph g;
    g.clear();
    lexFill(g);
    int a = exactAlpha(g);
    printf("N = %d\n", N);
    printf("lex-greedy C4-free graph : m = %d, alpha = %d  =>  R(C4, K_%d) >= %d\n",
           g.m, a, a + 1, N + 1);

    CircSearch cs;
    cs.run();
    Graph c;
    circGraph(cs.bestC, c);
    bool ok = isSimple(c) && isC4Free(c);
    int ca = exactAlpha(c);
    printf("best C4-free circulant   : m = %d, alpha = %d  =>  R(C4, K_%d) >= %d\n",
           c.m, ca, ca + 1, N + 1);
    printf("  connection set S = {");
    bool first = true;
    for (int s = 1; s < N; ++s)
        if (cs.bestC & bit(s)) { printf(first ? "%d" : ", %d", s); first = false; }
    printf("}\n");
    printf("  maximal C4-free circulants on Z_%d: %lld (%lld up to multiplier equivalence)\n",
           N, cs.maximalCount, cs.classCount);
    if (!ok || ca != cs.bestAlpha) {
        printf("  INTERNAL ERROR: circulant verification failed\n");
        return 3;
    }
    return 0;
}

// ---------------------------------------------------------------- search
static const double A_W = 13.0;      // weight of one unit of alpha
static const long long CNT_CAP = 4095; // log2(1 + cap) = 12 < A_W

static inline double energy(int alpha, long long cnt, int target) {
    return (alpha - target - 1) * A_W + std::log2(1.0 + (double)cnt);
}

int main(int argc, char **argv) {
    if (argc == 3 && std::string(argv[1]) == "--baselines") {
        int n = atoi(argv[2]);
        if (n < 1 || n > 64) { fprintf(stderr, "N must be in 1..64\n"); return 1; }
        return runBaselines(n);
    }
    if (argc != 6) {
        fprintf(stderr,
                "usage: %s <N> <target_alpha> <seconds> <seed> <out_file>\n"
                "       %s --baselines <N>\n", argv[0], argv[0]);
        return 1;
    }
    int n = atoi(argv[1]);
    int target = atoi(argv[2]);
    double seconds = atof(argv[3]);
    u64 seed = strtoull(argv[4], nullptr, 10);
    const char *outPath = argv[5];
    if (n < 1 || n > 64 || target < 1) { fprintf(stderr, "need 1 <= N <= 64, target_alpha >= 1\n"); return 1; }
    setN(n);
    Rng rng(seed);

    typedef std::chrono::steady_clock Clock;
    Clock::time_point t0 = Clock::now();
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - t0).count(); };

    Exact ex;
    Graph cur, bestG, cand;
    int curAlpha = 0, bestAlpha = 0;
    long long curCnt = 0;
    u64 curWit = 0;
    double curE = 0, bestE = 1e300;
    bool success = false;
    long long iters = 0, exactCalls = 0;

    auto evalFull = [&](const Graph &g, int &alpha, long long &cnt, u64 &wit) {
        u64 hw = 0;
        int lb = heurAlpha(g, 0, rng, &hw, 2 * N);
        ex.run(g, true, lb, 1000, CNT_CAP, hw);
        alpha = ex.best; cnt = ex.cnt; wit = ex.wit;
    };
    auto setCur = [&](const Graph &g) {
        cur = g;
        evalFull(cur, curAlpha, curCnt, curWit);
        curE = energy(curAlpha, curCnt, target);
        if (curAlpha <= target) success = true;
        if (curE < bestE) { bestE = curE; bestG = cur; bestAlpha = curAlpha; }
    };
    auto randomGraph = [&](Graph &g) { g.clear(); refill(g, rng); };

    // Starting points: best circulant (completed to a maximal graph) and a
    // random maximal graph; keep the better one.
    {
        CircSearch cs;
        cs.run();
        Graph c;
        circGraph(cs.bestC, c);
        fprintf(stderr, "[%.2fs] best circulant: m=%d alpha=%d\n", elapsed(), c.m, cs.bestAlpha);
        refill(c, rng);
        setCur(c);
        if (!success) {
            Graph r;
            randomGraph(r);
            int a; long long cn; u64 w;
            evalFull(r, a, cn, w);
            if (energy(a, cn, target) < curE) setCur(r);
        }
        fprintf(stderr, "[%.2fs] start: m=%d alpha=%d maxsets=%lld\n", elapsed(), cur.m, curAlpha, curCnt);
    }

    // ---------------- phase 1: reach alpha <= target
    const double T_HI = 1.2, T_LO = 0.08;
    double cycleLen = std::min(30.0, std::max(1.0, seconds / 6.0));
    double cycleStart = elapsed();
    double lastLog = elapsed();
    while (!success) {
        double now = elapsed();
        if (now >= seconds) break;
        double frac = (now - cycleStart) / cycleLen;
        if (frac >= 1.0) {
            cycleStart = now;
            frac = 0;
            if (rng.below(2)) {
                setCur(bestG);
            } else {
                Graph r;
                randomGraph(r);
                setCur(r);
            }
            continue;
        }
        double T = T_HI * std::pow(T_LO / T_HI, frac);
        ++iters;
        cand = cur;
        mutate(cand, curWit, rng);

        double r = rng.uni();
        double Emax = (r > 0) ? curE - T * std::log(r) : 1e18;
        double lim = target + 1 + std::floor((Emax - 1.0) / A_W + 1e-9);
        int limit = lim > N ? N : (int)lim;

        u64 hw = 0;
        int lb = heurAlpha(cand, curWit, rng, &hw, N);
        if (lb > limit) continue;
        ++exactCalls;
        if (!ex.run(cand, true, lb, limit, CNT_CAP, hw)) continue;
        int a = ex.best;
        long long cn = ex.cnt;
        if (a <= target) {
            cur = cand; curAlpha = a; curCnt = cn; curWit = ex.wit;
            success = true;
            break;
        }
        double E = energy(a, cn, target);
        if (E <= Emax) {
            cur = cand; curAlpha = a; curCnt = cn; curWit = ex.wit; curE = E;
            if (E < bestE) { bestE = E; bestG = cur; bestAlpha = a; }
        }
        if (now - lastLog > 5.0) {
            lastLog = now;
            fprintf(stderr, "[%.1fs] it=%lld exact=%lld T=%.3f cur: m=%d alpha=%d sets=%lld | best alpha=%d E=%.2f\n",
                    now, iters, exactCalls, T, cur.m, curAlpha, curCnt, bestAlpha, bestE);
        }
    }

    if (!success) {
        int a = 0;
        lexFill(bestG);
        bool ok = writeGraph(bestG, outPath, &a);
        fprintf(stderr, "[%.2fs] FAILED: best graph has m=%d alpha=%d > target %d (it=%lld)%s\n",
                elapsed(), bestG.m, a, target, iters, ok ? "; written anyway" : "");
        printf("FAIL N=%d target_alpha=%d best_alpha=%d m=%d\n", N, target, a, bestG.m);
        return 2;
    }

    // ---------------- phase 2: maximise edges subject to alpha <= target
    lexFill(cur); // no-op if already maximal
    bestG = cur;
    int wa = 0;
    if (!writeGraph(bestG, outPath, &wa) || wa > target) {
        fprintf(stderr, "INTERNAL ERROR: verification mismatch (alpha=%d)\n", wa);
        return 3;
    }
    fprintf(stderr, "[%.2fs] SUCCESS: m=%d alpha=%d <= %d  =>  R(C4, K_%d) >= %d (it=%lld)\n",
            elapsed(), bestG.m, wa, target, target + 1, N + 1, iters);
    {
        const double T2 = 0.6;
        u64 wit = 0;
        while (elapsed() < seconds) {
            ++iters;
            cand = cur;
            mutate(cand, 0, rng);
            u64 hw = 0;
            int lb = heurAlpha(cand, wit, rng, &hw, N);
            wit = hw;
            if (lb > target) continue;
            if (!ex.run(cand, false, lb, target, 0, hw)) { wit = ex.wit; continue; }
            int dm = cand.m - cur.m;
            if (dm >= 0 || rng.uni() < std::exp(dm / T2)) {
                cur = cand;
                if (cur.m > bestG.m) {
                    int a2 = 0;
                    Graph keep = bestG;
                    bestG = cur;
                    if (!writeGraph(bestG, outPath, &a2) || a2 > target) {
                        bestG = keep; // never happens unless there is a bug
                        writeGraph(bestG, outPath, &a2);
                    } else {
                        wa = a2;
                        fprintf(stderr, "[%.2fs] improved: m=%d alpha=%d\n", elapsed(), bestG.m, a2);
                    }
                }
            }
        }
    }
    printf("OK N=%d target_alpha=%d alpha=%d m=%d  R(C4,K_%d) >= %d\n",
           N, target, wa, bestG.m, target + 1, N + 1);
    return 0;
}
