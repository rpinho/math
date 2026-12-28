// solve_552.cpp -- lower-bound witnesses for Erdos Problem #552,
// the Ramsey numbers R(C_4, S_n) = R(C_4, K_{1,n}).
//
// Fact used: a simple C_4-free graph G on M vertices with delta(G) >= M - n
// proves R(C_4, K_{1,n}) >= M + 1 (red = G has no C_4; blue = complement has
// maximum degree <= n - 1, so no K_{1,n}).
// Parsons: R(C_4, K_{1,n}) <= n + ceil(sqrt(n)) + 1, so M <= n + ceil(sqrt(n)).
//
// Build:  g++ -O3 -std=c++17 solvers/solve_552.cpp -o /tmp/solve_552
// Run:    /tmp/solve_552 [seconds_per_target=20] [seed=552] [witness_dir=witnesses]
//
// What it does
//   1. Calibration at n = 38 (OEIS A006672: R = 45, so M = 44, delta >= 6).
//      The calibration witness is verified but never written to disk.
//   2. Deterministic baselines for n = 39..43: lexicographic greedy, exact
//      optimal circulant, polarity graph ER(5) of PG(2,5), reuse of the n = 38
//      witness.
//   3. Multi-start simulated annealing for n = 39..43, from M = n + 7 downward.
//      Starts cycle through: random C_4-free graph, random induced subgraph of
//      the polarity graph ER(7), random induced subgraph of the
//      Hoffman-Singleton graph. Energy = (#C_4 pairs) + (degree deficit).
//   4. Each witness is verified in memory, written, read back and verified again.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
static const int MAXV = 64;

struct Graph {
    int M = 0;
    std::array<u64, MAXV> adj{};
    explicit Graph(int m = 0) : M(m) { adj.fill(0); }
    bool has(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    void add(int u, int v) { adj[u] |= 1ULL << v; adj[v] |= 1ULL << u; }
    int deg(int v) const { return __builtin_popcountll(adj[v]); }
    int edges() const { int e = 0; for (int v = 0; v < M; ++v) e += deg(v); return e / 2; }
    int minDeg() const { int d = M; for (int v = 0; v < M; ++v) d = std::min(d, deg(v)); return M ? d : 0; }
};

// Independent check: simple, C_4-free (no two vertices share two neighbours).
static bool isC4Free(const Graph& g) {
    for (int u = 0; u < g.M; ++u) {
        if (g.has(u, u)) return false;
        for (int v = u + 1; v < g.M; ++v) {
            if (g.has(u, v) != g.has(v, u)) return false;
            if (__builtin_popcountll(g.adj[u] & g.adj[v]) >= 2) return false;
        }
    }
    return true;
}
static bool isWitness(const Graph& g, int n) { return isC4Free(g) && g.minDeg() >= g.M - n; }

// Adding the non-edge uv closes a C_4 iff there is a path u-w-x-v.
static bool addCreatesC4(const Graph& g, int u, int v) {
    u64 nu = g.adj[u];
    while (nu) {
        int w = __builtin_ctzll(nu); nu &= nu - 1;
        if (g.adj[w] & g.adj[v]) return true;
    }
    return false;
}

struct Rng {  // xoshiro256**
    u64 s[4];
    explicit Rng(u64 seed) {
        for (auto& x : s) {
            seed += 0x9E3779B97F4A7C15ULL;
            u64 z = seed; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; x = z ^ (z >> 31);
        }
    }
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int n) { return (int)((next() >> 32) * (u64)n >> 32); }
    double uni() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- seeds ----

// Erdos-Renyi polarity graph ER(q), q prime: points of PG(2,q), x ~ y iff x.y = 0.
static Graph polarityGraph(int q) {
    std::vector<std::array<int, 3>> pts;
    for (int a = 0; a < q; ++a) for (int b = 0; b < q; ++b) pts.push_back({1, a, b});
    for (int b = 0; b < q; ++b) pts.push_back({0, 1, b});
    pts.push_back({0, 0, 1});
    Graph g((int)pts.size());
    for (int i = 0; i < g.M; ++i)
        for (int j = i + 1; j < g.M; ++j)
            if ((pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]) % q == 0) g.add(i, j);
    return g;
}

// Hoffman-Singleton graph (Robertson): pentagons P_h, pentagrams Q_i,
// vertex j of P_h joined to vertex h*i + j of Q_i.
static Graph hoffmanSingleton() {
    Graph g(50);
    for (int h = 0; h < 5; ++h)
        for (int j = 0; j < 5; ++j) {
            g.add(5 * h + j, 5 * h + (j + 1) % 5);
            g.add(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5);
            for (int i = 0; i < 5; ++i) g.add(5 * h + j, 25 + 5 * i + (h * i + j) % 5);
        }
    return g;
}

static Graph randomInduced(const Graph& big, int M, Rng& rng) {
    std::vector<int> p(big.M);
    for (int i = 0; i < big.M; ++i) p[i] = i;
    for (int i = 0; i < M; ++i) std::swap(p[i], p[i + rng.below(big.M - i)]);
    Graph g(M);
    for (int i = 0; i < M; ++i)
        for (int j = i + 1; j < M; ++j)
            if (big.has(p[i], p[j])) g.add(i, j);
    return g;
}

// Random greedy: add random non-edges between vertices of degree < cap while C_4-free.
static void randomGreedyFill(Graph& g, int cap, Rng& rng) {
    std::vector<std::pair<int, int>> pairs;
    for (int u = 0; u < g.M; ++u) for (int v = u + 1; v < g.M; ++v) pairs.push_back({u, v});
    for (size_t i = pairs.size(); i > 1; --i) std::swap(pairs[i - 1], pairs[rng.below((int)i)]);
    for (auto [u, v] : pairs)
        if (!g.has(u, v) && g.deg(u) < cap && g.deg(v) < cap && !addCreatesC4(g, u, v)) g.add(u, v);
}

// ------------------------------------------------- simulated annealing ----

struct Annealer {
    int M, d;                         // target: C_4-free, all degrees >= d
    u64 adj[MAXV];
    int deg[MAXV];
    int cod[MAXV][MAXV];              // common-neighbour counts
    int c4 = 0, deficit = 0;          // c4 = sum over pairs of C(cod, 2)
    int best = 1 << 30;               // lowest energy seen by run()
    Annealer(const Graph& g, int d_) : M(g.M), d(d_) {
        std::memset(adj, 0, sizeof adj); std::memset(deg, 0, sizeof deg); std::memset(cod, 0, sizeof cod);
        deficit = M * d;
        for (int u = 0; u < M; ++u) for (int v = u + 1; v < M; ++v) if (g.has(u, v)) toggle(u, v);
    }
    int energy() const { return c4 + deficit; }
    void toggle(int u, int v) {
        u64 bu = 1ULL << u, bv = 1ULL << v;
        if (!(adj[u] & bv)) {
            for (u64 m = adj[v]; m; m &= m - 1) { int w = __builtin_ctzll(m); c4 += cod[u][w]; ++cod[u][w]; ++cod[w][u]; }
            for (u64 m = adj[u]; m; m &= m - 1) { int w = __builtin_ctzll(m); c4 += cod[v][w]; ++cod[v][w]; ++cod[w][v]; }
            adj[u] |= bv; adj[v] |= bu;
            if (deg[u]++ < d) --deficit;
            if (deg[v]++ < d) --deficit;
        } else {
            adj[u] &= ~bv; adj[v] &= ~bu;
            for (u64 m = adj[v]; m; m &= m - 1) { int w = __builtin_ctzll(m); --cod[u][w]; --cod[w][u]; c4 -= cod[u][w]; }
            for (u64 m = adj[u]; m; m &= m - 1) { int w = __builtin_ctzll(m); --cod[v][w]; --cod[w][v]; c4 -= cod[v][w]; }
            if (--deg[u] < d) ++deficit;
            if (--deg[v] < d) ++deficit;
        }
    }
    Graph graph() const { Graph g(M); for (int v = 0; v < M; ++v) g.adj[v] = adj[v]; return g; }

    // One annealing pass; returns true when energy reaches 0.
    bool run(Rng& rng, long iters, double T0, double T1, const std::atomic<bool>& stop) {
        const double cool = std::pow(T1 / T0, 1.0 / (double)iters);
        double T = T0;
        double acc[8];                               // Metropolis thresholds for delta 1..7
        long refresh = 0;
        for (long it = 0; it < iters; ++it, T *= cool) {
            if (energy() < best) { best = energy(); if (best == 0) return true; }
            if (refresh-- == 0) {
                refresh = 4096;
                for (int k = 1; k < 8; ++k) acc[k] = std::exp(-k / T);
                if (stop.load(std::memory_order_relaxed)) return false;
            }
            int e0 = energy();
            int a = -1, b = -1, c = -1;              // move: toggle (a,b), optionally toggle (a,c)
            int r = rng.below(8);
            if (r < 3) {                             // toggle a random pair
                a = rng.below(M); b = rng.below(M - 1); if (b >= a) ++b;
            } else if (r < 6) {                      // rewire: drop edge (a,b), add non-edge (a,c)
                a = rng.below(M);
                if (!deg[a] || deg[a] >= M - 1) continue;
                int k = rng.below(deg[a]); u64 m = adj[a];
                while (k--) m &= m - 1;
                b = __builtin_ctzll(m);
                do { c = rng.below(M); } while (c == a || ((adj[a] >> c) & 1ULL));
            } else {                                 // add an edge at a deficient vertex
                a = rng.below(M);
                if (deg[a] >= d) continue;
                do { b = rng.below(M); } while (b == a || ((adj[a] >> b) & 1ULL));
            }
            toggle(a, b);
            if (c >= 0) toggle(a, c);
            int delta = energy() - e0;
            if (delta > 0 && (delta >= 8 || rng.uni() >= acc[delta])) {
                if (c >= 0) toggle(a, c);
                toggle(a, b);
            }
        }
        best = std::min(best, energy());
        return best == 0;
    }
};

struct SearchResult { bool found = false; Graph g; std::string origin; long starts = 0; double secs = 0; int bestEnergy = 1 << 30; };

// Multi-start search for a C_4-free graph on M vertices with min degree >= d.
static SearchResult searchTarget(int M, int d, double seconds, u64 seed, int threads) {
    using clk = std::chrono::steady_clock;
    SearchResult res;
    if (d <= 0) { res.found = true; res.g = Graph(M); res.origin = "empty"; return res; }
    static const Graph er7 = polarityGraph(7), hs = hoffmanSingleton();
    std::atomic<bool> stop(false);
    std::atomic<long> starts(0);
    std::atomic<int> bestE(1 << 30);
    std::mutex mu;
    auto t0 = clk::now();
    auto worker = [&](int tid) {
        Rng rng(seed * 1000003ULL + (u64)M * 7919ULL + (u64)d * 104729ULL + (u64)tid);
        for (long s = 0; !stop.load(); ++s) {
            int kind = (int)((s + tid) % 3);
            Graph g(M);
            const char* origin = "random";
            if (kind == 1 && M <= er7.M) { g = randomInduced(er7, M, rng); origin = "ER(7) polarity"; }
            else if (kind == 2 && M <= hs.M) { g = randomInduced(hs, M, rng); origin = "Hoffman-Singleton"; }
            randomGreedyFill(g, d + (kind == 0 ? 0 : 1), rng);
            Annealer an(g, d);
            long iters = 2000000L << std::min<long>(s / 6, 4);
            bool ok = an.run(rng, iters, kind == 0 ? 0.60 : 0.40, 0.12, stop);
            ++starts;
            for (int cur = bestE.load(); an.best < cur && !bestE.compare_exchange_weak(cur, an.best);) {}
            if (ok) {
                std::lock_guard<std::mutex> lk(mu);
                if (!res.found) { res.found = true; res.g = an.graph(); res.origin = origin; }
                stop = true;
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    while (!stop.load()) {
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
        if (std::chrono::duration<double>(clk::now() - t0).count() > seconds) stop = true;
    }
    for (auto& th : pool) th.join();
    res.starts = starts;
    res.bestEnergy = bestE;
    res.secs = std::chrono::duration<double>(clk::now() - t0).count();
    return res;
}

// ------------------------------------------------------------ baselines ----

// (a) Lexicographic greedy: scan pairs in lex order, keep every edge that closes no C_4.
static Graph lexGreedy(int M) {
    Graph g(M);
    for (int u = 0; u < M; ++u) for (int v = u + 1; v < M; ++v) if (!addCreatesC4(g, u, v)) g.add(u, v);
    return g;
}

// (b) Exact maximum degree of a C_4-free circulant on Z_M (exhaustive DFS; C_4-freeness
// is hereditary, so pruning on the first violation loses nothing).
static Graph circulant(int M, const std::vector<int>& gens) {
    Graph g(M);
    for (int v = 0; v < M; ++v) for (int s : gens) if ((v + s) % M != v) g.add(v, (v + s) % M);
    return g;
}
static void circDfs(int M, int next, std::vector<int>& gens, int& best, std::vector<int>& bestGens) {
    int dg = circulant(M, gens).deg(0);
    if (dg > best) { best = dg; bestGens = gens; }
    for (int s = next; s <= M / 2; ++s) {
        gens.push_back(s);
        if (isC4Free(circulant(M, gens))) circDfs(M, s + 1, gens, best, bestGens);
        gens.pop_back();
    }
}
static int bestCirculantDegree(int M, std::vector<int>& bestGens) {
    int best = 0; std::vector<int> gens; bestGens.clear();
    if (M >= 2) circDfs(M, 1, gens, best, bestGens);
    return best;
}

// ------------------------------------------------------------------ I/O ----

static bool writeWitness(const std::string& path, const Graph& g, int n) {
    std::ofstream f(path);
    if (!f) return false;
    f << n << ' ' << g.M << ' ' << g.edges() << '\n';
    for (int u = 0; u < g.M; ++u) for (int v = u + 1; v < g.M; ++v) if (g.has(u, v)) f << u << ' ' << v << '\n';
    return (bool)f.flush();
}

// Read back and re-verify format (sorted, 0 <= u < v < M, exact count) and the witness property.
static bool verifyFile(const std::string& path, int n, int M, std::string& why) {
    std::ifstream f(path);
    long fn, fM, fE;
    if (!(f >> fn >> fM >> fE)) { why = "bad header"; return false; }
    if (fn != n || fM != M || fM > MAXV) { why = "header mismatch"; return false; }
    Graph g((int)fM);
    long pu = -1, pv = -1, u, v, cnt = 0;
    while (f >> u >> v) {
        if (!(0 <= u && u < v && v < fM)) { why = "edge out of range"; return false; }
        if (!(u > pu || (u == pu && v > pv))) { why = "edges not strictly sorted"; return false; }
        g.add((int)u, (int)v); pu = u; pv = v; ++cnt;
    }
    if (!f.eof() || cnt != fE) { why = "edge count mismatch"; return false; }
    if (!isC4Free(g)) { why = "contains C_4"; return false; }
    if (g.minDeg() < M - n) { why = "min degree too small"; return false; }
    return true;
}

int main(int argc, char** argv) {
    double seconds = argc > 1 ? std::atof(argv[1]) : 20.0;
    u64 seed = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 552ULL;
    std::string dir = argc > 3 ? argv[3] : "witnesses";
    int threads = (int)std::max(1u, std::thread::hardware_concurrency());
    auto parsons = [](int n) { return n + (int)std::ceil(std::sqrt((double)n) - 1e-9); };  // max M
    std::printf("Erdos #552: R(C4,K_{1,n}) lower bounds  [%.0fs per target, seed %llu, %d threads]\n",
                seconds, (unsigned long long)seed, threads);

    // ---- sanity of the algebraic seeds
    Graph er5 = polarityGraph(5), er7 = polarityGraph(7), hs = hoffmanSingleton();
    std::printf("seeds: ER(5) M=%d E=%d delta=%d C4free=%d | ER(7) M=%d E=%d delta=%d C4free=%d | HS M=%d E=%d delta=%d C4free=%d\n",
                er5.M, er5.edges(), er5.minDeg(), isC4Free(er5), er7.M, er7.edges(), er7.minDeg(), isC4Free(er7),
                hs.M, hs.edges(), hs.minDeg(), isC4Free(hs));

    // ---- 1. calibration, n = 38 (never written to disk)
    std::printf("\n== calibration n=38 (OEIS A006672: R=45, i.e. max M=44, delta>=6) ==\n");
    SearchResult cal = searchTarget(44, 6, std::max(seconds, 60.0), seed, threads);
    bool calOk = cal.found && isWitness(cal.g, 38);
    if (calOk) std::printf("M=44: FOUND  E=%d delta=%d  start=%s  %.2fs, %ld starts  -> R(C4,S_38) >= 45  [matches OEIS]\n",
                           cal.g.edges(), cal.g.minDeg(), cal.origin.c_str(), cal.secs, cal.starts);
    else std::printf("M=44: NOT FOUND in %.1fs (%ld starts)  [CALIBRATION FAILED]\n", cal.secs, cal.starts);
    SearchResult cal45 = searchTarget(45, 7, std::min(seconds, 10.0), seed, threads);
    std::printf("M=45 (delta>=7, impossible since R=45): %s in %.1fs, %ld starts, lowest energy %d\n",
                cal45.found && isWitness(cal45.g, 38) ? "FOUND (!! contradicts OEIS)" : "not found, as expected",
                cal45.secs, cal45.starts, cal45.bestEnergy);

    // ---- 2. baselines
    std::printf("\n== deterministic baselines (largest M with a graph of that family, delta >= M-n) ==\n");
    const int N0 = 39, N1 = 43, MTOP = N1 + 8;
    std::vector<int> lexDelta(MTOP + 1), circDeg(MTOP + 1);
    std::vector<std::vector<int>> circGens(MTOP + 1);
    for (int M = 1; M <= MTOP; ++M) {
        Graph lg = lexGreedy(M);
        lexDelta[M] = isC4Free(lg) ? lg.minDeg() : -1;
        circDeg[M] = bestCirculantDegree(M, circGens[M]);
    }
    int baseA[64], baseB[64], baseC[64], baseD[64];
    std::printf("  n | (a) lex greedy | (b) best circulant        | (c) ER(5) | (d) n=38 reuse | Parsons max M\n");
    for (int n = N0; n <= N1; ++n) {
        baseA[n] = baseB[n] = 0;
        for (int M = 1; M <= MTOP; ++M) {
            if (lexDelta[M] >= M - n) baseA[n] = M;
            if (circDeg[M] >= M - n) baseB[n] = M;
        }
        baseC[n] = (isC4Free(er5) && er5.minDeg() >= er5.M - n) ? er5.M : 0;
        baseD[n] = (calOk && isWitness(cal.g, n)) ? cal.g.M : 0;
        std::string gs;
        for (int s : circGens[baseB[n]]) gs += (gs.empty() ? "" : ",") + std::to_string(s);
        std::printf(" %2d | M=%2d (delta=%d) | M=%2d deg=%d S=+-{%s}%*s | M=%2d d=%d | M=%2d delta=%d  | %d\n",
                    n, baseA[n], lexDelta[baseA[n]], baseB[n], circDeg[baseB[n]], gs.c_str(),
                    (int)std::max<size_t>(0, 9 - gs.size()), "", baseC[n], er5.minDeg(), baseD[n],
                    calOk ? cal.g.minDeg() : 0, parsons(n));
    }
    std::printf("  (trivial floor: any graph on M=n vertices qualifies, since then M-n <= 0)\n");

    // ---- 3. search, 4. witnesses
    std::printf("\n== search n=39..43 ==\n");
    struct Row { int n, M, E, delta; bool fileOk; std::string path, origin; };
    std::vector<Row> rows;
    bool allOk = calOk;
    for (int n = N0; n <= N1; ++n) {
        bool done = false;
        for (int M = parsons(n); M > n && !done; --M) {
            int d = M - n;
            SearchResult r = searchTarget(M, d, seconds, seed + (u64)n, threads);
            if (!r.found || !isWitness(r.g, n)) {
                std::printf("n=%d M=%d (delta>=%d): not found in %.1fs, %ld starts, lowest energy %d\n", n, M, d, r.secs, r.starts, r.bestEnergy);
                continue;
            }
            std::string path = dir + "/e552_n" + std::to_string(n) + "_v" + std::to_string(M) + ".txt", why = "write failed";
            bool ok = writeWitness(path, r.g, n) && verifyFile(path, n, M, why);
            std::printf("n=%d M=%d (delta>=%d): FOUND  E=%d delta=%d  start=%s  %.2fs, %ld starts  -> %s %s\n",
                        n, M, d, r.g.edges(), r.g.minDeg(), r.origin.c_str(), r.secs, r.starts, path.c_str(),
                        ok ? "[file verified]" : ("[FILE CHECK FAILED: " + why + "]").c_str());
            rows.push_back({n, M, r.g.edges(), r.g.minDeg(), ok, path, r.origin});
            allOk = allOk && ok;
            done = true;
        }
        if (!done) { std::printf("n=%d: nothing found\n", n); allOk = false; }
    }

    // ---- summary
    std::printf("\n== summary ==\n");
    std::printf("calibration n=38: %s\n", calOk ? "M=44 found (R >= 45, equals the exact OEIS value)" : "FAILED");
    std::printf("  n |  M | M-n |   E | delta | bound proved      | best baseline a/b/c/d | Parsons max M | file\n");
    for (const Row& r : rows) {
        int bb = std::max(std::max(baseA[r.n], baseB[r.n]), std::max(baseC[r.n], baseD[r.n]));
        std::printf(" %2d | %2d | %3d | %3d | %5d | R(C4,S_%d) >= %d | %2d (%+d)%*s | %2d            | %s %s\n",
                    r.n, r.M, r.M - r.n, r.E, r.delta, r.n, r.M + 1, bb, r.M - bb, 14, "", parsons(r.n),
                    r.path.c_str(), r.fileOk ? "OK" : "BAD");
    }
    return allOk ? 0 : 1;
}
