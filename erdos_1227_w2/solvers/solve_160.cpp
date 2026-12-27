// Erdos Problem #160 solver: k-color {1..N} so that every 4-term AP has >= 3 distinct colors.
// Build: clang++ -O3 -std=c++17 -pthread solve_160.cpp -o solve_160
// Usage: ./solve_160 <k> <N> <threads> <seconds> <out_file>
// Exit codes: 0 = solution found, 1 = not found / infeasible, 2 = usage or I/O error

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;

// ---------- RNG (xoshiro256** seeded by splitmix64) ----------
struct Rng {
    uint64_t s[4];
    static uint64_t splitmix(uint64_t& x) {
        uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    explicit Rng(uint64_t seed) {
        for (auto& v : s) v = splitmix(seed);
    }
    static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
    inline uint64_t next() {
        const uint64_t result = rotl(s[1] * 5, 7) * 9;
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return result;
    }
    inline uint32_t below(uint32_t n) {
        return (uint32_t)(((next() >> 32) * (uint64_t)n) >> 32);
    }
    inline double uniform() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------- Shared, read-only problem data ----------
struct AP { int32_t p[4]; };
struct Inc { int32_t a, b, c, id; };  // the other three positions of the AP, and its index

struct Problem {
    int k = 0, N = 0;
    std::vector<AP> aps;
    std::vector<size_t> off;  // CSR offsets, size N+1
    std::vector<Inc> inc;     // APs containing each position

    void build() {
        size_t m = 0;
        for (int d = 1; 3 * d < N; ++d) m += (size_t)(N - 3 * d);
        aps.reserve(m);
        for (int d = 1; 3 * d < N; ++d)
            for (int a = 0; a + 3 * d < N; ++a)
                aps.push_back(AP{{a, a + d, a + 2 * d, a + 3 * d}});

        off.assign((size_t)N + 1, 0);
        for (const AP& q : aps)
            for (int j = 0; j < 4; ++j) ++off[(size_t)q.p[j] + 1];
        for (int x = 0; x < N; ++x) off[x + 1] += off[x];

        inc.resize(m * 4);
        std::vector<size_t> cur(off.begin(), off.end() - 1);
        for (size_t i = 0; i < m; ++i) {
            const int32_t* p = aps[i].p;
            inc[cur[p[0]]++] = Inc{p[1], p[2], p[3], (int32_t)i};
            inc[cur[p[1]]++] = Inc{p[0], p[2], p[3], (int32_t)i};
            inc[cur[p[2]]++] = Inc{p[0], p[1], p[3], (int32_t)i};
            inc[cur[p[3]]++] = Inc{p[0], p[1], p[2], (int32_t)i};
        }
    }
};

// ---------- Shared run state ----------
struct Shared {
    std::atomic<bool> stop{false};
    std::atomic<bool> won{false};
    std::atomic<bool> ioError{false};
    std::atomic<int> best{INT_MAX};
    std::atomic<uint64_t> iters{0};
    std::mutex io;
    std::string outFile;
};

// Independent from-scratch check; shares no data structures with the search.
static bool verifyColoring(const std::vector<uint8_t>& c, int k, int N) {
    if ((int)c.size() != N) return false;
    for (int x = 0; x < N; ++x)
        if ((int)c[x] >= k) return false;
    for (int a = 1; a <= N; ++a) {
        for (int d = 1; a + 3 * d <= N; ++d) {
            const int v[4] = {c[a - 1], c[a + d - 1], c[a + 2 * d - 1], c[a + 3 * d - 1]};
            int distinct = 0;
            for (int i = 0; i < 4; ++i) {
                bool fresh = true;
                for (int j = 0; j < i; ++j)
                    if (v[j] == v[i]) fresh = false;
                distinct += fresh ? 1 : 0;
            }
            if (distinct < 3) return false;
        }
    }
    return true;
}

static bool writeColoring(const std::vector<uint8_t>& c, const std::string& path) {
    std::FILE* f = std::fopen(path.c_str(), "w");
    if (!f) return false;
    bool ok = true;
    for (size_t i = 0; i < c.size(); ++i)
        if (std::fprintf(f, i ? " %d" : "%d", (int)c[i]) < 0) ok = false;
    if (std::fputc('\n', f) == EOF) ok = false;
    if (std::fclose(f) != 0) ok = false;
    return ok;
}

// ---------- Per-thread local search ----------
class Searcher {
public:
    Searcher(const Problem& p, Shared& sh, uint64_t seed, int tid)
        : P(p), S(sh), rng(seed), tid(tid), k(p.k), N(p.N),
          col(p.N, 0), bestCol(p.N, 0), cost((size_t)p.N * p.k, 0),
          tabu((size_t)p.N * p.k, 0), where(p.aps.size(), -1) {
        viol.reserve(p.aps.size());
    }

    void run() {
        bool firstRun = true;
        while (!S.stop.load(std::memory_order_relaxed)) {
            if (firstRun ? (tid % 2 == 0) : (rng.below(2) == 0)) initGreedy();
            else initRandom();
            rebuild();
            searchFrom(firstRun);
            firstRun = false;
        }
    }

private:
    const Problem& P;
    Shared& S;
    Rng rng;
    int tid, k, N;
    std::vector<uint8_t> col, bestCol;
    // cost[x*k+c]: violated APs through x if x had color c, omitting the
    // c-independent term from APs whose other three positions are monochromatic.
    std::vector<int32_t> cost;
    std::vector<uint64_t> tabu;  // tabu[x*k+c]: iteration until which x->c is tabu
    std::vector<int32_t> viol;   // indices of violated APs
    std::vector<int32_t> where;  // position in viol, or -1
    uint64_t it = 0;

    inline void addViol(int32_t id) {
        where[id] = (int32_t)viol.size();
        viol.push_back(id);
    }
    inline void delViol(int32_t id) {
        const int32_t pos = where[id];
        const int32_t last = viol.back();
        viol[pos] = last;
        where[last] = pos;
        viol.pop_back();
        where[id] = -1;
    }

    // Given three colors, if exactly two are distinct, return them in u, v.
    static inline bool twoDistinct(int a, int b, int c, int& u, int& v) {
        const int eq = (a == b) + (a == c) + (b == c);
        if (eq != 1) return false;
        if (a == b) { u = a; v = c; }
        else        { u = a; v = b; }
        return true;
    }

    void initRandom() {
        for (int x = 0; x < N; ++x) col[x] = (uint8_t)rng.below((uint32_t)k);
    }

    void initGreedy() {
        std::vector<int> cnt(k);
        for (int x = 0; x < N; ++x) {
            std::fill(cnt.begin(), cnt.end(), 0);
            for (int d = 1; 3 * d <= x; ++d) {
                int u, v;
                if (twoDistinct(col[x - d], col[x - 2 * d], col[x - 3 * d], u, v)) {
                    ++cnt[u];
                    ++cnt[v];
                }
            }
            int bestC = 0, bestV = INT_MAX;
            uint32_t ties = 0;
            for (int c = 0; c < k; ++c) {
                if (cnt[c] < bestV) { bestV = cnt[c]; bestC = c; ties = 1; }
                else if (cnt[c] == bestV && rng.below(++ties) == 0) bestC = c;
            }
            col[x] = (uint8_t)bestC;
        }
    }

    void rebuild() {
        std::fill(cost.begin(), cost.end(), 0);
        std::fill(tabu.begin(), tabu.end(), 0);
        std::fill(where.begin(), where.end(), -1);
        viol.clear();
        for (size_t i = 0; i < P.aps.size(); ++i) {
            const int32_t* p = P.aps[i].p;
            const int a = col[p[0]], b = col[p[1]], c = col[p[2]], d = col[p[3]];
            const int eq = (a == b) + (a == c) + (a == d) + (b == c) + (b == d) + (c == d);
            if (eq >= 2) addViol((int32_t)i);
        }
        for (int x = 0; x < N; ++x) {
            int32_t* g = &cost[(size_t)x * k];
            for (size_t j = P.off[x]; j < P.off[x + 1]; ++j) {
                const Inc& e = P.inc[j];
                int u, v;
                if (twoDistinct(col[e.a], col[e.b], col[e.c], u, v)) {
                    ++g[u];
                    ++g[v];
                }
            }
        }
    }

    // Update a cost row whose AP partners are (x, u, v), as x goes oc -> nc.
    static inline void updRow(int32_t* g, int u, int v, int oc, int nc) {
        if (u == v) {
            if (oc != u) { --g[u]; --g[oc]; }
            if (nc != u) { ++g[u]; ++g[nc]; }
        } else {
            const int d = (int)((nc == u) | (nc == v)) - (int)((oc == u) | (oc == v));
            g[u] += d;
            g[v] += d;
        }
    }

    void recolor(int x, int nc) {
        const int oc = col[x];
        if (oc == nc) return;
        col[x] = (uint8_t)nc;
        const uint8_t* C = col.data();
        int32_t* G = cost.data();
        const size_t K = (size_t)k;
        const Inc* e = P.inc.data() + P.off[x];
        const Inc* end = P.inc.data() + P.off[x + 1];
        for (; e != end; ++e) {
            const int ca = C[e->a], cb = C[e->b], cc = C[e->c];
            updRow(G + (size_t)e->a * K, cb, cc, oc, nc);
            updRow(G + (size_t)e->b * K, ca, cc, oc, nc);
            updRow(G + (size_t)e->c * K, ca, cb, oc, nc);
            // An AP has <= 2 distinct colors iff at least 2 of its 6 pairs are equal.
            const int eq = (ca == cb) + (ca == cc) + (cb == cc);
            const bool was = eq + (oc == ca) + (oc == cb) + (oc == cc) >= 2;
            const bool now = eq + (nc == ca) + (nc == cb) + (nc == cc) >= 2;
            if (was != now) {
                if (now) addViol(e->id);
                else delViol(e->id);
            }
        }
    }

    void publishBest(int v) {
        int cur = S.best.load(std::memory_order_relaxed);
        while (v < cur && !S.best.compare_exchange_weak(cur, v, std::memory_order_relaxed)) {}
    }

    // Returns true if the coloring passed independent verification.
    bool reportSuccess() {
        if (!verifyColoring(col, k, N)) {
            std::lock_guard<std::mutex> lk(S.io);
            std::fprintf(stderr, "[thread %d] internal error: verification failed, restarting\n", tid);
            return false;
        }
        if (!S.won.exchange(true)) {
            S.stop.store(true);
            std::lock_guard<std::mutex> lk(S.io);
            if (writeColoring(col, S.outFile)) {
                std::printf("SUCCESS k=%d N=%d thread=%d file=%s\n", k, N, tid, S.outFile.c_str());
            } else {
                S.ioError.store(true);
                std::fprintf(stderr, "error: could not write %s; coloring follows on stdout\n",
                             S.outFile.c_str());
                for (int x = 0; x < N; ++x) std::printf(x ? " %d" : "%d", (int)col[x]);
                std::printf("\n");
            }
            std::fflush(stdout);
        }
        return true;
    }

    void kickFromBest() {
        for (int x = 0; x < N; ++x)
            if (col[x] != bestCol[x]) recolor(x, bestCol[x]);
        const int lo = std::max(2, N / 100);
        const int hi = std::max(lo + 1, N / 10);
        const int strength = lo + (int)rng.below((uint32_t)(hi - lo + 1));
        if (rng.below(2) == 0) {
            // Scattered perturbation
            for (int i = 0; i < strength; ++i)
                recolor((int)rng.below((uint32_t)N), (int)rng.below((uint32_t)k));
        } else {
            // Contiguous block perturbation
            const int start = (int)rng.below((uint32_t)N);
            for (int i = 0; i < strength; ++i)
                recolor((start + i) % N, (int)rng.below((uint32_t)k));
        }
        std::fill(tabu.begin(), tabu.end(), 0);
    }

    void searchFrom(bool firstRun) {
        // Randomized parameters give a portfolio across threads and restarts.
        const bool metropolis = firstRun ? (tid % 4 >= 2) : (rng.below(2) == 0);
        const double noise = 0.0002 * std::pow(50.0, rng.uniform());  // 0.0002 .. 0.01
        const double tHi = 1.0 + 3.0 * rng.uniform();
        const double tLo = 0.15 + 0.25 * rng.uniform();
        const uint32_t tenBase = 3 + rng.below(12);
        const uint32_t tenRand = 5 + rng.below(15);
        const double tenViol = 0.6 * rng.uniform();
        const uint64_t stagnation = 20000 + 100ULL * (uint64_t)N;
        const uint64_t period = stagnation / 2;
        const int maxKicks = 12 + (int)rng.below(20);

        int best = (int)viol.size();
        bestCol = col;
        publishBest(best);
        uint64_t lastImprove = it, phaseStart = it, lastFlush = it;
        int kicks = 0;
        double T = tHi;

        for (;;) {
            if (viol.empty()) {
                reportSuccess();
                break;
            }
            ++it;
            if ((it & 255) == 0) {
                if (S.stop.load(std::memory_order_relaxed)) break;
                S.iters.fetch_add(it - lastFlush, std::memory_order_relaxed);
                lastFlush = it;
                const double phase = (double)((it - phaseStart) % period) / (double)period;
                T = tHi * std::pow(tLo / tHi, phase);
            }

            if (it - lastImprove > stagnation) {
                if (++kicks > maxKicks) break;  // full restart
                kickFromBest();
                lastImprove = it;
                phaseStart = it;
                T = tHi;
                continue;
            }

            const int cur = (int)viol.size();
            const AP& q = P.aps[viol[rng.below((uint32_t)cur)]];
            int mx = -1, mc = -1;

            if (rng.uniform() < noise) {
                mx = q.p[rng.below(4)];
                mc = (int)rng.below((uint32_t)(k - 1));
                if (mc >= col[mx]) ++mc;
            } else {
                int bestDelta = INT_MAX;
                uint32_t ties = 0;
                for (int j = 0; j < 4; ++j) {
                    const int x = q.p[j];
                    const int32_t* g = &cost[(size_t)x * k];
                    const uint64_t* tb = &tabu[(size_t)x * k];
                    const int cc = col[x];
                    const int base = g[cc];
                    for (int c = 0; c < k; ++c) {
                        if (c == cc) continue;
                        const int delta = g[c] - base;
                        if (delta > bestDelta) continue;
                        if (tb[c] > it && cur + delta >= best) continue;  // tabu, no aspiration
                        if (delta < bestDelta) {
                            bestDelta = delta;
                            ties = 1;
                            mx = x;
                            mc = c;
                        } else if (rng.below(++ties) == 0) {
                            mx = x;
                            mc = c;
                        }
                    }
                }
                if (mx < 0) continue;  // every move tabu; try another violated AP
                if (metropolis && bestDelta > 0 &&
                    rng.uniform() >= std::exp(-(double)bestDelta / T))
                    continue;
            }

            const int oc = col[mx];
            recolor(mx, mc);
            const int now = (int)viol.size();
            tabu[(size_t)mx * k + oc] =
                it + tenBase + rng.below(tenRand) + (uint64_t)(tenViol * std::min(now, 100));

            if (now < best) {
                best = now;
                bestCol = col;
                lastImprove = it;
                kicks = 0;
                publishBest(best);
            } else if (now == best) {
                bestCol = col;  // drift along the plateau so kicks start from varied points
            }
        }
        S.iters.fetch_add(it - lastFlush, std::memory_order_relaxed);
    }
};

// ---------- Main ----------
static bool parseInt(const char* s, long lo, long hi, int& out) {
    char* end = nullptr;
    const long v = std::strtol(s, &end, 10);
    if (end == s || *end != '\0' || v < lo || v > hi) return false;
    out = (int)v;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: %s <k> <N> <threads> <seconds> <out_file>\n", argv[0]);
        return 2;
    }
    Problem P;
    int threads = 0;
    char* end = nullptr;
    const double seconds = std::strtod(argv[4], &end);
    if (!parseInt(argv[1], 1, 255, P.k) || !parseInt(argv[2], 1, 50000, P.N) ||
        !parseInt(argv[3], 0, 4096, threads) || end == argv[4] || *end != '\0' ||
        !(seconds > 0.0)) {
        std::fprintf(stderr,
                     "error: need 1<=k<=255, 1<=N<=50000, 0<=threads<=4096 (0=auto), seconds>0\n");
        return 2;
    }
    if (threads == 0) threads = (int)std::max(1u, std::thread::hardware_concurrency());

    if (P.k < 3 && P.N >= 4) {
        std::printf("INFEASIBLE k=%d N=%d (at least 3 colors are needed)\n", P.k, P.N);
        return 1;
    }

    P.build();
    std::fprintf(stderr, "k=%d N=%d 4-APs=%zu threads=%d limit=%.1fs\n",
                 P.k, P.N, P.aps.size(), threads, seconds);

    Shared S;
    S.outFile = argv[5];

    std::random_device rd;
    uint64_t seed = ((uint64_t)rd() << 32) ^ (uint64_t)rd() ^
                    (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count();

    const auto t0 = Clock::now();
    std::vector<std::thread> pool;
    pool.reserve((size_t)threads);
    for (int t = 0; t < threads; ++t) {
        const uint64_t threadSeed = Rng::splitmix(seed);
        pool.emplace_back([&P, &S, threadSeed, t]() {
            Searcher s(P, S, threadSeed, t);
            s.run();
        });
    }

    double nextReport = 5.0;
    while (!S.stop.load()) {
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
        const double el = std::chrono::duration<double>(Clock::now() - t0).count();
        if (el >= seconds) {
            S.stop.store(true);
            break;
        }
        if (el >= nextReport) {
            const uint64_t n = S.iters.load();
            std::lock_guard<std::mutex> lk(S.io);
            std::fprintf(stderr, "[%.0fs] best=%d iters=%llu (%.2fM/s)\n", el, S.best.load(),
                         (unsigned long long)n, (double)n / el / 1e6);
            nextReport += 5.0;
        }
    }
    for (auto& th : pool) th.join();

    const double el = std::chrono::duration<double>(Clock::now() - t0).count();
    if (S.won.load()) {
        std::fprintf(stderr, "solved in %.3fs, iters=%llu\n", el,
                     (unsigned long long)S.iters.load());
        return S.ioError.load() ? 2 : 0;
    }
    std::printf("FAILED k=%d N=%d best_violations=%d time=%.1fs iters=%llu\n", P.k, P.N,
                S.best.load(), el, (unsigned long long)S.iters.load());
    return 1;
}
