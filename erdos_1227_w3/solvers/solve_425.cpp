// solve_425.cpp - Erdos Problem #425 / OEIS A400464
//
// Find a large A in {1..N} such that all products a*b (a<b, both in A) are distinct.
//
// Build: clang++ -O3 -std=c++17 -pthread solve_425.cpp -o solve_425
// Usage: ./solve_425 <N> <seconds> <threads> <output_file>
//
// This is a heuristic search: best_K is a verified lower bound. It is only proven
// optimal when the program says so (tiny N).
//
// If <output_file> already holds a valid set for this N, it is used as the starting
// record, so a rerun never replaces a better result with a worse one.
//
// State per thread, for the current core set A (locked primes excluded):
//   freq[p] = number of pairs a<b in A with a*b = p
//   W[u]    = sum of freq[a*u] over a in A, a != u
//   conflicts = sum over p of C(freq[p], 2)
// Hence adding u changes conflicts by +W[u], and removing u by -(W[u] - (|A|-1)).
// W is kept up to date using precomputed factor pairs of every product.
//
// Memory: about 6*N^2 bytes shared plus 2*N^2 bytes per thread.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <fstream>
#include <memory>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using std::vector;
using Clock = std::chrono::steady_clock;

static constexpr int MAX_N = 20000;

// ---------------------------------------------------------------- RNG
struct Rng {
    uint64_t s[4];
    explicit Rng(uint64_t seed) {
        for (auto& v : s) {
            seed += 0x9E3779B97F4A7C15ULL;
            uint64_t z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            v = z ^ (z >> 31);
        }
    }
    static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    uint64_t next() {  // xoshiro256**
        const uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return r;
    }
    uint32_t next32() { return static_cast<uint32_t>(next() >> 32); }
    uint32_t below(size_t n) {
        return static_cast<uint32_t>(
            (static_cast<uint64_t>(next32()) * static_cast<uint64_t>(n)) >> 32);
    }
    double real() { return static_cast<double>(next() >> 11) * 0x1.0p-53; }
};

// ---------------------------------------------------------------- Independent check
// Does not use any search state: recomputes every product from scratch.
static bool verifySet(int N, vector<int> a) {
    std::sort(a.begin(), a.end());
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] < 1 || a[i] > N) return false;
        if (i > 0 && a[i] == a[i - 1]) return false;
    }
    vector<uint64_t> prod;
    prod.reserve(a.size() * (a.size() + 1) / 2);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = i + 1; j < a.size(); ++j)
            prod.push_back(static_cast<uint64_t>(a[i]) * static_cast<uint64_t>(a[j]));
    std::sort(prod.begin(), prod.end());
    return std::adjacent_find(prod.begin(), prod.end()) == prod.end();
}

// ---------------------------------------------------------------- Shared read-only data
struct FactorPair {
    uint16_t y, z;
};

struct Problem {
    int N;
    vector<uint8_t> isPrime, isLocked;
    vector<int> universe;    // searchable elements
    vector<int> lockedList;  // primes in (N/2, N]
    vector<uint32_t> off;    // CSR offsets by product
    vector<FactorPair> pairs;

    explicit Problem(int n) : N(n), isPrime(n + 1, 1), isLocked(n + 1, 0) {
        isPrime[0] = 0;
        isPrime[1] = 0;
        for (int i = 2; static_cast<int64_t>(i) * i <= N; ++i)
            if (isPrime[i])
                for (int j = i * i; j <= N; j += i) isPrime[j] = 0;

        for (int v = 1; v <= N; ++v) {
            if (isPrime[v] && 2 * v > N) {
                isLocked[v] = 1;
                lockedList.push_back(v);
            } else {
                universe.push_back(v);
            }
        }

        const uint64_t M = static_cast<uint64_t>(N) * static_cast<uint64_t>(N);
        off.assign(M + 2, 0);
        const size_t u = universe.size();
        for (size_t i = 0; i < u; ++i)
            for (size_t j = i + 1; j < u; ++j)
                ++off[static_cast<uint64_t>(universe[i]) * static_cast<uint64_t>(universe[j]) + 1];
        for (uint64_t p = 1; p <= M + 1; ++p) off[p] += off[p - 1];
        pairs.resize(off[M + 1]);
        for (size_t i = 0; i < u; ++i)
            for (size_t j = i + 1; j < u; ++j) {
                const uint64_t p =
                    static_cast<uint64_t>(universe[i]) * static_cast<uint64_t>(universe[j]);
                pairs[off[p]++] = {static_cast<uint16_t>(universe[i]),
                                   static_cast<uint16_t>(universe[j])};
            }
        // Filling advanced each start to the next start; shift back.
        for (uint64_t p = M; p >= 1; --p) off[p] = off[p - 1];
        off[0] = 0;
    }
};

// ---------------------------------------------------------------- Global record
struct Global {
    const Problem& P;
    std::string path;
    Clock::time_point start;
    std::atomic<bool> stop{false};
    std::atomic<bool> proven{false};
    std::atomic<int> best{0};  // size of the full set, locked primes included
    std::mutex mu;
    vector<int> bestCore;
    vector<int> bestFull;
    bool saved = false;

    Global(const Problem& p, std::string out)
        : P(p), path(std::move(out)), start(Clock::now()) {}

    double elapsed() const {
        return std::chrono::duration<double>(Clock::now() - start).count();
    }

    // Caller holds mu. Writes to a temp file, then renames over the target.
    bool writeBest() {
        const std::string tmp = path + ".tmp";
        {
            std::ofstream f(tmp, std::ios::trunc);
            if (!f) return false;
            for (size_t i = 0; i < bestFull.size(); ++i) {
                if (i) f << ' ';
                f << bestFull[i];
            }
            f << '\n';
            f.flush();
            if (!f) return false;
        }
        return std::rename(tmp.c_str(), path.c_str()) == 0;
    }

    // Returns false only if the independent verification fails.
    bool record(const vector<int>& core) {
        vector<int> full = core;
        full.insert(full.end(), P.lockedList.begin(), P.lockedList.end());
        std::sort(full.begin(), full.end());
        if (!verifySet(P.N, full)) {
            std::lock_guard<std::mutex> g(mu);
            std::fprintf(stderr, "ERROR: self-check rejected a candidate of size %zu\n",
                         full.size());
            return false;
        }
        std::lock_guard<std::mutex> g(mu);
        if (static_cast<int>(full.size()) <= best.load()) return true;
        bestCore = core;
        bestFull = std::move(full);
        saved = writeBest();
        best.store(static_cast<int>(bestFull.size()));
        std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d (verified%s)\n", elapsed(), P.N,
                     best.load(), saved ? ", saved" : ", SAVE FAILED");
        return true;
    }

    vector<int> getBestCore() {
        std::lock_guard<std::mutex> g(mu);
        return bestCore;
    }
};

// ---------------------------------------------------------------- Per-thread search
class Searcher {
public:
    Searcher(const Problem& p, Global& g, int id, uint64_t seed)
        : P(p), G(g), N(p.N), id_(id), rng(seed),
          freq(static_cast<uint64_t>(p.N) * static_cast<uint64_t>(p.N) + 1, 0),
          W(p.N + 1, 0), in(p.N + 1, 0), pos(p.N + 1, 0), tabuUntil(p.N + 1, 0) {
        out = P.universe;
        for (size_t i = 0; i < out.size(); ++i) pos[out[i]] = static_cast<int>(i);
    }

    void run() {
        greedyInit(id_ % 4 != 3);
        feasible();

        const int lockedCount = static_cast<int>(P.lockedList.size());
        const int uSize = static_cast<int>(P.universe.size());
        vector<int> home;
        int64_t homeConf = 0;
        int homeTarget = -1;
        int fails = 0;

        while (!G.stop.load(std::memory_order_relaxed)) {
            targetFull = G.best.load() + 1;
            const int k = targetFull - lockedCount;
            if (k > uSize) {  // everything is already in A
                G.proven.store(true);
                G.stop.store(true);
                break;
            }
            if (homeTarget != k) {
                if (rng.below(2) == 0) loadSet(G.getBestCore());
                adjustTo(k);
                home = mem;
                homeConf = conflicts;
                homeTarget = k;
                fails = 0;
            }
            if (conflicts == 0) {
                feasible();
                homeTarget = -1;
                continue;
            }
            if (out.empty()) {  // the whole universe collides, so K-1 is optimal
                G.proven.store(true);
                G.stop.store(true);
                break;
            }

            epochBest = conflicts;
            epochSet = mem;
            // Restart lengths are heavy-tailed: 1x half the time, up to 64x.
            int level = 0;
            while (level < 6 && (rng.next32() & 1u)) ++level;
            const int64_t scale = int64_t{1} << level;
            if (rng.below(3) == 0) {
                tabuEpoch(scale * (2000 + 10 * static_cast<int64_t>(uSize)));
            } else {
                const int64_t nb =
                    static_cast<int64_t>(mem.size()) * static_cast<int64_t>(out.size());
                annealEpoch(scale * std::max<int64_t>(20000, 4 * nb));
            }

            if (conflicts == 0) {
                feasible();
                homeTarget = -1;
                continue;
            }
            if (interrupted()) continue;

            // Iterated local search: accept equal or better, else return home and kick.
            if (epochBest <= homeConf) {
                fails = (epochBest < homeConf) ? 0 : fails + 1;
                home = epochSet;
                homeConf = epochBest;
            } else {
                ++fails;
            }
            if (fails > 20) {
                fails = 0;
                if (rng.below(2) == 0) {
                    loadSet(G.getBestCore());
                } else {
                    loadSet({});
                    greedyInit(rng.below(4) != 0);
                }
                adjustTo(k);
                home = mem;
                homeConf = conflicts;
            } else {
                loadSet(home);
                kick();
            }
        }
    }

private:
    const Problem& P;
    Global& G;
    const int N;
    const int id_;
    Rng rng;

    vector<uint16_t> freq;
    vector<int32_t> W;
    vector<uint8_t> in;
    vector<int> pos;  // index in mem if a member, else index in out
    vector<int> mem, out;
    int64_t conflicts = 0;

    vector<int64_t> tabuUntil;
    int64_t tick = 0;
    vector<int> hot;  // members involved in at least one collision

    int targetFull = 0;
    int64_t epochBest = 0;
    vector<int> epochSet;

    bool interrupted() const {
        return G.stop.load(std::memory_order_relaxed) ||
               G.best.load(std::memory_order_relaxed) >= targetFull;
    }

    // ---- exact incremental updates
    void strideUpdate(int x, int sign) {
        const int32_t keep = W[x];
        const uint16_t* f = freq.data();
        int32_t* w = W.data();
        uint64_t p = 0;
        for (int u = 1; u <= N; ++u) {
            p += static_cast<uint64_t>(x);
            w[u] += sign * static_cast<int32_t>(f[p]);
        }
        W[x] = keep;  // u == x is not a product of distinct elements
    }

    template <int Sign>
    void productUpdate(int x) {
        const uint32_t* off = P.off.data();
        const FactorPair* pr = P.pairs.data();
        const uint8_t* inA = in.data();
        int32_t* w = W.data();
        uint16_t* f = freq.data();
        for (const int a : mem) {
            const uint64_t p = static_cast<uint64_t>(a) * static_cast<uint64_t>(x);
            f[p] = static_cast<uint16_t>(f[p] + Sign);
            for (uint32_t i = off[p], e = off[p + 1]; i < e; ++i) {
                const int y = pr[i].y, z = pr[i].z;
                w[y] += Sign * static_cast<int32_t>(inA[z]);
                w[z] += Sign * static_cast<int32_t>(inA[y]);
            }
        }
    }

    static void eraseAt(vector<int>& v, vector<int>& where, int x) {
        const int i = where[x], last = v.back();
        v[i] = last;
        where[last] = i;
        v.pop_back();
    }

    void add(int x) {
        conflicts += W[x];
        productUpdate<+1>(x);  // mem does not contain x yet
        strideUpdate(x, +1);
        eraseAt(out, pos, x);
        pos[x] = static_cast<int>(mem.size());
        mem.push_back(x);
        in[x] = 1;
    }

    void remove(int x) {
        conflicts -= W[x] - (static_cast<int64_t>(mem.size()) - 1);
        eraseAt(mem, pos, x);
        pos[x] = static_cast<int>(out.size());
        out.push_back(x);
        in[x] = 0;
        strideUpdate(x, -1);
        productUpdate<-1>(x);  // mem no longer contains x
    }

    void rebuild() {
        const vector<int> keep = mem;
        std::fill(freq.begin(), freq.end(), uint16_t{0});
        std::fill(W.begin(), W.end(), 0);
        std::fill(in.begin(), in.end(), uint8_t{0});
        mem.clear();
        out = P.universe;
        for (size_t i = 0; i < out.size(); ++i) pos[out[i]] = static_cast<int>(i);
        conflicts = 0;
        for (const int x : keep) add(x);
    }

    // ---- set-level helpers
    void loadSet(const vector<int>& target) {
        vector<uint8_t> want(N + 1, 0);
        for (const int x : target) want[x] = 1;
        const vector<int> cur = mem;
        for (const int x : cur)
            if (!want[x]) remove(x);
        for (const int x : target)
            if (!in[x]) add(x);
    }

    int minOutside() {
        int bestY = -1, ties = 0;
        int32_t bw = INT32_MAX;
        for (const int y : out) {
            const int32_t w = W[y];
            if (w < bw) {
                bw = w;
                bestY = y;
                ties = 1;
            } else if (w == bw && rng.below(static_cast<size_t>(++ties)) == 0) {
                bestY = y;
            }
        }
        return bestY;
    }

    int maxInside() {
        int bestX = -1, ties = 0;
        int32_t bw = INT32_MIN;
        for (const int x : mem) {
            const int32_t w = W[x];
            if (w > bw) {
                bw = w;
                bestX = x;
                ties = 1;
            } else if (w == bw && rng.below(static_cast<size_t>(++ties)) == 0) {
                bestX = x;
            }
        }
        return bestX;
    }

    void adjustTo(int k) {
        while (static_cast<int>(mem.size()) > k) remove(maxInside());
        while (static_cast<int>(mem.size()) < k && !out.empty()) add(minOutside());
    }

    void shuffle(vector<int>& v) {
        for (size_t i = v.size(); i > 1; --i) std::swap(v[i - 1], v[rng.below(i)]);
    }

    void greedyInit(bool primesFirst) {
        vector<int> order = P.universe;
        shuffle(order);
        if (primesFirst)
            std::stable_partition(order.begin(), order.end(),
                                  [&](int v) { return P.isPrime[v] != 0; });
        for (const int x : order)
            if (!in[x] && W[x] == 0) add(x);
    }

    // Called with conflicts == 0: extend for free, then verify and record.
    void feasible() {
        while (!out.empty()) {
            const int y = minOutside();
            if (W[y] != 0) break;
            add(y);
        }
        const int full = static_cast<int>(mem.size() + P.lockedList.size());
        if (full > G.best.load() && !G.record(mem)) rebuild();
    }

    void kick() {
        const int k = static_cast<int>(mem.size());
        if (k == 0 || out.empty()) return;
        const int r = 1 + static_cast<int>(rng.below(static_cast<size_t>(std::max(1, k / 10))));
        for (int i = 0; i < r; ++i) {
            const int x = mem[rng.below(mem.size())];
            int y = out[rng.below(out.size())];
            for (int j = 0; j < 3; ++j) {
                const int c = out[rng.below(out.size())];
                if (W[c] < W[y]) y = c;
            }
            remove(x);
            add(y);
        }
    }

    void noteBest() {
        if (conflicts < epochBest) {
            epochBest = conflicts;
            epochSet = mem;
        }
    }

    void buildHot() {
        hot.clear();
        const int32_t base = static_cast<int32_t>(mem.size()) - 1;
        for (const int x : mem)
            if (W[x] > base) hot.push_back(x);
    }

    // ---- conflict-directed tabu search
    void tabuEpoch(int64_t iters) {
        for (int64_t it = 0; it < iters; ++it) {
            if (conflicts == 0 || interrupted()) return;
            ++tick;
            buildHot();

            int x = -1;
            const uint32_t r = rng.below(512);
            if (r == 0) {
                x = mem[rng.below(mem.size())];  // rare random perturbation
            } else if (r >= 128) {
                int32_t bw = INT32_MIN;
                int ties = 0;
                for (const int c : hot) {
                    if (tabuUntil[c] > tick) continue;
                    if (W[c] > bw) {
                        bw = W[c];
                        x = c;
                        ties = 1;
                    } else if (W[c] == bw && rng.below(static_cast<size_t>(++ties)) == 0) {
                        x = c;
                    }
                }
            }
            if (x < 0) x = hot[rng.below(hot.size())];
            remove(x);

            int y = -1, ties = 0;
            int32_t bw = INT32_MAX;
            for (const int c : out) {
                const int32_t w = W[c];
                if (w > bw || c == x) continue;
                if (tabuUntil[c] > tick && conflicts + w >= epochBest) continue;
                if (w < bw) {
                    bw = w;
                    y = c;
                    ties = 1;
                } else if (rng.below(static_cast<size_t>(++ties)) == 0) {
                    y = c;
                }
            }
            if (y < 0) y = out[rng.below(out.size())];
            add(y);

            const int64_t outTenure = 6 + rng.below(10) + std::min<int64_t>(conflicts, 20);
            tabuUntil[x] = tick + std::min<int64_t>(
                                      outTenure, 1 + static_cast<int64_t>(out.size()) / 2);
            tabuUntil[y] = tick + 1 + rng.below(mem.size() / 8 + 1);
            noteBest();
        }
    }

    // Exact change in conflicts for swapping member x with non-member y.
    // Returns a value > limit as soon as the swap is known to exceed limit.
    int64_t swapDelta(int x, int y, int64_t limit) {
        const int64_t gain = W[x] - (static_cast<int64_t>(mem.size()) - 1);
        const int64_t d =
            static_cast<int64_t>(W[y]) -
            static_cast<int64_t>(freq[static_cast<uint64_t>(x) * static_cast<uint64_t>(y)]) -
            gain;
        // Products a*y that equal x*b lose one occurrence when x leaves:
        // a = x' t, b = y' t with x' = x/g, y' = y/g.
        const int g = std::gcd(x, y);
        const int xs = x / g, ys = y / g;
        const int tmax = N / std::max(xs, ys);
        if (d - tmax > limit) return d - tmax;
        in[x] = 0;
        int corr = 0;
        const uint8_t* inA = in.data();
        for (int t = 1, a = xs, b = ys; t <= tmax; ++t, a += xs, b += ys)
            corr += inA[a] & inA[b];
        in[x] = 1;
        return d - corr;
    }

    // ---- simulated annealing over swaps; rejected proposals cost no updates
    void annealEpoch(int64_t steps) {
        static constexpr int DMAX = 16;
        const double tHi = 0.30 + 0.50 * rng.real();
        const double tLo = 0.10 + 0.12 * rng.real();
        const double ratio = std::log(tLo / tHi);
        double accept[DMAX + 1] = {};
        bool hotDirty = true;

        for (int64_t s = 0; s < steps; ++s) {
            if ((s & 1023) == 0) {
                if (interrupted()) return;
                const double T =
                    tHi * std::exp(ratio * static_cast<double>(s) / static_cast<double>(steps));
                for (int d = 0; d <= DMAX; ++d) accept[d] = std::exp(-d / T);
            }
            int x;
            if (rng.next32() & 1u) {
                if (hotDirty) {
                    buildHot();
                    hotDirty = false;
                }
                x = hot[rng.below(hot.size())];
            } else {
                x = mem[rng.below(mem.size())];
            }
            const int y = out[rng.below(out.size())];
            const int64_t d = swapDelta(x, y, DMAX);
            if (d > DMAX) continue;
            if (d > 0 && rng.real() >= accept[d]) continue;

            remove(x);
            add(y);
            hotDirty = true;
            noteBest();
            if (conflicts == 0) return;
        }
    }
};

// ---------------------------------------------------------------- Main
static void loadExisting(Global& G) {
    std::ifstream f(G.path);
    if (!f) return;
    vector<int> all;
    long long v;
    while (f >> v) {
        if (v < 1 || v > G.P.N) {
            std::fprintf(stderr, "Existing %s is not a set for N=%d; ignoring it\n",
                         G.path.c_str(), G.P.N);
            return;
        }
        all.push_back(static_cast<int>(v));
    }
    f.close();
    if (all.empty()) return;
    if (!verifySet(G.P.N, all)) {
        std::fprintf(stderr, "Existing %s is not a valid set; ignoring it\n", G.path.c_str());
        return;
    }
    vector<int> core;
    for (const int x : all)
        if (!G.P.isLocked[x]) core.push_back(x);
    std::fprintf(stderr, "Starting from existing valid set in %s\n", G.path.c_str());
    G.record(core);
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "Usage: %s <N> <seconds> <threads> <output_file>\n", argv[0]);
        return 2;
    }
    char *e1 = nullptr, *e2 = nullptr, *e3 = nullptr;
    const long nArg = std::strtol(argv[1], &e1, 10);
    const double seconds = std::strtod(argv[2], &e2);
    const long tArg = std::strtol(argv[3], &e3, 10);
    if (e1 == argv[1] || *e1 || e2 == argv[2] || *e2 || e3 == argv[3] || *e3 || nArg < 1 ||
        nArg > MAX_N || !(seconds > 0) || tArg < 1 || tArg > 1024) {
        std::fprintf(stderr, "Invalid arguments: need 1 <= N <= %d, seconds > 0, "
                             "1 <= threads <= 1024\n", MAX_N);
        return 2;
    }
    const int N = static_cast<int>(nArg);
    const int threads = static_cast<int>(tArg);

    try {
        const Problem P(N);
        Global G(P, argv[4]);
        std::fprintf(stderr, "N=%d threads=%d locked_primes=%zu searchable=%zu\n", N, threads,
                     P.lockedList.size(), P.universe.size());
        loadExisting(G);

        std::random_device rd;
        const uint64_t seed =
            (static_cast<uint64_t>(rd()) << 32) ^ static_cast<uint64_t>(rd());
        vector<std::unique_ptr<Searcher>> searchers;
        for (int i = 0; i < threads; ++i)
            searchers.push_back(std::make_unique<Searcher>(
                P, G, i, seed + 0xD1342543DE82EF95ULL * static_cast<uint64_t>(i + 1)));

        G.start = Clock::now();
        vector<std::thread> pool;
        pool.reserve(static_cast<size_t>(threads));
        for (auto& s : searchers) pool.emplace_back([p = s.get()] { p->run(); });

        double nextReport = 5.0;
        while (!G.stop.load()) {
            const double t = G.elapsed();
            if (t >= seconds) {
                G.stop.store(true);
                break;
            }
            if (t >= nextReport) {
                std::lock_guard<std::mutex> g(G.mu);
                std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d (searching K=%d)\n", t, N,
                             G.best.load(), G.best.load() + 1);
                nextReport = t + 5.0;
            }
            const double waitMs = std::min(20.0, (seconds - t) * 1000.0);
            std::this_thread::sleep_for(std::chrono::duration<double, std::milli>(waitMs));
        }
        for (auto& th : pool) th.join();

        std::lock_guard<std::mutex> g(G.mu);
        if (!G.saved) G.saved = G.writeBest();
        const bool ok = !G.bestFull.empty() && verifySet(N, G.bestFull);
        std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d FINAL verified=%s saved=%s%s\n",
                     G.elapsed(), N, G.best.load(), ok ? "yes" : "NO", G.saved ? "yes" : "NO",
                     G.proven.load() ? " (proven optimal)" : "");
        return ok && G.saved ? 0 : 1;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "Fatal: %s\n", e.what());
        return 1;
    }
}
