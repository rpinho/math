// solve_819.cpp - multi-threaded local search for Erdos Problem #819.
// Build: g++ -std=c++17 -O3 -march=native -pthread solve_819.cpp -o solve_819
// Usage: ./solve_819 <N> <seconds> <threads> <out_file>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;

static Clock::time_point g_start;
static double g_limit = 0.0;

static double elapsed() {
    return std::chrono::duration<double>(Clock::now() - g_start).count();
}
static bool timeUp() { return elapsed() >= g_limit; }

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
    uint64_t next() {
        const uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return r;
    }
    // Uniform integer in [0, n), n >= 1.
    int below(int n) {
        return static_cast<int>(((next() >> 32) * static_cast<uint64_t>(n)) >> 32);
    }
    double u01() { return static_cast<double>(next() >> 11) * 0x1.0p-53; }
    double range(double a, double b) { return a + (b - a) * u01(); }
};

// ---------------------------------------------------------------- State
// A is kept sorted so every pass touches only the partners with sum <= N.
struct State {
    int N;
    std::vector<int> A;
    std::vector<uint16_t> cnt;   // cnt[s] = #{i <= j : A[i] + A[j] == s}, s <= N
    std::vector<uint8_t> mark;   // membership, stored with offset N
    int distinct = 0;

    explicit State(int n) : N(n), cnt(n + 1, 0), mark(2 * static_cast<size_t>(n) + 1, 0) {}
    State(const State&) = delete;
    State& operator=(const State&) = delete;

    bool has(int v) const { return mark[static_cast<size_t>(v + N)] != 0; }

    // Number of leading elements a of A with a + x <= N.
    int prefix(int x) const {
        return static_cast<int>(std::upper_bound(A.begin(), A.end(), N - x) - A.begin());
    }

    void remove(int x) {
        const int m = prefix(x);
        uint16_t* c = cnt.data() + x;
        const int* a = A.data();
        int d = 0;
        for (int i = 0; i < m; ++i) d += (--c[a[i]] == 0);  // includes x + x
        distinct -= d;
        A.erase(std::lower_bound(A.begin(), A.end(), x));
        mark[static_cast<size_t>(x + N)] = 0;
    }

    void add(int y) {
        A.insert(std::lower_bound(A.begin(), A.end(), y), y);
        mark[static_cast<size_t>(y + N)] = 1;
        const int m = prefix(y);
        uint16_t* c = cnt.data() + y;
        const int* a = A.data();
        int d = 0;
        for (int i = 0; i < m; ++i) d += (c[a[i]]++ == 0);  // includes y + y
        distinct += d;
    }

    // O(K) exact update.
    void replace(int x, int y) {
        remove(x);
        add(y);
    }

    // Exact change in distinct for x -> y, without modifying the state.
    int evalSwap(int x, int y) const {
        const int* a = A.data();
        const int mx = prefix(x), my = prefix(y);
        const uint16_t* cx = cnt.data() + x;
        int loss = 0;
        for (int i = 0; i < mx; ++i) loss += (cx[a[i]] == 1);

        const uint16_t* cy = cnt.data() + y;
        const uint8_t* mk = mark.data() + (N + y - x);  // mk[a] = has(y + a - x)
        int gain = 0;
        for (int i = 0; i < my; ++i) {
            const int v = a[i];
            const int c = cy[v];
            gain += static_cast<int>(v != x) & (static_cast<int>(c == 0) |
                                                (static_cast<int>(c == 1) & mk[v]));
        }
        if (2 * y <= N) {
            const int c = cnt[2 * y];
            gain += (c == 0) || (c == 1 && has(2 * y - x));
        }
        return gain - loss;
    }

    // g[y] = number of new sums obtained by adding y to the current set.
    void allGains(std::vector<uint16_t>& g) const {
        std::fill(g.begin(), g.end(), static_cast<uint16_t>(0));
        constexpr int B = 4096;
        for (int lo = 1; lo <= N; lo += B) {
            const int hi = std::min(N, lo + B - 1);
            for (int a : A) {
                const int e = std::min(hi, N - a);
                if (e < lo) break;
                const int len = e - lo + 1;
                const uint16_t* __restrict c = cnt.data() + a + lo;
                uint16_t* __restrict out = g.data() + lo;
                for (int j = 0; j < len; ++j)
                    out[j] = static_cast<uint16_t>(out[j] + (c[j] == 0));
            }
        }
        for (int y = 1; 2 * y <= N; ++y)
            g[y] = static_cast<uint16_t>(g[y] + (cnt[2 * y] == 0));
    }

    void assign(const std::vector<int>& v) {
        std::fill(cnt.begin(), cnt.end(), static_cast<uint16_t>(0));
        std::fill(mark.begin(), mark.end(), static_cast<uint8_t>(0));
        A.clear();
        distinct = 0;
        for (int x : v) add(x);
    }

    // Move to a sorted target set by applying only the differences.
    void morphTo(const std::vector<int>& target) {
        std::vector<int> out, in;
        std::set_difference(A.begin(), A.end(), target.begin(), target.end(),
                            std::back_inserter(out));
        std::set_difference(target.begin(), target.end(), A.begin(), A.end(),
                            std::back_inserter(in));
        for (int x : out) remove(x);
        for (int y : in) add(y);
    }
};

// ---------------------------------------------------------------- Global best
struct GlobalBest {
    int N, K;
    std::string path;
    std::mutex mtx;
    std::atomic<int> score{-1};
    std::vector<int> best;

    GlobalBest(int n, int k, std::string p) : N(n), K(k), path(std::move(p)) {}

    // Full recomputation; returns -1 if the set is invalid.
    int verify(const std::vector<int>& v) const {
        if (static_cast<int>(v.size()) != K) return -1;
        for (int i = 0; i < K; ++i) {
            if (v[i] < 1 || v[i] > N) return -1;
            if (i > 0 && v[i] <= v[i - 1]) return -1;
        }
        std::vector<uint8_t> seen(static_cast<size_t>(N) + 1, 0);
        int total = 0;
        for (int i = 0; i < K; ++i)
            for (int j = i; j < K; ++j) {
                const int s = v[i] + v[j];
                if (s > N) break;
                if (!seen[s]) {
                    seen[s] = 1;
                    ++total;
                }
            }
        return total;
    }

    bool writeFile() const {
        const std::string tmp = path + ".tmp";
        {
            std::ofstream f(tmp, std::ios::trunc);
            if (!f) return false;
            for (int i = 0; i < K; ++i) {
                if (i) f << ' ';
                f << best[i];
            }
            f << '\n';
            f.flush();
            if (!f) return false;
        }
        return std::rename(tmp.c_str(), path.c_str()) == 0;
    }

    void report(const std::vector<int>& candidate, int claimed, int tid, const char* tag) {
        if (claimed <= score.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lock(mtx);
        if (claimed <= score.load(std::memory_order_relaxed)) return;
        std::vector<int> v(candidate);
        std::sort(v.begin(), v.end());
        const int real = verify(v);
        if (real != claimed) {
            std::fprintf(stderr, "[error] verification failed: claimed %d, recomputed %d (%s)\n",
                         claimed, real, tag);
            return;
        }
        best = std::move(v);
        score.store(real, std::memory_order_relaxed);
        if (!writeFile())
            std::fprintf(stderr, "[error] could not write %s\n", path.c_str());
        std::printf("[%9.2fs] best=%d ratio=%.6f thread=%d phase=%s\n", elapsed(), real,
                    static_cast<double>(real) / N, tid, tag);
        std::fflush(stdout);
    }

    std::vector<int> snapshot() {
        std::lock_guard<std::mutex> lock(mtx);
        return best;
    }
};

// ---------------------------------------------------------------- Worker
class Worker {
public:
    Worker(int n, int k, int id, uint64_t seed, GlobalBest& gb)
        : N(n), K(k), tid(id), rng(seed), G(gb), S(n), gains(static_cast<size_t>(n) + 1, 0) {
        while ((1 << (logW + 1)) <= std::max(1, N / 4)) ++logW;
    }

    void run() {
        for (int r = 0; !timeUp(); ++r) {
            const double pick = rng.u01();
            double factor;
            const bool structuredOk = K >= 8;
            if (r == 0 ? (structuredOk && tid % 2 == 1) : (structuredOk && pick < 0.30)) {
                S.assign(sidonSeed());
                factor = rng.range(0.04, 0.30);
            } else if (r > 0 && pick >= 0.30 && pick < 0.60) {
                std::vector<int> b = G.snapshot();
                if (b.empty()) b = randomSeed();
                S.assign(b);
                factor = rng.range(0.03, 0.15);
            } else {
                S.assign(randomSeed());
                factor = rng.range(0.20, 0.60);
            }
            G.report(S.A, S.distinct, tid, "init");

            static const double kShare[4] = {0.05, 0.10, 0.20, 0.40};
            double dur = std::max(0.05, g_limit * kShare[rng.below(4)]);
            dur = std::min(dur, std::max(0.01, (g_limit - elapsed()) * 0.80));

            anneal(dur, factor);
            ascend();
            G.report(S.A, S.distinct, tid, "ascent");
            iterated(dur * 0.25);
        }
    }

private:
    int N, K, tid;
    Rng rng;
    GlobalBest& G;
    State S;
    std::vector<uint16_t> gains;
    int logW = 0;

    // ---------------- seeds
    void fillRandom(std::vector<int>& v, std::vector<uint8_t>& used) {
        const double p = rng.range(1.0, 2.2), hi = rng.range(0.5, 1.0);
        int fails = 0;
        while (static_cast<int>(v.size()) < K) {
            int y;
            if (fails < 50)
                y = 1 + static_cast<int>((N - 1) * hi * std::pow(rng.u01(), p));
            else
                y = 1 + rng.below(N);
            if (y < 1 || y > N || used[y]) {
                ++fails;
                continue;
            }
            used[y] = 1;
            v.push_back(y);
        }
    }

    std::vector<int> randomSeed() {
        std::vector<int> v;
        std::vector<uint8_t> used(static_cast<size_t>(N) + 1, 0);
        fillRandom(v, used);
        return v;
    }

    static bool isPrime(int p) {
        if (p < 2) return false;
        for (int d = 2; static_cast<long long>(d) * d <= p; ++d)
            if (p % d == 0) return false;
        return true;
    }

    static int primitiveRoot(int p) {
        for (int g = 2; g < p; ++g) {
            long long x = g;
            int ord = 1;
            while (x != 1) {
                x = x * g % p;
                ++ord;
            }
            if (ord == p - 1) return g;
        }
        return 1;
    }

    // Ruzsa's modular Sidon set (mod p(p-1)) under a random affine map,
    // completed by reflected and/or random elements.
    std::vector<int> sidonSeed() {
        const double target = N * rng.range(0.25, 1.0);
        int p = static_cast<int>(std::sqrt(target)) + 2;
        while (p > 5 && (!isPrime(p) || static_cast<double>(p) * (p - 1) > target)) --p;
        const long long M = static_cast<long long>(p) * (p - 1);
        if (p < 5 || M > N) return randomSeed();

        const int g = primitiveRoot(p);
        long long u;
        do {
            u = 1 + rng.below(static_cast<int>(M - 1));
        } while (std::gcd(u, M) != 1);
        const long long t = rng.below(static_cast<int>(M));

        std::vector<int> base;
        long long pw = 1;
        for (int i = 1; i < p; ++i) {
            pw = pw * g % p;
            long long e = (static_cast<long long>(p) * i - (p - 1) * pw) % M;
            if (e < 0) e += M;
            e = (e * u + t) % M;
            base.push_back(static_cast<int>(e) + 1);
        }
        for (int i = static_cast<int>(base.size()) - 1; i > 0; --i)
            std::swap(base[i], base[rng.below(i + 1)]);

        std::vector<int> v;
        std::vector<uint8_t> used(static_cast<size_t>(N) + 1, 0);
        auto push = [&](long long y) {
            if (y >= 1 && y <= N && !used[y] && static_cast<int>(v.size()) < K) {
                used[y] = 1;
                v.push_back(static_cast<int>(y));
            }
        };
        const int keep = std::max(1, static_cast<int>(K * rng.range(0.5, 1.0)));
        for (int i = 0; i < static_cast<int>(base.size()) && i < keep; ++i) push(base[i]);
        if (rng.u01() < 0.5) {
            const long long c = M + rng.below(static_cast<int>(N - M + 1));
            for (int b : base) push(c - b);
        }
        fillRandom(v, used);
        return v;
    }

    // ---------------- move proposal
    bool propose(int& x, int& y) {
        x = S.A[rng.below(K)];
        const int kind = rng.below(10);
        if (kind < 4) {  // log-uniform local shift
            const int d = 1 + rng.below(1 << rng.below(logW + 1));
            y = (rng.next() >> 63) ? x + d : x - d;
        } else if (kind < 7) {  // aim at an uncovered sum
            int s = 0;
            for (int t = 0; t < 8; ++t) {
                s = 1 + rng.below(N);
                if (S.cnt[s] == 0) break;
            }
            y = s - S.A[rng.below(K)];
        } else {
            y = 1 + rng.below(N);
        }
        return y >= 1 && y <= N && !S.has(y);
    }

    bool accept(int delta, double T) {
        if (delta >= 0) return true;
        const double e = delta / T;
        return e > -20.0 && rng.u01() < std::exp(e);
    }

    // ---------------- simulated annealing (leaves S at the best set of the run)
    void anneal(double dur, double factor) {
        double sum = 0.0;
        int neg = 0;
        for (int i = 0; i < 300; ++i) {
            int x, y;
            if (!propose(x, y)) continue;
            const int d = S.evalSwap(x, y);
            if (d < 0) {
                sum -= d;
                ++neg;
            }
        }
        const double T0 = std::max(0.4, factor * (neg ? sum / neg : 1.0));
        const double T1 = std::min(0.15, T0 * 0.5);
        const double logRatio = std::log(T1 / T0);
        const double t0 = elapsed();
        const double maxIters = 500.0 * K * static_cast<double>(N);

        std::vector<int> best = S.A;
        int bestScore = S.distinct;
        double iters = 0.0;

        for (;;) {
            const double now = elapsed();
            if (now >= g_limit) break;
            const double prog = std::max((now - t0) / dur, iters / maxIters);
            if (prog >= 1.0) break;
            const double T = T0 * std::exp(logRatio * prog);

            for (int it = 0; it < 128; ++it) {
                int x, y;
                if (!propose(x, y)) continue;
                if (rng.below(64) != 0) {
                    if (accept(S.evalSwap(x, y), T)) S.replace(x, y);
                } else {  // compound 2-swap
                    const int before = S.distinct;
                    S.replace(x, y);
                    int x2, y2;
                    const bool second = propose(x2, y2);
                    if (second) S.replace(x2, y2);
                    if (!accept(S.distinct - before, T)) {
                        if (second) S.replace(y2, x2);
                        S.replace(y, x);
                    }
                }
                if (S.distinct > bestScore) {
                    bestScore = S.distinct;
                    best = S.A;
                }
            }
            iters += 128.0;
            G.report(best, bestScore, tid, "anneal");
        }
        S.morphTo(best);
    }

    // ---------------- 1-swap steepest ascent
    // With x already removed: best replacement for x and its gain.
    int bestReplacement(int x, int& yOut) {
        S.allGains(gains);
        for (int a : S.A) gains[a] = 0;
        gains[x] = 0;
        uint16_t m = 0;
        for (int y = 1; y <= N; ++y) m = std::max(m, gains[y]);
        yOut = 0;
        if (m == 0) return 0;
        int y = 1 + rng.below(N);  // random tie-breaking
        while (gains[y] != m) y = (y == N) ? 1 : y + 1;
        yOut = y;
        return m;
    }

    void ascend() {
        const bool full = static_cast<double>(N) * K * K <= 3e8;
        bool improved = true;
        while (improved && !timeUp()) {
            improved = false;
            std::vector<int> order = S.A;
            for (int i = K - 1; i > 0; --i) std::swap(order[i], order[rng.below(i + 1)]);

            int bestDelta = 0, bx = 0, by = 0;
            for (int x : order) {
                if (timeUp()) break;
                const int before = S.distinct;
                S.remove(x);
                const int loss = before - S.distinct;
                int y = 0;
                const int delta = bestReplacement(x, y) - loss;
                if (!full && y != 0 && delta > 0) {
                    // Large instances: take the steepest swap for this x at once.
                    S.add(y);
                    improved = true;
                    continue;
                }
                S.add(x);
                if (y != 0 && delta > bestDelta) {
                    bestDelta = delta;
                    bx = x;
                    by = y;
                }
            }
            if (full && bestDelta > 0) {
                S.replace(bx, by);
                improved = true;
            }
            G.report(S.A, S.distinct, tid, "ascent");
        }
    }

    // ---------------- iterated local search with 2-swap kicks
    void iterated(double dur) {
        const double t0 = elapsed();
        std::vector<int> base = S.A;
        int baseScore = S.distinct;
        const int maxStall = 40 + 4 * K;
        int stall = 0;
        while (stall < maxStall && !timeUp() && elapsed() - t0 < dur) {
            for (int done = 0, tries = 0; done < 2 && tries < 200; ++tries) {
                // Keep the least damaging of a few proposals as the kick.
                int bx = 0, by = 0, bd = 0;
                for (int c = 0; c < 8; ++c) {
                    int x, y;
                    if (!propose(x, y)) continue;
                    const int d = S.evalSwap(x, y);
                    if (by == 0 || d > bd) {
                        bd = d;
                        bx = x;
                        by = y;
                    }
                }
                if (by != 0) {
                    S.replace(bx, by);
                    ++done;
                }
            }
            G.report(S.A, S.distinct, tid, "2-swap");
            ascend();
            if (S.distinct >= baseScore) {
                stall = (S.distinct > baseScore) ? 0 : stall + 1;
                baseScore = S.distinct;
                base = S.A;
            } else {
                ++stall;
                S.morphTo(base);
            }
        }
    }
};

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <N> <seconds> <threads> <out_file>\n", argv[0]);
        return 1;
    }
    const long long nArg = std::atoll(argv[1]);
    g_limit = std::atof(argv[2]);
    int threads = std::atoi(argv[3]);
    const std::string path = argv[4];

    if (nArg < 1 || nArg > 500000000LL) {
        std::fprintf(stderr, "N must be in [1, 500000000]\n");
        return 1;
    }
    if (!(g_limit > 0.0)) {
        std::fprintf(stderr, "seconds must be positive\n");
        return 1;
    }
    if (threads <= 0) threads = std::max(1u, std::thread::hardware_concurrency());

    const int N = static_cast<int>(nArg);
    long long k = static_cast<long long>(std::sqrt(static_cast<double>(N)));
    while (k * k > N) --k;
    while ((k + 1) * (k + 1) <= N) ++k;
    const int K = static_cast<int>(k);

    g_start = Clock::now();
    std::printf("N=%d K=%d seconds=%.2f threads=%d out=%s\n", N, K, g_limit, threads,
                path.c_str());
    std::fflush(stdout);

    GlobalBest G(N, K, path);
    {
        // Guarantee a valid output file from the start.
        std::vector<int> v(K);
        std::iota(v.begin(), v.end(), 1);
        G.report(v, G.verify(v), -1, "trivial");
    }

    if (N > K) {
        std::random_device rd;
        const uint64_t seed =
            (static_cast<uint64_t>(rd()) << 32) ^ rd() ^
            static_cast<uint64_t>(
                std::chrono::high_resolution_clock::now().time_since_epoch().count());
        std::vector<std::thread> pool;
        pool.reserve(threads);
        for (int t = 0; t < threads; ++t)
            pool.emplace_back([&G, N, K, t, seed] {
                Worker w(N, K, t, seed + 0xD1B54A32D192ED03ULL * static_cast<uint64_t>(t + 1), G);
                w.run();
            });
        for (auto& th : pool) th.join();
    }

    const int finalScore = G.verify(G.best);
    std::printf("[%9.2fs] done N=%d K=%d best=%d ratio=%.6f verified=%s\n", elapsed(), N, K,
                finalScore, static_cast<double>(finalScore) / N,
                finalScore == G.score.load() ? "yes" : "NO");
    return finalScore == G.score.load() ? 0 : 2;
}
