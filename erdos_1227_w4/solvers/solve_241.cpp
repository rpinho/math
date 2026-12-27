// solve_241.cpp - multi-threaded local search for B_3 sets (Erdos Problem #241)
//
// Build: g++ -O3 -march=native -std=c++17 -pthread solve_241.cpp -o solve_241
//        (clang++ accepts the same flags; use -mcpu=native if -march=native fails)
// Usage: ./solve_241 <N> <K> <seconds> <threads> <out_file>
// Exit:  0 = solution verified and written, 1 = not found in time,
//        2 = bad arguments or impossible by counting, 3 = internal/I-O error
//
// Cost = sum over s of cnt[s]*(cnt[s]-1)/2, i.e. the number of colliding triple pairs.
//
// The triples containing x = A[idx] are x + (any 2-multiset of A, x included), so
// looping over i <= j of x + A[i] + A[j] visits each exactly once, K*(K+1)/2 in all.
// This covers (x,x,x), (x,x,y), (x,y,z) and also (x,y,y), which is needed to reach
// that total.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;
using i64 = std::int64_t;
using u64 = std::uint64_t;

static constexpr i64 INF = std::numeric_limits<i64>::max();

// ---------------------------------------------------------------- RNG
struct Rng {
    u64 s[4];
    static u64 splitmix(u64& x) {
        u64 z = (x += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    explicit Rng(u64 seed) {
        for (auto& v : s) v = splitmix(seed);
    }
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        const u64 r = rotl(s[1] * 5, 7) * 9;
        const u64 t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return r;
    }
    // Uniform-enough integer in [0, n), n < 2^32
    int below(int n) {
        return static_cast<int>(((next() >> 32) * static_cast<u64>(n)) >> 32);
    }
    // Uniform in (0, 1]
    double unit() {
        return (static_cast<double>(next() >> 11) + 1.0) * (1.0 / 9007199254740992.0);
    }
};

// ---------------------------------------------------------------- Verification
// Independent of the incremental state: recomputes everything from scratch.
static bool verifyB3(const std::vector<int>& A, int N, int K) {
    if (static_cast<int>(A.size()) != K) return false;
    for (int i = 0; i < K; ++i) {
        if (A[i] < 1 || A[i] > N) return false;
        if (i > 0 && A[i] <= A[i - 1]) return false;
    }
    std::vector<i64> sums;
    const i64 expected = static_cast<i64>(K) * (K + 1) * (K + 2) / 6;
    sums.reserve(static_cast<std::size_t>(expected));
    for (int i = 0; i < K; ++i)
        for (int j = i; j < K; ++j)
            for (int k = j; k < K; ++k)
                sums.push_back(static_cast<i64>(A[i]) + A[j] + A[k]);
    if (static_cast<i64>(sums.size()) != expected) return false;
    std::sort(sums.begin(), sums.end());
    return std::adjacent_find(sums.begin(), sums.end()) == sums.end();
}

// ---------------------------------------------------------------- Shared state
struct Shared {
    int N = 0;
    int K = 0;
    Clock::time_point deadline;
    std::atomic<bool> found{false};
    std::atomic<bool> timeUp{false};
    std::atomic<i64> bestCost{INF};
    std::atomic<u64> totalMoves{0};
    std::atomic<u64> totalRestarts{0};
    std::mutex mtx;
    std::vector<int> solution;

    bool stopped() const {
        return found.load(std::memory_order_relaxed) ||
               timeUp.load(std::memory_order_relaxed);
    }
    bool checkClock() {
        if (Clock::now() >= deadline) timeUp.store(true, std::memory_order_relaxed);
        return stopped();
    }
    void reportCost(i64 c) {
        i64 cur = bestCost.load(std::memory_order_relaxed);
        while (c < cur &&
               !bestCost.compare_exchange_weak(cur, c, std::memory_order_relaxed)) {
        }
    }
};

// ---------------------------------------------------------------- Search state
class Searcher {
public:
    Searcher(Shared& shared, u64 seed)
        : sh(shared), N(shared.N), K(shared.K), rng(seed),
          a(static_cast<std::size_t>(shared.K)),
          in(static_cast<std::size_t>(shared.N) + 1, 0),
          cnt(3 * static_cast<std::size_t>(shared.N) + 1, 0) {}

    void run() {
        std::vector<int> best;
        u64 restart = 0;
        while (!sh.stopped()) {
            const bool reheat = !best.empty() && rng.below(2) == 0;
            if (reheat) {
                a = best;
            } else {
                randomSet();
            }
            rebuild();
            sh.totalRestarts.fetch_add(1, std::memory_order_relaxed);
            anneal(best, restart, reheat);
            ++restart;
        }
        sh.totalMoves.fetch_add(moves, std::memory_order_relaxed);
    }

private:
    Shared& sh;
    const int N;
    const int K;
    Rng rng;
    std::vector<int> a;
    std::vector<std::uint8_t> in;
    std::vector<std::uint32_t> cnt;
    i64 cost = 0;
    u64 moves = 0;

    void randomSet() {
        std::fill(in.begin(), in.end(), std::uint8_t{0});
        for (int i = 0; i < K; ++i) {
            int x;
            do {
                x = 1 + rng.below(N);
            } while (in[x]);
            in[x] = 1;
            a[i] = x;
        }
    }

    // Full O(N + K^3) recomputation of membership, counts and cost from a[].
    void rebuild() {
        std::fill(in.begin(), in.end(), std::uint8_t{0});
        std::fill(cnt.begin(), cnt.end(), 0u);
        cost = 0;
        for (int v : a) in[v] = 1;
        for (int i = 0; i < K; ++i)
            for (int j = i; j < K; ++j)
                for (int k = j; k < K; ++k)
                    cost += cnt[a[i] + a[j] + a[k]]++;
    }

    // Remove every triple containing a[idx]. a[idx] keeps its value.
    void removeTriples(int idx) {
        const int* A = a.data();
        std::uint32_t* C = cnt.data();
        const int x = A[idx];
        i64 c = cost;
        for (int i = 0; i < K; ++i) {
            std::uint32_t* row = C + x + A[i];
            for (int j = i; j < K; ++j) c -= --row[A[j]];
        }
        cost = c;
    }

    // Set a[idx] = x and add its triples. Adding only ever raises the cost, so once
    // the limit is exceeded the move is certain to fail: undo and return false.
    bool addTriples(int idx, int x, i64 limit) {
        a[idx] = x;
        const int* A = a.data();
        std::uint32_t* C = cnt.data();
        i64 c = cost;
        for (int i = 0; i < K; ++i) {
            std::uint32_t* row = C + x + A[i];
            for (int j = i; j < K; ++j) c += row[A[j]]++;
            if (c > limit) {
                for (int r = 0; r <= i; ++r) {
                    std::uint32_t* undo = C + x + A[r];
                    for (int j = r; j < K; ++j) --undo[A[j]];
                }
                return false;
            }
        }
        cost = c;
        return true;
    }

    // Prefer an element of a colliding triple, found by sampling random triples.
    int pickIndex(bool focused) {
        if (focused) {
            for (int t = 0; t < 48; ++t) {
                const int i = rng.below(K), j = rng.below(K), k = rng.below(K);
                if (cnt[a[i] + a[j] + a[k]] > 1) {
                    const int w = rng.below(3);
                    return w == 0 ? i : (w == 1 ? j : k);
                }
            }
        }
        return rng.below(K);
    }

    // Candidate not in A: half local shifts, half uniform over [1, N].
    int pickCandidate(int old) {
        if (rng.next() >> 63) {
            const int width = (rng.next() >> 63) ? 3 : std::max(3, N / 40);
            for (int t = 0; t < 4; ++t) {
                const int d = 1 + rng.below(width);
                const int x = (rng.next() >> 63) ? old + d : old - d;
                if (x >= 1 && x <= N && !in[x]) return x;
            }
        }
        int x;
        do {
            x = 1 + rng.below(N);
        } while (in[x]);
        return x;
    }

    // One annealing step: lift out one element, try a few replacements.
    void step(double T) {
        const int idx = pickIndex(rng.below(4) != 0);
        const int old = a[idx];
        const i64 before = cost;
        removeTriples(idx);
        for (int t = 0; t < 4; ++t) {
            const int x = pickCandidate(old);
            ++moves;
            // Metropolis test with its random threshold drawn up front.
            const i64 limit = before + static_cast<i64>(-T * std::log(rng.unit()));
            if (addTriples(idx, x, limit)) {
                in[old] = 0;
                in[x] = 1;
                return;
            }
        }
        addTriples(idx, old, INF);
    }

    // Move one conflicting element to its best position over all of [1, N],
    // breaking ties at random. Never increases the cost.
    void repairScan() {
        const int idx = pickIndex(true);
        const int old = a[idx];
        i64 limit = cost;
        removeTriples(idx);
        int bestX = old;
        int ties = 0;
        for (int x = 1; x <= N; ++x) {
            if ((x & 1023) == 0 && sh.checkClock()) break;
            if (in[x]) continue;
            ++moves;
            if (!addTriples(idx, x, limit)) continue;
            const i64 c = cost;
            removeTriples(idx);
            if (c < limit) {
                limit = c;
                ties = 1;
                bestX = x;
            } else if (rng.below(++ties) == 0) {
                bestX = x;
            }
            if (limit == 0) break;
        }
        addTriples(idx, bestX, INF);
        if (bestX != old) {
            in[old] = 0;
            in[bestX] = 1;
        }
    }

    // Verify the current set and publish it. Only the first finder stores a result.
    bool publish() {
        std::vector<int> s(a);
        std::sort(s.begin(), s.end());
        if (!verifyB3(s, N, K)) return false;
        std::lock_guard<std::mutex> lock(sh.mtx);
        if (!sh.found.load(std::memory_order_relaxed)) {
            sh.solution = std::move(s);
            sh.found.store(true, std::memory_order_release);
        }
        return true;
    }

    void anneal(std::vector<int>& best, u64 restart, bool reheat) {
        i64 runBest = cost;
        best = a;
        sh.reportCost(cost);
        if (cost == 0) {
            if (publish()) return;
            rebuild();
        }

        // Run lengths cycle through 50k, 100k, ..., 3.2M steps.
        const i64 steps = i64{50000} << (restart % 7);
        const double perElement = 3.0 * static_cast<double>(cost) / K;
        double T0 = std::max(1.0, 0.5 * std::sqrt(perElement));
        if (reheat) T0 = 0.5 + 0.5 * rng.unit();
        T0 *= 0.7 + 0.6 * rng.unit();
        const double T1 = 0.10 + 0.15 * rng.unit();
        const double alpha = std::pow(T1 / T0, 1.0 / static_cast<double>(steps));
        const i64 scanPeriod = std::max<i64>(256, 4 * static_cast<i64>(N));
        const i64 scanBelow = std::max<i64>(4, K);

        double T = T0;
        for (i64 it = 1; it <= steps; ++it) {
            if (sh.stopped()) return;
            if ((it & 63) == 0 && sh.checkClock()) return;

            if (it % scanPeriod == 0 && cost <= scanBelow) {
                repairScan();
            } else {
                step(T);
            }
            T *= alpha;

            if (cost < runBest) {
                runBest = cost;
                best = a;
                sh.reportCost(cost);
                if (cost == 0) {
                    if (publish()) return;
                    rebuild();  // unreachable unless the incremental state is wrong
                    runBest = cost;
                }
            }
        }
    }
};

// ---------------------------------------------------------------- CLI
static bool parseInt(const char* s, i64 lo, i64 hi, int& out) {
    char* end = nullptr;
    const long long v = std::strtoll(s, &end, 10);
    if (end == s || *end != '\0' || v < lo || v > hi) return false;
    out = static_cast<int>(v);
    return true;
}

int main(int argc, char** argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: %s <N> <K> <seconds> <threads> <out_file>\n",
                     argv[0]);
        return 2;
    }

    int N = 0, K = 0, threads = 0;
    char* end = nullptr;
    double seconds = std::strtod(argv[3], &end);
    const bool secondsOk =
        end != argv[3] && *end == '\0' && std::isfinite(seconds) && seconds > 0;
    if (!parseInt(argv[1], 1, 200000000, N) || !parseInt(argv[2], 1, 100000, K) ||
        !parseInt(argv[4], 1, 4096, threads) || !secondsOk) {
        std::fprintf(stderr,
                     "error: need 1<=N<=200000000, 1<=K<=100000, seconds>0, "
                     "1<=threads<=4096\n");
        return 2;
    }
    seconds = std::min(seconds, 1e9);
    const std::string outFile = argv[5];

    // All triple sums lie in [3, 3N], so there must be at most 3N-2 of them.
    const i64 triples = static_cast<i64>(K) * (K + 1) * (K + 2) / 6;
    if (K > N || triples > 3 * static_cast<i64>(N) - 2) {
        std::printf("IMPOSSIBLE N=%d K=%d: %lld triple sums, only %lld values\n", N, K,
                    static_cast<long long>(triples),
                    static_cast<long long>(3 * static_cast<i64>(N) - 2));
        return 2;
    }

    Shared sh;
    sh.N = N;
    sh.K = K;
    const auto start = Clock::now();
    sh.deadline = start + std::chrono::duration_cast<Clock::duration>(
                              std::chrono::duration<double>(seconds));

    std::random_device rd;
    u64 seed = (static_cast<u64>(rd()) << 32) ^ rd() ^
               static_cast<u64>(start.time_since_epoch().count());

    std::vector<std::thread> pool;
    pool.reserve(static_cast<std::size_t>(threads));
    for (int t = 0; t < threads; ++t) {
        const u64 threadSeed = Rng::splitmix(seed);
        pool.emplace_back([&sh, threadSeed] {
            Searcher searcher(sh, threadSeed);
            searcher.run();
        });
    }
    for (auto& th : pool) th.join();

    const double elapsed =
        std::chrono::duration<double>(Clock::now() - start).count();
    const unsigned long long moves = sh.totalMoves.load();
    const unsigned long long restarts = sh.totalRestarts.load();

    if (!sh.found.load(std::memory_order_acquire)) {
        const i64 bc = sh.bestCost.load();
        std::printf("NOT_FOUND N=%d K=%d best_conflicts=%lld time=%.2fs moves=%llu "
                    "restarts=%llu\n",
                    N, K, static_cast<long long>(bc == INF ? -1 : bc), elapsed, moves,
                    restarts);
        return 1;
    }

    // Final from-scratch check, immediately before writing.
    if (!verifyB3(sh.solution, N, K)) {
        std::printf("ERROR N=%d K=%d: verification failed, nothing written\n", N, K);
        return 3;
    }

    std::ofstream out(outFile, std::ios::trunc);
    for (int i = 0; i < K; ++i) {
        if (i) out << ' ';
        out << sh.solution[i];
    }
    out << '\n';
    out.close();
    if (!out) {
        std::printf("ERROR N=%d K=%d: could not write %s\n", N, K, outFile.c_str());
        return 3;
    }

    std::printf("FOUND N=%d K=%d triples=%lld verified=yes time=%.2fs moves=%llu "
                "restarts=%llu out=%s\n",
                N, K, static_cast<long long>(triples), elapsed, moves, restarts,
                outFile.c_str());
    return 0;
}
