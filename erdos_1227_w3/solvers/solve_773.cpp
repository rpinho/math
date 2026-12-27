// solve_773.cpp - Erdos Problem #773 / OEIS A390813
//
// Find a large A subset of {1..N} such that all sums a^2+b^2 (a<=b, a,b in A)
// are pairwise distinct.
//
// Build: clang++ -O3 -std=c++17 -pthread solve_773.cpp -o solve_773
// Usage: ./solve_773 <N> <seconds> <threads> <output_file>
//
// Method
//   conflicts = sum over s of C(freq[s],2), kept exact by O(|A|) updates of a
//   per-thread flat freq[] array. In addition, every identity
//   a^2+b^2 = c^2+d^2 in {1..N} is precomputed as a 3- or 4-element edge, and
//     cost[x] = number of edges through x whose other members are all in A
//   is maintained incrementally. cost[x] is the exact conflict change of
//   adding x (x outside A) or removing x (x in A), so the best replacement
//   over all of {1..N}\A takes one linear scan.
//
//   Each thread searches at fixed size K = best+1 using tabu search with
//   annealed acceptance, conflict-focused swaps, destroy/rebuild perturbation
//   and restarts. At 0 conflicts the set is independently verified, saved, and
//   the target size grows.
//
// Notes
//   * This is a heuristic: it gives verified lower bounds, not optimality
//     proofs (except in the trivial case K = N).
//   * If <output_file> already holds a valid witness for this N, it is used as
//     a warm start, so a rerun never replaces it with a smaller set. Any other
//     non-empty file there is renamed to <output_file>.old-<unixtime>.
//     Use a fresh filename for a cold start.
//   * Written without access to a compiler: not yet built or run.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <exception>
#include <fstream>
#include <memory>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

static constexpr int MAX_N = 10000;

// ---------------------------------------------------------------- RNG
struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    uint64_t next() {  // splitmix64
        uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    // uniform in [0, n), n >= 1
    uint32_t below(uint32_t n) {
        return static_cast<uint32_t>(((next() >> 32) * static_cast<uint64_t>(n)) >> 32);
    }
    double real() { return static_cast<double>(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- Instance
struct Tri {
    uint16_t a, b, c;  // other members of an edge; 0 is an "always present" filler
};

struct Instance {
    int N;
    uint64_t maxSum;
    std::vector<uint32_t> sumOff;                      // reps of s: [sumOff[s], sumOff[s+1])
    std::vector<std::pair<uint16_t, uint16_t>> reps;   // pairs (a<=b)
    std::vector<size_t> adjOff;                        // edges of v: [adjOff[v], adjOff[v+1])
    std::vector<Tri> adj;
    size_t edges = 0;

    explicit Instance(int n) : N(n), maxSum(2ULL * n * n) {
        const uint64_t un = static_cast<uint64_t>(N);
        sumOff.assign(static_cast<size_t>(maxSum) + 3, 0);
        for (uint64_t a = 1; a <= un; ++a)
            for (uint64_t b = a; b <= un; ++b) ++sumOff[a * a + b * b + 2];
        for (size_t i = 1; i < sumOff.size(); ++i) sumOff[i] += sumOff[i - 1];
        reps.resize(static_cast<size_t>(un * (un + 1) / 2));
        for (uint64_t a = 1; a <= un; ++a)
            for (uint64_t b = a; b <= un; ++b)
                reps[sumOff[a * a + b * b + 1]++] = {static_cast<uint16_t>(a),
                                                     static_cast<uint16_t>(b)};

        adjOff.assign(static_cast<size_t>(N) + 3, 0);
        forEachEdge([&](const uint16_t* v, int cnt) {
            ++edges;
            for (int i = 0; i < cnt; ++i) ++adjOff[static_cast<size_t>(v[i]) + 2];
        });
        for (size_t i = 1; i < adjOff.size(); ++i) adjOff[i] += adjOff[i - 1];
        adj.resize(adjOff.back());
        forEachEdge([&](const uint16_t* v, int cnt) {
            for (int i = 0; i < cnt; ++i) {
                uint16_t o[3];
                int m = 0;
                for (int j = 0; j < 4; ++j)
                    if (j != i) o[m++] = v[j];
                adj[adjOff[static_cast<size_t>(v[i]) + 1]++] = Tri{o[0], o[1], o[2]};
            }
        });
    }

    size_t degree(int v) const { return adjOff[v + 1] - adjOff[v]; }

private:
    // Calls f(v, cnt): cnt is 3 or 4 distinct members, v[3] = 0 when cnt == 3.
    template <class F>
    void forEachEdge(F&& f) const {
        for (uint64_t s = 2; s <= maxSum; ++s) {
            const uint32_t lo = sumOff[s], hi = sumOff[s + 1];
            if (hi - lo < 2) continue;
            for (uint32_t i = lo; i < hi; ++i)
                for (uint32_t j = i + 1; j < hi; ++j) {
                    const auto p = reps[i], q = reps[j];
                    uint16_t v[4];
                    int cnt;
                    if (p.first == p.second) {
                        v[0] = p.first; v[1] = q.first; v[2] = q.second; v[3] = 0;
                        cnt = 3;
                    } else if (q.first == q.second) {
                        v[0] = q.first; v[1] = p.first; v[2] = p.second; v[3] = 0;
                        cnt = 3;
                    } else {
                        v[0] = p.first; v[1] = p.second; v[2] = q.first; v[3] = q.second;
                        cnt = 4;
                    }
                    f(v, cnt);
                }
        }
    }
};

// ---------------------------------------------------------------- Verification
// Independent of all incremental data: recompute every sum, sort, compare.
static bool verifyWitness(std::vector<int> a, int N) {
    if (a.empty()) return false;
    std::sort(a.begin(), a.end());
    if (a.front() < 1 || a.back() > N) return false;
    if (std::adjacent_find(a.begin(), a.end()) != a.end()) return false;
    std::vector<uint64_t> sums;
    sums.reserve(a.size() * (a.size() + 1) / 2);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = i; j < a.size(); ++j) {
            const uint64_t x = static_cast<uint64_t>(a[i]), y = static_cast<uint64_t>(a[j]);
            sums.push_back(x * x + y * y);
        }
    std::sort(sums.begin(), sums.end());
    return std::adjacent_find(sums.begin(), sums.end()) == sums.end();
}

// ---------------------------------------------------------------- Shared state
struct Shared {
    int N = 0;
    std::string path;
    Clock::time_point start;
    std::atomic<bool> stop{false};
    std::atomic<int> bestK{0};
    std::atomic<uint64_t> iters{0};
    std::mutex mu;
    std::vector<int> best;  // guarded by mu
    bool saved = true;      // guarded by mu

    double elapsed() const {
        return std::chrono::duration<double>(Clock::now() - start).count();
    }

    // Write to a temporary file, then rename, so the witness file is never partial.
    bool writeLocked() {
        const std::string tmp = path + ".tmp";
        {
            std::ofstream out(tmp, std::ios::trunc);
            if (!out) return false;
            for (size_t i = 0; i < best.size(); ++i) {
                if (i) out << ' ';
                out << best[i];
            }
            out << '\n';
            out.flush();
            if (!out) return false;
        }
        return std::rename(tmp.c_str(), path.c_str()) == 0;
    }

    void report(const std::vector<int>& cand) {
        const int k = static_cast<int>(cand.size());
        if (k <= bestK.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lk(mu);
        if (k <= bestK.load(std::memory_order_relaxed)) return;
        std::vector<int> a = cand;
        std::sort(a.begin(), a.end());
        if (!verifyWitness(a, N)) {
            std::fprintf(stderr, "FATAL: self-check failed at K=%d; nothing written\n", k);
            std::_Exit(3);
        }
        best = std::move(a);
        saved = writeLocked();
        bestK.store(k, std::memory_order_release);
        std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d (verified%s)\n", elapsed(), N, k,
                     saved ? ", saved" : ", WARNING: could not write output file");
        if (k >= N) stop.store(true);
    }

    std::vector<int> snapshot() {
        std::lock_guard<std::mutex> lk(mu);
        return best;
    }
};

// ---------------------------------------------------------------- Worker
class Worker {
public:
    Worker(const Instance& inst, Shared& sh, int tid, uint64_t seed)
        : I(inst), G(sh), N(inst.N), rng(seed),
          freq(static_cast<size_t>(inst.maxSum) + 1, 0),
          cost(inst.N + 1, 0), inA(inst.N + 1, 0), pos(inst.N + 1, -1),
          tabuAdd(inst.N + 1, 0), tabuRem(inst.N + 1, 0) {
        inA[0] = 1;  // filler member of 3-element edges
        A.reserve(N);
        ties.reserve(N);
        // Thread portfolio: different temperatures, focus and round lengths.
        static const double hot[4] = {0.45, 0.60, 0.80, 0.35};
        static const double foc[3] = {0.92, 0.85, 0.97};
        static const int mult[3] = {1, 2, 4};
        tHi = hot[tid % 4];
        tLo = 0.14;
        focus = foc[tid % 3];
        roundLen = static_cast<uint64_t>(5000 + 10 * N) * mult[(tid / 2) % 3];
        temp = tHi;
    }

    void run() {
        greedyInit();
        G.report(A);
        uint64_t sinceFlush = 0;
        int rounds = 0, restartAfter = 30;

        while (!G.stop.load(std::memory_order_relaxed)) {
            const int g = G.bestK.load(std::memory_order_acquire);
            const int target = g + 1;
            if (target > N) break;

            if (size() < target) {
                // Another thread is ahead: sometimes adopt its witness,
                // otherwise grow our own set to keep the threads diverse.
                if (size() < g && !keepOwn && rng.below(2) == 0) load(G.snapshot());
                keepOwn = false;
                growTo(target);
                bestConf = conflicts;
                stagnation = roundIter = 0;
                rounds = 0;
            }
            if (conflicts == 0) {
                G.report(A);
                continue;
            }

            step();
            ++it;
            ++roundIter;
            if (conflicts < bestConf) {
                bestConf = conflicts;
                stagnation = 0;
            } else {
                ++stagnation;
            }

            if ((roundIter & 255) == 0) {
                const double phase =
                    std::min(1.0, static_cast<double>(roundIter) / static_cast<double>(roundLen));
                temp = tHi * std::pow(tLo / tHi, phase);
            }
            if (++sinceFlush == 1024) {
                G.iters.fetch_add(sinceFlush, std::memory_order_relaxed);
                sinceFlush = 0;
            }

            if (roundIter >= roundLen && stagnation >= roundLen) {
                if (++rounds >= restartAfter) {
                    restart();
                    rounds = 0;
                    restartAfter = std::min(restartAfter + 10, 200);
                } else {
                    perturb(target);
                }
            }
        }
        G.iters.fetch_add(sinceFlush, std::memory_order_relaxed);
    }

private:
    const Instance& I;
    Shared& G;
    const int N;
    Rng rng;
    std::vector<uint16_t> freq;   // freq[s] = pairs (a<=b) in A with a^2+b^2 = s
    std::vector<int32_t> cost;
    std::vector<uint8_t> inA;
    std::vector<int> pos;
    std::vector<uint64_t> tabuAdd, tabuRem;  // forbidden while value > it
    std::vector<int> A, ties, members;
    int64_t conflicts = 0;
    int64_t bestConf = 0;
    uint64_t it = 0, stagnation = 0, roundIter = 0, roundLen = 0;
    double tHi = 0.5, tLo = 0.14, temp = 0.5, focus = 0.9;
    bool keepOwn = false;

    int size() const { return static_cast<int>(A.size()); }

    static uint64_t sq(int x) { return static_cast<uint64_t>(x) * static_cast<uint64_t>(x); }

    template <int D>
    void updateCosts(int z) {
        const Tri* p = I.adj.data() + I.adjOff[z];
        const Tri* const e = I.adj.data() + I.adjOff[z + 1];
        const uint8_t* in = inA.data();
        int32_t* c = cost.data();
        for (; p != e; ++p) {
            const int m = in[p->a] + in[p->b] + in[p->c];
            if (m < 2) continue;
            if (m == 3) {
                c[p->a] += D;
                c[p->b] += D;
                c[p->c] += D;
            } else {
                const int miss = !in[p->a] ? p->a : (!in[p->b] ? p->b : p->c);
                c[miss] += D;
            }
        }
    }

    void add(int x) {
        const uint64_t xx = sq(x);
        uint16_t* f = freq.data();
        for (int y : A) conflicts += f[xx + sq(y)]++;
        conflicts += f[2 * xx]++;
        updateCosts<+1>(x);
        inA[x] = 1;
        pos[x] = size();
        A.push_back(x);
    }

    void remove(int x) {
        const int p = pos[x], last = A.back();
        A[p] = last;
        pos[last] = p;
        A.pop_back();
        pos[x] = -1;
        inA[x] = 0;
        const uint64_t xx = sq(x);
        uint16_t* f = freq.data();
        for (int y : A) conflicts -= --f[xx + sq(y)];
        conflicts -= --f[2 * xx];
        updateCosts<-1>(x);
    }

    void clear() {
        while (!A.empty()) remove(A.back());
    }

    void load(const std::vector<int>& w) {
        clear();
        for (int x : w) add(x);
    }

    void clearTabu() {
        std::fill(tabuAdd.begin(), tabuAdd.end(), 0);
        std::fill(tabuRem.begin(), tabuRem.end(), 0);
    }

    // Minimum-cost element outside A, random ties. A tabu element is allowed
    // only if it would beat the best conflict count at this size.
    int bestOutside(int exclude, bool useTabu) {
        int32_t best = INT32_MAX;
        ties.clear();
        for (int x = 1; x <= N; ++x) {
            const int32_t c = cost[x];
            if (c > best || inA[x] || x == exclude) continue;
            if (useTabu && tabuAdd[x] > it && conflicts + c >= bestConf) continue;
            if (c < best) {
                best = c;
                ties.clear();
            }
            ties.push_back(x);
        }
        if (ties.empty()) return 0;
        return ties[rng.below(static_cast<uint32_t>(ties.size()))];
    }

    // Conflict-free randomized greedy, biased toward elements in few identities.
    void greedyInit() {
        clear();
        const int tournament = 1 + static_cast<int>(rng.below(5));
        while (!G.stop.load(std::memory_order_relaxed)) {
            ties.clear();
            for (int x = 1; x <= N; ++x)
                if (!inA[x] && cost[x] == 0) ties.push_back(x);
            if (ties.empty()) break;
            const uint32_t n = static_cast<uint32_t>(ties.size());
            int pick = ties[rng.below(n)];
            for (int t = 1; t < tournament; ++t) {
                const int c = ties[rng.below(n)];
                if (I.degree(c) < I.degree(pick)) pick = c;
            }
            add(pick);
        }
    }

    void growTo(int target) {
        while (size() < target) {
            const int x = bestOutside(0, false);
            if (!x) break;
            add(x);
        }
    }

    // Random element of A that takes part in at least one collision.
    int randomConflicted() {
        int pick = 0;
        uint32_t cnt = 0;
        for (int y : A)
            if (cost[y] > 0 && rng.below(++cnt) == 0) pick = y;
        return pick;
    }

    // Fill members with the elements of a random colliding sum through v.
    void collidingMembers(int v) {
        members.clear();
        const uint64_t vv = sq(v);
        uint64_t s = 0;
        uint32_t cnt = 0;
        for (int y : A) {
            const uint64_t t = vv + sq(y);
            if (freq[t] >= 2 && rng.below(++cnt) == 0) s = t;
        }
        if (!cnt) {
            members.push_back(v);
            return;
        }
        for (uint32_t i = I.sumOff[s]; i < I.sumOff[s + 1]; ++i) {
            const int a = I.reps[i].first, b = I.reps[i].second;
            if (!inA[a] || !inA[b]) continue;
            members.push_back(a);
            if (b != a) members.push_back(b);
        }
    }

    // Choose from a list: highest cost (random ties) or uniform; prefers non-tabu.
    int chooseFrom(const std::vector<int>& list, bool greedy) {
        int pick = 0;
        int32_t best = -1;
        uint32_t cnt = 0;
        for (int y : list) {
            if (tabuRem[y] > it) continue;
            if (greedy && cost[y] > best) {
                best = cost[y];
                pick = y;
                cnt = 1;
            } else if (!greedy || cost[y] == best) {
                if (rng.below(++cnt) == 0) pick = y;
            }
        }
        if (!pick) pick = list[rng.below(static_cast<uint32_t>(list.size()))];
        return pick;
    }

    int chooseRemoval() {
        if (rng.real() < focus) {
            const int v = randomConflicted();
            if (v) {
                collidingMembers(v);
                return chooseFrom(members, rng.below(10) < 6);
            }
        }
        return chooseFrom(A, rng.below(2) == 0);
    }

    // One swap: remove u, insert the best replacement, annealed acceptance.
    void step() {
        const int64_t before = conflicts;
        const int u = chooseRemoval();
        remove(u);
        const int x = bestOutside(u, true);
        const uint64_t capRem = static_cast<uint64_t>(size() / 4);
        if (!x) {
            add(u);
            tabuRem[u] = it + 1 + std::min<uint64_t>(capRem, 3 + rng.below(5));
            return;
        }
        const int64_t delta = conflicts + cost[x] - before;
        if (delta > 0 && rng.real() >= std::exp(-static_cast<double>(delta) / temp)) {
            add(u);
            tabuRem[u] = it + 1 + std::min<uint64_t>(capRem, 3 + rng.below(5));
            return;
        }
        add(x);
        const uint64_t capAdd = static_cast<uint64_t>((N - size()) / 3);
        const uint64_t extra = static_cast<uint64_t>(std::min<int64_t>(conflicts, 20));
        tabuAdd[u] = it + 1 + std::min<uint64_t>(capAdd, 8 + rng.below(12) + extra);
        tabuRem[x] = it + 1 + std::min<uint64_t>(capRem, 2 + rng.below(6));
    }

    // Destroy 2-4 elements, rebuild greedily, reheat.
    void perturb(int target) {
        clearTabu();
        const int k = std::min(size() - 1, 2 + static_cast<int>(rng.below(3)));
        for (int i = 0; i < k; ++i) {
            int u = rng.below(2) ? randomConflicted() : 0;
            if (!u) u = A[rng.below(static_cast<uint32_t>(size()))];
            remove(u);
            tabuAdd[u] = it + 1 + 50;
        }
        while (size() < target) {
            int x = bestOutside(0, true);
            if (!x) x = bestOutside(0, false);
            if (!x) break;
            add(x);
        }
        bestConf = conflicts;
        stagnation = roundIter = 0;
        temp = tHi;
    }

    // Fresh greedy start, or the best witness with 10-35% removed.
    // The main loop then grows the set back to the target size.
    void restart() {
        clearTabu();
        if (rng.below(3) == 0) {
            greedyInit();
            G.report(A);
        } else {
            load(G.snapshot());
            const int k = static_cast<int>(size() * (0.10 + 0.25 * rng.real()));
            for (int i = 0; i < k && size() > 1; ++i)
                remove(A[rng.below(static_cast<uint32_t>(size()))]);
        }
        keepOwn = true;
        temp = tHi;
        stagnation = roundIter = 0;
        bestConf = conflicts;
    }
};

// ---------------------------------------------------------------- Existing output
static void handleExistingOutput(Shared& G) {
    std::vector<int> w;
    bool clean = true, nonEmpty = false;
    {
        std::ifstream in(G.path);
        if (!in) return;
        nonEmpty = in.peek() != std::ifstream::traits_type::eof();
        if (!nonEmpty) return;
        long long v;
        while (in >> v) {
            if (v < 1 || v > G.N) {
                clean = false;
                break;
            }
            w.push_back(static_cast<int>(v));
        }
        if (clean && !in.eof()) clean = false;
    }
    if (clean && verifyWitness(w, G.N)) {
        std::sort(w.begin(), w.end());
        G.best = w;
        G.bestK.store(static_cast<int>(w.size()));
        std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d (warm start from %s)\n", G.elapsed(), G.N,
                     static_cast<int>(w.size()), G.path.c_str());
        return;
    }
    const std::string bak =
        G.path + ".old-" + std::to_string(static_cast<long long>(std::time(nullptr)));
    if (std::rename(G.path.c_str(), bak.c_str()) != 0) {
        std::fprintf(stderr, "error: %s is not a valid witness for N=%d and cannot be renamed\n",
                     G.path.c_str(), G.N);
        std::exit(2);
    }
    std::fprintf(stderr, "existing %s is not a valid witness for N=%d; kept as %s\n",
                 G.path.c_str(), G.N, bak.c_str());
}

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <N> <seconds> <threads> <output_file>\n", argv[0]);
        return 2;
    }
    char *e1 = nullptr, *e2 = nullptr, *e3 = nullptr;
    const long n = std::strtol(argv[1], &e1, 10);
    const double seconds = std::strtod(argv[2], &e2);
    const long threads = std::strtol(argv[3], &e3, 10);
    if (e1 == argv[1] || *e1 || n < 1 || n > MAX_N) {
        std::fprintf(stderr, "error: N must be an integer in 1..%d\n", MAX_N);
        return 2;
    }
    if (e2 == argv[2] || *e2 || !(seconds > 0) || !std::isfinite(seconds)) {
        std::fprintf(stderr, "error: seconds must be a positive number\n");
        return 2;
    }
    if (e3 == argv[3] || *e3 || threads < 1 || threads > 1024) {
        std::fprintf(stderr, "error: threads must be an integer in 1..1024\n");
        return 2;
    }

    Shared G;
    G.N = static_cast<int>(n);
    G.path = argv[4];
    G.start = Clock::now();

    try {
        handleExistingOutput(G);

        const Instance inst(G.N);
        std::fprintf(stderr, "[t=%.2f] N=%d identities=%zu threads=%ld\n", G.elapsed(), G.N,
                     inst.edges, threads);

        std::random_device rd;
        const uint64_t base = (static_cast<uint64_t>(rd()) << 32) ^ rd();
        std::vector<std::unique_ptr<Worker>> workers;
        for (long t = 0; t < threads; ++t) {
            Rng mix(base + 0xD1B54A32D192ED03ULL * static_cast<uint64_t>(t + 1));
            workers.push_back(
                std::make_unique<Worker>(inst, G, static_cast<int>(t), mix.next()));
        }

        std::vector<std::thread> pool;
        for (auto& w : workers) pool.emplace_back([p = w.get()] { p->run(); });

        double nextPrint = G.elapsed() + 5.0;
        while (!G.stop.load()) {
            const double now = G.elapsed();
            if (now >= seconds || G.bestK.load() >= G.N) break;
            if (now >= nextPrint) {
                std::fprintf(stderr, "[t=%.1f] N=%d best_K=%d iters=%llu\n", now, G.N,
                             G.bestK.load(), static_cast<unsigned long long>(G.iters.load()));
                nextPrint = now + 5.0;
            }
            const double wait = std::min(0.05, seconds - now);
            std::this_thread::sleep_for(std::chrono::duration<double>(wait));
        }
        G.stop.store(true);
        for (auto& th : pool) th.join();
    } catch (const std::exception& ex) {
        std::fprintf(stderr, "error: %s\n", ex.what());
        std::_Exit(1);
    }

    std::lock_guard<std::mutex> lk(G.mu);
    if (!G.saved) G.saved = G.writeLocked();
    std::fprintf(stderr, "[t=%.2f] N=%d best_K=%d iters=%llu done%s\n", G.elapsed(), G.N,
                 G.bestK.load(), static_cast<unsigned long long>(G.iters.load()),
                 G.saved ? "" : " (ERROR: output file could not be written)");
    return G.saved ? 0 : 1;
}
