// solve_357_v2.cpp - Erdos Problem #357: conflict-focused + tabu + SA hybrid.
//
// Find 1 <= a_1 < ... < a_k <= N with all k(k+1)/2 consecutive-segment sums distinct.
//
// Build: clang++ -O3 -std=c++17 -march=native -pthread solve_357_v2.cpp -o solve_357_v2
// Usage: ./solve_357_v2 <k> <N> <threads> <seconds> <out_file>
// Exit:  0 = solution found and written, 1 = not found in time, 2 = usage or I/O error
//
// Key idea: once the segments touching the moved element are taken out of cnt[], every
// candidate value x costs  base + sum_t cnt[t + x]  over one fixed list of offsets t.
// Collisions inside that list do not depend on x. So one element can be scored exactly
// against every value in its gap, or against every unused value in [1..N].

#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;

// ---------------------------------------------------------------- RNG
static inline uint64_t splitmix64(uint64_t& s) {
    uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

struct Rng {
    uint64_t s[4];
    explicit Rng(uint64_t seed) {
        for (auto& w : s) w = splitmix64(seed);
    }
    static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
    inline uint64_t next() {
        const uint64_t res = rotl(s[0] + s[3], 23) + s[0];
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return res;
    }
    // Uniform in [0, n), n >= 1
    inline int below(int n) {
        return (int)(((next() >> 32) * (uint64_t)(uint32_t)n) >> 32);
    }
    inline double uniform() { return (double)(next() >> 11) * 0x1.0p-53; }
    inline bool chance(double p) { return uniform() < p; }
};

// ---------------------------------------------------------------- Shared state
struct Shared {
    int k = 0, N = 0;
    std::string outFile;
    std::atomic<bool> stop{false};
    std::atomic<int> bestE{INT_MAX};
    std::atomic<uint64_t> iters{0};
    std::atomic<uint64_t> restarts{0};
    std::mutex mu;
    std::condition_variable cv;
    std::vector<int> bestSeq;  // guarded by mu
    bool solved = false;       // guarded by mu
    bool ioError = false;      // guarded by mu
};

// Independent from-scratch check; shares no code with the search.
static bool verifySolution(const std::vector<int>& v, int k, int N) {
    if ((int)v.size() != k) return false;
    for (int i = 0; i < k; ++i) {
        if (v[i] < 1 || v[i] > N) return false;
        if (i > 0 && v[i] <= v[i - 1]) return false;
    }
    std::vector<long long> sums;
    sums.reserve((size_t)k * (k + 1) / 2);
    for (int u = 0; u < k; ++u) {
        long long acc = 0;
        for (int w = u; w < k; ++w) {
            acc += v[w];
            sums.push_back(acc);
        }
    }
    if (sums.size() != (size_t)k * (k + 1) / 2) return false;
    std::sort(sums.begin(), sums.end());
    return std::adjacent_find(sums.begin(), sums.end()) == sums.end();
}

// Verifies, writes the file, prints SUCCESS and stops all threads.
static bool reportSolution(Shared& sh, const std::vector<int>& v) {
    if (!verifySolution(v, sh.k, sh.N)) {
        std::fprintf(stderr, "[warn] E==0 state failed independent verification; ignored\n");
        return false;
    }
    std::lock_guard<std::mutex> lk(sh.mu);
    if (sh.solved) return true;
    sh.solved = true;
    sh.bestE.store(0);
    sh.bestSeq = v;

    std::string line;
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) line += ' ';
        line += std::to_string(v[i]);
    }
    std::ofstream out(sh.outFile);
    out << line << '\n';
    out.close();
    if (!out) {
        sh.ioError = true;
        std::fprintf(stderr, "[error] could not write %s\n", sh.outFile.c_str());
    }
    std::printf("SUCCESS k=%d N=%d\n%s\n", sh.k, sh.N, line.c_str());
    std::fflush(stdout);
    sh.stop.store(true);
    sh.cv.notify_all();
    return true;
}

// ---------------------------------------------------------------- Solver
class Solver {
public:
    Solver(Shared& shared, int threadId, uint64_t seed)
        : sh(shared), k(shared.k), N(shared.N), rng(seed) {
        const size_t maxSum = (size_t)k * (size_t)N + (size_t)N + 64;
        a.assign(k + 4, 0);
        P.assign(k + 4, 0);
        cnt.assign(maxSum, 0);
        c2.assign(maxSum, 0);
        lpos.assign(maxSum, 0);
        lst.assign((size_t)k * (k + 1) / 2 + 8, 0);
        used.assign(N + 2, 0);
        tabuIn.assign(N + 2, 0);
        tabuOut.assign(N + 2, 0);
        buf.assign((size_t)(k + 3) * (k + 3), 0);
        acc.assign(N + 8, 0);
        candX.assign(N + 2, 0);
        candE.assign(N + 2, 0);
        segU.assign(k + 2, 0);
        segV.assign(k + 2, 0);

        // Small portfolio across threads.
        static const double hi[4] = {0.70, 0.95, 0.55, 1.25};
        static const double lo[4] = {0.18, 0.24, 0.14, 0.30};
        static const double nz[4] = {0.03, 0.06, 0.01, 0.10};
        static const double fl[4] = {0.55, 0.40, 0.75, 0.50};
        const int c = threadId & 3;
        tHi = hi[c];
        tLo = lo[c];
        noise = nz[c];
        pFull = fl[c];
        if (k > 64) pFull *= 0.4;
        clearState();
    }

    void run() {
        const int baseCycle = std::max(4000, std::min(40000, 900000 / std::max(1, k)));
        while (!stopped()) {
            construct();
            if (stopped()) return;
            sh.restarts.fetch_add(1, std::memory_order_relaxed);
            runBest = E;
            saveRunBest();
            publish();
            if (E == 0 && finish()) return;

            int stale = 0;
            const int maxStale = 5 + rng.below(6);
            while (stale < maxStale) {
                const int cycle = baseCycle / 2 + rng.below(baseCycle);
                const double ratio = std::log(tLo / tHi);
                const int before = runBest;
                for (int it = 0; it < cycle; ++it) {
                    if ((it & 63) == 0) {
                        if (stopped()) return;
                        T = tHi * std::exp(ratio * (double)it / (double)cycle);
                        sh.iters.fetch_add(64, std::memory_order_relaxed);
                    }
                    ++iter;
                    step();
                    if (E < runBest) {
                        runBest = E;
                        saveRunBest();
                        publish();
                        if (E == 0) {
                            if (finish()) return;
                            break;
                        }
                    }
                }
                if (runBest == 0) break;  // only after a failed verification
                stale = (runBest < before) ? 0 : stale + 1;
                if (stale < maxStale && rng.chance(0.5)) load(runBestSeq);
            }
        }
    }

private:
    Shared& sh;
    const int k, N;
    Rng rng;

    int n = 0;                  // current length (k, or shorter during a move)
    std::vector<int> a;         // a[0]=0, a[1..n], a[n+1]=N+1
    std::vector<int> P;         // prefix sums P[0..n]
    std::vector<uint8_t> cnt;   // cnt[s] <= n <= 250, since sums from a fixed start are distinct
    std::vector<uint8_t> c2;    // scratch counts, all zero between uses
    std::vector<int> lst, lpos; // colliding sums and their positions in lst
    int lsz = 0;
    int E = 0;
    std::vector<uint8_t> used;

    std::vector<uint64_t> tabuIn, tabuOut;
    uint64_t iter = 0;

    std::vector<int> buf;
    std::vector<uint16_t> acc;
    std::vector<int> candX, candE;
    int candN = 0, candMin = INT_MAX, forbidX = 0;
    int prune = INT_MAX;
    std::vector<int> segU, segV;

    int runBest = INT_MAX;
    std::vector<int> runBestSeq;
    double T = 0.5, tHi = 0.7, tLo = 0.2, noise = 0.03, pFull = 0.5;

    inline bool stopped() const { return sh.stop.load(std::memory_order_relaxed); }

    // ---- counts and the colliding-sum list
    inline void inc(int s) {
        const int c = cnt[s];
        E += c;
        cnt[s] = (uint8_t)(c + 1);
        if (c == 1) {
            lpos[s] = lsz;
            lst[lsz++] = s;
        }
    }
    inline void dec(int s) {
        const int c = cnt[s] - 1;
        E -= c;
        cnt[s] = (uint8_t)c;
        if (c == 1) {
            const int at = lpos[s];
            const int last = lst[--lsz];
            lst[at] = last;
            lpos[last] = at;
        }
    }

    // ---- state primitives
    void clearState() {
        std::fill(cnt.begin(), cnt.end(), (uint8_t)0);
        std::fill(used.begin(), used.end(), (uint8_t)0);
        n = 0;
        E = 0;
        lsz = 0;
        a[0] = 0;
        a[1] = N + 1;
        P[0] = 0;
    }

    void load(const std::vector<int>& v) {
        clearState();
        n = (int)v.size();
        for (int i = 1; i <= n; ++i) {
            a[i] = v[i - 1];
            P[i] = P[i - 1] + a[i];
            used[a[i]] = 1;
        }
        a[n + 1] = N + 1;
        for (int p = 0; p < n; ++p)
            for (int q = p + 1; q <= n; ++q) inc(P[q] - P[p]);
    }

    void removeAt(int i) {
        const int y = a[i];
        for (int p = 0; p < i; ++p) {
            const int b = P[p];
            for (int q = i; q <= n; ++q) dec(P[q] - b);
        }
        for (int t = i; t <= n; ++t) a[t] = a[t + 1];
        for (int t = i; t < n; ++t) P[t] = P[t + 1] - y;
        --n;
        used[y] = 0;
        for (int p = 0; p < i - 1; ++p) {
            const int b = P[p];
            for (int q = i; q <= n; ++q) inc(P[q] - b);
        }
    }

    void insertVal(int x) {
        int g = 0;
        while (a[g + 1] < x) ++g;  // a[g] < x < a[g+1]
        for (int p = 0; p < g; ++p) {
            const int b = P[p];
            for (int q = g + 1; q <= n; ++q) dec(P[q] - b);
        }
        for (int t = n + 1; t > g; --t) a[t + 1] = a[t];
        a[g + 1] = x;
        for (int t = n; t >= g; --t) P[t + 1] = P[t] + x;
        ++n;
        used[x] = 1;
        for (int p = 0; p <= g; ++p) {
            const int b = P[p];
            for (int q = g + 1; q <= n; ++q) inc(P[q] - b);
        }
    }

    // a[i] += d, staying strictly between its neighbours: only i*(n-i+1) segments move.
    void shiftAt(int i, int d) {
        for (int p = 0; p < i; ++p) {
            const int b = P[p];
            for (int q = i; q <= n; ++q) dec(P[q] - b);
        }
        used[a[i]] = 0;
        a[i] += d;
        used[a[i]] = 1;
        for (int q = i; q <= n; ++q) P[q] += d;
        for (int p = 0; p < i; ++p) {
            const int b = P[p];
            for (int q = i; q <= n; ++q) inc(P[q] - b);
        }
    }

    int indexOf(int x) const {
        int i = 1;
        while (i <= n && a[i] != x) ++i;
        return i;
    }

    int randomUnused() {
        int x;
        do {
            x = 1 + rng.below(N);
        } while (used[x]);
        return x;
    }

    // ---- exact batch evaluation
    // buf[0..L) holds offsets t; candidate x creates sums t + x. The moved segments are
    // already out of cnt, and e is the energy of what remains.
    template <class Visit>
    inline void scoreRange(int L, int e, int lo, int hi, Visit&& visit) {
        const int* __restrict b = buf.data();
        uint8_t* __restrict z = c2.data();
        for (int t = 0; t < L; ++t) {
            const int c = z[b[t]];
            e += c;
            z[b[t]] = (uint8_t)(c + 1);
        }
        for (int t = 0; t < L; ++t) z[b[t]] = 0;
        if (e > prune) return;  // lower bound for the whole range

        const int R = hi - lo + 1;
        const uint8_t* __restrict base = cnt.data();
        if (R < 8) {
            for (int x = lo; x <= hi; ++x) {
                const uint8_t* __restrict c = base + x;
                uint32_t sum = 0;
                for (int t = 0; t < L; ++t) sum += c[b[t]];
                visit(x, e + (int)sum);
            }
        } else {
            uint16_t* __restrict ac = acc.data();
            for (int r = 0; r < R; ++r) ac[r] = 0;
            for (int t = 0; t < L; ++t) {
                const uint8_t* __restrict c = base + b[t] + lo;
                for (int r = 0; r < R; ++r) ac[r] = (uint16_t)(ac[r] + c[r]);
            }
            for (int r = 0; r < R; ++r) visit(lo + r, e + (int)ac[r]);
        }
    }

    // Score every value a[i] can take between its neighbours (its own value included).
    template <class Visit>
    void evalInPlace(int i, Visit&& visit) {
        const int lo = a[i - 1] + 1, hi = a[i + 1] - 1;
        if (lo >= hi) return;  // only the current value fits
        const int y = a[i];
        int L = 0, e = E;
        {
            uint8_t* __restrict c = cnt.data();
            int* __restrict b = buf.data();
            const int* __restrict pr = P.data();
            for (int p = 0; p < i; ++p) {
                const int o = pr[p];
                for (int q = i; q <= n; ++q) {
                    const int s = pr[q] - o;
                    const int v = c[s] - 1;
                    c[s] = (uint8_t)v;
                    e -= v;
                    b[L++] = s - y;
                }
            }
        }
        scoreRange(L, e, lo, hi, visit);
        {
            uint8_t* __restrict c = cnt.data() + y;
            const int* __restrict b = buf.data();
            for (int t = 0; t < L; ++t) ++c[b[t]];
        }
    }

    // Score every insertion into the gap between a[g] and a[g+1].
    template <class Visit>
    void evalGap(int g, Visit&& visit) {
        const int lo = a[g] + 1, hi = a[g + 1] - 1;
        if (lo > hi) return;
        int L = 0, e = E;
        {
            uint8_t* __restrict c = cnt.data();
            int* __restrict b = buf.data();
            const int* __restrict pr = P.data();
            for (int p = 0; p < g; ++p) {
                const int o = pr[p];
                for (int q = g + 1; q <= n; ++q) {
                    const int s = pr[q] - o;
                    const int v = c[s] - 1;
                    c[s] = (uint8_t)v;
                    e -= v;
                    b[L++] = s;
                }
            }
        }
        const int crossing = L;
        for (int p = 0; p <= g; ++p) buf[L++] = P[g] - P[p];
        for (int q = g + 1; q <= n; ++q) buf[L++] = P[q] - P[g];
        scoreRange(L, e, lo, hi, visit);
        {
            uint8_t* __restrict c = cnt.data();
            const int* __restrict b = buf.data();
            for (int t = 0; t < crossing; ++t) ++c[b[t]];
        }
    }

    // ---- candidate collection
    void beginCands(int forbid) {
        candN = 0;
        candMin = INT_MAX;
        forbidX = forbid;
        prune = INT_MAX;
    }
    inline void collect(int x, int e) {
        if (x == forbidX) return;
        if (tabuIn[x] > iter && e >= runBest) return;  // tabu without aspiration
        if (e < candMin) {
            candMin = e;
            prune = e + 2;
        }
        candX[candN] = x;
        candE[candN] = e;
        ++candN;
    }
    void evalAllInsertions() {
        for (int g = 0; g <= n; ++g)
            evalGap(g, [this](int x, int e) { collect(x, e); });
    }
    // Best candidate with random ties; occasionally accepts one of slightly worse energy.
    bool pickCand(int& x, int& e) {
        if (candN == 0) return false;
        int lim = candMin;
        if (candMin > 0 && rng.chance(noise)) lim = candMin + 1 + rng.below(2);
        int seen = 0;
        for (int t = 0; t < candN; ++t) {
            if (candE[t] <= lim) {
                ++seen;
                if (seen == 1 || rng.below(seen) == 0) {
                    x = candX[t];
                    e = candE[t];
                }
            }
        }
        return true;
    }

    inline bool accept(int dE) {
        return dE <= 0 || rng.uniform() < std::exp(-(double)dE / T);
    }

    void setTabu(int removed, int inserted) {
        const int span = std::max(1, std::min(k, N - k) / 2);
        tabuIn[removed] = iter + 3 + (uint64_t)rng.below(span + 1);
        tabuOut[inserted] = iter + 2 + (uint64_t)rng.below(k / 4 + 1);
    }

    // ---- conflict-directed index choice
    int conflictIndexOnce() {
        const int s = lst[rng.below(lsz)];
        int m = 0;
        for (int p = 0, q = 1; q <= n;) {
            const int d = P[q] - P[p];
            if (d == s) {
                segU[m] = p + 1;
                segV[m] = q;
                ++m;
                ++p;
                ++q;
            } else if (d < s) {
                ++q;
            } else {
                ++p;
            }
        }
        if (m < 2) return 1 + rng.below(n);  // cannot happen for a listed sum

        int x = rng.below(m), y = rng.below(m - 1);
        if (y >= x) ++y;
        if (x > y) std::swap(x, y);
        const int u1 = segU[x], v1 = segV[x], u2 = segU[y], v2 = segV[y];

        if (rng.chance(0.15)) {  // boundary positions u-1, u, v, v+1
            const bool first = rng.chance(0.5);
            const int u = first ? u1 : u2, v = first ? v1 : v2;
            int i;
            switch (rng.below(4)) {
                case 0: i = u - 1; break;
                case 1: i = u; break;
                case 2: i = v; break;
                default: i = v + 1; break;
            }
            return std::max(1, std::min(n, i));
        }
        // Elements in both segments shift both sums equally and cannot separate them,
        // so choose from the symmetric difference.
        const int lEnd = std::min(v1, u2 - 1);
        const int rBeg = std::max(u2, v1 + 1);
        const int lc = lEnd - u1 + 1, rc = v2 - rBeg + 1;
        const int r = rng.below(lc + rc);
        return r < lc ? u1 + r : rBeg + (r - lc);
    }

    int conflictIndex() {
        int i = 1;
        for (int tries = 0; tries < 4; ++tries) {
            i = conflictIndexOnce();
            if (tabuOut[a[i]] <= iter) break;
        }
        return i;
    }

    // ---- moves
    void step() {
        if (lsz == 0) return;
        const double r = rng.uniform();
        if (r < 0.70) {
            moveConflict();
        } else if (r < 0.90) {
            moveRandom();
        } else if (E <= 6) {
            moveTargetedPair();
        } else {
            moveConflict();
        }
    }

    void moveConflict() {
        const int i = conflictIndex();
        if (E <= 4 && rng.chance(0.10)) {
            movePairShift(i);
            return;
        }
        const int y = a[i], e0 = E;
        int x = 0, e = 0;

        if (!rng.chance(pFull)) {
            beginCands(y);
            evalInPlace(i, [this](int xx, int ee) { collect(xx, ee); });
            if (pickCand(x, e)) {
                if (accept(e - e0)) {
                    shiftAt(i, x - y);
                    setTabu(y, x);
                }
                return;
            }
            // Gap closed or fully tabu: use the full neighbourhood.
        }
        removeAt(i);
        beginCands(y);
        evalAllInsertions();
        if (pickCand(x, e) && accept(e - e0)) {
            insertVal(x);
            setTabu(y, x);
        } else {
            insertVal(y);
        }
    }

    // a[i] += d1 with |d1| <= 3, combined with the best in-gap change of any other a[j].
    void movePairShift(int i) {
        const int y = a[i], e0 = E;
        int bestE = INT_MAX, bestD = 0, bestJ = 0, bestX = 0, ties = 0;
        for (int d = -3; d <= 3; ++d) {
            const int ny = y + d;
            if (d == 0 || ny <= a[i - 1] || ny >= a[i + 1]) continue;
            shiftAt(i, d);
            if (E == 0) return;
            const bool firstTabu = tabuIn[ny] > iter;
            for (int j = 1; j <= n; ++j) {
                if (j == i) continue;
                const int yj = a[j];
                prune = bestE;
                evalInPlace(j, [&](int x, int e) {
                    if (x == yj || e > bestE) return;
                    if ((firstTabu || tabuIn[x] > iter) && e >= runBest) return;
                    if (e < bestE) {
                        bestE = e;
                        ties = 0;
                    }
                    ++ties;
                    if (ties == 1 || rng.below(ties) == 0) {
                        bestD = d;
                        bestJ = j;
                        bestX = x;
                    }
                });
                if (bestE == 0) break;
            }
            shiftAt(i, -d);
            if (bestE == 0) break;
        }
        if (bestJ == 0 || !accept(bestE - e0)) return;
        shiftAt(i, bestD);
        const int yj = a[bestJ];
        shiftAt(bestJ, bestX - yj);
        setTabu(y, y + bestD);
        setTabu(yj, bestX);
    }

    void moveRandom() {
        const int i = 1 + rng.below(n);
        const int y = a[i], e0 = E;
        const int lo = a[i - 1] + 1, hi = a[i + 1] - 1;
        if (hi > lo && rng.chance(0.5)) {
            int x = lo + rng.below(hi - lo);
            if (x >= y) ++x;
            shiftAt(i, x - y);
            if (E == 0) return;
            if (accept(E - e0)) setTabu(y, x);
            else shiftAt(i, y - x);
            return;
        }
        const int x = randomUnused();
        removeAt(i);
        insertVal(x);
        if (E == 0) return;
        if (accept(E - e0)) {
            setTabu(y, x);
        } else {
            removeAt(indexOf(x));
            insertVal(y);
        }
    }

    // Replace two conflicting elements: the first at random, the second optimally.
    void moveTargetedPair() {
        const int i1 = conflictIndex();
        int i2 = i1;
        for (int t = 0; t < 8 && i2 == i1; ++t) i2 = conflictIndexOnce();
        if (i2 == i1) {
            moveRandom();
            return;
        }
        const int y1 = a[i1], y2 = a[i2], e0 = E;
        const int x1 = randomUnused();
        removeAt(i1);
        insertVal(x1);
        if (E == 0) return;

        removeAt(indexOf(y2));
        beginCands(y2);
        evalAllInsertions();
        int x2 = 0, e = 0;
        if (pickCand(x2, e) && accept(e - e0)) {
            insertVal(x2);
            if (x2 != y1) setTabu(y1, x1);
            setTabu(y2, x2);
        } else {
            insertVal(y2);
            removeAt(indexOf(x1));
            insertVal(y1);
        }
    }

    // ---- restarts
    // A few random seeds, then repeated insertion of the value adding fewest collisions.
    void construct() {
        clearState();
        std::fill(tabuIn.begin(), tabuIn.end(), (uint64_t)0);
        std::fill(tabuOut.begin(), tabuOut.end(), (uint64_t)0);
        runBest = INT_MAX;
        const int seeds = 1 + rng.below(std::max(1, k / 3));
        while (n < k && n < seeds) insertVal(randomUnused());
        while (n < k) {
            if (stopped()) return;
            beginCands(0);
            evalAllInsertions();
            int x = 0, e = 0;
            if (!pickCand(x, e)) x = randomUnused();
            insertVal(x);
        }
    }

    void saveRunBest() { runBestSeq.assign(a.begin() + 1, a.begin() + 1 + n); }

    void publish() {
        if (E >= sh.bestE.load(std::memory_order_relaxed) || E == 0) return;
        std::lock_guard<std::mutex> lk(sh.mu);
        if (!sh.solved && E < sh.bestE.load()) {
            sh.bestE.store(E);
            sh.bestSeq = runBestSeq;
        }
    }

    bool finish() { return reportSolution(sh, runBestSeq); }
};

// ---------------------------------------------------------------- main
static bool parseInt(const char* s, long long& out) {
    char* end = nullptr;
    out = std::strtoll(s, &end, 10);
    return end != s && *end == '\0';
}

int main(int argc, char** argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: %s <k> <N> <threads> <seconds> <out_file>\n", argv[0]);
        return 2;
    }
    long long k = 0, N = 0, threads = 0;
    char* end = nullptr;
    const double seconds = std::strtod(argv[4], &end);
    const bool secondsOk = end != argv[4] && *end == '\0' && seconds > 0 && seconds < 1e9;
    if (!parseInt(argv[1], k) || !parseInt(argv[2], N) || !parseInt(argv[3], threads) ||
        !secondsOk) {
        std::fprintf(stderr, "error: bad numeric argument\n");
        return 2;
    }
    if (k < 1 || k > 250) {
        std::fprintf(stderr, "error: k must be in 1..250\n");
        return 2;
    }
    if (N < k || N > 4000000) {
        std::fprintf(stderr, "error: N must be in k..4000000\n");
        return 2;
    }
    if (threads <= 0) threads = std::max(1u, std::thread::hardware_concurrency());
    threads = std::min(threads, 1024LL);

    Shared sh;
    sh.k = (int)k;
    sh.N = (int)N;
    sh.outFile = argv[5];

    if (N == k) {  // only one candidate exists
        std::vector<int> v;
        for (int i = 1; i <= sh.k; ++i) v.push_back(i);
        if (verifySolution(v, sh.k, sh.N)) {
            reportSolution(sh, v);
            return sh.ioError ? 2 : 0;
        }
        std::printf("IMPOSSIBLE: N == k and 1..k has repeated segment sums\n");
        return 1;
    }

    const auto t0 = Clock::now();
    const auto deadline =
        t0 + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    uint64_t seed = (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count();

    std::fprintf(stderr, "k=%lld N=%lld threads=%lld seconds=%.1f\n", k, N, threads, seconds);

    std::vector<std::thread> pool;
    pool.reserve((size_t)threads);
    for (int t = 0; t < (int)threads; ++t) {
        const uint64_t s = splitmix64(seed);
        pool.emplace_back([&sh, t, s] {
            Solver solver(sh, t, s);
            solver.run();
        });
    }

    {
        std::unique_lock<std::mutex> lk(sh.mu);
        auto nextReport = t0 + std::chrono::seconds(5);
        while (!sh.stop.load()) {
            sh.cv.wait_until(lk, std::min(deadline, nextReport), [&] { return sh.stop.load(); });
            if (sh.stop.load()) break;
            const auto now = Clock::now();
            if (now >= deadline) {
                sh.stop.store(true);
                break;
            }
            if (now >= nextReport) {
                const double el = std::chrono::duration<double>(now - t0).count();
                const double it = (double)sh.iters.load();
                const int b = sh.bestE.load();
                std::fprintf(stderr, "[%7.1fs] best E=%d  moves=%.3gM  (%.3gM/s)  restarts=%llu\n",
                             el, b == INT_MAX ? -1 : b, it / 1e6, it / 1e6 / el,
                             (unsigned long long)sh.restarts.load());
                nextReport = now + std::chrono::seconds(5);
            }
        }
    }
    for (auto& th : pool) th.join();

    const double el = std::chrono::duration<double>(Clock::now() - t0).count();
    std::fprintf(stderr, "elapsed %.2fs, moves %.3gM, restarts %llu\n", el,
                 (double)sh.iters.load() / 1e6, (unsigned long long)sh.restarts.load());

    if (sh.solved) return sh.ioError ? 2 : 0;

    const int b = sh.bestE.load();
    std::printf("NOT FOUND k=%lld N=%lld best E=%d\n", k, N, b == INT_MAX ? -1 : b);
    if (!sh.bestSeq.empty()) {
        std::printf("best near-miss:");
        for (int v : sh.bestSeq) std::printf(" %d", v);
        std::printf("\n");
    }
    return 1;
}
