// solve_864.cpp - Erdos Problem #864: large A in {1..N} with at most one integer s
// having more than one representation s = a + b (a <= b, a, b in A).
//
// Build: clang++ -O3 -std=c++17 -pthread solve_864.cpp -o solve_864
// Usage: ./solve_864 <N> <target_size> <threads> <seconds> <out_file>
// Status: written without access to a compiler; not yet compiled or benchmarked.
//
// Core data, for exception sum E:
//   w[s] = number of representations of s, with w[E] held at 0 (true value in cntE)
//   D[v] = sum_{a in A} w[a+v] + w[2v] = exact energy increase from adding v
// One add/remove costs O(N) vectorised + O(|A|^2) = O(N), and prices ALL N possible
// insertions at once, i.e. amortised O(1) per candidate rather than O(|A|).
// Search: greedy, algebraic (Ruzsa) or warm start -> ruin/recreate (k-out, k+1-in)
// -> heat-bath annealing or tabu swaps of singles and symmetric pairs (x, E-x).

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    uint64_t next() {
        uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    int below(int n) { return (int)(((next() >> 32) * (uint64_t)n) >> 32); }
    double uni() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- shared state
struct Shared {
    int N = 0, target = 0;
    std::string outFile;
    Clock::time_point start, deadline;
    std::atomic<int> best{0};
    std::atomic<bool> stop{false};
    std::mutex mu;
    std::vector<int> bestA;
    int bestE = 0;

    bool stopped() {
        if (stop.load(std::memory_order_relaxed)) return true;
        if (Clock::now() >= deadline) {
            stop.store(true);
            return true;
        }
        return false;
    }

    // From-scratch check, independent of all incremental data.
    bool verify(const std::vector<int>& a, int& exc, int& excCount) const {
        exc = 0;
        excCount = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            if (a[i] < 1 || a[i] > N) return false;
            if (i > 0 && a[i] <= a[i - 1]) return false;
        }
        std::vector<int> c((size_t)2 * N + 1, 0);
        for (size_t i = 0; i < a.size(); ++i)
            for (size_t j = i; j < a.size(); ++j) c[(size_t)(a[i] + a[j])]++;
        int bad = 0;
        for (int s = 2; s <= 2 * N; ++s)
            if (c[(size_t)s] > 1) {
                ++bad;
                exc = s;
                excCount = c[(size_t)s];
            }
        return bad <= 1;
    }

    void report(const std::vector<int>& A, int E, int tid) {
        if ((int)A.size() <= best.load()) return;
        std::vector<int> a(A);
        std::sort(a.begin(), a.end());
        int exc = 0, ec = 0;
        if (!verify(a, exc, ec)) {
            std::fprintf(stderr, "[t%d] internal error: candidate failed verification\n", tid);
            return;
        }
        std::lock_guard<std::mutex> lk(mu);
        const int sz = (int)a.size();
        if (sz <= best.load()) return;
        bestA = a;
        bestE = exc ? exc : E;
        best.store(sz);

        const std::string tmp = outFile + ".tmp";
        bool ok = false;
        if (FILE* f = std::fopen(tmp.c_str(), "w")) {
            for (int i = 0; i < sz; ++i)
                std::fprintf(f, "%d%c", a[(size_t)i], i + 1 == sz ? '\n' : ' ');
            ok = std::fclose(f) == 0;
            ok = ok && std::rename(tmp.c_str(), outFile.c_str()) == 0;
        }
        if (!ok) std::fprintf(stderr, "warning: could not write %s\n", outFile.c_str());

        const double t = std::chrono::duration<double>(Clock::now() - start).count();
        std::printf("[%9.2fs] t%-3d size=%d  |A|/sqrt(N)=%.4f  exception=%d (x%d)  E/N=%.4f\n",
                    t, tid, sz, sz / std::sqrt((double)N), exc, ec, (double)bestE / N);
        std::fflush(stdout);
        if (sz >= target || sz >= N) stop.store(true);
    }
};

// -------------------------------------------------------------------- worker
class Worker {
    static constexpr int BIG = 1 << 28;  // bias on D[v] while v is in A
    static constexpr int TAB = 64;

    Shared& g;
    const int N, tid;
    Rng rng;

    std::vector<int> wBuf, dBuf, P, cand;
    std::vector<uint8_t> inBuf;
    std::vector<double> cw;
    std::vector<long long> tabu;
    int* w;
    int* D;
    uint8_t* in;

    std::vector<int> A;
    int E = 0, cntE = 0;
    long long energy = 0, iter = 1;

    double T = 0.3, tab[TAB];
    int W = 4;
    const double logN;

    // per-run parameters
    double pPair = 1.0, qConf = 0.3, Thi = 0.5, Tlo = 0.15, tscale = 1.0;
    bool useTabu = false, dynamicE = false, lex = false;
    double effort = 1.0;
    long long runs = 0;

public:
    Worker(Shared& sh, int id, uint64_t seed)
        : g(sh), N(sh.N), tid(id), rng(seed),
          wBuf((size_t)2 * sh.N + 8, 0), dBuf((size_t)3 * sh.N + 32, 0),
          P((size_t)sh.N + 8, 0), cand((size_t)sh.N + 8, 0),
          inBuf((size_t)3 * sh.N + 32, 0), cw((size_t)sh.N + 8, 0.0),
          tabu((size_t)sh.N + 8, 0), logN(std::log((double)sh.N + 10.0)) {
        w = wBuf.data();
        D = dBuf.data() + N + 8;
        in = inBuf.data() + N + 8;
        A.reserve((size_t)N + 8);
        setT(0.3);
    }

    void loop() {
        while (!g.stopped()) {
            const int before = g.best.load();
            run();
            ++runs;
            if (g.best.load() > before) effort = 1.0;
            else effort = std::min(effort * 1.15, 200.0);
        }
    }

private:
    int size() const { return (int)A.size(); }

    void reset(int newE) {
        std::fill(wBuf.begin(), wBuf.end(), 0);
        std::fill(dBuf.begin(), dBuf.end(), 0);
        std::fill(inBuf.begin(), inBuf.end(), (uint8_t)0);
        std::fill(tabu.begin(), tabu.end(), 0LL);
        A.clear();
        E = newE;
        cntE = 0;
        energy = 0;
        iter = 1;
    }

    // ------------------------------------------------------ incremental core
    void add(int u) {
        {
            int* __restrict d = D + 1;
            const int* __restrict q = w + u + 1;
            for (int i = 0; i < N; ++i) d[i] += q[i];
        }
        A.push_back(u);
        const int m = size();
        const int* a = A.data();
        for (int i = 0; i < m; ++i) {
            const int s = u + a[i];
            if (s == E) {
                ++cntE;
                continue;
            }
            energy += w[s];
            ++w[s];
            int* base = D + s;
            for (int j = 0; j < m; ++j) ++base[-a[j]];
            if (!(s & 1)) ++D[s >> 1];
        }
        in[u] = 1;
        D[u] += BIG;
    }

    void removeAt(int idx) {
        const int u = A[(size_t)idx];
        const int m = size();
        const int* a = A.data();
        for (int i = 0; i < m; ++i) {
            const int s = u + a[i];
            if (s == E) {
                --cntE;
                continue;
            }
            --w[s];
            energy -= w[s];
            int* base = D + s;
            for (int j = 0; j < m; ++j) --base[-a[j]];
            if (!(s & 1)) --D[s >> 1];
        }
        A[(size_t)idx] = A.back();
        A.pop_back();
        {
            int* __restrict d = D + 1;
            const int* __restrict q = w + u + 1;
            for (int i = 0; i < N; ++i) d[i] -= q[i];
        }
        in[u] = 0;
        D[u] -= BIG;
    }

    void removeVal(int u) {
        const int m = size();
        for (int i = 0; i < m; ++i)
            if (A[(size_t)i] == u) {
                removeAt(i);
                return;
            }
    }

    void shiftWeight(int s, int delta) {
        w[s] += delta;
        for (int a : A) D[s - a] += delta;
        if (!(s & 1)) D[s >> 1] += delta;
    }

    void setE(int ne) {
        if (ne == E) return;
        energy += (long long)cntE * (cntE - 1) / 2;
        shiftWeight(E, cntE);
        const int c = w[ne];
        energy -= (long long)c * (c - 1) / 2;
        shiftWeight(ne, -c);
        cntE = c;
        E = ne;
    }

    void retargetE() {
        int mx = 0;
        for (int s = 2; s <= 2 * N; ++s) mx = w[s] > mx ? w[s] : mx;
        if (mx <= cntE) return;
        for (int s = 2; s <= 2 * N; ++s)
            if (w[s] == mx) {
                setE(s);
                return;
            }
    }

    // Energy from adding x and y=E-x together, beyond D[x] + D[y].
    int pairInteraction(int x) const {
        const int y = E - x, d = y - x;
        int c = in[2 * x - y] + in[2 * y - x];
        for (int a : A) c += in[a + d];
        return c;
    }

    // -------------------------------------------------------------- sampling
    void setT(double t) {
        T = t;
        for (int k = 0; k < TAB; ++k) tab[k] = std::exp(-k / T);
        W = std::min(40, (int)(T * (logN + 4.0)) + 2);
    }

    int drawIndex(int n, double tot) {
        const double r = rng.uni() * tot;
        const int i = (int)(std::upper_bound(cw.begin(), cw.begin() + n, r) - cw.begin());
        return std::min(i, n - 1);
    }

    // Heat-bath draw of one insertion; 0 if nothing is available.
    int sampleSingle(bool tb) {
        const int* d = D;
        int mn = BIG;
        for (int v = 1; v <= N; ++v) mn = d[v] < mn ? d[v] : mn;
        if (mn >= BIG / 2) return 0;
        const int thr = mn + W;
        int n = 0;
        int* c = cand.data();
        for (int v = 1; v <= N; ++v) {
            c[n] = v;
            n += d[v] <= thr;
        }
        double tot = 0;
        for (int i = 0; i < n; ++i) {
            const int v = c[i];
            double wt = tab[d[v] - mn];
            if (tb && tabu[(size_t)v] > iter && !(energy == 0 && d[v] == 0)) wt = 0;
            tot += wt;
            cw[(size_t)i] = tot;
        }
        if (!(tot > 0)) return 0;
        return c[drawIndex(n, tot)];
    }

    // Heat-bath draw of x for the pair (x, E-x); the interaction term is
    // applied by rejection. 0 if nothing was accepted.
    int samplePair(bool tb) {
        const int lo = std::max(1, E - N), hi = (E - 1) / 2;
        const int len = hi - lo + 1;
        if (len <= 0) return 0;
        int* __restrict p = P.data();
        const int* dl = D + lo;
        const int* dr = D + (E - lo);
        int mn = BIG;
        for (int i = 0; i < len; ++i) {
            const int t = dl[i] + dr[-i];
            p[i] = t;
            mn = t < mn ? t : mn;
        }
        if (mn >= BIG / 2) return 0;
        const int thr = mn + W;
        int n = 0;
        int* c = cand.data();
        for (int i = 0; i < len; ++i) {
            c[n] = i;
            n += p[i] <= thr;
        }
        double tot = 0;
        for (int i = 0; i < n; ++i) {
            const int x = lo + c[i];
            double wt = tab[p[c[i]] - mn];
            if (tb && (tabu[(size_t)x] > iter || tabu[(size_t)(E - x)] > iter) &&
                !(energy == 0 && p[c[i]] == 0))
                wt = 0;
            tot += wt;
            cw[(size_t)i] = tot;
        }
        if (!(tot > 0)) return 0;
        for (int t = 0; t < 24; ++t) {
            const int x = lo + c[drawIndex(n, tot)];
            const int I = pairInteraction(x);
            if (I == 0 || (I < TAB && rng.uni() < tab[I])) return x;
        }
        return 0;
    }

    // ---------------------------------------------------- greedy construction
    void completePairs() {
        const int lo = std::max(1, E - N), hi = (E - 1) / 2;
        std::vector<int> L;
        for (int x = lo; x <= hi; ++x)
            if (D[x] + D[E - x] == 0) L.push_back(x);
        while (!L.empty() && !g.stopped()) {
            const int n = (int)L.size();
            const int i = lex ? rng.below(std::min(n, 4)) : rng.below(n);
            const int x = L[(size_t)i];
            if (pairInteraction(x) != 0) {
                L.erase(L.begin() + i);
                continue;
            }
            add(x);
            add(E - x);
            L.erase(std::remove_if(L.begin(), L.end(),
                                   [&](int z) { return D[z] + D[E - z] != 0; }),
                    L.end());
        }
    }

    void completeSingles() {
        std::vector<int> L;
        for (int v = 1; v <= N; ++v)
            if (D[v] == 0) L.push_back(v);
        while (!L.empty() && !g.stopped()) {
            add(L[(size_t)rng.below((int)L.size())]);
            L.erase(std::remove_if(L.begin(), L.end(), [&](int z) { return D[z] != 0; }),
                    L.end());
        }
    }

    void complete(bool pairs) {
        if (pairs) completePairs();
        completeSingles();
    }

    static bool isPrime(int p) {
        if (p < 2) return false;
        for (int q = 2; (long long)q * q <= p; ++q)
            if (p % q == 0) return false;
        return true;
    }

    static int primitiveRoot(int p) {
        for (int r = 2; r < p; ++r) {
            long long x = r;
            int ord = 1;
            while (x != 1) {
                x = x * r % p;
                ++ord;
            }
            if (ord == p - 1) return r;
        }
        return 1;
    }

    // Ruzsa Sidon set modulo p(p-1), dilated, best window of length ~E/3,
    // then mirrored through E. Conflicting pairs are simply skipped.
    void algebraicSeed() {
        const int lo = std::max(1, E - N);
        const int span = E - 2 * lo;
        if (span < 12) return;
        const int L = (int)(span / 3.0 * (1.0 + 0.15 * rng.uni())) + 1;
        std::vector<int> primes;
        const int pmax = (int)std::sqrt(1.6 * L) + 3;
        for (int p = 3; p <= pmax; ++p) {
            const double M = (double)p * (p - 1);
            if (isPrime(p) && M >= 0.7 * L && M <= 1.6 * L) primes.push_back(p);
        }
        if (primes.empty()) {
            int p = std::max(3, (int)std::sqrt((double)L));
            while (!isPrime(p)) ++p;
            primes.push_back(p);
        }
        const int p = primes[(size_t)rng.below((int)primes.size())];
        const long long M = (long long)p * (p - 1);
        const long long win = std::min<long long>(L, M);
        const int root = primitiveRoot(p);
        std::vector<long long> R;
        long long pw = 1;
        for (int i = 1; i < p; ++i) {
            pw = pw * root % p;
            long long x = ((long long)i * p - (long long)(p - 1) * pw) % M;
            if (x < 0) x += M;
            R.push_back(x);
        }
        std::vector<int> bestB;
        for (int tr = 0; tr < 40; ++tr) {
            long long c = 1 + rng.below((int)std::min<long long>(M - 1, 2000000000LL));
            while (std::gcd(c, M) != 1) c = c % M + 1;
            std::vector<long long> b;
            for (long long r : R) b.push_back(r * c % M);
            std::sort(b.begin(), b.end());
            const size_t k = b.size();
            for (size_t i = 0; i < k; ++i) b.push_back(b[i] + M);
            size_t j = 0, bi = 0, bc = 0;
            for (size_t i = 0; i < k; ++i) {
                if (j < i) j = i;
                while (j < i + k && b[j] - b[i] < win) ++j;
                if (j - i > bc) {
                    bc = j - i;
                    bi = i;
                }
            }
            if (bc > bestB.size()) {
                bestB.clear();
                for (size_t i = bi; i < bi + bc; ++i) bestB.push_back((int)(b[i] - b[bi]));
            }
        }
        for (int off : bestB) {
            const int x = lo + off, y = E - x;
            if (x >= y || y > N) continue;
            if (D[x] + D[y] == 0 && pairInteraction(x) == 0) {
                add(x);
                add(y);
            }
        }
    }

    // ---------------------------------------- k-out / (k+1)-in on valid sets
    void exchange(int k) {
        const int m0 = size();
        if (m0 <= k) return;
        std::vector<int> removed;
        bool pairOut = false;
        while ((int)removed.size() < k) {
            const int u = A[(size_t)rng.below(size())];
            const int y = E - u;
            removed.push_back(u);
            removeVal(u);
            if ((int)removed.size() < k && y != u && in[y] && rng.uni() < pPair) {
                removed.push_back(y);
                removeVal(y);
                pairOut = true;
            }
        }
        const int base = size();
        complete(pairOut && rng.uni() < 0.7);
        if (size() < m0) {
            while (size() > base) removeAt(size() - 1);
            for (int u : removed) add(u);
        }
    }

    void polish() {
        const int trials = std::min(400, 2 * size() + 10);
        for (int t = 0; t < trials && !g.stopped(); ++t) {
            exchange(1 + rng.below(4));
            if (size() > g.best.load()) g.report(A, E, tid);
        }
    }

    // ------------------------------------------------------- fixed-size search
    int findUnpaired() {
        int pick = 0, n = 0;
        for (int a : A)
            if (!in[E - a] && rng.below(++n) == 0) pick = a;
        return pick;
    }

    bool growTo(int goal) {
        setT(0.2 * tscale);
        while (size() < goal) {
            if (g.stopped()) return false;
            const int gap = goal - size();
            if (rng.uni() < pPair) {
                if (gap >= 2) {
                    const int x = samplePair(false);
                    if (x) {
                        add(x);
                        add(E - x);
                        continue;
                    }
                } else {
                    const int s = findUnpaired();
                    if (s) {
                        removeVal(s);
                        const int x = samplePair(false);
                        if (x) {
                            add(x);
                            add(E - x);
                            continue;
                        }
                        add(s);
                    }
                }
            }
            const int v = sampleSingle(false);
            if (!v) return false;
            add(v);
        }
        return true;
    }

    int pickRemoval() {
        const int m = size();
        if (rng.uni() < qConf) {
            int pick = 0, n = 0;
            for (int u : A) {
                const int r = D[u] - BIG - w[2 * u] - (m - (int)in[E - u]);
                if (r > 0 && rng.below(++n) == 0) pick = u;
            }
            if (pick) return pick;
        }
        return A[(size_t)rng.below(m)];
    }

    void step() {
        ++iter;
        const int u = pickRemoval();
        const int y = E - u;
        if (y != u && in[y] && rng.uni() < pPair) {
            removeVal(u);
            removeVal(y);
            if (useTabu) {
                const long long until = iter + 3 + rng.below(size() / 4 + 4);
                tabu[(size_t)u] = until;
                tabu[(size_t)y] = until;
            }
            int x = samplePair(useTabu);
            if (!x) x = u;
            add(x);
            add(E - x);
        } else {
            removeVal(u);
            if (useTabu) tabu[(size_t)u] = iter + 3 + rng.below(size() / 4 + 4);
            int v = sampleSingle(useTabu);
            if (!v) v = u;
            add(v);
        }
    }

    bool anneal(long long steps) {
        const double ratio = Tlo / Thi;
        for (long long i = 0; i < steps; ++i) {
            if ((i & 15) == 0) {
                if (g.stopped()) return false;
                if (size() < g.best.load()) return false;
                setT(Thi * std::pow(ratio, (double)i / (double)steps));
            }
            step();
            if (dynamicE && (i & 31) == 31) retargetE();
            if (energy == 0) return true;
        }
        return false;
    }

    // --------------------------------------------------------------- one run
    int clampE(long long e) const {
        return (int)std::max<long long>(2, std::min<long long>(2LL * N, e));
    }

    int chooseE() {
        const double r = rng.uni();
        if (runs == 0 && tid < 3) return clampE((long long)N + 1 - tid);
        if (r < 0.30) {
            static const int off[] = {1, 0, -1, 2, -2, 3, -3, 4};
            return clampE((long long)N + off[rng.below(8)]);
        }
        if (r < 0.50) {
            int be;
            {
                std::lock_guard<std::mutex> lk(g.mu);
                be = g.bestE;
            }
            if (be > 0) {
                const int rad = std::max(2, N / 100);
                return clampE((long long)be + rng.below(2 * rad + 1) - rad);
            }
        }
        double f = tid * 0.6180339887498949 + (double)runs * 0.7548776662466927;
        f -= std::floor(f);
        return clampE(std::llround((0.85 + 0.40 * f) * N));
    }

    void run() {
        const double r = rng.uni();
        pPair = r < 0.55 ? 1.0 : (r < 0.80 ? 0.6 : 0.15);
        const double q = rng.uni();
        qConf = q < 0.3 ? 0.0 : (q < 0.7 ? 0.3 : 0.6);
        useTabu = rng.uni() < 0.35;
        dynamicE = rng.uni() < 0.2;
        lex = rng.uni() < 0.5;
        tscale = std::max(0.4, std::min(1.6, 7.0 / logN));
        if (pPair > 0.5) tscale *= 1.5;
        Thi = (0.30 + 0.30 * rng.uni()) * tscale;
        Tlo = (0.10 + 0.08 * rng.uni()) * tscale;
        if (useTabu) Thi = Tlo = (0.12 + 0.15 * rng.uni()) * tscale;

        // Initial valid set.
        const double kind = rng.uni();
        bool warm = false;
        if (runs > 0 && kind < 0.35) {
            std::vector<int> a;
            int e = 0;
            {
                std::lock_guard<std::mutex> lk(g.mu);
                a = g.bestA;
                e = g.bestE;
            }
            if (!a.empty() && e > 0) {
                reset(clampE(e));
                for (int x : a) add(x);
                warm = true;
                if (!useTabu) Thi = std::max(Tlo, Thi * 0.7);
            }
        }
        if (!warm) {
            reset(chooseE());
            if (kind > 0.70 || (runs == 0 && (tid & 1) == 0)) algebraicSeed();
            complete(rng.uni() < std::max(pPair, 0.5));
        }

        int fails = 0;
        for (int round = 0; round < 40 && !g.stopped();) {
            if (energy == 0) {
                ++round;
                complete(pPair > 0.5);
                g.report(A, E, tid);
                polish();
                g.report(A, E, tid);
                if (g.stopped()) return;
                const int goal =
                    std::max(size() + 1, g.best.load() + (rng.uni() < 0.7 ? 1 : 0));
                if (!growTo(goal)) return;
                fails = 0;
                continue;
            }
            const long long steps = (long long)((3000.0 + 30.0 * size()) * effort);
            if (!anneal(steps * (1 + fails))) {
                if (size() < g.best.load()) return;
                const int maxFails = size() > g.best.load() ? 3 : 2;
                if (++fails >= maxFails) return;
            }
        }
    }
};

// ---------------------------------------------------------------------- main
int main(int argc, char** argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: %s <N> <target_size> <threads> <seconds> <out_file>\n",
                     argv[0]);
        return 2;
    }
    const long long n = std::atoll(argv[1]);
    const int target = std::atoi(argv[2]);
    int threads = std::atoi(argv[3]);
    const double seconds = std::atof(argv[4]);
    if (n < 1 || n > 100000000LL || target < 1 || !(seconds > 0)) {
        std::fprintf(stderr, "error: need 1 <= N <= 1e8, target_size >= 1, seconds > 0\n");
        return 2;
    }
    if (threads <= 0) threads = std::max(1, (int)std::thread::hardware_concurrency());

    Shared g;
    g.N = (int)n;
    g.target = target;
    g.outFile = argv[5];
    g.start = Clock::now();
    g.deadline = g.start + std::chrono::duration_cast<Clock::duration>(
                               std::chrono::duration<double>(seconds));

    std::printf("N=%d target=%d threads=%d seconds=%.1f  (2/sqrt(3))*sqrt(N)=%.2f\n", g.N,
                target, threads, seconds, 2.0 / std::sqrt(3.0) * std::sqrt((double)g.N));
    std::fflush(stdout);

    std::random_device rd;
    const uint64_t seed = ((uint64_t)rd() << 32) ^ (uint64_t)rd() ^
                          (uint64_t)Clock::now().time_since_epoch().count();
    std::vector<std::thread> pool;
    pool.reserve((size_t)threads);
    for (int t = 0; t < threads; ++t)
        pool.emplace_back([&g, t, seed]() {
            Worker wk(g, t, seed + 0xD1342543DE82EF95ULL * (uint64_t)(t + 1));
            wk.loop();
        });
    for (auto& th : pool) th.join();

    const double el = std::chrono::duration<double>(Clock::now() - g.start).count();
    const int best = g.best.load();
    std::printf("done: best=%d target=%d (%s) elapsed=%.2fs file=%s\n", best, target,
                best >= target ? "reached" : "not reached", el, g.outFile.c_str());
    return best >= target ? 0 : 1;
}
