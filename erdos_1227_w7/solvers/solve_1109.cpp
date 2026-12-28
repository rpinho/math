// Erdos #1109 / OEIS A392164: max A in {1..N} with every a+b (a<=b in A) squarefree.
//
// Vertices of residue r (mod 4) are stored by slot i, value 4i+r. Then
// value(i)+value(j) = 4(i+j)+2r depends only on i+j, so the non-adjacency row of
// slot j is a contiguous window bad[j..j+M) of ONE array. Adding, dropping or swapping
// a vertex is a pure SIMD pass over M ~ N/4 slots, with no V*V bitset.
//
// Each slice: seed (empty / greedy / residue classes / reheated elite / "wave" rebuilt from
// an elite's dominant frequencies mod p^2), anneal, then breakout local search (BLS).
// Above N=3065 outputs are constructive lower bounds, not proven optima; results vary by seed
// and time budget.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>

using u8 = uint8_t; using u16 = uint16_t; using u32 = uint32_t; using u64 = uint64_t;

static volatile std::sig_atomic_t g_stop = 0;
static void on_signal(int) { g_stop = 1; }

static double now_s() {
    using namespace std::chrono;
    return duration<double>(steady_clock::now().time_since_epoch()).count();
}

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed) {}
    u64 next() {  // splitmix64
        u64 z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    u32 below(u32 n) { return (u32)(((next() >> 32) * (u64)n) >> 32); }
};

static std::vector<u8> sieve_squarefree(int limit) {
    std::vector<u8> sf((size_t)limit + 1, 1);
    sf[0] = 0;
    int root = 1;
    while ((int64_t)(root + 1) * (root + 1) <= limit) ++root;
    std::vector<u8> comp((size_t)root + 1, 0);
    for (int p = 2; p <= root; ++p) {
        if (comp[p]) continue;
        for (int64_t q = (int64_t)p * p; q <= root; q += p) comp[(size_t)q] = 1;
        const int64_t pp = (int64_t)p * p;
        for (int64_t m = pp; m <= limit; m += pp) sf[(size_t)m] = 0;
    }
    return sf;
}

static const double PI = 3.14159265358979323846;
static const int PR[8] = {3, 5, 7, 11, 13, 17, 19, 23};

// A good clique and, per prime p, the frequency c/p^2 (with weight w) maximising
// mean sin(2 pi c a / p^2): members crowd into a half-arc mod p^2, so sums avoid 0.
struct Elite { std::vector<int> C; int c[8]; double w[8]; };

// T holds slot indices: u16 while N/4 < 65536, u32 beyond that.
template <class T>
struct Solver {
    static constexpr T IN_C = (T)0x2000;     // bias on slots in the clique
    static constexpr T NOT_V = (T)0x4000;    // bias on slots that are not vertices
    static constexpr int BLK = 64;

    int N, r, M;
    Rng rng;
    std::vector<T> bad;       // bad[s] = all-ones if 4s+2r is NOT squarefree, else 0
    std::vector<T> nn;        // number of clique members blocking slot i (+ bias)
    std::vector<T> xr;        // xor of blocking members: the sole blocker when nn==1
    std::vector<T> pool;      // scratch mask for the greedy construction
    std::vector<u64> tabu;    // iteration until which the slot may not enter by a swap
    std::vector<u64> stamp;   // last iteration at which the slot moved
    std::vector<int> C, pos, verts, add, one, two, tie;
    std::vector<int> best, localBest;
    u64 it = 0, lastImp = 0, starts = 0;
    int stalls = 0;
    static constexpr u64 plateau = 4000;
    std::vector<Elite> elites;

    Solver(int N_, int r_, const std::vector<u8>& sf, u64 seed) : N(N_), r(r_), rng(seed) {
        const int slots = N >= r ? (N - r) / 4 + 1 : 0;
        M = (slots + BLK - 1) / BLK * BLK;
        bad.assign((size_t)2 * M + BLK, 0);
        for (int s = 0; s <= 2 * (slots - 1); ++s)
            bad[s] = sf[(size_t)4 * s + 2 * r] ? (T)0 : (T)~(T)0;
        nn.assign(M, NOT_V); xr.assign(M, 0); pool.assign(M, 0);
        tabu.assign(M, 0); stamp.assign(M, 0); pos.assign(M, -1);
        for (int i = 0; i < slots; ++i)
            if (sf[(size_t)4 * i + r]) { nn[i] = 0; verts.push_back(i); }
    }
    int val(int i) const { return 4 * i + r; }

    void push(int v) { pos[v] = (int)C.size(); C.push_back(v); nn[v] = (T)(nn[v] + IN_C); }
    void pull(int u) {
        const int p = pos[u], w = C.back();
        C[p] = w; pos[w] = p; C.pop_back(); pos[u] = -1; nn[u] = (T)(nn[u] - IN_C);
    }
    void addV(int v) {
        push(v);
        const T* __restrict b = bad.data() + v; T* __restrict a = nn.data(); T* __restrict x = xr.data();
        const T k = (T)v; const int m = M;
        for (int i = 0; i < m; ++i) { a[i] = (T)(a[i] - b[i]); x[i] = (T)(x[i] ^ (b[i] & k)); }
        stamp[v] = it;
    }
    void dropV(int u) {
        pull(u);
        const T* __restrict b = bad.data() + u; T* __restrict a = nn.data(); T* __restrict x = xr.data();
        const T k = (T)u; const int m = M;
        for (int i = 0; i < m; ++i) { a[i] = (T)(a[i] + b[i]); x[i] = (T)(x[i] ^ (b[i] & k)); }
        stamp[u] = it;
    }
    void swapV(int u, int v) {  // u leaves, v enters
        pull(u); push(v);
        const T* __restrict bu = bad.data() + u; const T* __restrict bv = bad.data() + v;
        T* __restrict a = nn.data(); T* __restrict x = xr.data();
        const T ku = (T)u, kv = (T)v; const int m = M;
        for (int i = 0; i < m; ++i) {
            a[i] = (T)(a[i] + bu[i] - bv[i]);
            x[i] = (T)(x[i] ^ (bu[i] & ku) ^ (bv[i] & kv));
        }
        stamp[u] = stamp[v] = it;
    }
    // Collect slots with nn==0 / nn==1 (and nn==2 on request).
    void scan(bool wantTwo) {
        add.clear(); one.clear(); two.clear();
        const T lim = wantTwo ? 2 : 1;
        const T* a = nn.data();
        for (int s = 0; s < M; s += BLK) {
            T mn = (T)~(T)0;
            for (int i = 0; i < BLK; ++i) mn = std::min(mn, a[s + i]);
            if (mn > lim) continue;
            for (int i = s; i < s + BLK; ++i) {
                if (a[i] > lim) continue;
                (a[i] == 0 ? add : a[i] == 1 ? one : two).push_back(i);
            }
        }
    }
    // Number of pool slots compatible with v.
    int poolDegree(int v) const {
        const T* __restrict b = bad.data() + v; const T* __restrict p = pool.data();
        int total = 0;
        for (int s = 0; s < M; s += BLK) {
            T c = 0;
            for (int i = 0; i < BLK; ++i) c = (T)(c + (p[s + i] & (T)(b[s + i] + 1) & 1));
            total += c;
        }
        return total;
    }
    void clearC() { while (!C.empty()) dropV(C.back()); }
    void noteBest(double t0) {
        if (C.size() > localBest.size()) { localBest = C; lastImp = it; stalls = 0; }
        if (C.size() > best.size()) {
            best = C;
            printf("[%8.2fs] r=%d K=%zu start=%llu it=%llu\n", now_s() - t0, r, best.size(),
                   (unsigned long long)starts, (unsigned long long)it);
            fflush(stdout);
        }
    }
    // Greedy fill from the nn==0 pool: best remaining degree over a random sample.
    // order: 0 degree, 1 small values, 2 large values, 3 random.
    void greedy(int order, int sample) {
        for (;;) {
            scan(false);
            if (add.empty()) return;
            int pick = add[rng.below((u32)add.size())];
            if (order == 1) pick = add[rng.below((u32)std::min<size_t>(3, add.size()))];
            else if (order == 2) pick = add[add.size() - 1 - rng.below((u32)std::min<size_t>(3, add.size()))];
            else if (order == 0) {
                for (int i = 0; i < M; ++i) pool[i] = nn[i] == 0;
                int bd = -1;
                const int k = std::min<int>(sample, (int)add.size());
                for (int t = 0; t < k; ++t) {
                    const int j = t + (int)rng.below((u32)(add.size() - t));
                    std::swap(add[t], add[j]);
                    const int d = poolDegree(add[t]);
                    if (d > bd) { bd = d; pick = add[t]; }
                }
            }
            addV(pick);
        }
    }
    // Seed inside residue classes that cannot collide modulo small p^2.
    void residueSeed(int mode) {
        static const int P2[4] = {9, 25, 49, 121};
        std::vector<u8> ok((size_t)4 * 121, 1);
        for (int k = 0; k < 4; ++k) {
            const int q = P2[k]; u8* o = &ok[(size_t)k * 121];
            if (k >= mode) continue;
            if (k == 0 && rng.below(2)) {                       // a single class mod 9
                const int c = 1 + (int)rng.below(8);
                for (int x = 0; x < q; ++x) o[x] = x == c;
            } else {                                            // one of each pair {x,-x}
                o[0] = 0;
                for (int x = 1; x <= q / 2; ++x) { const u8 b = rng.below(2); o[x] = b; o[q - x] = !b; }
            }
        }
        std::vector<int> cand;
        for (int v : verts) {
            bool good = true;
            for (int k = 0; k < 4 && good; ++k) good = ok[(size_t)k * 121 + val(v) % P2[k]];
            if (good) cand.push_back(v);
        }
        std::vector<int> rest;
        while (!cand.empty()) {
            std::fill(pool.begin(), pool.end(), (T)0);
            for (int v : cand) pool[v] = 1;
            int pick = -1, bd = -1;
            for (int t = 0; t < 24; ++t) {
                const int v = cand[rng.below((u32)cand.size())], d = poolDegree(v);
                if (d > bd) { bd = d; pick = v; }
            }
            addV(pick);
            rest.clear();
            for (int v : cand) if (nn[v] == 0) rest.push_back(v);
            cand.swap(rest);
        }
    }
    void restart() {
        clearC();
        ++it;
        const u32 k = (u32)(starts++ % 8);
        static const int MODE[8] = {0, 1, 2, 3, 0, 1, 4, 0};
        if (MODE[k]) residueSeed(MODE[k]);
        greedy(k == 4 ? 1 + (int)rng.below(3) : 0, 32);
        localBest.clear(); lastImp = it; stalls = 0;
    }
    int oldest(const std::vector<int>& v) {
        int b = v[0]; u32 ties = 1;
        for (size_t i = 1; i < v.size(); ++i) {
            if (stamp[v[i]] < stamp[b]) { b = v[i]; ties = 1; }
            else if (stamp[v[i]] == stamp[b] && rng.below(++ties) == 0) b = v[i];
        }
        return b;
    }
    void forceIn(int v) {  // evict every blocker of v, then add it
        std::vector<int> out;
        for (int u : C) if (bad[u + v]) out.push_back(u);
        for (int u : out) { dropV(u); tabu[u] = it + 7 + rng.below(10); }
        addV(v);
    }
    // One BLS move: add if possible, else a non-tabu 1-1 swap, else drop / perturb.
    void step(double t0) {
        ++it;
        scan(false);
        if (!add.empty()) {
            addV(add.size() == 1 ? add[0] : oldest(add));
            if (C.size() > localBest.size() || C.size() > best.size()) noteBest(t0);
            return;
        }
        if (it - lastImp > plateau) {                            // plateau exhausted
            lastImp = it;
            ++stalls;
            if (stalls % 4 == 0) {                               // back to the incumbent
                clearC();
                for (int v : localBest) addV(v);
            }
            const int k = 1 + (int)rng.below((u32)(2 + std::min(stalls, 20) / 2));
            for (int t = 0; t < k; ++t) {
                scan(true);
                if (!two.empty() && rng.below(4)) forceIn(two[rng.below((u32)two.size())]);
                else {
                    int v = verts[rng.below((u32)verts.size())];
                    for (int q = 0; q < 50; ++q) {
                        const int w = verts[rng.below((u32)verts.size())];
                        if (pos[w] < 0 && (pos[v] >= 0 || nn[w] < nn[v])) v = w;
                    }
                    if (pos[v] < 0) forceIn(v);
                }
            }
            return;
        }
        tie.clear();
        for (int v : one) if (tabu[v] <= it) tie.push_back(v);
        if (!tie.empty()) {
            const int v = rng.below(100) < 90 ? oldest(tie) : tie[rng.below((u32)tie.size())];
            const int u = (int)xr[v];
            tabu[u] = it + 7 + rng.below((u32)one.size() / 4 + 5);
            swapV(u, v);
            return;
        }
        if (C.empty()) return;
        const int u = C[rng.below((u32)C.size())];               // all swaps tabu: drop one
        tabu[u] = it + 7 + rng.below(10);
        dropV(u);
    }
    // One annealing pass: a random vertex evicts its k blockers with prob exp(-(k-1)/temp).
    void anneal(double tb, double te, double until, double t0) {
        const double ts = now_s(), span = std::max(1e-3, until - ts);
        localBest.clear();
        u32 accept[33];
        const u32 nv = (u32)verts.size();
        std::vector<int> out;
        while (!g_stop) {
            const double f = (now_s() - ts) / span;
            if (f >= 1) break;
            const double temp = tb * std::pow(te / tb, f);
            accept[0] = accept[1] = ~0u;
            for (int k = 2; k < 33; ++k) accept[k] = (u32)(4294967295.0 * std::exp(-(k - 1) / temp));
            for (int moves = 0, tries = 0; moves < 64 && tries < 60000; ++tries) {
                const u64 z = rng.next();
                const int v = verts[(u32)(((z >> 32) * nv) >> 32)];
                const u32 k = nn[v];
                if (k > 32 || (u32)z > accept[k]) continue;
                ++moves; ++it;
                if (k == 0) { addV(v); if (C.size() > localBest.size()) noteBest(t0); }
                else if (k == 1) swapV((int)xr[v], v);
                else {
                    out.clear();
                    for (int u : C) if (bad[u + v]) out.push_back(u);
                    for (size_t i = 1; i < out.size(); ++i) dropV(out[i]);
                    swapV(out[0], v);
                }
            }
        }
    }
    const Elite& pickElite(const std::vector<Elite>& e) {        // sorted; within 4% of the top
        u32 n = 1;
        while (n < e.size() && e[n].C.size() * 100 >= e[0].C.size() * 96) ++n;
        return e[rng.below(n)];
    }
    void bls(double until, double t0) {                          // from localBest
        clearC();
        for (int v : localBest) addV(v);
        lastImp = it; stalls = 0;
        while (!g_stop && now_s() < until) for (int k = 0; k < 32; ++k) step(t0);
    }
    void addElite() {
        if (localBest.empty()) return;
        for (const Elite& e : elites) if (e.C.size() == localBest.size()) {
            size_t common = 0;
            for (int v : e.C) common += std::find(localBest.begin(), localBest.end(), v) != localBest.end();
            if (common * 10 > e.C.size() * 9) return;            // near duplicate
        }
        Elite e; e.C = localBest;
        for (int k = 0; k < 8; ++k) {
            const int q = PR[k] * PR[k];
            std::vector<double> sn(q), h(q, 0.0);
            for (int x = 0; x < q; ++x) sn[x] = std::sin(2 * PI * x / q);
            for (int v : e.C) h[val(v) % q] += 1.0 / e.C.size();
            e.c[k] = 1; e.w[k] = -2;
            for (int c = 1; c < q; ++c) {
                double m = 0;
                for (int x = 0, y = 0; x < q; ++x, y = (y + c) % q) m += h[x] * sn[y];
                if (m > e.w[k]) { e.w[k] = m; e.c[k] = c; }
            }
        }
        elites.push_back(e);
        std::stable_sort(elites.begin(), elites.end(),
                         [](const Elite& a, const Elite& b) { return a.C.size() > b.C.size(); });
        if (elites.size() > 8) elites.pop_back();
    }
    // Rebuild a clique from an elite's frequencies. Signs are free, so each draw is new.
    void waveSeed(const Elite& e) {
        std::vector<std::pair<double, int>> ord;
        int c[8]; bool use[8];
        for (int k = 0; k < 8; ++k) {
            const int q = PR[k] * PR[k];
            c[k] = rng.below(2) ? e.c[k] : q - e.c[k];
            use[k] = rng.below(8) != 0;
        }
        for (int v : verts) {
            double s = 0;
            for (int k = 0; k < 8; ++k) if (use[k]) {
                const int q = PR[k] * PR[k];
                s += e.w[k] * std::min(0.5, std::sin(2 * PI * ((int64_t)c[k] * val(v) % q) / q));
            }
            ord.push_back({-s, v});
        }
        std::sort(ord.begin(), ord.end());
        clearC();
        for (auto& o : ord) if (nn[o.second] == 0) addV(o.second);
    }
    void run(double until, double t0, double frac, const std::vector<Elite>& other) {
        if (verts.empty()) return;
        const double t = now_s(), mid = t + 0.85 * (until - t), x = rng.below(1000) / 1000.0;
        double hot = 0.6 + 0.4 * rng.below(1000) / 1000.0;
        const double warm = 0.38 * (0.75 + 0.5 * rng.below(1000) / 1000.0);
        ++starts;
        if (frac > 0.35 && !elites.empty() && x < 0.4) {
            hot = warm;
            clearC();
            for (int v : pickElite(elites).C) addV(v);
        } else if (frac > 0.35 && !elites.empty() && x < 0.8) {
            hot = warm;
            const std::vector<Elite>& src =
                !other.empty() && other[0].C.size() > elites[0].C.size() ? other : elites;
            waveSeed(pickElite(src));
        } else if (rng.below(4) == 0) restart();
        else clearC();
        anneal(hot, 0.15, mid, t0);
        bls(until, t0);
        addElite();
    }
    std::vector<int> bestValues() const {
        std::vector<int> a;
        for (int i : best) a.push_back(val(i));
        std::sort(a.begin(), a.end());
        return a;
    }
};

// Independent check: shares nothing with the sieve or the search.
static bool verify(const std::vector<int>& a, int N) {
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] < 1 || a[i] > N || (i && a[i] <= a[i - 1])) return false;
        for (size_t j = i; j < a.size(); ++j) {
            const int64_t s = (int64_t)a[i] + a[j];
            for (int64_t d = 2; d * d <= s; ++d) if (s % (d * d) == 0) return false;
        }
    }
    return !a.empty();
}

template <class T>
static int solve(int N, double secs, u64 seed, const char* out) {
    const double t0 = now_s(), tEnd = t0 + secs;
    const std::vector<u8> sf = sieve_squarefree(2 * N + 8);
    Solver<T> s1(N, 1, sf, seed * 2 + 1), s3(N, 3, sf, (seed * 2 + 2) ^ 0xD1B54A32D192ED03ULL);
    printf("N=%d V1=%zu V3=%zu seconds=%.1f seed=%llu\n", N, s1.verts.size(), s3.verts.size(), secs,
           (unsigned long long)seed);
    fflush(stdout);
    // One slice is one anneal + BLS polish. Residues alternate evenly for half the budget,
    // then the leader gets 3 of every 4 slices.
    const double M = std::max(1, s1.M);
    const double slice = std::min(secs / 24, std::max(0.05, 1.8 * (M / 15000) * (M / 15000)) *
                                                 std::max(1.0, std::sqrt(secs / 60)));
    for (u64 k = 0; !g_stop && now_s() < tEnd; ++k) {
        const double frac = (now_s() - t0) / secs;
        bool first = k % 2 == 0;
        if (frac > 0.5 && s1.best.size() != s3.best.size() && k % 4 < 2) first = s1.best.size() > s3.best.size();
        const double until = std::min(tEnd, now_s() + slice);
        if (first) s1.run(until, t0, frac, s3.elites); else s3.run(until, t0, frac, s1.elites);
    }
    const bool one = s1.best.size() >= s3.best.size();
    const std::vector<int> a = one ? s1.bestValues() : s3.bestValues();
    printf("r=1: K=%zu it=%llu starts=%llu | r=3: K=%zu it=%llu starts=%llu\n", s1.best.size(),
           (unsigned long long)s1.it, (unsigned long long)s1.starts, s3.best.size(),
           (unsigned long long)s3.it, (unsigned long long)s3.starts);
    if (!verify(a, N)) { fprintf(stderr, "FATAL: verification failed, nothing written\n"); return 2; }
    FILE* f = fopen(out, "w");
    if (!f) { perror(out); return 3; }
    for (int x : a) fprintf(f, "%d\n", x);
    if (fclose(f) != 0) { perror(out); return 3; }
    printf("N=%d K=%zu mod4=%d\n", N, a.size(), one ? 1 : 3);
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 5) { fprintf(stderr, "usage: %s <N> <seconds> <seed> <out_file>\n", argv[0]); return 1; }
    const long N = atol(argv[1]);
    const double secs = atof(argv[2]);
    const u64 seed = strtoull(argv[3], nullptr, 10);
    if (N < 1 || N > 100000000L || !(secs > 0)) { fprintf(stderr, "bad N or seconds\n"); return 1; }
    std::signal(SIGINT, on_signal);
    std::signal(SIGTERM, on_signal);
    return N / 4 + 64 < 65536 ? solve<u16>((int)N, secs, seed, argv[4]) : solve<u32>((int)N, secs, seed, argv[4]);
}
