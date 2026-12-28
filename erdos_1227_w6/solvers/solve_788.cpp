// solve_788.cpp - heuristic upper bounds for Erdos Problem #788 (OEIS A401830).
// Build: c++ -O3 -march=native -std=c++17 -pthread solve_788.cpp -o solve_788
// Usage: ./solve_788 <n> <seconds> <threads> <out_file>
//
// Vertex i in [0,m), m = n-1, stands for the integer n+1+i.  The sum of vertices i<j is
// 2n+2+t with t = i+j in [1, 2m-3], so B is stored as a 128-bit mask over t.
// The search is heuristic, but alpha(G_B) is exact and is recomputed by an independent routine
// before anything is reported or written.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using Clock = std::chrono::steady_clock;

static inline int pop(u64 x) { return __builtin_popcountll(x); }
static inline int low(u64 x) { return __builtin_ctzll(x); }
static inline int pop128(u128 x) { return pop((u64)x) + pop((u64)(x >> 64)); }
static inline u128 bit128(int t) { return (u128)1 << t; }

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed) {}
    u64 next() {  // splitmix64
        u64 z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    int below(int n) { return (int)(((next() >> 32) * (u64)n) >> 32); }
    double real() { return ((next() >> 11) + 1) * (1.0 / 9007199254740992.0); }  // (0,1]
};

// Exact maximum independent set: branch and bound with degree reductions and a greedy
// clique-cover bound (= greedy colouring bound for cliques in the complement graph).
struct Mis {
    u64 adj[64] = {};
    int best = 0, stopAt = 64;
    u64 bestSet = 0;

    void toggle(int t, int m) {
        for (int i = std::max(0, t - m + 1); 2 * i < t; ++i) {
            int j = t - i;
            adj[i] ^= 1ULL << j;
            adj[j] ^= 1ULL << i;
        }
    }

    // Returns true once an independent set of size >= stopAt has been found.
    bool rec(u64 P, u64 S, int size) {
        for (;;) {
            int maxDeg, maxV;
            bool changed;
            do {
                if (size + pop(P) <= best) return false;
                changed = false;
                maxDeg = -1;
                maxV = -1;
                for (u64 Q = P; Q;) {
                    int v = low(Q);
                    Q &= Q - 1;
                    int d = pop(adj[v] & P);
                    if (d <= 1) {  // some maximum independent set contains v
                        S |= 1ULL << v;
                        ++size;
                        P &= ~(adj[v] | (1ULL << v));
                        Q &= P;
                        changed = true;
                    } else if (d > maxDeg) {
                        maxDeg = d;
                        maxV = v;
                    }
                }
            } while (changed && P);
            if (!P) {
                if (size > best) {
                    best = size;
                    bestSet = S;
                }
                return best >= stopAt;
            }
            if (maxDeg == 2) {  // disjoint cycles: any vertex is in a maximum set
                S |= 1ULL << maxV;
                ++size;
                P &= ~(adj[maxV] | (1ULL << maxV));
                continue;
            }
            int need = best - size, cover = 0;
            for (u64 U = P; U && cover <= need; ++cover) {
                for (u64 Q = U; Q;) {
                    int v = low(Q);
                    U &= ~(1ULL << v);
                    Q &= adj[v];
                    Q &= U;
                }
            }
            if (cover <= need) return false;
            if (rec(P & ~(adj[maxV] | (1ULL << maxV)), S | (1ULL << maxV), size + 1)) return true;
            P &= ~(1ULL << maxV);
        }
    }

    // Exact unless the result reaches 'stop'. 'known' must be independent.
    int solve(u64 all, u64 known, int stop) {
        best = pop(known);
        bestSet = known;
        stopAt = stop;
        if (best < stopAt) rec(all, 0, 0);
        return best;
    }
};

// Independent check, straight from the definition; shares no code with Mis.
struct Verifier {
    std::vector<std::vector<char>> e;
    int best = 0;
    void go(const std::vector<int>& P, int size) {
        if (size + (int)P.size() <= best) return;
        int pick = -1, bd = -1;
        for (int v : P) {
            int d = 0;
            for (int w : P) d += e[v][w];
            if (d <= 1) {
                pick = v;
                bd = d;
                break;
            }
            if (d > bd) {
                bd = d;
                pick = v;
            }
        }
        if (pick < 0) {
            best = size;
            return;
        }
        std::vector<int> a, b;
        for (int w : P)
            if (w != pick) {
                b.push_back(w);
                if (!e[pick][w]) a.push_back(w);
            }
        go(a, size + 1);
        if (bd > 1) go(b, size);
    }
    static int alpha(int n, const std::vector<int>& B) {
        std::vector<char> in(4 * n + 1, 0);
        for (int b : B) in[b] = 1;
        Verifier v;
        int m = n - 1;
        v.e.assign(m, std::vector<char>(m, 0));
        std::vector<int> P;
        for (int i = 0; i < m; ++i) {
            P.push_back(i);
            for (int j = 0; j < m; ++j) v.e[i][j] = i != j && in[(n + 1 + i) + (n + 1 + j)];
        }
        v.go(P, 0);
        return v.best;
    }
};

struct Shared {
    int n = 0, m = 0, T = 0;  // usable t: 1..T
    std::string out;
    Clock::time_point start, end;
    std::mutex mu;
    std::atomic<int> bestF{1 << 30};
    int bestAlpha = 0;
    std::vector<u128> pool;  // distinct solutions attaining bestF
    std::atomic<bool> ioError{false};
    std::atomic<u64> evals{0};

    std::vector<int> toList(u128 B) const {
        std::vector<int> r;
        for (int t = 0; t < 128; ++t)
            if ((B >> t) & 1) r.push_back(2 * n + 2 + t);
        return r;
    }
    void write(const std::vector<int>& L) {
        std::string tmp = out + ".tmp";
        FILE* fp = std::fopen(tmp.c_str(), "w");
        bool ok = fp != nullptr;
        if (fp) {
            std::fprintf(fp, "%d %d\n", n, (int)L.size());
            if (!L.empty()) {
                for (size_t i = 0; i < L.size(); ++i) std::fprintf(fp, i ? " %d" : "%d", L[i]);
                std::fprintf(fp, "\n");
            }
            ok = !std::ferror(fp);
            ok = (std::fclose(fp) == 0) && ok;
            ok = ok && std::rename(tmp.c_str(), out.c_str()) == 0;
        }
        ioError = !ok;
    }
    void submit(u128 B, int alpha) {
        int f = pop128(B) + alpha;
        std::lock_guard<std::mutex> g(mu);
        if (f > bestF) return;
        if (f == bestF) {
            if (pool.size() < 256 && std::find(pool.begin(), pool.end(), B) == pool.end())
                pool.push_back(B);
            return;
        }
        std::vector<int> L = toList(B);
        int check = Verifier::alpha(n, L);
        if (check != alpha) {
            std::fprintf(stderr, "internal error: alpha %d but verifier says %d\n", alpha, check);
            std::abort();
        }
        bestF = f;
        bestAlpha = alpha;
        pool.assign(1, B);
        if (!L.empty()) write(L);
        std::fprintf(stderr, "[%8.2fs] |B|=%d alpha=%d f<=%d\n",
                     std::chrono::duration<double>(Clock::now() - start).count(), (int)L.size(),
                     alpha, f);
    }
};

struct Worker {
    static constexpr double EPS = 0.04;  // tie-break: prefer smaller alpha at equal f
    static constexpr int CACHE = 512;

    Shared& sh;
    Rng rng;
    int m, T;
    u64 all;
    Mis g;
    u128 B = 0;
    int k = 0, alpha = 0;
    u64 C = 0;  // a maximum independent set of the current graph
    int localF = 1 << 30;
    u64 step = 0, evals = 0;
    u64 tabu[128] = {};
    // Known independent sets, stored as sum masks: S is independent for B iff sums(S)&B == 0.
    u128 cSum[CACHE] = {};
    int cSize[CACHE] = {};
    int cPos = 0;

    Worker(Shared& s, u64 seed)
        : sh(s), rng(seed), m(s.m), T(s.T), all(m >= 64 ? ~0ULL : (1ULL << m) - 1) {}

    static double cost(int k, int a) { return k + a * (1.0 + EPS); }

    static u128 sums(u64 S) {
        u128 r = 0;
        for (u64 P = S; P;) {
            int v = low(P);
            P &= P - 1;
            r |= (u128)P << v;
        }
        return r;
    }

    void remember(u64 S) {
        cSum[cPos] = sums(S);
        cSize[cPos] = pop(S);
        cPos = (cPos + 1) % CACHE;
    }

    bool refuted(u128 NB, int limit) {
        for (int i = 0; i < CACHE; ++i)
            if (cSize[i] > limit && !(cSum[i] & NB)) {
                if (i) {  // transpose towards the front so useful witnesses are found early
                    int j = i / 2;
                    std::swap(cSum[i], cSum[j]);
                    std::swap(cSize[i], cSize[j]);
                }
                return true;
            }
        return false;
    }

    void applyMask(u128 D) {
        for (u64 lo = (u64)D; lo; lo &= lo - 1) g.toggle(low(lo), m);
        for (u64 hi = (u64)(D >> 64); hi; hi &= hi - 1) g.toggle(64 + low(hi), m);
    }

    void load(u128 NB) {
        applyMask(B ^ NB);
        B = NB;
        k = pop128(B);
        alpha = g.solve(all, 0, 64);
        C = g.bestSet;
        ++evals;
        remember(C);
        note();
    }

    void note() {
        if (k + alpha < localF) localF = k + alpha;
        if (k + alpha <= sh.bestF) sh.submit(B, alpha);
    }

    // Moves to NB if its cost is at most thr.
    bool tryMove(u128 NB, double thr) {
        int nk = pop128(NB);
        double room = (thr - nk) / (1.0 + EPS);
        if (room < 1.0) return false;
        int limit = std::min(m, (int)std::floor(room + 1e-9));
        u128 D = B ^ NB;
        bool onlyAdds = !(B & ~NB), onlyDels = !(NB & ~B);
        if (onlyDels && alpha > limit) return false;
        bool keepC = !(sums(C) & NB);
        if (keepC && alpha > limit) return false;
        if (onlyAdds && keepC) {  // alpha cannot rise, and C still attains it
            applyMask(D);
            B = NB;
            k = nk;
            return true;
        }
        if (refuted(NB, limit)) return false;
        applyMask(D);
        int stop = limit + 1;
        if (onlyAdds) stop = std::min(stop, alpha);
        // Seed with what is left of C, made independent greedily.
        u64 seed = 0;
        for (u64 P = C; P;) {
            int v = low(P);
            seed |= 1ULL << v;
            P &= ~(g.adj[v] | (1ULL << v));
        }
        int a = g.solve(all, seed, stop);
        ++evals;
        remember(g.bestSet);
        if (a > limit) {
            applyMask(D);
            return false;
        }
        B = NB;
        k = nk;
        alpha = a;
        C = g.bestSet;
        return true;
    }

    int randomIn(u128 X) {
        int c = pop128(X);
        if (!c) return -1;
        int r = rng.below(c);
        u64 w = (u64)X;
        int base = 0;
        if (r >= pop(w)) {
            r -= pop(w);
            w = (u64)(X >> 64);
            base = 64;
        }
        while (r--) w &= w - 1;
        return base + low(w);
    }

    // A sum hitting the current maximum independent set: the most frequent one, or one
    // sampled in proportion to its frequency.
    int smartAdd() {
        int v[64], c = 0;
        for (u64 P = C; P; P &= P - 1) v[c++] = low(P);
        if (c < 2) return -1;
        if (rng.below(2)) {
            int i = rng.below(c), j = rng.below(c - 1);
            if (j >= i) ++j;
            return v[i] + v[j];
        }
        int cnt[128] = {}, bestC = 0, ties = 0, pick = -1;
        for (int i = 0; i < c; ++i)
            for (int j = i + 1; j < c; ++j) ++cnt[v[i] + v[j]];
        for (int t = 1; t <= T; ++t) {
            if (cnt[t] > bestC) {
                bestC = cnt[t];
                ties = 1;
                pick = t;
            } else if (cnt[t] && cnt[t] == bestC && rng.below(++ties) == 0) {
                pick = t;
            }
        }
        return pick;
    }

    int pickAdd(u128 NB) {
        int t = rng.below(100) < 65 ? smartAdd() : -1;
        if (t < 0 || ((NB >> t) & 1)) {
            u128 universe = (bit128(T + 1) - 1) & ~(u128)1;
            t = randomIn(universe & ~NB);
        }
        return t;
    }

    u128 propose() {
        u128 NB = B;
        int r = rng.below(100), dels, adds;
        if (r < 15) dels = 0, adds = 1;
        else if (r < 32) dels = 1, adds = 0;
        else if (r < 82) dels = 1, adds = 1;
        else if (r < 90) dels = 2, adds = 2;
        else if (r < 95) dels = 2, adds = 1;
        else dels = 1, adds = 2;
        if (rng.below(100) < 12 && dels == 1 && adds == 1) {  // slide an element slightly
            int t = randomIn(B);
            if (t >= 0) {
                int d = 1 + rng.below(2), u = rng.below(2) ? t + d : t - d;
                if (u >= 1 && u <= T && !((B >> u) & 1)) return (B ^ bit128(t)) | bit128(u);
            }
        }
        for (int i = 0; i < dels; ++i) {
            int t = randomIn(NB & B);
            if (t >= 0) NB ^= bit128(t);
        }
        for (int i = 0; i < adds; ++i) {
            int t = pickAdd(NB | B);
            if (t >= 0) NB |= bit128(t);
        }
        return NB;
    }

    void restart(int cycle) {
        u128 NB = 0;
        bool fromPool = cycle > 0 && rng.below(100) < 50;
        if (fromPool) {
            std::lock_guard<std::mutex> lk(sh.mu);
            NB = sh.pool[rng.below((int)sh.pool.size())];
        }
        if (fromPool) {
            load(NB);
            return;
        }
        load(0);  // greedy construction from the empty set
        int target = 1 + (int)(std::sqrt((double)m) * (1.0 + rng.real()));
        while (k < T && k < target && alpha > 1) {
            int t = pickAdd(B);
            if (t < 0) break;
            tryMove(B | bit128(t), 1e9);
            note();
        }
    }

    void run() {
        double total = std::chrono::duration<double>(sh.end - sh.start).count();
        double len = std::max(0.02, std::min(1.0, total / 20));
        for (int cycle = 0;; ++cycle) {
            auto c0 = Clock::now();
            if (c0 >= sh.end) break;
            restart(cycle);
            std::fill(std::begin(tabu), std::end(tabu), 0);
            localF = k + alpha;
            double tHi = 0.45 + 0.35 * rng.real(), tLo = 0.10 + 0.06 * rng.real();
            double temp = tHi;
            for (u64 it = 0;; ++it) {
                if ((it & 127) == 0) {
                    auto now = Clock::now();
                    if (now >= sh.end) break;
                    double x = std::chrono::duration<double>(now - c0).count() / len;
                    if (x >= 1) break;
                    temp = tHi * std::pow(tLo / tHi, x);
                }
                u128 NB = propose(), D = NB ^ B;
                if (!D) continue;
                double thr = cost(k, alpha) - temp * std::log(rng.real());
                bool isTabu = false;
                for (u128 X = D; X; X &= X - 1) {
                    int t = (u64)X ? low((u64)X) : 64 + low((u64)(X >> 64));
                    if (tabu[t] > step) isTabu = true;
                }
                // Aspiration: a tabu move must beat the best value of this cycle.
                if (isTabu) thr = std::min(thr, (localF - 1) * 1.0 + EPS * alpha);
                if (tryMove(NB, thr)) {
                    ++step;
                    for (u128 X = D; X; X &= X - 1) {
                        int t = (u64)X ? low((u64)X) : 64 + low((u64)(X >> 64));
                        tabu[t] = step + 1 + rng.below(4);
                    }
                    note();
                }
            }
            len = std::min(len * 1.3, std::max(0.02, total / 6));
        }
        sh.evals += evals;
    }
};

static bool parseNum(const char* s, double& v) {
    char* e = nullptr;
    v = std::strtod(s, &e);
    return e != s && *e == 0 && std::isfinite(v);
}

int main(int argc, char** argv) {
    double dn, secs, dth;
    if (argc != 5 || !parseNum(argv[1], dn) || !parseNum(argv[2], secs) || !parseNum(argv[3], dth)) {
        std::fprintf(stderr, "usage: %s <n> <seconds> <threads> <out_file>\n", argv[0]);
        return 2;
    }
    if (dn < 1 || dn > 64 || dn != std::floor(dn) || secs < 0 || secs > 1e8 || dth < 1 ||
        dth > 4096 || dth != std::floor(dth)) {
        std::fprintf(stderr, "error: need integer 1<=n<=64, 0<=seconds<=1e8, 1<=threads<=4096\n");
        return 2;
    }
    Shared sh;
    sh.n = (int)dn;
    sh.m = sh.n - 1;
    sh.T = 2 * sh.m - 3;
    sh.out = argv[4];
    sh.start = Clock::now();
    sh.end = sh.start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(secs));
    if (sh.T >= 1) {
        u128 initB = (u128)1 << (sh.m - 1);  // central sum 3n in [2n+3, 4n-3]
        int initAlpha = Verifier::alpha(sh.n, sh.toList(initB));
        sh.submit(initB, initAlpha);
    } else {
        sh.submit(0, sh.m);  // no usable sums exist for n <= 2 (not written to file)
    }
    if (sh.T >= 1) {
        u64 seed = (u64)std::chrono::system_clock::now().time_since_epoch().count();
        std::vector<std::thread> th;
        for (int i = 0; i < (int)dth; ++i)
            th.emplace_back([&sh, seed, i] {
                Worker w(sh, seed + 0xD1342543DE82EF95ULL * (u64)(i + 1));
                w.run();
            });
        for (auto& t : th) t.join();
    }
    int k = pop128(sh.pool[0]);
    std::fprintf(stderr, "alpha branch-and-bound calls (including bounded cutoffs): %llu\n", (unsigned long long)sh.evals.load());
    std::fprintf(stderr, "BEST n=%d |B|=%d alpha=%d f<=%d\n", sh.n, k, sh.bestAlpha, sh.bestF.load());
    if (sh.ioError) {
        std::fprintf(stderr, "error: could not write %s\n", sh.out.c_str());
        return 1;
    }
    return 0;
}
