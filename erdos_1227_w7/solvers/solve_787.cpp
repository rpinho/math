// solve_787.cpp -- Erdos Problem #787 / OEIS A403678 upper-bound witness search.
// Build: g++ -O3 -march=native -std=c++17 solve_787.cpp -o solve_787
// Usage: ./solve_787 <n> <seconds> <seed> <out_file>        (4 <= n <= 128)
//
// G_A: vertices A, edge {x,y} (x != y) iff x+y in A.  alpha(G_A) >= g(n).
// Search: for a fixed level k, anneal on F_k(A) = #independent k-sets of G_A.
// F_k = 0 proves alpha <= k-1, after which k is lowered.  F_k is computed exactly
// by a clique-cover (= colouring of the complement) pruned branch and bound.
//
// Best alpha seen in testing (runs of 45-75 s, single thread, output files re-checked with a
// separate solver):  n:      58  59  64  72  80  90  100  110
//                    alpha:   7   7   8   8   9   9   10   11
// These are heuristic upper-bound witnesses, not proofs of optimality.  Results depend on the
// seed: n=58 reached 7 on 5 of 12 seeds at 60 s, so run several seeds in parallel.
// Note: OEIS A403678 lists a(44..59) = 7, so g(57) = 7, not 8; the first deviation from
// round(sqrt(n-1)) is still n = 58.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

typedef __uint128_t u128;
typedef uint64_t u64;
typedef int64_t i64;

static const int MAXN = 128;
static const i64 LIMIT = (i64)1 << 45;  // |a| bound, keeps every sum far from overflow

static inline int popc(u128 x) {
    return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64));
}
static inline int lowbit(u128 x) {
    u64 lo = (u64)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(x >> 64));
}
static inline u128 bit(int i) { return (u128)1 << i; }
static inline u128 full(int n) { return n >= 128 ? ~(u128)0 : bit(n) - 1; }

struct Rng {
    u64 s[2];
    explicit Rng(u64 seed) {
        for (int i = 0; i < 2; i++) {
            u64 z = (seed += 0x9E3779B97F4A7C15ULL);
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            s[i] = z ^ (z >> 31);
        }
    }
    u64 next() {
        u64 a = s[0], b = s[1], r = a + b;
        b ^= a;
        s[0] = ((a << 24) | (a >> 40)) ^ b ^ (b << 16);
        s[1] = (b << 37) | (b >> 27);
        return r;
    }
    int below(int n) { return (int)(((next() >> 32) * (u64)n) >> 32); }
    i64 range(i64 lo, i64 hi) { return lo + (i64)(next() % (u64)(hi - lo + 1)); }
    double unit() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- exact alpha
struct AlphaSolver {
    const u128* adj;
    int best;
    u128 bestSet;
    void rec(u128 P, int size, u128 cur) {
        if (!P) {
            if (size > best) { best = size; bestSet = cur; }
            return;
        }
        // Cover P greedily by cliques of G; an independent set takes <= 1 from each.
        int ord[MAXN], col[MAXN], m = 0, c = 0;
        u128 U = P;
        while (U) {
            ++c;
            u128 Q = U;
            while (Q) {
                int v = lowbit(Q);
                U &= ~bit(v);
                Q &= adj[v];
                ord[m] = v; col[m++] = c;
            }
        }
        for (int i = m - 1; i >= 0; i--) {
            if (size + col[i] <= best) return;
            int v = ord[i];
            P &= ~bit(v);
            rec(P & ~adj[v], size + 1, cur | bit(v));
        }
    }
};

static int exact_alpha(int n, const u128* adj, u128* witness = nullptr) {
    // Relabel by decreasing degree in G: helps both the colouring and the first dive.
    int perm[MAXN], pos[MAXN];
    for (int i = 0; i < n; i++) perm[i] = i;
    std::stable_sort(perm, perm + n, [&](int a, int b) { return popc(adj[a]) > popc(adj[b]); });
    for (int i = 0; i < n; i++) pos[perm[i]] = i;
    u128 re[MAXN];
    for (int i = 0; i < n; i++) {
        re[i] = 0;
        for (u128 t = adj[perm[i]]; t; t &= t - 1) re[i] |= bit(pos[lowbit(t)]);
    }
    AlphaSolver s;
    s.adj = re; s.best = 0; s.bestSet = 0;
    s.rec(full(n), 0, 0);
    if (witness) {
        *witness = 0;
        for (u128 t = s.bestSet; t; t &= t - 1) *witness |= bit(perm[lowbit(t)]);
    }
    return s.best;
}

// ------------------------------------------- count independent k-sets, capped
struct Counter {
    const u128* adj;
    i64 cnt, cap;
    void rec(u128 P, int r) {
        if (r == 0) { cnt += 1; return; }
        if (r == 1) { cnt += popc(P); return; }
        if (r == 2) {
            while (P) {
                int v = lowbit(P);
                P &= P - 1;
                cnt += popc(P & ~adj[v]);
            }
            return;
        }
        // The first r-1 cliques hold no independent r-set: branch on the rest only.
        u128 U = P;
        for (int c = 1; c < r; c++) {
            u128 Q = U;
            while (Q) {
                int v = lowbit(Q);
                U &= ~bit(v);
                Q &= adj[v];
            }
            if (!U) return;
        }
        while (U) {
            int v = lowbit(U);
            U &= U - 1;
            P &= ~bit(v);
            u128 N = P & ~adj[v];
            if (popc(N) >= r - 1) rec(N, r - 1);
            if (cnt > cap) return;
        }
    }
};

static i64 count_sets(int n, const u128* adj, int k, i64 cap) {
    if (k <= 0) return 1;
    Counter c;
    c.adj = adj; c.cnt = 0; c.cap = cap;
    c.rec(full(n), k);
    return c.cnt;
}

// #k-sets independent in graph `to` but not in graph `from`, where the graphs differ in
// the m vertex slots idx[] (different elements) and in some edges among the other slots.
// Edges only in `from` are released one at a time, so each set is counted exactly once
// (at its last released edge).  Stops early once the count exceeds cap.
static i64 count_gained(int n, const u128* from, const u128* to, const int* idx, int m, int k, i64 cap) {
    u128 w[MAXN], V = full(n);
    for (int i = 0; i < m; i++) V &= ~bit(idx[i]);
    for (int i = 0; i < n; i++) w[i] = to[i];
    for (u128 t = V; t; t &= t - 1) { int i = lowbit(t); w[i] |= from[i] & V; }
    Counter c;
    c.adj = w; c.cnt = 0; c.cap = cap;
    u128 P = full(n);
    for (int i = 0; i < m; i++) {
        P &= ~bit(idx[i]);
        u128 N = P & ~w[idx[i]];
        if (popc(N) >= k - 1) c.rec(N, k - 1);
        if (c.cnt > cap) return c.cnt;
    }
    for (u128 t = V; t; t &= t - 1) {
        int i = lowbit(t);
        for (u128 r = w[i] & ~to[i] & V; r; r &= r - 1) {
            int j = lowbit(r);
            w[i] &= ~bit(j); w[j] &= ~bit(i);
            u128 N = full(n) & ~(w[i] | w[j] | bit(i) | bit(j));
            if (popc(N) >= k - 2) c.rec(N, k - 2);
            if (c.cnt > cap) return c.cnt;
        }
    }
    return c.cnt;
}

// ------------------------------------------------ set with incremental graph
struct State {
    static const int HS = 1024;
    int n = 0;
    i64 a[MAXN];
    u128 adj[MAXN];
    i64 key[HS];
    int16_t slot[HS];

    State() { clear(); }
    void clear() {
        n = 0;
        for (int i = 0; i < HS; i++) slot[i] = -1;
        for (int i = 0; i < MAXN; i++) { a[i] = 0; adj[i] = 0; }
    }
    static int hash(i64 x) { return (int)(((u64)x * 0x9E3779B97F4A7C15ULL) >> 54); }
    int find(i64 x) const {
        for (int h = hash(x); slot[h] >= 0; h = (h + 1) & (HS - 1))
            if (key[h] == x) return slot[h];
        return -1;
    }
    void hput(i64 x, int s) {
        int h = hash(x);
        while (slot[h] >= 0) h = (h + 1) & (HS - 1);
        key[h] = x; slot[h] = (int16_t)s;
    }
    void hdel(i64 x) {
        int h = hash(x);
        while (key[h] != x || slot[h] < 0) h = (h + 1) & (HS - 1);
        int j = h;
        for (;;) {  // backward-shift deletion
            j = (j + 1) & (HS - 1);
            if (slot[j] < 0) break;
            int t = hash(key[j]);
            if (((j - t) & (HS - 1)) >= ((j - h) & (HS - 1))) {
                key[h] = key[j]; slot[h] = slot[j]; h = j;
            }
        }
        slot[h] = -1;
    }
    void link(int i, int j) { adj[i] |= bit(j); adj[j] |= bit(i); }
    void unlink(int i, int j) { adj[i] &= ~bit(j); adj[j] &= ~bit(i); }

    // Put y (not present) in vertex slot s; slot s must be empty.
    void put(int s, i64 y) {
        a[s] = y;
        hput(y, s);
        for (int i = 0; i < n; i++) {
            if (i == s || find(a[i]) != i) continue;
            if (find(y + a[i]) >= 0) link(i, s);
            int j = find(y - a[i]);
            if (j >= 0 && j != i) link(i, j);
        }
    }
    void drop(int s) {
        i64 x = a[s];
        for (int i = 0; i < n; i++) {
            if (find(a[i]) != i) continue;
            int j = find(x - a[i]);
            if (j >= 0 && j != i) unlink(i, j);
        }
        for (u128 t = adj[s]; t; t &= t - 1) adj[lowbit(t)] &= ~bit(s);
        adj[s] = 0;
        hdel(x);
    }
    void push(i64 y) { int s = n++; adj[s] = 0; put(s, y); }
    int edges() const {
        int e = 0;
        for (int i = 0; i < n; i++) e += popc(adj[i]);
        return e / 2;
    }
    // Edges y would create if added.
    int gain(i64 y) const {
        int g = 0, h = 0;
        for (int i = 0; i < n; i++) {
            if (find(y + a[i]) >= 0) g++;
            int j = find(y - a[i]);
            if (j >= 0 && j != i) h++;
        }
        return g + h / 2;
    }
};

// ----------------------------------------------------------------- the search
struct Search {
    int n;
    Rng rng;
    std::string path;
    std::chrono::steady_clock::time_point t0;
    double limit;
    int bestAlpha = 1 << 20;
    std::vector<i64> best;
    u64 evals = 0;
    State scratch;

    Search(int n_, double sec, u64 seed, const char* p)
        : n(n_), rng(seed), path(p), t0(std::chrono::steady_clock::now()), limit(sec) {}

    double elapsed() const {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    }

    // Independent from-scratch check (sorted array + binary search, no hash/incremental data).
    static bool verify(std::vector<i64>& v, int n, int& alpha, int& edges) {
        std::sort(v.begin(), v.end());
        if ((int)v.size() != n || std::adjacent_find(v.begin(), v.end()) != v.end()) return false;
        u128 adj[MAXN];
        for (int i = 0; i < n; i++) adj[i] = 0;
        edges = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (std::binary_search(v.begin(), v.end(), v[i] + v[j])) {
                    adj[i] |= bit(j); adj[j] |= bit(i); edges++;
                }
        u128 w = 0;
        alpha = exact_alpha(n, adj, &w);
        if (popc(w) != alpha) return false;
        for (u128 t = w; t; t &= t - 1)
            if (adj[lowbit(t)] & w) return false;
        return count_sets(n, adj, alpha + 1, 0) == 0;
    }

    bool record(const State& s, const char* tag) {
        std::vector<i64> v(s.a, s.a + s.n);
        i64 g = 0;
        for (i64 x : v) { i64 p = x < 0 ? -x : x; while (p) { i64 t = g % p; g = p; p = t; } }
        if (g > 1) for (i64& x : v) x /= g;
        int al = 0, ed = 0;
        if (!verify(v, n, al, ed)) { fprintf(stderr, "internal error: verification failed\n"); return false; }
        if (al >= bestAlpha) return true;
        std::string tmp = path + ".tmp";
        FILE* f = fopen(tmp.c_str(), "w");
        bool ok = f != nullptr;
        if (f) {
            for (i64 x : v) ok = fprintf(f, "%lld\n", (long long)x) > 0 && ok;
            ok = fclose(f) == 0 && ok;
        }
        if (!ok || rename(tmp.c_str(), path.c_str()) != 0) {
            fprintf(stderr, "cannot write %s\n", path.c_str());
            exit(1);
        }
        bestAlpha = al; best = v;
        printf("[%8.2fs] n=%d alpha=%d edges=%d (%s)\n", elapsed(), n, al, ed, tag);
        fflush(stdout);
        return true;
    }

    // ---- initial sets
    static bool symmetricOK(const State& s) {
        int bad = 0;
        for (int i = 0; i < s.n; i++) bad += s.find(-s.a[i]) < 0;
        return bad <= 1;
    }
    // n lattice points of Z^d nearest a centre in a random weighted norm, embedded in Z.
    void initLattice(State& s, int d, bool sym) {
        static const i64 base[5] = {1, 211, 44521, 9393931, 1982119441};
        double w[5], c[5];
        int R[5];
        double p = 1.0 + 2.0 * rng.unit();
        for (int i = 0; i < d; i++) {
            w[i] = 0.5 + 1.5 * rng.unit();
            c[i] = sym ? 0.0 : 2.0 * rng.unit() - 0.5;
            R[i] = d == 1 ? n : d == 2 ? 14 : d == 3 ? 5 : d == 4 ? 3 : 2;
        }
        std::vector<std::pair<double, i64>> pts;
        int x[5];
        for (int i = 0; i < d; i++) x[i] = -R[i];
        for (;;) {
            double q = 0; i64 v = 0;
            for (int i = 0; i < d; i++) {
                q += std::pow(std::fabs(x[i] - c[i]) * w[i], p);
                v += base[i] * x[i];
            }
            // The jitter is a function of |v| so that +v and -v stay together.
            if (!(sym && v == 0 && n % 2 == 0)) {
                u64 h = (u64)(v < 0 ? -v : v) * 0x9E3779B97F4A7C15ULL;
                pts.push_back(std::make_pair(q + 1e-9 * (double)(h >> 40), v));
            }
            int i = 0;
            while (i < d && ++x[i] > R[i]) { x[i] = -R[i]; i++; }
            if (i == d) break;
        }
        std::sort(pts.begin(), pts.end());
        for (int i = 0; i < n; i++) s.push(pts[i].second);
    }
    void initInterval(State& s) {
        i64 M = n + rng.below(2 * n);
        i64 lo = rng.below(2) ? 1 : -rng.range(0, M);
        while (s.n < n) {
            i64 y = lo + rng.below((int)M + 1);
            if (s.find(y) < 0) s.push(y);
        }
    }
    // Multi-scale shape: symmetric union of dilated intervals d_j*{-r_j..r_j}, 1 = d_1 | d_2 | ...,
    // plus a few outlier pairs.  Every small extremal set found has it, e.g. n = 57, alpha = 7:
    // {-16..16} u 2{-14..14} u 4{-12..12} u {-76,76}.  Anneal over the shape parameters.
    struct Shape {
        int L, r[7];
        i64 d[7];
        std::vector<i64> ex;
    };
    // Number of positive elements, or -1 if degenerate.
    int buildShape(const Shape& q, State& t, bool zero, int lone, int N) const {
        t.clear();
        if (zero) t.push(0);
        int c = 0;
        for (int j = 0; j < q.L + (int)q.ex.size(); j++) {
            bool e = j >= q.L;
            i64 d = e ? q.ex[j - q.L] : q.d[j];
            for (i64 x = d; x <= (e ? d : d * q.r[j]); x += d) {
                if (t.find(x) >= 0) { if (e) return -1; continue; }
                if (t.n + 2 > N) return -1;
                t.push(x); t.push(-x); c++;
            }
        }
        if (lone) {
            if (t.n + 1 > N || t.find(lone) >= 0) return -1;
            t.push(lone);
        }
        return c;
    }
    void initScales(State& s, double budget) {
        // Even n, four variants: pairs only / 0 + pairs + one lone element / a symmetric set of
        // size n+1 minus its least useful element (twice as likely).  Odd n: 0 + pairs.
        int var = (n & 1) ? 0 : rng.below(4);
        if (n == MAXN && var >= 2) var = 0;
        const int N = var >= 2 ? n + 1 : n;
        const bool zero = (n & 1) || var >= 1, single = var == 1;
        const int h = (N - (zero ? 1 : 0)) / 2;
        const i64 INF = (i64)1 << 60;
        double start = elapsed(), end = std::min(limit, start + budget);
        State t;
        std::vector<i64> best_;
        int bk = MAXN; i64 bc = INF;
        do {
            Shape q;
            int lone = 0;
            do {
                q.L = 2 + rng.below(n < 40 ? 2 : 4);
                i64 d = 1;
                double reach = h * (0.3 + 0.4 * rng.unit());
                for (int j = 0; j < q.L; j++) {
                    q.d[j] = d;
                    q.r[j] = std::max(1, (int)(reach / (double)d));
                    d *= rng.below(6) ? 2 : 3;
                    reach *= 1.4 + 0.6 * rng.unit();
                }
                q.ex.clear();
                lone = single ? (1 + rng.below(4 * h)) * (rng.below(2) ? 1 : -1) : 0;
                int c = buildShape(q, t, zero, lone, N);
                for (int g = 0; c >= 0 && c < h && g < 50; g++) {
                    q.ex.push_back(1 + rng.below(6 * h));
                    int c2 = buildShape(q, t, zero, lone, N);
                    if (c2 < 0) q.ex.pop_back(); else c = c2;
                }
                buildShape(q, t, zero, lone, N);
            } while ((t.n != N || (int)q.ex.size() > 4 + n / 25) && elapsed() < limit);
            if (t.n != N) break;
            int k = exact_alpha(N, t.adj);
            i64 cur = count_sets(N, t.adj, k, INF);
            const int IT = 1500;
            for (int it = 0; it < IT; it++) {
                if ((it & 15) == 0 && elapsed() >= end) break;
                if (N == n && (k < bk || (k == bk && cur < bc))) { bk = k; bc = cur; best_.assign(t.a, t.a + n); }
                Shape p = q;
                int ln = lone, r = rng.below(100);
                if (r < 45) {
                    p.r[rng.below(p.L)] += rng.below(2) ? 1 : -1;
                    if (rng.below(2)) p.r[rng.below(p.L)] += rng.below(2) ? 1 : -1;
                } else if (r < 85 && !p.ex.empty()) {
                    i64 a = t.a[rng.below(N)], b = t.a[rng.below(N)];
                    i64 y = rng.below(8) ? a + b : a - 2 * b;
                    p.ex[rng.below((int)p.ex.size())] = y < 0 ? -y : y;
                } else if (single) {
                    ln = (int)(t.a[rng.below(N)] + t.a[rng.below(N)]);
                    if (!ln) continue;
                } else p.r[rng.below(p.L)] += rng.below(2) ? 1 : -1;
                bool ok = true;
                for (int j = 0; j < p.L; j++) if (p.r[j] < 1) ok = false;
                for (i64 x : p.ex) if (x == 0) ok = false;
                if (!ok) continue;
                State& w = scratch;
                int c = buildShape(p, w, zero, ln, N);
                // Repair the size with outliers.
                if (c < 0 && !p.ex.empty()) {
                    p.ex.erase(p.ex.begin() + rng.below((int)p.ex.size()));
                    c = buildShape(p, w, zero, ln, N);
                }
                for (int g = 0; c >= 0 && c < h && g < 20; g++) {
                    i64 y = t.a[rng.below(N)] + t.a[rng.below(N)];
                    if (y == 0) continue;
                    p.ex.push_back(y < 0 ? -y : y);
                    int c2 = buildShape(p, w, zero, ln, N);
                    if (c2 < 0) p.ex.pop_back(); else c = c2;
                }
                if (c != h) continue;
                if (buildShape(p, w, zero, ln, N) != h || w.n != N) continue;
                double T = 0.6 * std::pow(0.1, (double)it / IT);
                double cd = (double)(cur + 1) * std::pow(rng.unit() + 1e-300, -T) - 1.0;
                i64 cap = cd > 1e17 ? (i64)1e17 : (i64)cd;
                i64 z = count_sets(N, w.adj, k, cap);
                evals++;
                if (z > cap) continue;
                q = p; lone = ln; cur = z; t = w;
                if (cur == 0) { k = exact_alpha(N, t.adj); cur = count_sets(N, t.adj, k, INF); it = 0; }
            }
            if (N > n) {
                for (int e = 0; e < N; e++) {
                    scratch.clear();
                    for (int i = 0; i < N; i++) if (i != e) scratch.push(t.a[i]);
                    k = exact_alpha(n, scratch.adj);
                    if (k > bk) continue;
                    cur = count_sets(n, scratch.adj, k, INF);
                    if (k < bk || cur < bc) { bk = k; bc = cur; best_.assign(scratch.a, scratch.a + n); }
                    if (k < bestAlpha) record(scratch, "scales-1");
                }
            } else if (k < bestAlpha) record(t, "scales");
        } while (elapsed() < end);
        s.clear();
        for (i64 x : best_) s.push(x);
        if (s.n != n) { s.clear(); initLattice(s, 1, true); }
    }
    // Grow a small seed; each step takes the candidate creating most edges.
    void initGreedy(State& s, bool sym) {
        int m = 3 + rng.below(4);
        i64 span = 8 + rng.below(1000);
        if (sym && (n & 1)) s.push(0);
        while (s.n < n) {
            i64 y = 0;
            if (s.n < 2 * m) y = rng.range(-span, span);
            else {
                int bg = -1;
                for (int t = 0; t < 24; t++) {
                    i64 z = candidate(s, sym);
                    int g = s.gain(z);
                    if (g > bg) { bg = g; y = z; }
                }
            }
            if (s.find(y) >= 0 || (sym && y == 0)) continue;
            s.push(y);
            if (sym) s.push(-y);
        }
    }

    // ---- moves
    i64 candidate(const State& s, bool sym) {
        for (int tries = 0; tries < 200; tries++) {
            i64 y;
            int r = rng.below(100);
            i64 p = s.a[rng.below(s.n)], q = s.a[rng.below(s.n)];
            if (r < 45) y = p + q;
            else if (r < 92) y = p - q;
            else if (r < 96) y = -p;
            else {
                i64 lo = s.a[0], hi = s.a[0];
                for (int i = 1; i < s.n; i++) { lo = std::min(lo, s.a[i]); hi = std::max(hi, s.a[i]); }
                i64 span = hi - lo + 1;
                y = rng.range(lo - span / 4, hi + span / 4);
            }
            if (y > LIMIT || y < -LIMIT || s.find(y) >= 0 || (sym && y == 0)) continue;
            return y;
        }
        for (;;) {
            i64 y = rng.range(-LIMIT, LIMIT);
            if (y && s.find(y) < 0) return y;
        }
    }
    i64 pick(const State& s, bool sym) {
        i64 y = candidate(s, sym);
        int g = s.gain(y);
        for (int t = rng.below(4); t > 0; t--) {
            i64 z = candidate(s, sym);
            int h = s.gain(z);
            if (h > g) { g = h; y = z; }
        }
        return y;
    }

    void anneal(State& s, bool sym, const char* tag, double budget, double T0) {
        int k = exact_alpha(n, s.adj);
        if (k < bestAlpha) record(s, tag);
        const i64 INF = (i64)1 << 60;
        i64 cur = count_sets(n, s.adj, k, INF);
        double start = elapsed(), stop = std::min(limit, start + budget);
        double T = T0;
        const double T1 = 0.04;
        double lvl = start;
        for (u64 it = 0;; it++) {
            if ((it & 63) == 0) {
                double now = elapsed();
                if (now >= stop) break;
                double f = (now - lvl) / std::max(1e-9, stop - lvl);
                T = T0 * std::pow(T1 / T0, f);
            }
            int idx[2], m = 0;
            i64 old[2], neu[2];
            idx[0] = rng.below(n);
            if (sym) {
                if (s.a[idx[0]] == 0) continue;
                idx[1] = s.find(-s.a[idx[0]]);
                m = idx[1] < 0 ? 1 : 2;  // at most one element has no mirror image
            } else {
                m = rng.below(100) < 80 ? 1 : 2;
                if (m == 2) do idx[1] = rng.below(n); while (idx[1] == idx[0]);
            }
            u128 before[MAXN];
            for (int i = 0; i < n; i++) before[i] = s.adj[i];
            for (int i = 0; i < m; i++) { old[i] = s.a[idx[i]]; s.drop(idx[i]); }
            // Dropped slots still hold their old value in a[], a fine candidate source;
            // find() reports them absent, so gain/put stay consistent.
            if (sym) {
                do neu[0] = pick(s, true);
                while (neu[0] == old[0] || neu[0] == -old[0] || s.find(-neu[0]) >= 0);
                neu[1] = -neu[0];
                for (int i = 0; i < m; i++) s.put(idx[i], neu[i]);
            } else {
                for (int i = 0; i < m; i++) {
                    do neu[i] = pick(s, false); while (neu[i] == old[i]);
                    s.put(idx[i], neu[i]);
                }
            }
            // Metropolis on log(count), rewritten as a cap so hopeless moves abort early.
            double u = rng.unit() + 1e-300;
            double capd = (double)(cur + 1) * std::pow(u, -T) - 1.0;
            i64 cap = capd > 1e17 ? (i64)1e17 : (i64)capd;
            // new count = cur - lost + gained, and lost <= cur, so gained > cap already rejects.
            i64 c = count_gained(n, before, s.adj, idx, m, k, cap);
            if (c <= cap && (c > 0 || cur > 0))
                c += cur - count_gained(n, s.adj, before, idx, m, k, INF);
            evals++;
            if (c <= cap) {
                cur = c;
                if (cur == 0) {
                    k = exact_alpha(n, s.adj);
                    if (k < bestAlpha) record(s, tag);
                    cur = count_sets(n, s.adj, k, INF);
                    lvl = elapsed();
                    stop = std::min(limit, lvl + budget);
                }
            } else {
                for (int i = 0; i < m; i++) s.hdel(neu[i]);
                for (int i = 0; i < m; i++) { s.a[idx[i]] = old[i]; s.hput(old[i], idx[i]); }
                for (int i = 0; i < n; i++) s.adj[i] = before[i];
            }
        }
    }

    void run() {
        const double budget = std::min(20.0, std::max(0.25, limit / 12.0));
        for (int round = 0; elapsed() < limit; round++) {
            State s;
            bool sym = false;
            double T0 = 0.35, polish = budget;
            char tag[64];
            if (round % 4 != 3) {
                initScales(s, 0.8 * budget);
                sym = symmetricOK(s) && rng.below(4) != 0;
                T0 = 0.05 + 0.25 * rng.unit();
                polish = 0.2 * budget;
                snprintf(tag, sizeof tag, "scales+anneal%s", sym ? "/sym" : "");
            } else {
                int fam = (round / 4) % 8;
                if (fam < 5) {
                    static const int dims[5] = {1, 2, 3, 1, 4};
                    sym = fam != 3;
                    initLattice(s, dims[fam], sym);
                    snprintf(tag, sizeof tag, "lattice%d%s", dims[fam], sym ? "/sym" : "");
                } else if (fam == 5) {
                    initInterval(s);
                    snprintf(tag, sizeof tag, "interval");
                } else {
                    sym = fam == 6;
                    initGreedy(s, sym);
                    snprintf(tag, sizeof tag, "greedy%s", sym ? "/sym" : "");
                }
                if (sym && !symmetricOK(s)) sym = false;
            }
            anneal(s, sym, tag, polish, T0);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s <n> <seconds> <seed> <out_file>\n", argv[0]);
        return 2;
    }
    int n = atoi(argv[1]);
    double sec = atof(argv[2]);
    u64 seed = strtoull(argv[3], nullptr, 10);
    if (n < 4 || n > MAXN || !(sec > 0)) {
        fprintf(stderr, "need 4 <= n <= %d and seconds > 0\n", MAXN);
        return 2;
    }
    Search S(n, sec, seed, argv[4]);
    S.run();
    int al = 0, ed = 0;
    if (!Search::verify(S.best, n, al, ed)) {
        fprintf(stderr, "no verified set\n");
        return 1;
    }
    printf("n=%d alpha=%d edges=%d\n", n, al, ed);
    return 0;
}
