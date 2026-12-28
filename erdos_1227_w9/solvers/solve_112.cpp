// solve_112.cpp -- Erdos Problem #112 (m = 3), oriented Ramsey number k(n,3), OEIS A403296.
//
// Finds TT_3-free oriented graphs D on N vertices with exact independence number alpha.
// Such a D proves k(alpha+1, 3) >= N+1.  Everything written is a construction (a lower
// bound); nothing here proves an upper bound on k(n,3).
//
// Build:  clang++ -O3 -std=c++17 -o /tmp/solve_112 solve_112.cpp
// Usage:  solve_112 all <witness_dir>              calibration + baselines + 5 witnesses
//         solve_112 search <spec> <alpha> <sec> <seed> [out_file]
//         solve_112 circ <Nlo> <Nhi> [cap]         exhaustive optimal circulants, alpha <= cap
//   <spec> = m:k[:f[:h[:r]]]  k blocks of size m, f fixed points, optional multiplier h,
//            r = 1 also imposes the arc-reversing symmetry x -> -x on every block.
//
// Facts used
//   * D is TT_3-free iff no arc u->v lies in a transitive triangle, i.e. iff for each arc
//     out(u)&out(v), in(u)&in(v) and out(u)&in(v) are all empty.  So every out- and
//     in-neighbourhood is independent, and both have size <= alpha.
//   * A circulant with connection set S is TT_3-free iff S is sum-free (s+t not in S, with
//     s = t allowed), and it is oriented iff S and -S are disjoint.
//
// Search
//   State: a TT_3-free oriented graph invariant under a prescribed permutation group (Z_m
//   acting on k blocks; m = 1 is the unrestricted search).  Moves act on whole arc orbits:
//   insert an orbit, evict one orbit of each transitive triangle it creates, then refill to
//   a maximal TT_3-free graph.  A short tabu list blocks re-insertion of evicted orbits.
//   Energy: the exact number of independent (alpha+1)-sets, counted through orbit
//   representatives.  Energy 0 means alpha(D) <= alpha.
//   alpha is then recomputed by bitset branch and bound (Tomita-style greedy colouring of
//   the complement graph), and cross-checked by plain enumeration without a bound.
//
// Results (2026-12-27)
//   alpha       5   6   7   8   9
//   N          28  38  46  60  67     witnesses written by `all`
//   circulant  28  36  45  60  67     largest N over all circulants
//   `all` scans circulants to N = 67.  Separate `circ N N 9` runs on N = 68..92 found none
//   with alpha <= 9, and N <= n^2-n+2 (Ihringer, Rajendraprasad, Weinert) excludes N > 92.
//   OEIS A403296 (read 2026-12-27) lists k(6,3) >= 30, k(7,3) >= 39 and k(8,3) >= 47, so
//   N = 38 and 46 match the listed bounds and N = 28 is one below.  N = 29 at alpha = 5 was
//   tried with several symmetry groups and missed (fewest independent 6-sets left: 9).
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using Clock = std::chrono::steady_clock;
static double since(Clock::time_point t) {
    return std::chrono::duration<double>(Clock::now() - t).count();
}

// ------------------------------------------------------------------ bitsets (N <= 128)
struct B1 {
    u64 a = 0;
    static constexpr int cap = 64;
    void set(int i) { a |= 1ULL << i; }
    void clr(int i) { a &= ~(1ULL << i); }
    bool has(int i) const { return a >> i & 1; }
    bool any() const { return a; }
    int cnt() const { return __builtin_popcountll(a); }
    int low() const { return __builtin_ctzll(a); }
    void pop() { a &= a - 1; }
    B1 operator&(B1 o) const { return {a & o.a}; }
    B1 operator|(B1 o) const { return {a | o.a}; }
    B1 minus(B1 o) const { return {a & ~o.a}; }
};
struct B2 {
    u64 a = 0, b = 0;
    static constexpr int cap = 128;
    void set(int i) { (i < 64 ? a : b) |= 1ULL << (i & 63); }
    void clr(int i) { (i < 64 ? a : b) &= ~(1ULL << (i & 63)); }
    bool has(int i) const { return (i < 64 ? a : b) >> (i & 63) & 1; }
    bool any() const { return a | b; }
    int cnt() const { return __builtin_popcountll(a) + __builtin_popcountll(b); }
    int low() const { return a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(b); }
    void pop() { if (a) a &= a - 1; else b &= b - 1; }
    B2 operator&(B2 o) const { return {a & o.a, b & o.b}; }
    B2 operator|(B2 o) const { return {a | o.a, b | o.b}; }
    B2 minus(B2 o) const { return {a & ~o.a, b & ~o.b}; }
};

// ------------------------------------------------------------------ oriented graph
struct Digraph {
    int n = 0;
    std::vector<std::pair<int, int>> arcs;   // sorted lexicographically
};

// ------------------------------------------------------------------ exact alpha
// Max clique of the complement: candidates are greedily partitioned into cliques of the
// underlying graph (colour classes of the complement), and #classes bounds the set size.
template <class B> struct MaxIS {
    int n;
    std::vector<B> adj, non;
    std::vector<int> cur, best;
    int stopAt = 1 << 30;
    long long nodes = 0;
    MaxIS(int n_, const std::vector<B>& adj_) : n(n_), adj(adj_), non(n_) {
        for (int v = 0; v < n; v++)
            for (int w = 0; w < n; w++) if (w != v && !adj[v].has(w)) non[v].set(w);
    }
    void rec(B P) {
        nodes++;
        int order[128], col[128], m = 0, c = 0;
        B U = P;
        int need = (int)best.size() - (int)cur.size();
        while (U.any()) {
            c++;
            B Q = U;
            while (Q.any()) {
                int v = Q.low();
                Q = Q & adj[v];
                U.clr(v);
                order[m] = v; col[m++] = c;
            }
        }
        for (int i = m - 1; i >= 0; i--) {
            if (col[i] <= need) return;
            int v = order[i];
            cur.push_back(v);
            B R = P & non[v];
            if (R.any()) rec(R);
            else if (cur.size() > best.size()) best = cur;
            cur.pop_back();
            if ((int)best.size() >= stopAt) return;
            need = (int)best.size() - (int)cur.size();
            P.clr(v);
        }
    }
    std::vector<int> solve() {
        B P; for (int v = 0; v < n; v++) P.set(v);
        rec(P);
        std::sort(best.begin(), best.end());
        return best;
    }
};
template <class B> static std::vector<B> underlying(const Digraph& D) {
    std::vector<B> adj(D.n);
    for (auto [u, v] : D.arcs) { adj[u].set(v); adj[v].set(u); }
    return adj;
}
static std::vector<int> maxIndependentSet(const Digraph& D) {
    if (D.n <= 64) return MaxIS<B1>(D.n, underlying<B1>(D)).solve();
    return MaxIS<B2>(D.n, underlying<B2>(D)).solve();
}
static int alphaOf(const Digraph& D) { return (int)maxIndependentSet(D).size(); }

// Number of independent r-subsets of P, plain enumeration (no colouring bound).
template <class B> static long long countIS(const std::vector<B>& non, B P, int r) {
    if (r == 0) return 1;
    int c = P.cnt();
    if (c < r) return 0;
    if (r == 1) return c;
    long long s = 0;
    if (r == 2) {
        while (P.any()) { int v = P.low(); P.pop(); s += (P & non[v]).cnt(); }
        return s;
    }
    while (c-- >= r) { int v = P.low(); P.pop(); s += countIS(non, P & non[v], r - 1); }
    return s;
}

// Independent recheck from the arc list: format, orientation, TT_3 by triple loop, exact
// alpha by branch and bound, and alpha+1 excluded again by plain enumeration.
static bool verify(const Digraph& D, int alpha, std::vector<int>* setOut, std::string* why) {
    auto fail = [&](const char* s) { if (why) *why = s; return false; };
    std::vector<std::vector<char>> A(D.n, std::vector<char>(D.n, 0));
    for (size_t i = 0; i < D.arcs.size(); i++) {
        auto [u, v] = D.arcs[i];
        if (u < 0 || v < 0 || u >= D.n || v >= D.n || u == v) return fail("bad arc");
        if (i && !(D.arcs[i - 1] < D.arcs[i])) return fail("not sorted / duplicate");
        if (A[v][u]) return fail("bidirected pair");
        A[u][v] = 1;
    }
    for (int u = 0; u < D.n; u++) for (int v = 0; v < D.n; v++) if (A[u][v])
        for (int w = 0; w < D.n; w++) if (A[v][w] && A[u][w]) return fail("TT_3 found");
    std::vector<int> I = maxIndependentSet(D);
    if ((int)I.size() != alpha) return fail("alpha mismatch");
    for (int x : I) for (int y : I) if (A[x][y]) return fail("reported set not independent");
    MaxIS<B2> h(D.n, underlying<B2>(D));
    B2 all; for (int v = 0; v < D.n; v++) all.set(v);
    if (countIS<B2>(h.non, all, alpha + 1) != 0) return fail("enumeration found alpha+1 set");
    if (setOut) *setOut = I;
    return true;
}

// ------------------------------------------------------------------ symmetric annealing
struct Spec {
    int m = 1, k = 1, f = 0, h = 1, r = 0;
    int n() const { return m * k + f; }
    std::string str() const {
        return "Z" + std::to_string(m) + "x" + std::to_string(k) + "blk" +
               (f ? "+" + std::to_string(f) + "fix" : "") + (h > 1 ? ",mult" + std::to_string(h) : "") + (r ? ",rev" : "");
    }
};
static Spec parseSpec(const std::string& s) {
    Spec p; sscanf(s.c_str(), "%d:%d:%d:%d:%d", &p.m, &p.k, &p.f, &p.h, &p.r); return p;
}

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed * 0x9E3779B97F4A7C15ULL + 0x1234567) {}
    u64 next() { u64 z = (s += 0x9E3779B97F4A7C15ULL); z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9ULL;
                 z = (z ^ z >> 27) * 0x94D049BB133111EBULL; return z ^ z >> 31; }
    int below(int k) { return (int)((unsigned __int128)next() * k >> 64); }
    double unit() { return (next() >> 11) * 0x1.0p-53; }
};

template <class B> struct Annealer {
    Spec sp; int n, t;                       // t = alpha+1, the forbidden set size
    std::vector<std::vector<int>> orb;       // arc -> orbit id (-1 on the diagonal)
    std::vector<std::vector<std::pair<int, int>>> arcs;
    std::vector<int> rev;
    std::vector<char> ok;
    std::vector<int> cand;                   // usable orbits
    std::vector<std::pair<int, int>> vreps;  // (vertex representative, orbit size)
    struct State { std::vector<B> out, in, non; std::vector<char> on; };
    State S;
    std::vector<long long> tabu;
    long long iter = 0;
    Rng rng;

    Annealer(Spec s, int alpha, u64 seed) : sp(s), n(s.n()), t(alpha + 1), rng(seed) {
        std::vector<std::vector<int>> gens;
        std::vector<int> g(n), h(n), neg(n);
        for (int v = 0; v < n; v++) {
            if (v >= sp.m * sp.k) { g[v] = h[v] = neg[v] = v; continue; }
            int b = v / sp.m, x = v % sp.m;
            g[v] = b * sp.m + (x + 1) % sp.m;
            neg[v] = b * sp.m + (sp.m - x) % sp.m;
            h[v] = b * sp.m + (int)((long long)x * sp.h % sp.m);
        }
        gens.push_back(g);
        if (sp.h > 1) gens.push_back(h);
        orb.assign(n, std::vector<int>(n, -1));
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (u != v && orb[u][v] < 0) {
            int id = (int)arcs.size();
            arcs.push_back({{u, v}});
            orb[u][v] = id;
            for (size_t i = 0; i < arcs[id].size(); i++) for (auto& p : gens) {
                auto [a, b] = arcs[id][i];
                if (orb[p[a]][p[b]] < 0) { orb[p[a]][p[b]] = id; arcs[id].push_back({p[a], p[b]}); }
            }
            // the reversal maps the arc a->b to neg(b)->neg(a) and normalises the group above
            if (sp.r) for (size_t i = 0; i < arcs[id].size(); i++) {
                auto [a, b] = arcs[id][i];
                if (orb[neg[b]][neg[a]] < 0) { orb[neg[b]][neg[a]] = id; arcs[id].push_back({neg[b], neg[a]}); }
            }
        }
        std::vector<char> seen(n, 0);
        for (int v = 0; v < n; v++) if (!seen[v]) {
            std::vector<int> q{v}; seen[v] = 1;
            for (size_t i = 0; i < q.size(); i++) for (auto& p : gens)
                if (!seen[p[q[i]]]) { seen[p[q[i]]] = 1; q.push_back(p[q[i]]); }
            vreps.push_back({v, (int)q.size()});
        }
        int m = (int)arcs.size();
        rev.resize(m); ok.assign(m, 1);
        clear();
        for (int o = 0; o < m; o++) {
            rev[o] = orb[arcs[o][0].second][arcs[o][0].first];
            if (rev[o] == o) { ok[o] = 0; continue; }
            put(o, true);
            if (conflict(o).any()) ok[o] = 0;
            put(o, false);
            if (ok[o]) cand.push_back(o);
        }
        tabu.assign(m, 0);
    }
    void clear() {
        S.out.assign(n, B()); S.in.assign(n, B()); S.non.assign(n, B());
        S.on.assign(arcs.size(), 0);
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (u != v) S.non[u].set(v);
    }
    void put(int o, bool on) {
        S.on[o] = on;
        for (auto [u, v] : arcs[o]) {
            if (on) { S.out[u].set(v); S.in[v].set(u); S.non[u].clr(v); S.non[v].clr(u); }
            else    { S.out[u].clr(v); S.in[v].clr(u); S.non[u].set(v); S.non[v].set(u); }
        }
    }
    // third vertices of transitive triangles through the orbit's representative arc
    B conflict(int o) const {
        auto [u, v] = arcs[o][0];
        return (S.out[u] & S.out[v]) | (S.in[u] & S.in[v]) | (S.out[u] & S.in[v]);
    }
    void insert(int o) {
        if (S.on[rev[o]]) { put(rev[o], false); tabu[rev[o]] = iter + 3 + rng.below(6); }
        put(o, true);
        auto [u, v] = arcs[o][0];
        for (B C = conflict(o); C.any(); C = conflict(o)) {
            int w = C.low();
            int x = S.on[orb[u][w]] ? orb[u][w] : orb[w][u];
            int y = S.on[orb[v][w]] ? orb[v][w] : orb[w][v];
            int z = (x == o) ? y : (y == o) ? x : (rng.next() & 1 ? x : y);
            put(z, false);
            tabu[z] = iter + 3 + rng.below(6);
        }
    }
    void fill() {
        for (size_t i = cand.size(); i > 1; i--) std::swap(cand[i - 1], cand[rng.below((int)i)]);
        for (int o : cand) if (!S.on[o] && !S.on[rev[o]] && !conflict(o).any()) {
            put(o, true);                              // recheck: a triangle may use two arcs of o
            if (conflict(o).any()) put(o, false);
        }
    }
    // t * (number of independent t-sets); once the total exceeds cap the count stops early
    // and any returned value > cap only means "more than cap".
    long long energy(double cap = 1e18) const {
        long long e = 0;
        for (auto [v, w] : vreps) {
            B P = S.non[v];
            for (int c = P.cnt(); c >= t - 1; c--) {
                int x = P.low(); P.pop();
                e += w * countIS<B>(S.non, P & S.non[x], t - 2);
                if (e > cap) return e;
            }
        }
        return e;
    }
    Digraph graph() const {
        Digraph D; D.n = n;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (S.out[u].has(v)) D.arcs.push_back({u, v});
        return D;
    }
    // Returns true with S an energy-0 state.  steps = annealing length of one restart.
    bool run(double seconds, long long steps, long long* bestOut = nullptr) {
        if (cand.empty()) return false;
        auto t0 = Clock::now();
        double scale = (double)t * sp.m * (sp.h > 1 ? 1.5 : 1);   // energy of one typical set orbit
        long long best = 1LL << 60;
        while (true) {
            clear(); fill();
            long long e = energy();
            State keep;
            for (long long s = 0; s < steps && e > 0; s++) {
                iter++;
                if ((s & 63) == 0 && since(t0) > seconds) { if (bestOut) *bestOut = best / t;
                    if (getenv("ITER")) fprintf(stderr, "%s iters=%lld\n", sp.str().c_str(), iter); return false; }
                double T = scale * 4.0 * std::pow(0.15 / 4.0, (double)s / steps);
                int o = -1;
                for (int tr = 0; tr < 50; tr++) {
                    o = cand[rng.below((int)cand.size())];
                    if (!S.on[o] && tabu[o] <= iter) break;
                }
                if (S.on[o]) continue;
                keep = S;
                insert(o); fill();
                double cap = e - T * std::log(1.0 - rng.unit());   // Metropolis threshold, drawn first
                long long e2 = energy(cap);
                if (e2 <= cap) { e = e2; best = std::min(best, e); }
                else std::swap(S, keep);
            }
            best = std::min(best, e);
            if (e == 0) { if (bestOut) *bestOut = 0; return true; }
        }
    }
};
static bool searchGraph(Spec sp, int alpha, double sec, long long steps, u64 seed, Digraph& D, long long* best = nullptr) {
    if (sp.n() <= 64) {
        Annealer<B1> A(sp, alpha, seed);
        if (!A.run(sec, steps, best)) return false;
        D = A.graph();
    } else {
        Annealer<B2> A(sp, alpha, seed);
        if (!A.run(sec, steps, best)) return false;
        D = A.graph();
    }
    return true;
}

// ------------------------------------------------------------------ baselines
static Digraph c3Blowup(int alpha) {
    Digraph D; D.n = 3 * alpha;
    for (int u = 0; u < D.n; u++) for (int v = 0; v < D.n; v++)
        if ((u / alpha + 1) % 3 == v / alpha) D.arcs.push_back({u, v});
    return D;
}
static Digraph addIsolated(const Digraph& D0, int extra) { Digraph D = D0; D.n += extra; return D; }
// Pairs u < v in lexicographic order: take u->v if TT_3-free, else v->u if TT_3-free.
static Digraph lexGreedy(int n) {
    std::vector<B2> out(n), in(n);
    Digraph D; D.n = n;
    auto good = [&](int u, int v) {
        return !((out[u] & out[v]) | (in[u] & in[v]) | (out[u] & in[v])).any();
    };
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        int a = u, b = v;
        if (!good(a, b)) { std::swap(a, b); if (!good(a, b)) continue; }
        out[a].set(b); in[b].set(a); D.arcs.push_back({a, b});
    }
    std::sort(D.arcs.begin(), D.arcs.end());
    return D;
}

// Exhaustive minimum of alpha over all TT_3-free oriented circulants on Z_n (n <= 127),
// restricted to alpha <= cap (best stays cap+1 if there is none).
// alpha >= |S| (out-neighbourhoods are independent) prunes the set size; alpha is monotone
// under adding arcs, so only maximal S matter; if S has a unit, scaling puts 1 in S.
struct CircSearch {
    using W = unsigned __int128;
    int n, best; std::vector<int> bestS; long long tested = 0; W full;
    CircSearch(int n_, int cap) : n(n_), best(cap + 1), full(((W)1 << n_) - 1) {}
    static W bit(int i) { return (W)1 << i; }
    W rot(W S, int s) const { return s ? ((S << s) | (S >> (n - s))) & full : S; }
    // S sum-free, R = -S.  Is S + {s} sum-free and antisymmetric?
    bool canAdd(W S, W R, int s) const {
        if (s == 0 || 2 * s == n || (R >> s & 1)) return false;
        W S2 = S | bit(s);
        return !(rot(S2, s) & S2) && !(rot(R, s) & S);
    }
    template <class B> static B conv(W x);
    // vertex-transitive: alpha = 1 + alpha(non-neighbours of 0); stops once it reaches best
    template <class B> int alphaCirc(W U) const {
        static thread_local MaxIS<B> h(0, {});
        h.n = n; h.adj.resize(n); h.non.resize(n);
        for (int v = 0; v < n; v++) {
            W a = rot(U, v);
            h.adj[v] = conv<B>(a); h.non[v] = conv<B>(full & ~a & ~bit(v));
        }
        h.cur.clear(); h.best.clear(); h.stopAt = best - 1;
        h.rec(h.non[0]);
        return 1 + (int)h.best.size();
    }
    void leaf(W S, W R) {
        for (int x = 1; x < n; x++) if (!(S >> x & 1) && canAdd(S, R, x)) return;
        tested++;
        int a = n <= 64 ? alphaCirc<B1>(S | R) : alphaCirc<B2>(S | R);
        if (a < best) { best = a; bestS.clear(); for (int x = 1; x < n; x++) if (S >> x & 1) bestS.push_back(x); }
    }
    void rec(int d, W S, W R, int sz, bool skipUnits) {
        while (skipUnits && 2 * d < n && std::gcd(d, n) == 1) d++;
        if (2 * d >= n) { leaf(S, R); return; }
        if (sz + 1 < best) for (int s : {d, n - d}) if (canAdd(S, R, s))
            rec(d + 1, S | bit(s), R | bit(n - s), sz + 1, skipUnits);
        rec(d + 1, S, R, sz, skipUnits);
    }
    void run() {
        if (canAdd(0, 0, 1)) rec(2, bit(1), bit(n - 1), 1, false);
        rec(1, 0, 0, 0, true);
    }
    Digraph graph() const {
        Digraph D; D.n = n;
        for (int u = 0; u < n; u++) for (int s : bestS) D.arcs.push_back({u, (u + s) % n});
        std::sort(D.arcs.begin(), D.arcs.end());
        return D;
    }
};
template <> B1 CircSearch::conv<B1>(W x) { return {(u64)x}; }
template <> B2 CircSearch::conv<B2>(W x) { return {(u64)x, (u64)(x >> 64)}; }

// ------------------------------------------------------------------ output
static bool writeWitness(const std::string& path, const Digraph& D, int alpha, const std::vector<int>& I) {
    FILE* f = fopen(path.c_str(), "w");
    if (!f) return false;
    fprintf(f, "# problem=112 n=%d m=%zu alpha=%d ramsey_n=%d ramsey_lb=%d\n", D.n, D.arcs.size(), alpha, alpha + 1, D.n + 1);
    for (auto [u, v] : D.arcs) fprintf(f, "%d %d\n", u, v);
    fprintf(f, "# max_independent_set:");
    for (int v : I) fprintf(f, " %d", v);
    fprintf(f, "\n");
    return fclose(f) == 0;
}

// ------------------------------------------------------------------ full pipeline
static int runAll(const std::string& dir) {
    auto T0 = Clock::now();
    const int NMAX = 67;
    // 1. calibration
    printf("== calibration: k(5,3) >= 23 (N=22, alpha=4), not saved ==\n");
    Digraph cal;
    for (const char* sp : {"22:1", "11:2"}) {
        auto t0 = Clock::now();
        Digraph D; std::vector<int> I; std::string why = "search missed";
        bool ok = searchGraph(parseSpec(sp), 4, 10, 3000, 1, D);
        double ts = since(t0);
        ok = ok && verify(D, 4, &I, &why);
        printf("  %-12s N=%d M=%zu alpha=%zu search=%.4fs verify=%s\n", parseSpec(sp).str().c_str(), D.n,
               D.arcs.size(), I.size(), ts, ok ? "OK" : why.c_str());
        if (!ok) return 1;
        cal = D;
    }
    // 2. baselines
    auto tb = Clock::now();
    std::vector<int> circA(NMAX + 1, 0), greedyA(NMAX + 1, 0);
    std::vector<Digraph> circG(NMAX + 1);
    std::atomic<int> next(NMAX);
    std::vector<std::thread> pool;
    for (int i = 0; i < 6; i++) pool.emplace_back([&] {
        for (int n; (n = next--) >= 3;) {
            CircSearch C(n, std::min(n, 10)); C.run();
            circA[n] = C.best; circG[n] = C.graph();     // best = 11 would mean alpha > 10
        }
    });
    for (auto& t : pool) t.join();
    for (int n = 3; n <= NMAX; n++) {
        Digraph G = lexGreedy(n);
        greedyA[n] = alphaOf(G);
        std::string why;
        if (!verify(G, greedyA[n], nullptr, &why)) { printf("greedy N=%d: %s\n", n, why.c_str()); return 1; }
    }
    printf("== baselines: largest N <= %d with exact alpha (%.2fs) ==\n", NMAX, since(tb));
    printf("  alpha  C3-blowup  lifted-shift  lex-greedy  circulant\n");
    std::vector<int> circBest(10, 0);
    for (int a = 5; a <= 9; a++) {
        Digraph B = c3Blowup(a), L = addIsolated(cal, a - 4);
        std::string why;
        if (!verify(B, a, nullptr, &why) || !verify(L, a, nullptr, &why)) { printf("baseline: %s\n", why.c_str()); return 1; }
        int g = 0;
        for (int n = 3; n <= NMAX; n++) { if (greedyA[n] == a) g = n; if (circA[n] == a) circBest[a] = n; }
        printf("  %5d  %9d  %12d  %10d  %9d\n", a, B.n, L.n, g, circBest[a]);
    }
    // 3. search, keeping the larger of the annealed graph and the best circulant
    printf("== search ==\n");
    struct Job { int alpha; const char* spec; double sec; u64 seed; };
    const Job jobs[] = {{5, "28:1", 5, 1}, {6, "19:2:0:1:1", 10, 1}, {7, "23:2:0:1:1", 15, 1},
                        {8, "60:1", 10, 2}, {9, "67:1", 10, 2}};
    std::vector<std::string> rows;
    for (const Job& j : jobs) {
        auto t0 = Clock::now();
        Digraph D, C = circG[circBest[j.alpha]]; std::string src = "annealing " + parseSpec(j.spec).str();
        bool hit = searchGraph(parseSpec(j.spec), j.alpha, j.sec, 3000, j.seed, D) && alphaOf(D) == j.alpha;
        double ts = since(t0);
        printf("  alpha=%d %s: %s in %.2fs\n", j.alpha, src.c_str(), hit ? "hit" : "miss", ts);
        if (!hit || D.n < C.n) { D = C; src = "exhaustive circulant"; }
        std::vector<int> I; std::string why;
        if (!verify(D, j.alpha, &I, &why)) { printf("  verify failed: %s\n", why.c_str()); return 1; }
        std::string path = dir + "/e112_n" + std::to_string(D.n) + "_a" + std::to_string(j.alpha) + ".txt";
        if (!writeWitness(path, D, j.alpha, I)) { printf("  cannot write %s\n", path.c_str()); return 1; }
        char buf[256];
        snprintf(buf, sizeof buf, "  %5d  %3d  %4zu  k(%d,3)>=%-3d  %11d  %15d  %6.2fs  %s", j.alpha, D.n, D.arcs.size(),
                 j.alpha + 1, D.n + 1, greedyA[D.n], circA[D.n], ts, src.c_str());
        rows.push_back(buf);
    }
    printf("== witnesses (all verified) ==\n");
    printf("  alpha    N     M  bound        greedy a(N)  circulant a(N)  search   source\n");
    for (auto& s : rows) printf("%s\n", s.c_str());
    printf("total %.2fs\n", since(T0));
    return 0;
}

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "search" && argc >= 6) {
        Spec sp = parseSpec(argv[2]);
        int alpha = atoi(argv[3]); double sec = atof(argv[4]); u64 seed = strtoull(argv[5], 0, 10);
        long long steps = getenv("STEPS") ? atoll(getenv("STEPS")) : 20000;
        auto t0 = Clock::now();
        Digraph D; long long best = 0;
        bool ok = searchGraph(sp, alpha, sec, steps, seed, D, &best);
        printf("%s N=%d alpha<=%d %s seed=%llu bestE=%lld t=%.2f", ok ? "HIT " : "miss", sp.n(), alpha,
               sp.str().c_str(), (unsigned long long)seed, best, since(t0));
        if (ok) {
            std::vector<int> I; std::string why;
            int a = alphaOf(D);
            bool v = verify(D, a, &I, &why);
            printf(" exact_alpha=%d m=%zu verify=%s", a, D.arcs.size(), v ? "OK" : why.c_str());
            if (v && argc > 6) writeWitness(argv[6], D, a, I);
        }
        printf("\n");
        return ok ? 0 : 2;
    }
    if (mode == "circ" && argc >= 4) {
        for (int n = atoi(argv[2]); n <= atoi(argv[3]); n++) {
            auto t0 = Clock::now();
            CircSearch C(n, argc > 4 ? atoi(argv[4]) : n); C.run();
            printf("circ N=%d alpha=%d tested=%lld t=%.2f S=", n, C.best, C.tested, since(t0));
            for (int s : C.bestS) printf("%d ", s);
            printf("\n");
        }
        return 0;
    }
    if (mode == "all" && argc >= 3) return runAll(argv[2]);
    fprintf(stderr, "usage: see header\n");
    return 1;
}
