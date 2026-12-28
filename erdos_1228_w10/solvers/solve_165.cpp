// Erdos Problem #165: constructive lower bounds for the off-diagonal Ramsey numbers R(3,k).
//
// A triangle-free graph on N vertices with independence number alpha = k-1 proves R(3,k) >= N+1.
//
// Build:  g++ -O3 -std=c++17 solvers/solve_165.cpp -o /tmp/solve_165     (add -pthread on Linux)
// Run:    /tmp/solve_165 [--out witnesses] [--threads 6]
//         /tmp/solve_165 --probe N alpha m fixed mult T steps sub drop T2 steps2 seconds threads [seed]
//         (--probe runs one search plan from the given seed and writes nothing)
//
// Method
//  1. Exact circulant search: every maximal symmetric sum-free S in Z_N with |S| <= alpha, for every N
//     up to the elementary bound R(3,k) <= k(k+1)/2. Neighbourhoods are independent, so |S| <= alpha
//     is forced, and extending S never raises alpha: the resulting optimum is exhaustive.
//  2. Simulated annealing on triangle-free graphs that are invariant under a permutation group
//     (blocks of Z_m, optional fixed points, optional multiplier; m = 1 is an unrestricted graph).
//     The state carries the explicit list of independent (alpha+1)-sets. A move joins two vertices
//     of one such set, deletes edges to destroy the triangles this creates, and updates the list.
//  3. Every witness is made edge-maximal, checked by an exact branch and bound, written, then read
//     back from disk and checked again by a second, independent routine.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using Clock = std::chrono::steady_clock;
using Edge = std::pair<int, int>;

static double secondsSince(Clock::time_point t) {
    return std::chrono::duration<double>(Clock::now() - t).count();
}

// ---------------------------------------------------------------- bit sets
static inline int pop(u64 x) { return __builtin_popcountll(x); }
static inline int pop(u128 x) { return pop(u64(x)) + pop(u64(x >> 64)); }
static inline int low(u64 x) { return __builtin_ctzll(x); }
static inline int low(u128 x) { return u64(x) ? low(u64(x)) : 64 + low(u64(x >> 64)); }
template <class W> static inline W bit(int i) { return W(1) << i; }
template <class W> static inline W full(int n) { return n == int(sizeof(W) * 8) ? ~W(0) : bit<W>(n) - 1; }

// ---------------------------------------------------------------- plain graph and exact alpha
struct Graph {
    int n = 0;
    std::vector<u128> adj;
    explicit Graph(int n_ = 0) : n(n_), adj(n_, 0) {}
    void add(int u, int v) { adj[u] |= bit<u128>(v); adj[v] |= bit<u128>(u); }
    bool has(int u, int v) const { return (adj[u] >> v) & 1; }
    std::vector<Edge> edges() const {
        std::vector<Edge> e;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) if (has(u, v)) e.push_back({u, v});
        return e;
    }
    int minDeg() const { int d = n; for (auto a : adj) d = std::min(d, pop(a)); return d; }
    int maxDeg() const { int d = 0; for (auto a : adj) d = std::max(d, pop(a)); return d; }
    bool triangleFree() const {
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) if (has(u, v) && (adj[u] & adj[v])) return false;
        return true;
    }
};

// Branch and bound: take vertices of degree <= 1, otherwise branch on a maximum-degree vertex.
struct Alpha {
    const std::vector<u128>& adj;
    int best = 0, stopAt;
    long long nodes = 0;
    Alpha(const Graph& g, int stop) : adj(g.adj), stopAt(stop) { rec(full<u128>(g.n), 0); }
    void rec(u128 P, int size) {
        nodes++;
        for (;;) {
            if (best >= stopAt) return;
            if (!P) { best = std::max(best, size); return; }
            int cnt = pop(P);
            if (size + cnt <= best) return;
            int bv = -1, bd = -1, leaf = -1;
            for (u128 Q = P; Q; Q &= Q - 1) {
                int v = low(Q), d = pop(adj[v] & P);
                if (d <= 1) { leaf = v; break; }
                if (d > bd) bd = d, bv = v;
            }
            if (leaf >= 0) { P &= ~(adj[leaf] | bit<u128>(leaf)); size++; continue; }
            // greedy matching M: alpha(P) <= |P| - |M|
            int bound = cnt;
            for (u128 Q = P; Q;) {
                int v = low(Q); Q &= Q - 1;
                if (u128 c = adj[v] & Q) { Q &= ~bit<u128>(low(c)); bound--; }
            }
            if (size + bound <= best) return;
            rec(P & ~(adj[bv] | bit<u128>(bv)), size + 1);
            P &= ~bit<u128>(bv);
        }
    }
};
static int alphaOf(const Graph& g) { return Alpha(g, 1 << 20).best; }
static bool alphaAtMost(const Graph& g, int a) { return Alpha(g, a + 1).best <= a; }

// Second, independent alpha routine: plain vertex-order search with a suffix table (Ostergard style).
struct AlphaOrdered {
    std::vector<u128> non;
    std::vector<int> c;
    int best = 0;
    explicit AlphaOrdered(const Graph& g) : non(g.n), c(g.n + 1, 0) {
        for (int v = 0; v < g.n; v++) non[v] = full<u128>(g.n) & ~g.adj[v] & ~bit<u128>(v);
        for (int i = g.n - 1; i >= 0; i--) {
            expand(non[i] & ~full<u128>(i + 1), 1);
            c[i] = best;
        }
    }
    bool expand(u128 P, int size) {
        if (!P) { if (size > best) { best = size; return true; } return false; }
        while (P) {
            if (size + pop(P) <= best) return false;
            int v = low(P);
            if (size + c[v] <= best) return false;
            P &= P - 1;
            if (expand(P & non[v], size + 1)) return true;
        }
        return false;
    }
};

// Add every edge that closes no triangle, in random order (keeps alpha from below `alpha`).
static void makeMaximal(Graph& g, int alpha, std::mt19937_64& rng) {
    std::vector<Edge> cand;
    for (int u = 0; u < g.n; u++)
        for (int v = u + 1; v < g.n; v++) if (!g.has(u, v)) cand.push_back({u, v});
    std::shuffle(cand.begin(), cand.end(), rng);
    for (auto [u, v] : cand) {
        if (g.adj[u] & g.adj[v]) continue;
        Graph h = g; h.add(u, v);
        if (!alphaAtMost(h, alpha - 1)) g = h;
    }
}

// ---------------------------------------------------------------- exact circulant search
struct CirculantSearch {
    int N, a;
    std::vector<int> conn, found;
    u128 S = 0;                       // connection set as a subset of Z_N
    long long tested = 0;
    CirculantSearch(int N_, int a_) : N(N_), a(a_) {}
    bool in(int x) const { return (S >> (x % N)) & 1; }
    // S + S. As S = -S, +-d can join S iff d is not in S+S, 2d is not in S, and 3d != 0 (mod N).
    u128 sums() const {
        u128 r = 0;
        for (u128 Q = S; Q; Q &= Q - 1) { int s = low(Q); r |= (S << s) | (S >> (N - s)); }
        return r & full<u128>(N);
    }
    bool ok(int d, u128 SS) const { return 3 * d % N != 0 && !((SS >> d) & 1) && !in(2 * d); }
    Graph graph(const std::vector<int>& D) const {
        Graph g(N);
        for (int u = 0; u < N; u++) for (int d : D) g.add(u, (u + d) % N);
        return g;
    }
    bool rec(int from) {
        const u128 SS = sums();
        bool maximal = true;
        for (int d = 1; d <= N / 2 && maximal; d++) if (!in(d) && ok(d, SS)) maximal = false;
        if (maximal) {
            tested++;
            if (alphaAtMost(graph(conn), a)) { found = conn; return true; }
            return false;
        }
        if (pop(S) >= a) return false;                         // a maximal extension has degree > a
        for (int d = from; d <= N / 2; d++) {
            if (in(d) || !ok(d, SS)) continue;
            u128 old = S;
            S |= bit<u128>(d) | bit<u128>(N - d);
            if (pop(S) <= a) {
                conn.push_back(d);
                if (rec(d + 1)) return true;
                conn.pop_back();
            }
            S = old;
        }
        return false;
    }
};

struct Circulant { int N = 0; std::vector<int> D; Graph g; long long tested = 0; int top = 0; };

static Circulant bestCirculant(int a, int threads) {
    int k = a + 1;
    std::atomic<int> next{k * (k + 1) / 2 - 1};
    std::mutex mu;
    Circulant best;
    best.top = next;
    auto work = [&] {
        for (;;) {
            int N = next--;
            { std::lock_guard<std::mutex> l(mu); if (N < 5 || N < best.N) return; }
            CirculantSearch cs(N, a);
            bool ok = cs.rec(1);
            std::lock_guard<std::mutex> l(mu);
            best.tested += cs.tested;
            if (ok && N > best.N) { best.N = N; best.D = cs.found; best.g = cs.graph(cs.found); }
        }
    };
    std::vector<std::thread> pool;
    for (int i = 0; i < threads; i++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    return best;
}

// ---------------------------------------------------------------- symmetric annealing
struct Symmetry {
    int n = 0, g = 1, orbits = 0;
    std::vector<std::vector<uint8_t>> perm;     // all group elements
    std::vector<std::vector<int>> orb;          // orb[u][v] = edge orbit
    std::vector<std::vector<Edge>> edges;       // edges of each orbit
    std::vector<char> legal;                    // orbit alone is triangle-free
    // N = blocks*m + fixed; generators x -> x+step (mod m) and, if mult > 1, x -> mult*x on each block
    Symmetry(int N, int m, int fixed, int mult, int step) : n(N) {
        std::vector<uint8_t> id(N), shift(N), mul(N);
        for (int i = 0; i < N; i++) {
            id[i] = shift[i] = mul[i] = uint8_t(i);
            if (i < N - fixed) {
                int b = i / m, x = i % m;
                shift[i] = uint8_t(b * m + (x + step) % m);
                mul[i] = uint8_t(b * m + x * mult % m);
            }
        }
        std::set<std::vector<uint8_t>> seen{id};
        perm.push_back(id);
        for (size_t i = 0; i < perm.size(); i++)
            for (const auto* gen : {&shift, &mul}) {
                std::vector<uint8_t> p(N);
                for (int x = 0; x < N; x++) p[x] = (*gen)[perm[i][x]];
                if (seen.insert(p).second) perm.push_back(p);
            }
        g = int(perm.size());
        orb.assign(N, std::vector<int>(N, -1));
        for (int u = 0; u < N; u++)
            for (int v = u + 1; v < N; v++) {
                if (orb[u][v] >= 0) continue;
                edges.emplace_back();
                for (auto& p : perm) {
                    int x = std::min(p[u], p[v]), y = std::max(p[u], p[v]);
                    if (orb[x][y] >= 0) continue;
                    orb[x][y] = orb[y][x] = orbits;
                    edges.back().push_back({x, y});
                }
                orbits++;
            }
        legal.assign(orbits, 1);
        for (int o = 0; o < orbits; o++) {
            auto [u, v] = edges[o][0];
            for (int w = 0; w < N; w++)
                if (w != u && w != v && orb[u][w] == o && orb[v][w] == o) legal[o] = 0;
        }
    }
};

template <class W> struct Annealer {
    const Symmetry& sy;
    int n, a;
    std::mt19937_64 rng;
    std::vector<W> adj;
    std::vector<W> bad, fresh;                  // independent (a+1)-sets, one per group orbit in `bad`
    std::vector<W> orbAdj;                      // orbAdj[o*n + v] = neighbours of v inside edge orbit o
    double weight = 0, cap = 0;                 // running size of `fresh` in group orbits, and its limit
    int cur = -1;                               // edge orbit being deleted (-1 while starting)
    long long steps = 0;
    std::vector<W> bestAdj;                     // state with the fewest bad orbits so far
    size_t bestBad = 0;

    Annealer(const Symmetry& s, int a_, u64 seed) : sy(s), n(s.n), a(a_), rng(seed), adj(s.n, 0),
        orbAdj(size_t(s.orbits) * s.n, 0) {
        for (int o = 0; o < s.orbits; o++)
            for (auto [u, v] : s.edges[o]) {
                orbAdj[size_t(o) * n + u] |= bit<W>(v);
                orbAdj[size_t(o) * n + v] |= bit<W>(u);
            }
    }
    int rnd(int k) { return int(rng() % u64(k)); }
    double unit() { return double(rng() >> 11) * 0x1.0p-53; }
    bool has(int u, int v) const { return (adj[u] >> v) & 1; }
    void flip(int o) {
        const W* m = &orbAdj[size_t(o) * n];
        for (int v = 0; v < n; v++) adj[v] ^= m[v];
    }
    int edgesInside(int o, W s) const {
        const W* m = &orbAdj[size_t(o) * n];
        int c = 0;
        for (W Q = s; Q; Q &= Q - 1) c += pop(W(m[low(Q)] & s));
        return c / 2;
    }
    bool hits(int o, W s) const {
        const W* m = &orbAdj[size_t(o) * n];
        for (W Q = s; Q; Q &= Q - 1) if (m[low(Q)] & s) return true;
        return false;
    }

    // Record a new set. Double counting (set, edge) pairs: the sets that meet edge orbit o number
    // sum over sets S containing one fixed edge of |o| / (edges of o inside S).
    bool record(W s) {
        fresh.push_back(s);
        weight += cur < 0 || sy.g == 1 ? 1.0
                  : double(sy.edges[cur].size()) / (double(edgesInside(cur, s)) * sy.g);
        return weight <= cap;
    }

    // Append to `fresh` every independent set C + (need vertices of P); false once cap is exceeded.
    bool enumerate(W P, W C, int need) {
        if (need == 0) return record(C);
        for (;;) {
            int cnt = pop(P);
            if (cnt < need) return true;
            int bv = -1, bd = -1;
            for (W Q = P; Q; Q &= Q - 1) {
                int v = low(Q), d = pop(W(adj[v] & P));
                if (d > bd) bd = d, bv = v;
            }
            if (bd > 0 && cnt < 2 * need) {
                int bound = cnt;
                for (W Q = P; Q;) {
                    int v = low(Q); Q &= Q - 1;
                    if (W c = adj[v] & Q) { Q &= ~bit<W>(low(c)); bound--; }
                }
                if (bound < need) return true;
            }
            if (!enumerate(P & ~(adj[bv] | bit<W>(bv)), C | bit<W>(bv), need - 1)) return false;
            P &= ~bit<W>(bv);
        }
    }

    // Replace fresh[from..] by one canonical representative per group orbit.
    void canonicalise(size_t from) {
        if (sy.g == 1) return;
        for (size_t i = from; i < fresh.size(); i++) {
            int vs[128], c = 0;
            for (W Q = fresh[i]; Q; Q &= Q - 1) vs[c++] = low(Q);
            W best = ~W(0);
            for (auto& p : sy.perm) {
                W s = 0;
                for (int j = 0; j < c; j++) s |= bit<W>(p[vs[j]]);
                if (s < best) best = s;
            }
            fresh[i] = best;
        }
        std::sort(fresh.begin() + from, fresh.end());
        fresh.erase(std::unique(fresh.begin() + from, fresh.end()), fresh.end());
    }

    // Orbits to delete so that orbit o can be added; false if impossible.
    bool conflicts(int o, std::vector<int>& out) {
        out.clear();
        auto [u, v] = sy.edges[o][0];
        auto gone = [&](int x) { return std::find(out.begin(), out.end(), x) != out.end(); };
        for (int w = 0; w < n; w++) {
            if (w == u || w == v) continue;
            int p = sy.orb[u][w], q = sy.orb[v][w];
            bool hp = p == o || (has(u, w) && !gone(p)), hq = q == o || (has(v, w) && !gone(q));
            if (!hp || !hq) continue;
            if (p == o && q == o) return false;
            out.push_back(p == o ? q : q == o ? p : (rng() & 1) ? p : q);
        }
        return true;
    }

    bool start(const Graph* seedGraph) {
        std::fill(adj.begin(), adj.end(), W(0));
        std::vector<int> order(sy.orbits);
        for (int i = 0; i < sy.orbits; i++) order[i] = i;
        std::shuffle(order.begin(), order.end(), rng);
        if (seedGraph)                                   // old vertices keep their edges
            for (auto [u, v] : seedGraph->edges()) if (!has(u, v)) flip(sy.orb[u][v]);
        std::vector<int> c;
        for (int o : order) {
            auto [u, v] = sy.edges[o][0];
            if (!sy.legal[o] || has(u, v) || !conflicts(o, c) || !c.empty()) continue;
            if (pop(adj[u]) + int(sy.edges[o].size() * 2 / sy.g) > a || pop(adj[v]) >= a) continue;
            flip(o);
        }
        fresh.clear();
        weight = 0; cap = 2000000; cur = -1;
        if (!enumerate(full<W>(n), W(0), a + 1)) return false;
        canonicalise(0);
        bad = fresh;
        bestAdj = adj;
        bestBad = bad.size();
        return true;
    }

    // Cool geometrically from 2*T0 to T0/4 (units: group orbits of bad sets) over maxSteps moves.
    // True when no bad set is left. The trajectory depends only on the seed and the arguments.
    template <class Stop> bool run(double T0, long long maxSteps, Stop stop) {
        std::vector<int> rem;
        std::vector<size_t> from;
        double T = 2 * T0;
        for (long long left = maxSteps; !bad.empty();) {
            ++steps;
            if (--left < 0) return false;
            if ((steps & 63) == 0) {
                if (stop()) return false;
                T = 2 * T0 * std::pow(0.125, 1.0 - double(left) / double(maxSteps));
            }
            W B = bad[rng() % bad.size()];
            int vs[64], c = 0;
            for (W Q = B; Q; Q &= Q - 1) vs[c++] = low(Q);
            int i = rnd(c), j = rnd(c - 1);
            if (j >= i) j++;
            int o = sy.orb[vs[i]][vs[j]];
            if (!sy.legal[o] || !conflicts(o, rem)) continue;
            size_t destroyed = 0;
            if (sy.g == 1) {
                W e = bit<W>(vs[i]) | bit<W>(vs[j]);
                for (W s : bad) destroyed += (s & e) == e;
            } else {
                for (W s : bad) destroyed += hits(o, s);
            }
            cap = double(destroyed) - T * std::log(unit() + 1e-300);
            weight = 0;
            fresh.clear();
            from.clear();
            flip(o);
            // Delete one orbit at a time: each new set is then produced at exactly one step.
            bool ok = true;
            size_t done = 0;
            for (; done < rem.size() && ok; done++) {
                cur = rem[done];
                flip(cur);
                auto [u, v] = sy.edges[cur][0];
                W uv = bit<W>(u) | bit<W>(v);
                from.push_back(fresh.size());
                ok = enumerate(full<W>(n) & ~(adj[u] | adj[v] | uv), uv, a - 1);
            }
            if (!ok) {
                while (done > 0) flip(rem[--done]);
                flip(o);
                continue;
            }
            while (!from.empty()) { canonicalise(from.back()); from.pop_back(); }
            bad.erase(std::remove_if(bad.begin(), bad.end(), [&](W s) { return hits(o, s); }), bad.end());
            bad.insert(bad.end(), fresh.begin(), fresh.end());
            if (bad.size() < bestBad) { bestBad = bad.size(); bestAdj = adj; }
        }
        return true;
    }
    Graph bestGraph() const {
        Graph g(n);
        for (int u = 0; u < n; u++) for (W Q = bestAdj[u]; Q; Q &= Q - 1) g.add(u, low(Q));
        return g;
    }
};

// Delete `drop` vertices, each time one lying in the most independent (a+1)-sets.
static Graph dropVertices(Graph g, int a, int drop) {
    for (; drop > 0; drop--) {
        Symmetry trivial(g.n, 1, 0, 1, 1);
        Annealer<u128> an(trivial, a, 1);
        std::vector<int> count(g.n, 0);
        if (an.start(&g)) for (u128 s : an.bad) for (; s; s &= s - 1) count[low(s)]++;
        int x = int(std::max_element(count.begin(), count.end()) - count.begin());
        Graph h(g.n - 1);
        for (auto [u, v] : g.edges()) if (u != x && v != x) h.add(u - (u > x), v - (v > x));
        g = h;
    }
    return g;
}

// One attempt: anneal with full symmetry; if that stalls, delete `drop` vertices from the best state
// and keep annealing under the subgroup x -> x+sub (sub = 0: skip, sub = m or drop > 0: no symmetry).
struct Plan {
    int N, a, m, fixed, mult;
    double T; long long steps;
    int sub, drop; double T2; long long steps2;
};
struct Outcome { bool ok = false; Graph g; size_t bad1 = 0, bad2 = 0; };

template <class Stop> static Outcome attempt(const Plan& p, const Symmetry& s1, const Symmetry& s2,
                                             u64 seed, Stop stop) {
    auto go = [&](auto tag) {
        using W = decltype(tag);
        Outcome r;
        {
            Annealer<W> an(s1, p.a, seed);
            if (!an.start(nullptr)) { r.bad1 = r.bad2 = size_t(-1); return r; }
            r.ok = an.run(p.T, p.steps, stop);
            r.bad1 = r.bad2 = an.bestBad;
            r.g = an.bestGraph();
        }
        if (r.ok || p.sub == 0 || stop()) return r;
        Graph h = dropVertices(r.g, p.a, p.drop);
        Annealer<W> an(s2, p.a, seed ^ 0x9e3779b97f4a7c15ull);
        if (!an.start(&h)) return r;
        r.ok = an.run(p.T2, p.steps2, stop);
        r.bad2 = an.bestBad;
        r.g = an.bestGraph();
        return r;
    };
    return p.N <= 64 ? go(u64(0)) : go(u128(0));
}

struct SearchResult { bool found = false; Graph g; u64 seed = 0, tries = 0; size_t bad1 = size_t(-1), bad2 = size_t(-1); };

static SearchResult search(const Plan& p, u64 seed0, int threads, double seconds) {
    Symmetry s1(p.N, p.m, p.fixed, p.mult, 1);
    Symmetry s2 = p.drop > 0 ? Symmetry(p.N - p.drop, 1, 0, 1, 1)
                             : Symmetry(p.N, p.m, p.fixed, 1, p.sub ? p.sub : 1);
    std::atomic<bool> stop{false};
    std::atomic<u64> next{0};
    std::mutex mu;
    SearchResult res;
    auto t0 = Clock::now();
    auto halt = [&] { return stop || secondsSince(t0) > seconds; };
    auto work = [&] {
        while (!halt()) {
            u64 seed = seed0 + next++;
            Outcome o = attempt(p, s1, s2, seed, halt);
            std::lock_guard<std::mutex> l(mu);
            res.bad1 = std::min(res.bad1, o.bad1);
            res.bad2 = std::min(res.bad2, o.bad2);
            if (o.ok && !res.found) { res.found = true; res.g = o.g; res.seed = seed; stop = true; }
        }
    };
    std::vector<std::thread> pool;
    for (int i = 0; i < threads; i++) pool.emplace_back(work);
    for (auto& t : pool) t.join();
    res.tries = next;
    return res;
}

// ---------------------------------------------------------------- baselines and witnesses
static Graph lexGreedy(int n) {
    Graph g(n);
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) if (!(g.adj[u] & g.adj[v])) g.add(u, v);
    return g;
}
static Graph completeBipartite(int a) {
    Graph g(2 * a);
    for (int u = 0; u < a; u++) for (int v = a; v < 2 * a; v++) g.add(u, v);
    return g;
}
static Graph withIsolated(const Graph& h, int extra) {
    Graph g(h.n + extra);
    for (auto [u, v] : h.edges()) g.add(u, v);
    return g;
}
static bool exact(const Graph& g, int a) { return g.triangleFree() && alphaOf(g) == a; }

static std::string writeWitness(const Graph& g, int a, const std::string& dir) {
    std::string path = dir + "/e165_n" + std::to_string(g.n) + "_a" + std::to_string(a) + ".txt";
    std::ofstream f(path);
    auto e = g.edges();
    f << g.n << ' ' << e.size() << ' ' << a << '\n';
    for (auto [u, v] : e) f << u << ' ' << v << '\n';
    return path;
}
// Re-read a witness from disk and check the format, triangles, and alpha with the second routine.
static bool verifyFile(const std::string& path, int wantN, int wantA) {
    std::ifstream f(path);
    int n, a; size_t m;
    if (!(f >> n >> m >> a) || n != wantN || a != wantA || n > 128) return false;
    Graph g(n);
    Edge last{-1, -1};
    for (size_t i = 0; i < m; i++) {
        int u, v;
        if (!(f >> u >> v) || u < 0 || u >= v || v >= n || !(last < Edge{u, v})) return false;
        g.add(u, v);
        last = {u, v};
    }
    std::string rest;
    if (f >> rest) return false;
    return g.triangleFree() && AlphaOrdered(g).best == a;
}

// Search plans. All but one carry a seed that succeeded in the exploratory --probe runs, so the default
// run replays them in seconds. If a replay does not reproduce (log/pow and std::shuffle may differ
// between platforms), the search carries on from that seed until its time budget ends. The N=46 plan
// has never succeeded; it is a short live attempt, and the optimal circulant (N=45) stands if it fails.
struct Recorded { Plan plan; u64 seed; double seconds; };
static const std::vector<Recorded> PLANS = {
    //  N   a   m  fix mul  T   steps   sub drop T2 steps2   seed  seconds
    {{39, 9, 2, 1, 1, 3.0, 2500000, 0, 0, 1, 1}, 101, 90},
    {{46, 10, 5, 1, 1, 7.0, 300000, 0, 0, 1, 1}, 1, 15},
    {{51, 11, 10, 1, 1, 2.0, 150000, 0, 0, 1, 1}, 10, 60},
    {{58, 12, 29, 0, 12, 1.0, 4400, 0, 0, 1, 1}, 1, 60},
    {{64, 13, 9, 1, 4, 1.0, 25200, 0, 0, 1, 1}, 131, 60},
};

static int probe(int argc, char** argv) {
    auto I = [&](int i) { return atoi(argv[i]); };
    Plan p{I(2), I(3), I(4), I(5), I(6), atof(argv[7]), atoll(argv[8]), I(9), I(10), atof(argv[11]), atoll(argv[12])};
    auto t0 = Clock::now();
    SearchResult r = search(p, argc > 15 ? atoll(argv[15]) : 1, I(14), atof(argv[13]));
    std::ostringstream line;
    for (int i = 2; i < argc; i++) line << argv[i] << ' ';
    line << ": " << (r.found ? "FOUND" : "no") << " bad1=" << (long long)r.bad1 << " bad2=" << (long long)r.bad2
         << " tries=" << r.tries << " t=" << secondsSince(t0);
    if (r.found) line << " seed=" << r.seed << " N=" << r.g.n << " trianglefree=" << r.g.triangleFree()
                      << " alpha=" << alphaOf(r.g) << " M=" << r.g.edges().size();
    std::cout << line.str() << std::endl;
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 15 && std::string(argv[1]) == "--probe") return probe(argc, argv);
    std::string out = "witnesses";
    int threads = 6;
    for (int i = 1; i < argc; i++) {
        std::string s = argv[i];
        if (s == "--out" && i + 1 < argc) out = argv[++i];
        else if (s == "--threads" && i + 1 < argc) threads = std::max(1, atoi(argv[++i]));
        else { std::cerr << "usage: solve_165 [--out DIR] [--threads K]\n"; return 2; }
    }
    auto t0 = Clock::now();

    // 1. Calibration: R(3,9) = 36, so the optimum for alpha = 8 is exactly N = 35.
    Circulant cal = bestCirculant(8, threads);
    SearchResult calSA = search({35, 8, 35, 0, 1, 1.0, 2000, 0, 0, 1, 1}, 1, threads, 30);
    bool calOk = cal.N == 35 && exact(cal.g, 8) && AlphaOrdered(cal.g).best == 8 &&
                 calSA.found && exact(calSA.g, 8);
    printf("CALIBRATION k=9 alpha=8: circulant N=%d alpha=%d, annealer N=%d alpha=%d, known optimum 35: %s"
           " (no file written)\n", cal.N, alphaOf(cal.g), calSA.found ? calSA.g.n : 0,
           calSA.found ? alphaOf(calSA.g) : 0, calOk ? "PASS" : "FAIL");
    if (!calOk) return 1;

    // 2. Baselines. Each one is built as a graph and checked, not just quoted.
    printf("\nBASELINES (N; every graph checked triangle-free with exact alpha)\n");
    printf("alpha  K_{a,a}  lifted-35  lex-greedy  circulant  connection set\n");
    std::vector<Circulant> circ(14);
    for (int a = 9; a <= 13; a++) {
        Graph kb = completeBipartite(a), lift = withIsolated(cal.g, a - 8);
        int lex = 1;
        while (alphaAtMost(lexGreedy(lex + 1), a)) lex++;
        circ[a] = bestCirculant(a, threads);
        const Circulant& c = circ[a];
        bool ok = exact(kb, a) && exact(lift, a) && exact(lexGreedy(lex), a) && exact(c.g, a);
        printf("%5d  %7d  %9d  %10d  %9d  +-{", a, kb.n, lift.n, lex, c.N);
        for (size_t i = 0; i < c.D.size(); i++) printf("%s%d", i ? "," : "", c.D[i]);
        printf("}  exhaustive to N=%d%s\n", c.top, ok ? "" : "  CHECK FAILED");
        fflush(stdout);
        if (!ok) return 1;
    }

    // 3. Search, falling back to the optimal circulant.
    printf("\nWITNESSES\n");
    bool allOk = true;
    for (int a = 9; a <= 13; a++) {
        Graph g = circ[a].g;
        std::string how = "optimal circulant";
        for (const auto& r : PLANS) {
            if (r.plan.a != a || r.plan.N - r.plan.drop <= g.n) continue;
            SearchResult s = search(r.plan, r.seed, threads, r.seconds);
            if (!s.found || !exact(s.g, a)) {
                printf("     alpha=%d: N=%d not reached in %.0fs (%llu runs, best had %zu bad orbits)\n", a, r.plan.N,
                       r.seconds, (unsigned long long)s.tries, std::min(s.bad1, s.bad2));
                continue;
            }
            g = s.g;
            how = "annealed, Z_" + std::to_string(r.plan.m) + " x" + std::to_string((r.plan.N - r.plan.fixed) / r.plan.m) +
                  " blocks +" + std::to_string(r.plan.fixed) + " fixed, mult " + std::to_string(r.plan.mult) +
                  ", seed " + std::to_string(s.seed);
            break;
        }
        std::mt19937_64 rng(165);
        makeMaximal(g, a, rng);
        bool ok = exact(g, a);
        std::string path = ok ? writeWitness(g, a, out) : "";
        ok = ok && verifyFile(path, g.n, a);
        allOk = allOk && ok;
        printf("%s %s  N=%d M=%zu alpha=%d deg=%d..%d  R(3,%d)>=%d  (circulant %+d)  %s\n", ok ? "PASS" : "FAIL",
               path.c_str(), g.n, g.edges().size(), a, g.minDeg(), g.maxDeg(), a + 1, g.n + 1, g.n - circ[a].N, how.c_str());
        fflush(stdout);
    }
    printf("\n%s in %.1fs\n", allOk ? "All witnesses verified" : "VERIFICATION FAILED", secondsSince(t0));
    return allOk ? 0 : 1;
}
