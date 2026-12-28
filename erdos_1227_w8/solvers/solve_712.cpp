// solve_712.cpp - heuristic search for dense K_5^3-free 3-uniform hypergraphs
// (Erdos #712, r=3, k=5), i.e. small Turan (n,5,3)-systems.
//
// The hypergraph is stored through its MISSING triples. A missing-triple set is
// valid iff every 5-subset contains at least one missing triple, so the task is
// a minimum set cover: columns = triples, rows = 5-subsets.
//
// Search components
//   * Penalty annealing on E = #missing + #uncovered. The penalty is exact: any
//     uncovered 5-set can be repaired with one triple, so a state of energy E
//     always yields a valid system with at most E missing triples.
//   * Fixed-target weighted WalkSAT / set-cover search at t = best-1, lowering t
//     each time 0 uncovered is reached.
//   * Annealing on orbits of random permutation groups, lifted and polished.
//   * Starts: Turan 2-part, optimal 3/4/5-part blowup patterns, collinear-triple
//     systems from PG(2,3), and random perturbations.
//
// Results are constructions (lower bounds on ex(n,K_5^3)); optimality is only
// reported when the averaging lower bound on #missing is met.
//
// Missing triples reached in test runs of at most 60 s (2-part value in brackets):
//   n=9: 12 (14)    n=11: 29 (30)    n=13: 52 (55)    n=15: 89 (91)
//   n=17: 136 (140) n=19: 200 (204)  n=21: 280 (285)  n=23: 380 (385)
// For even n the tests (n = 6, 8, 10, 12, 14, 22, 24) never beat the 2-part value.
//
// Build:  c++ -std=c++17 -O3 -march=native -o solve_712 solve_712.cpp
// Usage:  ./solve_712 <n> <seconds> <seed> <out_file>
//         ./solve_712 --baselines <n>
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using std::vector;
using Clock = std::chrono::steady_clock;

static constexpr int MIN_N = 5, MAX_N = 40;

static volatile std::sig_atomic_t g_stop = 0;
static void on_signal(int) { g_stop = 1; }

static double now_s() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

// ---------------------------------------------------------------- RNG
struct Rng {  // xoshiro256++
    uint64_t s[4];
    explicit Rng(uint64_t seed) {
        for (auto& v : s) {
            seed += 0x9e3779b97f4a7c15ULL;
            uint64_t z = seed;
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            v = z ^ (z >> 31);
        }
    }
    static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    uint64_t next() {
        uint64_t r = rotl(s[0] + s[3], 23) + s[0], t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
        s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int n) { return int(((next() >> 32) * uint64_t(n)) >> 32); }
    double real() { return double(next() >> 11) * 0x1.0p-53; }
    template <class T> void shuffle(vector<T>& v) {
        for (int i = int(v.size()) - 1; i > 0; --i) std::swap(v[i], v[below(i + 1)]);
    }
};

// ---------------------------------------------------------------- geometry
struct Geometry {
    int n, nt, nf;
    vector<std::array<uint8_t, 3>> tri;       // lexicographic order
    vector<std::array<uint8_t, 5>> five;      // lexicographic order
    vector<int> tid;                          // n*n*n -> id, any vertex order
    vector<std::array<uint16_t, 10>> five_tri;
    vector<int> triple_to_fives;              // flat, deg entries per triple
    int deg;                                  // C(n-3,2)
    long long bin[MAX_N + 1][6];

    explicit Geometry(int n_) : n(n_) {
        for (int i = 0; i <= MAX_N; ++i)
            for (int k = 0; k < 6; ++k) bin[i][k] = binom(i, k);
        nt = int(binom(n, 3));
        nf = int(binom(n, 5));
        deg = int(binom(n - 3, 2));
        tid.assign(size_t(n) * n * n, -1);
        tri.reserve(nt);
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c) {
                    int p[3] = {a, b, c}, id = int(tri.size());
                    do tid[(size_t(p[0]) * n + p[1]) * n + p[2]] = id;
                    while (std::next_permutation(p, p + 3));
                    tri.push_back({uint8_t(a), uint8_t(b), uint8_t(c)});
                }
        five.reserve(nf);
        five_tri.reserve(nf);
        triple_to_fives.assign(size_t(nt) * deg, 0);
        vector<int> fill(nt, 0);
        for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
        for (int c = b + 1; c < n; ++c)
        for (int d = c + 1; d < n; ++d)
        for (int e = d + 1; e < n; ++e) {
            int v[5] = {a, b, c, d, e}, q = 0, id = int(five.size());
            std::array<uint16_t, 10> ts{};
            for (int i = 0; i < 5; ++i)
                for (int j = i + 1; j < 5; ++j)
                    for (int k = j + 1; k < 5; ++k) {
                        int t = triple(v[i], v[j], v[k]);
                        ts[q++] = uint16_t(t);
                        triple_to_fives[size_t(t) * deg + fill[t]++] = id;
                    }
            five.push_back({uint8_t(a), uint8_t(b), uint8_t(c), uint8_t(d), uint8_t(e)});
            five_tri.push_back(ts);
        }
    }
    int triple(int a, int b, int c) const { return tid[(size_t(a) * n + b) * n + c]; }
    // Lexicographic rank of a 5-set given in any order.
    int five_id(std::array<int, 5> v) const {
        std::sort(v.begin(), v.end());
        long long r = nf - 1;
        for (int i = 0; i < 5; ++i) r -= bin[n - 1 - v[i]][5 - i];
        return int(r);
    }
};

// Independent O(C(n,5)) check. Uses only the edge list, none of the search tables.
static bool verify_edges(int n, const vector<std::array<int, 3>>& edges) {
    vector<char> E(size_t(n) * n * n, 0);
    auto at = [&](int a, int b, int c) -> char& { return E[(size_t(a) * n + b) * n + c]; };
    for (size_t i = 0; i < edges.size(); ++i) {
        auto [a, b, c] = edges[i];
        if (!(0 <= a && a < b && b < c && c < n)) return false;
        if (i && !(edges[i - 1] < edges[i])) return false;
        at(a, b, c) = 1;
    }
    for (int a = 0; a < n; ++a)
    for (int b = a + 1; b < n; ++b)
    for (int c = b + 1; c < n; ++c) {
        if (!at(a, b, c)) continue;
        for (int d = c + 1; d < n; ++d) {
            if (!(at(a, b, d) && at(a, c, d) && at(b, c, d))) continue;
            for (int e = d + 1; e < n; ++e)
                if (at(a, b, e) && at(a, c, e) && at(a, d, e) &&
                    at(b, c, e) && at(b, d, e) && at(c, d, e)) return false;
        }
    }
    return true;
}

// ---------------------------------------------------------------- cover engine
struct Instance {  // weighted set cover in CSR form
    int nc = 0, nr = 0;
    vector<int> cost;            // per column
    vector<int> pen;             // per row: cheapest column covering it
    vector<int> rptr, cptr;
    vector<int> rcol, crow;

    void finish() {              // derives pen and column lists from rptr/rcol/cost
        pen.assign(nr, INT_MAX);
        cptr.assign(nc + 1, 0);
        for (int r = 0; r < nr; ++r)
            for (int k = rptr[r]; k < rptr[r + 1]; ++k) {
                pen[r] = std::min(pen[r], cost[rcol[k]]);
                ++cptr[rcol[k] + 1];
            }
        for (int c = 0; c < nc; ++c) cptr[c + 1] += cptr[c];
        crow.resize(rcol.size());
        vector<int> f(cptr.begin(), cptr.end() - 1);
        for (int r = 0; r < nr; ++r)
            for (int k = rptr[r]; k < rptr[r + 1]; ++k) crow[f[rcol[k]]++] = r;
    }
};

static Instance full_instance(const Geometry& G) {
    Instance I;
    I.nc = G.nt; I.nr = G.nf;
    I.cost.assign(I.nc, 1);
    I.rptr.resize(I.nr + 1);
    for (int r = 0; r <= I.nr; ++r) I.rptr[r] = 10 * r;
    I.rcol.reserve(size_t(I.nr) * 10);
    for (auto& ts : G.five_tri) for (int t : ts) I.rcol.push_back(t);
    I.pen.assign(I.nr, 1);
    I.cptr.resize(I.nc + 1);
    for (int c = 0; c <= I.nc; ++c) I.cptr[c] = c * G.deg;
    I.crow = G.triple_to_fives;
    return I;
}

struct Engine {
    const Instance& I;
    vector<int> hit;        // hit_count: chosen columns covering the row
    vector<int> xr;         // XOR of those columns (names the sole one when hit==1)
    vector<int> w;          // row weight (penalty when uncovered)
    vector<int> mk, brk;    // weight gained by adding / lost by removing a column
    vector<int> unc, upos;  // uncovered rows
    vector<int> sel, spos;  // chosen columns
    long long cost = 0, uw = 0;

    explicit Engine(const Instance& i) : I(i) { clear(); }

    void clear() {
        hit.assign(I.nr, 0);
        xr.assign(I.nr, 0);
        w = I.pen;
        mk.assign(I.nc, 0);
        brk.assign(I.nc, 0);
        unc.resize(I.nr);
        std::iota(unc.begin(), unc.end(), 0);
        upos = unc;
        sel.clear();
        spos.assign(I.nc, -1);
        cost = uw = 0;
        for (int r = 0; r < I.nr; ++r) {
            uw += w[r];
            for (int k = I.rptr[r]; k < I.rptr[r + 1]; ++k) mk[I.rcol[k]] += w[r];
        }
    }
    void load(const vector<char>& x) {
        clear();
        for (int c = 0; c < I.nc; ++c) if (x[c]) add(c);
    }
    vector<char> state() const {
        vector<char> x(I.nc, 0);
        for (int c : sel) x[c] = 1;
        return x;
    }
    bool in(int c) const { return spos[c] >= 0; }
    long long energy() const { return cost + uw; }

    void add(int c) {
        for (int k = I.cptr[c], e = I.cptr[c + 1]; k < e; ++k) {
            int r = I.crow[k], h = hit[r]++;
            if (h == 0) {
                int wr = w[r], p = upos[r], l = unc.back();
                brk[c] += wr;
                uw -= wr;
                unc[p] = l; upos[l] = p; unc.pop_back(); upos[r] = -1;
                for (int j = I.rptr[r]; j < I.rptr[r + 1]; ++j) mk[I.rcol[j]] -= wr;
            } else if (h == 1) {
                brk[xr[r]] -= w[r];
            }
            xr[r] ^= c;
        }
        spos[c] = int(sel.size());
        sel.push_back(c);
        cost += I.cost[c];
    }
    void remove(int c) {
        for (int k = I.cptr[c], e = I.cptr[c + 1]; k < e; ++k) {
            int r = I.crow[k], h = --hit[r];
            xr[r] ^= c;
            if (h == 0) {
                int wr = w[r];
                brk[c] -= wr;
                uw += wr;
                upos[r] = int(unc.size()); unc.push_back(r);
                for (int j = I.rptr[r]; j < I.rptr[r + 1]; ++j) mk[I.rcol[j]] += wr;
            } else if (h == 1) {
                brk[xr[r]] += w[r];
            }
        }
        int p = spos[c], l = sel.back();
        sel[p] = l; spos[l] = p; sel.pop_back(); spos[c] = -1;
        cost -= I.cost[c];
    }
    // Cover everything greedily, then drop redundant columns. With the default
    // weights this never raises the energy.
    void repair(Rng& g) {
        while (!unc.empty()) {
            int r = unc[g.below(int(unc.size()))], best = -1, ties = 0;
            double bs = -1e300;
            for (int k = I.rptr[r]; k < I.rptr[r + 1]; ++k) {
                int c = I.rcol[k];
                double s = double(mk[c]) - I.cost[c];
                if (s > bs) bs = s, best = c, ties = 1;
                else if (s == bs && g.below(++ties) == 0) best = c;
            }
            add(best);
        }
        prune(g);
    }
    void prune(Rng& g) {
        vector<int> o = sel;
        g.shuffle(o);
        std::stable_sort(o.begin(), o.end(),
                         [&](int a, int b) { return I.cost[a] > I.cost[b]; });
        for (int c : o) if (brk[c] == 0) remove(c);
    }
};

// Penalty annealing, geometric cooling T0 -> T1 over `secs`. Returns the best
// repaired cover found and its cost.
static std::pair<long long, vector<char>> anneal(Engine& E, double T0, double T1,
                                                 double secs, Rng& g) {
    const Instance& I = E.I;
    long long best = LLONG_MAX;
    vector<char> bx;
    auto capture = [&] {
        E.repair(g);
        if (E.cost < best) { best = E.cost; bx = E.state(); }
    };
    static constexpr int TAB = 4096;
    vector<double> ex(TAB);
    const double start = now_s();
    while (!g_stop) {
        double f = (now_s() - start) / secs;
        if (f >= 1) break;
        double T = T0 * std::pow(T1 / T0, f);
        int lim = std::min(TAB - 1, int(T * 30) + 1);
        for (int d = 0; d <= lim; ++d) ex[d] = std::exp(-d / T);
        for (int it = 0; it < 4096; ++it) {
            int c = g.below(I.nc);
            bool present = E.in(c);
            int d = present ? E.brk[c] - I.cost[c] : I.cost[c] - E.mk[c];
            if (d > 0 && (d > lim || g.real() >= ex[d])) continue;
            if (present) E.remove(c); else E.add(c);
            if (E.energy() < best) capture();
        }
    }
    capture();
    return {best, bx};
}

// ---------------------------------------------------------------- blowup patterns
// Vertices are split into p balanced parts; a triple is missing or not according
// only to the multiset of parts it meets. The best pattern for the given sizes is
// a small weighted hitting-set problem, solved by branch and bound.
struct Pattern {
    int n = 0, p = 0;
    vector<int> size;
    vector<std::array<int, 3>> type;
    vector<int> typeId;          // p^3 -> type
    vector<long long> cost;
    vector<vector<int>> rows;
    vector<char> cur, best;      // cur: 0 free, 1 chosen, 2 forbidden
    long long bestCost = 0, nodes = 0;
    bool exact = true;
    static constexpr long long NODE_LIMIT = 3000000;

    Pattern(int n_, int p_) : n(n_), p(p_) {
        for (int i = 0; i < p; ++i) size.push_back(n / p + (i < n % p));
        typeId.assign(size_t(p) * p * p, -1);
        for (int a = 0; a < p; ++a) for (int b = a; b < p; ++b) for (int c = b; c < p; ++c) {
            int q[3] = {a, b, c}, id = int(type.size());
            do typeId[(q[0] * p + q[1]) * p + q[2]] = id;
            while (std::next_permutation(q, q + 3));
            type.push_back({a, b, c});
            cost.push_back(ways({a, b, c}));
        }
        std::array<int, 5> m{};
        enumerate(0, 0, m);
        std::sort(rows.begin(), rows.end(),
                  [](const auto& a, const auto& b) { return a.size() < b.size(); });
        // Upper bound: everything inside {even parts} or inside {odd parts}.
        best.assign(type.size(), 0);
        for (size_t i = 0; i < type.size(); ++i) {
            auto t = type[i];
            if (t[0] % 2 == t[1] % 2 && t[1] % 2 == t[2] % 2) { best[i] = 1; bestCost += cost[i]; }
        }
        cur.assign(type.size(), 0);
        solve(0);
    }
    long long ways(const vector<int>& parts) const {
        long long r = 1;
        for (int i = 0; i < p; ++i)
            r *= binom(size[i], int(std::count(parts.begin(), parts.end(), i)));
        return r;
    }
    void enumerate(int k, int from, std::array<int, 5>& m) {
        if (k == 5) {
            if (ways(vector<int>(m.begin(), m.end())) == 0) return;
            vector<int> r;
            for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int l = j + 1; l < 5; ++l)
                r.push_back(typeId[(m[i] * p + m[j]) * p + m[l]]);
            std::sort(r.begin(), r.end());
            r.erase(std::unique(r.begin(), r.end()), r.end());
            rows.push_back(r);
            return;
        }
        for (int i = from; i < p; ++i) { m[k] = i; enumerate(k + 1, i, m); }
    }
    void solve(long long c) {
        if (c >= bestCost) return;
        if (++nodes > NODE_LIMIT) { exact = false; return; }
        // Bound: uncovered rows with pairwise disjoint free columns.
        uint64_t used = 0;
        long long lb = c;
        int pick = -1, pickFree = INT_MAX;
        for (size_t r = 0; r < rows.size(); ++r) {
            uint64_t mask = 0;
            long long mn = LLONG_MAX;
            int fr = 0;
            bool cov = false;
            for (int t : rows[r]) {
                if (cur[t] == 1) { cov = true; break; }
                if (cur[t] == 0) { ++fr; mask |= 1ULL << t; mn = std::min(mn, cost[t]); }
            }
            if (cov) continue;
            if (fr == 0) return;
            if (fr < pickFree) { pickFree = fr; pick = int(r); }
            if (!(mask & used)) { used |= mask; lb += mn; }
        }
        if (pick < 0) {
            bestCost = c;
            for (size_t i = 0; i < cur.size(); ++i) best[i] = cur[i] == 1;
            return;
        }
        if (lb >= bestCost) return;
        vector<int> br;
        for (int t : rows[pick]) if (cur[t] == 0) br.push_back(t);
        std::sort(br.begin(), br.end(), [&](int a, int b) { return cost[a] < cost[b]; });
        for (int t : br) {
            cur[t] = 1;
            solve(c + cost[t]);
            cur[t] = 2;
        }
        for (int t : br) cur[t] = 0;
    }
    vector<char> missing(const Geometry& G) const {
        vector<int> part;
        for (int i = 0; i < p; ++i) part.insert(part.end(), size[i], i);
        vector<char> x(G.nt, 0);
        for (int t = 0; t < G.nt; ++t) {
            auto [a, b, c] = G.tri[t];
            x[t] = best[typeId[(part[a] * p + part[b]) * p + part[c]]];
        }
        return x;
    }
};

// Collinear triples of a map V -> PG(2,3). Arcs there have at most 4 points and
// repeated points count as collinear, so every map gives a valid system.
static vector<char> plane_system(const Geometry& G, Rng& g) {
    vector<std::array<int, 3>> pts;
    for (int x = 0; x < 3; ++x) for (int y = 0; y < 3; ++y) for (int z = 0; z < 3; ++z) {
        int lead = x ? x : y ? y : z;
        if (lead == 1) pts.push_back({x, y, z});
    }
    if (g.below(2))  // affine plane AG(2,3)
        pts.erase(std::remove_if(pts.begin(), pts.end(),
                                 [](const auto& q) { return q[0] == 0; }), pts.end());
    g.shuffle(pts);
    vector<char> x(G.nt, 0);
    int P = int(pts.size());
    for (int t = 0; t < G.nt; ++t) {
        auto& a = pts[G.tri[t][0] % P];
        auto& b = pts[G.tri[t][1] % P];
        auto& c = pts[G.tri[t][2] % P];
        int det = a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) +
                  a[2] * (b[0] * c[1] - b[1] * c[0]);
        x[t] = det % 3 == 0;
    }
    return x;
}

// Averaging bound T(n) >= ceil(n T(n-1) / (n-3)), from T(5,5,3) = 1.
static long long lower_bound_missing(int n) {
    long long t = 1;
    for (int k = 6; k <= n; ++k) t = (t * k + k - 4) / (k - 3);
    return t;
}

// ---------------------------------------------------------------- solver
struct Solver {
    int n;
    double t0, deadline;
    Rng g;
    std::string out;
    Geometry G;
    Instance F;
    Engine E;
    vector<char> best;
    long long bestT = LLONG_MAX, lb;
    bool io_ok = true;

    Solver(int n_, double secs, uint64_t seed, std::string o)
        : n(n_), t0(now_s()), deadline(t0 + secs), g(seed), out(std::move(o)),
          G(n_), F(full_instance(G)), E(F), lb(lower_bound_missing(n_)) {}

    double left() const { return deadline - now_s(); }
    bool done() const { return g_stop || bestT <= lb || left() <= 0; }

    // Verify exactly, then save, any strict improvement.
    bool record(const vector<char>& x, const char* src) {
        long long t = std::count(x.begin(), x.end(), char(1));
        if (t >= bestT) return false;
        vector<std::array<int, 3>> edges;
        for (int i = 0; i < G.nt; ++i)
            if (!x[i]) edges.push_back({G.tri[i][0], G.tri[i][1], G.tri[i][2]});
        if (!verify_edges(n, edges)) {
            std::fprintf(stderr, "BUG: candidate from %s failed verification, discarded\n", src);
            return false;
        }
        best = x;
        bestT = t;
        io_ok = save(edges);
        std::fprintf(stderr, "[%8.2fs] m=%zu missing=%lld (%s)%s\n", now_s() - t0,
                     edges.size(), t, src, io_ok ? "" : "  ** SAVE FAILED **");
        return true;
    }
    bool save(const vector<std::array<int, 3>>& edges) const {
        std::string tmp = out + ".tmp";
        FILE* f = std::fopen(tmp.c_str(), "w");
        if (!f) { std::perror(tmp.c_str()); return false; }
        std::fprintf(f, "%d %zu\n", n, edges.size());
        for (auto& e : edges) std::fprintf(f, "%d %d %d\n", e[0], e[1], e[2]);
        bool ok = !std::ferror(f);
        ok = (std::fclose(f) == 0) && ok;
        if (ok && std::rename(tmp.c_str(), out.c_str()) != 0) ok = false;
        if (!ok) std::perror(out.c_str());
        return ok;
    }

    vector<char> perturbed(vector<char> x, double frac) {
        for (auto& v : x) if (v && g.real() < frac) v = 0;
        E.load(x);
        E.repair(g);
        return E.state();
    }

    // Fixed-target search: exactly t = best-1 triples, minimise weighted uncovered.
    void walk(const vector<char>& start, double secs) {
        const double end = std::min(deadline, now_s() + secs);
        E.load(start);
        vector<long long> stamp(F.nc, 0);
        int lastAdd = -1, lastRem = -1;
        auto dropMin = [&](long long step) {
            int b = -1;
            for (int c : E.sel) {
                if (c == lastAdd) continue;
                if (b < 0 || E.brk[c] < E.brk[b] ||
                    (E.brk[c] == E.brk[b] && stamp[c] < stamp[b])) b = c;
            }
            if (b < 0) b = E.sel[0];
            E.remove(b);
            stamp[b] = step;
            lastRem = b;
        };
        while (E.cost > bestT - 1) dropMin(0);
        while (E.cost < bestT - 1) {       // start was smaller than the target
            int c = g.below(F.nc);
            if (!E.in(c)) E.add(c);
        }
        for (long long step = 1; step < 4000000; ++step) {
            if ((step & 255) == 0 && (now_s() >= end || g_stop)) break;
            if (E.unc.empty()) {
                record(E.state(), "walk");
                if (done()) break;
                dropMin(step);             // target t decreases by one
                continue;
            }
            dropMin(step);
            int r = E.unc[g.below(int(E.unc.size()))], b = -1;
            for (int k = F.rptr[r]; k < F.rptr[r + 1]; ++k) {
                int c = F.rcol[k];
                if (c == lastRem) continue;
                if (b < 0 || E.mk[c] > E.mk[b] ||
                    (E.mk[c] == E.mk[b] && stamp[c] < stamp[b])) b = c;
            }
            E.add(b);
            stamp[b] = step;
            lastAdd = b;
            for (int u : E.unc) {
                ++E.w[u];
                ++E.uw;
                for (int k = F.rptr[u]; k < F.rptr[u + 1]; ++k) ++E.mk[F.rcol[k]];
            }
        }
    }

    // Quotient of the problem by a random group given by one or two generators.
    bool random_quotient(Instance& Q, vector<int>& orb) {
        int d = 2 + g.below(n - 1);
        int m = n / d;
        if (m > 1 && g.below(4) == 0) --m;
        vector<vector<int>> gens;
        vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        vector<int> id = p;
        for (int v = 0; v < m * d; ++v) p[v] = v / d * d + (v % d + 1) % d;
        gens.push_back(p);
        int extra = g.below(4);
        if (extra == 0 && d > 2) {         // multiplier on every cycle
            int a = 2 + g.below(d - 2);
            if (std::gcd(a, d) == 1) {
                p = id;
                for (int v = 0; v < m * d; ++v) p[v] = v / d * d + (v % d) * a % d;
                gens.push_back(p);
            }
        } else if (extra == 1 && m > 1) {  // rotate the cycles
            p = id;
            for (int v = 0; v < m * d; ++v) p[v] = (v + d) % (m * d);
            gens.push_back(p);
        }
        auto find = [](vector<int>& f, int x) {
            while (f[x] != x) x = f[x] = f[f[x]];
            return x;
        };
        vector<int> ft(G.nt), ff(G.nf);
        std::iota(ft.begin(), ft.end(), 0);
        std::iota(ff.begin(), ff.end(), 0);
        for (auto& q : gens) {
            for (int t = 0; t < G.nt; ++t) {
                auto [a, b, c] = G.tri[t];
                int x = find(ft, t), y = find(ft, G.triple(q[a], q[b], q[c]));
                ft[std::max(x, y)] = std::min(x, y);
            }
            for (int s = 0; s < G.nf; ++s) {
                auto& v = G.five[s];
                int x = find(ff, s);
                int y = find(ff, G.five_id({q[v[0]], q[v[1]], q[v[2]], q[v[3]], q[v[4]]}));
                ff[std::max(x, y)] = std::min(x, y);
            }
        }
        orb.assign(G.nt, -1);
        Q = Instance();
        for (int t = 0; t < G.nt; ++t) {
            int r = find(ft, t);
            if (r == t) { orb[t] = Q.nc++; Q.cost.push_back(0); }
            else orb[t] = orb[r];
            ++Q.cost[orb[t]];
        }
        if (Q.nc < 4) return false;
        Q.rptr.push_back(0);
        for (int s = 0; s < G.nf; ++s) {
            if (find(ff, s) != s) continue;
            int c[10];
            for (int i = 0; i < 10; ++i) c[i] = orb[G.five_tri[s][i]];
            std::sort(c, c + 10);
            Q.rcol.insert(Q.rcol.end(), c, std::unique(c, c + 10));
            Q.rptr.push_back(int(Q.rcol.size()));
            ++Q.nr;
        }
        Q.finish();
        return true;
    }

    void symmetric_round(double secs) {
        Instance Q;
        vector<int> orb;
        if (!random_quotient(Q, orb)) return;
        Engine S(Q);
        double c = *std::max_element(Q.cost.begin(), Q.cost.end());
        double slice = std::min({secs, left(), 0.02 + secs * 2.0 * Q.nc / G.nt});
        if (slice <= 0) return;
        auto [cost, xq] = anneal(S, 0.7 * c, 0.12 * c, slice, g);
        vector<char> x(G.nt);
        for (int t = 0; t < G.nt; ++t) x[t] = xq[orb[t]];
        record(x, "symmetric");
        if (cost <= bestT + 2 + bestT / 50 && !done()) {   // promising: break the symmetry
            E.load(x);
            record(anneal(E, 0.25, 0.12, std::min(left(), secs * 0.5), g).second, "polish");
        }
    }

    int run() {
        vector<vector<char>> pool;
        for (int p = 2; p <= 5 && p <= n; ++p) {
            if (p > 2 && done()) break;
            pool.push_back(Pattern(n, p).missing(G));
            record(pool.back(), p == 2 ? "Turan 2-part" : "blowup pattern");
            E.load(pool.back());
            E.prune(g);
            record(E.state(), "pruned blowup");
        }
        for (int i = 0; i < 20 && !done(); ++i) {
            E.load(plane_system(G, g));
            E.prune(g);
            pool.push_back(E.state());
            record(pool.back(), "PG(2,3) collinear");
        }
        long long rounds = 0;
        double slice = 0.25;
        while (!done()) {
            double s = std::min(slice, left());
            int k = g.below(10);
            if (k < 2) {
                symmetric_round(s);
            } else if (k < 3) {            // full anneal from scratch
                E.clear();
                record(anneal(E, 0.6, 0.12, s, g).second, "anneal");
            } else if (k < 5) {            // reheat the best or a structured start
                const auto& b = g.below(3) ? best : pool[g.below(int(pool.size()))];
                E.load(b);
                record(anneal(E, 0.2 + 0.2 * g.real(), 0.12, s, g).second, "reheat");
            } else {                       // fixed-target weighted walk
                const auto& b = g.below(3) ? best : pool[g.below(int(pool.size()))];
                walk(perturbed(b, 0.3 * g.real()), s);
            }
            ++rounds;
            slice = std::min(slice * 1.1, 20.0);
        }
        long long turan = binom(n / 2, 3) + binom(n - n / 2, 3);
        std::fprintf(stderr,
                     "done: n=%d m=%lld missing=%lld (2-part: %lld, averaging bound: >=%lld%s) "
                     "rounds=%lld time=%.2fs\n",
                     n, G.nt - bestT, bestT, turan, lb, bestT == lb ? ", OPTIMAL" : "",
                     rounds, now_s() - t0);
        if (!io_ok) return 1;
        std::printf("%d %lld\n", n, G.nt - bestT);
        return 0;
    }
};

// ---------------------------------------------------------------- baselines
static int baselines(int n) {
    Geometry G(n);
    auto check = [&](const vector<char>& miss) {
        vector<std::array<int, 3>> e;
        for (int t = 0; t < G.nt; ++t)
            if (!miss[t]) e.push_back({G.tri[t][0], G.tri[t][1], G.tri[t][2]});
        return verify_edges(n, e) ? "verified" : "INVALID";
    };
    std::printf("n=%d triples=%d five_subsets=%d\n", n, G.nt, G.nf);
    std::printf("turan_2part_complement: m=%lld missing=%lld\n",
                G.nt - binom(n / 2, 3) - binom(n - n / 2, 3),
                binom(n / 2, 3) + binom(n - n / 2, 3));
    for (int p = 2; p <= 5 && p <= n; ++p) {
        Pattern P(n, p);
        std::printf("best_balanced_%d-part_blowup: m=%lld missing=%lld (%s, %s)\n", p,
                    G.nt - P.bestCost, P.bestCost, check(P.missing(G)),
                    P.exact ? "optimal pattern" : "node limit hit, best pattern found");
    }
    vector<uint8_t> cnt(G.nf, 0);
    vector<char> miss(G.nt, 0);
    int m = 0;
    for (int t = 0; t < G.nt; ++t) {
        const int* f = &G.triple_to_fives[size_t(t) * G.deg];
        bool ok = std::none_of(f, f + G.deg, [&](int s) { return cnt[s] == 9; });
        if (!ok) { miss[t] = 1; continue; }
        for (int i = 0; i < G.deg; ++i) ++cnt[f[i]];
        ++m;
    }
    std::printf("lexicographic_greedy: m=%d missing=%d (%s)\n", m, G.nt - m, check(miss));
    std::printf("averaging_upper_bound: m<=%lld missing>=%lld\n",
                G.nt - lower_bound_missing(n), lower_bound_missing(n));
    return 0;
}

// ---------------------------------------------------------------- CLI
static int usage(const char* a) {
    std::fprintf(stderr,
                 "usage: %s <n> <seconds> <seed> <out_file>\n       %s --baselines <n>\n"
                 "       (%d <= n <= %d)\n", a, a, MIN_N, MAX_N);
    return 2;
}
static bool parse_n(const char* s, int& n) {
    char* e = nullptr;
    long v = std::strtol(s, &e, 10);
    if (e == s || *e || v < MIN_N || v > MAX_N) return false;
    n = int(v);
    return true;
}

int main(int argc, char** argv) {
    int n = 0;
    if (argc == 3 && !std::strcmp(argv[1], "--baselines"))
        return parse_n(argv[2], n) ? baselines(n) : usage(argv[0]);
    if (argc != 5 || !parse_n(argv[1], n)) return usage(argv[0]);
    char *e1 = nullptr, *e2 = nullptr;
    double secs = std::strtod(argv[2], &e1);
    uint64_t seed = std::strtoull(argv[3], &e2, 10);
    if (e1 == argv[2] || *e1 || !(secs > 0) || e2 == argv[3] || *e2) return usage(argv[0]);
    std::signal(SIGINT, on_signal);
    std::signal(SIGTERM, on_signal);
    Solver S(n, secs, seed, argv[4]);
    return S.run();
}
