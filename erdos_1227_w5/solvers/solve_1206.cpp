// solve_1206.cpp - large Sidon subsets of {1^3,...,N^3} (Erdos #1206).
// Build: c++ -O3 -std=c++17 -march=native -pthread solve_1206.cpp -o solve_1206
// Usage: ./solve_1206 <N> <seconds> <threads> <out_file>
//
// 1. Enumerate every collision a^3+b^3 = c^3+d^3 with a windowed parallel sort.
// 2. Each collision is a hyperedge that A may not fully contain, so the removed
//    set is a minimum hitting set. Lossless reductions shrink the hypergraph.
// 3. Split into components. Each gets greedy starts, 1-for-2 and 2-for-3 swaps,
//    a short local search and a node-limited exact branch and bound.
// 4. Remaining time: simulated annealing and edge-weighted tabu search on the
//    components that are not yet proven optimal.
// 5. The result is re-verified from scratch, independently of the hypergraph.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <memory>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static Clock::time_point g_start, g_deadline;
static double elapsed() { return std::chrono::duration<double>(Clock::now() - g_start).count(); }
static bool timeUp() { return Clock::now() >= g_deadline; }

struct Rng {
    u64 s[2];
    explicit Rng(u64 seed) {
        for (auto& x : s) {
            seed += 0x9E3779B97F4A7C15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            x = z ^ (z >> 31);
        }
    }
    u64 next() {
        u64 a = s[0], b = s[1];
        s[0] = b;
        a ^= a << 23;
        s[1] = a ^ b ^ (a >> 17) ^ (b >> 26);
        return s[1] + b;
    }
    int below(int n) { return (int)(((next() >> 32) * (u64)n) >> 32); }
    double real() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Edge {
    int v[4];
    int sz;
    bool operator<(const Edge& o) const {
        if (sz != o.sz) return sz < o.sz;
        return std::lexicographical_compare(v, v + sz, o.v, o.v + sz);
    }
    bool operator==(const Edge& o) const { return sz == o.sz && std::equal(v, v + sz, o.v); }
};

static inline u64 cube(u64 x) { return x * x * x; }

// Smallest b >= 0 with b^3 >= x.
static u64 ceilCbrt(u64 x) {
    u64 r = (u64)std::cbrt((double)x);
    while (r > 0 && (__int128)r * r * r >= (__int128)x) --r;
    while ((__int128)r * r * r < (__int128)x) ++r;
    return r;
}

// ---------------------------------------------------------------- collisions
static std::vector<Edge> findCollisions(int N, int threads) {
    struct Pair { u64 sum; uint32_t a, b; };
    const u64 maxSum = 2 * cube(N);
    const u64 pairs = (u64)N * (N + 1) / 2;
    const u64 windows = pairs / 1000000 + 1;
    const u64 width = maxSum / windows + 1;
    std::atomic<u64> nextWindow{0};
    std::vector<std::vector<Edge>> found(threads);
    auto work = [&](int id) {
        std::vector<Pair> buf;
        for (u64 w; (w = nextWindow.fetch_add(1)) < windows;) {
            const u64 lo = w * width, hi = std::min(maxSum + 1, lo + width);  // [lo, hi)
            buf.clear();
            for (u64 a = 1; a <= (u64)N; ++a) {
                const u64 ca = cube(a);
                if (2 * ca >= hi) break;
                if (ca + cube(N) < lo) continue;
                u64 b = a;
                if (lo > ca) b = std::max(b, ceilCbrt(lo - ca));
                for (; b <= (u64)N; ++b) {
                    const u64 s = ca + cube(b);
                    if (s >= hi) break;
                    buf.push_back({s, (uint32_t)a, (uint32_t)b});
                }
            }
            std::sort(buf.begin(), buf.end(), [](const Pair& x, const Pair& y) { return x.sum < y.sum; });
            for (size_t i = 0, j; i < buf.size(); i = j) {
                for (j = i + 1; j < buf.size() && buf[j].sum == buf[i].sum;) ++j;
                for (size_t p = i; p < j; ++p)
                    for (size_t q = p + 1; q < j; ++q) {
                        Edge e{{(int)buf[p].a, (int)buf[p].b, (int)buf[q].a, (int)buf[q].b}, 0};
                        std::sort(e.v, e.v + 4);
                        e.sz = (int)(std::unique(e.v, e.v + 4) - e.v);
                        found[id].push_back(e);
                    }
            }
        }
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(work, t);
    for (auto& t : pool) t.join();
    std::vector<Edge> all;
    for (auto& f : found) all.insert(all.end(), f.begin(), f.end());
    std::sort(all.begin(), all.end());
    all.erase(std::unique(all.begin(), all.end()), all.end());
    return all;
}

// ---------------------------------------------------------------- reductions
// Lossless for maximum |A|:
//  - an edge that contains another edge is redundant;
//  - if every edge of v also contains u, some optimum keeps v: drop v from edges;
//  - an edge reduced to one vertex forces that vertex out of A.
static void reduceHypergraph(int N, std::vector<Edge>& E, std::vector<char>& forcedOut) {
    std::vector<std::vector<int>> adj(N + 1);
    std::vector<char> alive(E.size(), 1);
    for (size_t e = 0; e < E.size(); ++e)
        for (int i = 0; i < E[e].sz; ++i) adj[E[e].v[i]].push_back((int)e);
    auto has = [&](int e, int v) {
        for (int i = 0; i < E[e].sz; ++i)
            if (E[e].v[i] == v) return true;
        return false;
    };
    auto unlink = [&](int v, int e) {
        auto& a = adj[v];
        auto it = std::find(a.begin(), a.end(), e);
        *it = a.back();
        a.pop_back();
    };
    auto killEdge = [&](int e) {
        alive[e] = 0;
        for (int i = 0; i < E[e].sz; ++i) unlink(E[e].v[i], e);
    };
    for (bool changed = true; changed;) {
        changed = false;
        for (int e = 0; e < (int)E.size(); ++e) {
            if (!alive[e]) continue;
            if (E[e].sz == 1) {
                const int v = E[e].v[0];
                forcedOut[v] = 1;
                const std::vector<int> es = adj[v];
                for (int f : es) killEdge(f);
                changed = true;
                continue;
            }
            bool redundant = false;
            for (int i = 0; i < E[e].sz && !redundant; ++i)
                for (int f : adj[E[e].v[i]]) {
                    if (f == e || E[f].sz > E[e].sz) continue;
                    bool subset = true;
                    for (int k = 0; k < E[f].sz && subset; ++k) subset = has(e, E[f].v[k]);
                    if (subset) { redundant = true; break; }
                }
            if (redundant) { killEdge(e); changed = true; }
        }
        for (int v = 1; v <= N; ++v) {
            if (adj[v].empty()) continue;
            const Edge first = E[adj[v][0]];
            bool dominated = false;
            for (int i = 0; i < first.sz && !dominated; ++i) {
                const int u = first.v[i];
                if (u == v || adj[u].size() < adj[v].size()) continue;
                dominated = std::all_of(adj[v].begin(), adj[v].end(), [&](int e) { return has(e, u); });
            }
            if (!dominated) continue;
            for (int e : adj[v]) {
                int* end = std::remove(E[e].v, E[e].v + E[e].sz, v);
                E[e].sz = (int)(end - E[e].v);
            }
            adj[v].clear();
            changed = true;
        }
    }
    std::vector<Edge> kept;
    for (size_t e = 0; e < E.size(); ++e)
        if (alive[e]) kept.push_back(E[e]);
    E.swap(kept);
}

// ---------------------------------------------------------------- components
struct Comp {
    int n = 0, m = 0;
    std::vector<int> label;       // local vertex -> integer in 1..N
    std::vector<Edge> E;          // local vertex ids
    std::vector<int> start, inc;  // CSR incidence
    std::mutex mu;
    std::vector<char> best;       // best[v] = 1 iff v in A
    int bestSize = -1;
    int upper = 0;
    std::atomic<bool> proven{false};

    int deg(int v) const { return start[v + 1] - start[v]; }
    void finalize() {
        n = (int)label.size();
        m = (int)E.size();
        start.assign(n + 1, 0);
        for (auto& e : E)
            for (int i = 0; i < e.sz; ++i) ++start[e.v[i] + 1];
        for (int v = 0; v < n; ++v) start[v + 1] += start[v];
        inc.resize(start[n]);
        std::vector<int> p(start.begin(), start.end() - 1);
        for (int e = 0; e < m; ++e)
            for (int i = 0; i < E[e].sz; ++i) inc[p[E[e].v[i]]++] = e;
        upper = n;
    }
    // Equal-size solutions replace the incumbent to keep restarts diverse.
    void publish(const std::vector<char>& a, int size) {
        std::lock_guard<std::mutex> g(mu);
        if (size >= bestSize) {
            bestSize = size;
            best = a;
            if (bestSize >= upper) proven = true;
        }
    }
    int snapshot(std::vector<char>& a) {
        std::lock_guard<std::mutex> g(mu);
        a = best;
        return bestSize;
    }
};

static std::vector<std::unique_ptr<Comp>> splitComponents(int N, const std::vector<Edge>& E) {
    std::vector<int> par(N + 1);
    std::iota(par.begin(), par.end(), 0);
    auto find = [&](int x) {
        while (par[x] != x) x = par[x] = par[par[x]];
        return x;
    };
    std::vector<char> used(N + 1, 0);
    for (auto& e : E)
        for (int i = 0; i < e.sz; ++i) {
            used[e.v[i]] = 1;
            par[find(e.v[i])] = find(e.v[0]);
        }
    std::vector<int> id(N + 1, -1), local(N + 1, -1);
    std::vector<std::unique_ptr<Comp>> comps;
    for (int v = 1; v <= N; ++v) {
        if (!used[v]) continue;
        const int r = find(v);
        if (id[r] < 0) {
            id[r] = (int)comps.size();
            comps.push_back(std::make_unique<Comp>());
        }
        Comp& c = *comps[id[r]];
        local[v] = (int)c.label.size();
        c.label.push_back(v);
    }
    for (Edge e : E) {
        Comp& c = *comps[id[find(e.v[0])]];
        for (int i = 0; i < e.sz; ++i) e.v[i] = local[e.v[i]];
        c.E.push_back(e);
    }
    for (auto& c : comps) c->finalize();
    std::sort(comps.begin(), comps.end(), [](const auto& x, const auto& y) { return x->n < y->n; });
    return comps;
}

// ---------------------------------------------------------------- search state
struct IndexSet {
    std::vector<int> items, pos;
    void init(int n) { items.clear(); pos.assign(n, -1); }
    bool has(int x) const { return pos[x] >= 0; }
    int size() const { return (int)items.size(); }
    bool empty() const { return items.empty(); }
    void add(int x) { pos[x] = (int)items.size(); items.push_back(x); }
    void del(int x) {
        const int p = pos[x], y = items.back();
        items[p] = y;
        pos[y] = p;
        items.pop_back();
        pos[x] = -1;
    }
};

// miss[e] = vertices of e outside A (active count = size - miss); missXor[e] is
// their XOR, which identifies the missing vertex in O(1) when miss[e] == 1.
// conf[v] = total weight of edges through v whose other vertices are all in A.
struct State {
    const Comp& c;
    std::vector<char> in;
    std::vector<int> miss, missXor, w, conf;
    IndexSet violated, freeV, out;  // miss==0 edges; addable vertices; V \ A
    int size = 0;

    explicit State(const Comp& comp) : c(comp) { clear(); }

    void clear() {
        in.assign(c.n, 0);
        miss.resize(c.m);
        missXor.assign(c.m, 0);
        w.assign(c.m, 1);
        conf.assign(c.n, 0);
        violated.init(c.m);
        freeV.init(c.n);
        out.init(c.n);
        size = 0;
        for (int e = 0; e < c.m; ++e) {
            miss[e] = c.E[e].sz;
            for (int i = 0; i < c.E[e].sz; ++i) missXor[e] ^= c.E[e].v[i];
            if (miss[e] == 1) conf[missXor[e]] += 1;
        }
        for (int v = 0; v < c.n; ++v) {
            out.add(v);
            if (conf[v] == 0) freeV.add(v);
        }
    }
    void load(const std::vector<char>& a) {
        clear();
        for (int v = 0; v < c.n; ++v)
            if (a[v]) add(v);
    }
    inline void bump(int u, int d) {
        conf[u] += d;
        if (in[u]) return;
        const bool f = conf[u] == 0;
        if (f != freeV.has(u)) { if (f) freeV.add(u); else freeV.del(u); }
    }
    void add(int v) {
        if (freeV.has(v)) freeV.del(v);
        in[v] = 1;
        out.del(v);
        ++size;
        for (int k = c.start[v]; k < c.start[v + 1]; ++k) {
            const int e = c.inc[k];
            missXor[e] ^= v;
            if (--miss[e] == 0) {
                violated.add(e);
                const Edge& ed = c.E[e];
                for (int i = 0; i < ed.sz; ++i)
                    if (ed.v[i] != v) bump(ed.v[i], w[e]);
            } else if (miss[e] == 1) {
                bump(missXor[e], w[e]);
            }
        }
    }
    void remove(int v) {
        for (int k = c.start[v]; k < c.start[v + 1]; ++k) {
            const int e = c.inc[k];
            if (miss[e] == 0) {
                violated.del(e);
                const Edge& ed = c.E[e];
                for (int i = 0; i < ed.sz; ++i)
                    if (ed.v[i] != v) bump(ed.v[i], -w[e]);
            } else if (miss[e] == 1) {
                bump(missXor[e], -w[e]);
            }
            ++miss[e];
            missXor[e] ^= v;
        }
        in[v] = 0;
        out.add(v);
        --size;
        if (conf[v] == 0) freeV.add(v);
    }
    void fill(Rng& r) {
        while (!freeV.empty()) add(freeV.items[r.below(freeV.size())]);
    }
};

// mode 0: low degree first; 1: high degree first; 2: random; 3: noisy degree.
static void greedy(State& s, int mode, Rng& r) {
    s.clear();
    std::vector<std::pair<double, int>> ord(s.c.n);
    for (int v = 0; v < s.c.n; ++v) {
        const double d = s.c.deg(v), x = r.real();
        const double key = mode == 0 ? d + 0.5 * x : mode == 1 ? -d + 0.5 * x : mode == 2 ? x : d * (0.5 + x);
        ord[v] = {key, v};
    }
    std::sort(ord.begin(), ord.end());
    for (auto& p : ord)
        if (s.freeV.has(p.second)) s.add(p.second);
}

// Add `need` more vertices drawn from the current free set, or restore and fail.
static bool extendBy(State& s, int need) {
    if (s.freeV.size() < need) return false;
    if (need == 1) { s.add(s.freeV.items[0]); return true; }
    const std::vector<int> cand = s.freeV.items;
    for (int x : cand) {
        s.add(x);
        if (extendBy(s, need - 1)) return true;
        s.remove(x);
    }
    return false;
}

static bool swap12(State& s, Rng& r) {
    const int off = r.below(s.c.n);
    for (int i = 0; i < s.c.n; ++i) {
        const int v = (i + off) % s.c.n;
        if (!s.in[v]) continue;
        s.remove(v);
        if (extendBy(s, 2)) return true;
        s.add(v);
    }
    return false;
}

static bool swap23(State& s, Rng& r) {
    const Comp& c = s.c;
    const int off = r.below(c.n);
    std::vector<int> cand;
    for (int i = 0; i < c.n; ++i) {
        const int v = (i + off) % c.n;
        if (!s.in[v]) continue;
        if ((i & 15) == 0 && timeUp()) return false;
        s.remove(v);
        // Partners u: still blocking some outside vertex that shares an edge with v.
        cand.clear();
        for (int k = c.start[v]; k < c.start[v + 1]; ++k) {
            const Edge& e = c.E[c.inc[k]];
            for (int a = 0; a < e.sz; ++a) {
                const int z = e.v[a];
                if (z == v || s.in[z] || s.conf[z] == 0) continue;
                for (int q = c.start[z]; q < c.start[z + 1]; ++q) {
                    const int f = c.inc[q];
                    if (s.miss[f] != 1) continue;
                    for (int b = 0; b < c.E[f].sz; ++b)
                        if (c.E[f].v[b] != z) cand.push_back(c.E[f].v[b]);
                }
            }
        }
        std::sort(cand.begin(), cand.end());
        cand.erase(std::unique(cand.begin(), cand.end()), cand.end());
        for (int u : cand) {
            s.remove(u);
            if (extendBy(s, 3)) return true;
            s.add(u);
        }
        s.add(v);
    }
    return false;
}

static void polish(State& s, Rng& r, bool deep) {
    s.fill(r);
    while (!timeUp()) {
        if (swap12(s, r) || (deep && swap23(s, r))) s.fill(r);
        else break;
    }
}

// Feasible-space annealing: insert v, evict one vertex per broken edge, refill.
static void anneal(State& s, Comp& c, long long steps, double t0, double t1, Rng& r) {
    std::vector<char> best = s.in;
    int bestSize = s.size;
    const double ratio = std::pow(t1 / t0, 1.0 / 256);
    const long long block = std::max(1LL, steps / 256);
    double T = t0;
    for (long long it = 1; it <= steps && !s.out.empty(); ++it) {
        if (it % block == 0) T *= ratio;
        if ((it & 255) == 0 && (c.proven || timeUp())) break;
        const int v = s.out.items[r.below(s.out.size())];
        const int k = s.conf[v];
        if (k > 1 && r.real() >= std::exp(-(k - 1) / T)) continue;
        s.add(v);
        while (!s.violated.empty()) {
            const Edge& e = c.E[s.violated.items[0]];
            int pick = -1, ties = 0;
            for (int i = 0; i < e.sz; ++i) {
                const int u = e.v[i];
                if (u == v) continue;
                if (pick < 0 || s.conf[u] > s.conf[pick]) { pick = u; ties = 1; }
                else if (s.conf[u] == s.conf[pick] && r.below(++ties) == 0) pick = u;
            }
            s.remove(pick);
        }
        s.fill(r);
        if (s.size > bestSize) { bestSize = s.size; best = s.in; }
    }
    s.load(best);
}

// Fixed-size infeasible search with edge weights and tabu: hold |A| one above
// the best known, repair violated edges, and raise the weight of stubborn ones.
static void weightedTabu(State& s, Comp& c, long long steps, Rng& r) {
    std::vector<char> best = s.in;
    int bestSize = s.size;
    std::vector<long long> stamp(c.n, 0);
    std::vector<char> ready(c.n, 1);  // configuration checking
    long long totalW = c.m;
    const long long maxW = 60LL * c.m + 1000;
    auto touch = [&](int v) {
        for (int k = c.start[v]; k < c.start[v + 1]; ++k) {
            const Edge& e = c.E[c.inc[k]];
            for (int i = 0; i < e.sz; ++i) ready[e.v[i]] = 1;
        }
    };
    auto cheapest = [&](int banned) {  // outside vertex with the least added conflict
        const int n = s.out.size();
        const int tries = std::min(n, 60);
        int pick = -1;
        for (int i = 0; i < tries; ++i) {
            const int v = s.out.items[n <= 60 ? i : r.below(n)];
            if (v == banned) continue;
            if (pick < 0 || s.conf[v] < s.conf[pick] ||
                (s.conf[v] == s.conf[pick] && stamp[v] < stamp[pick])) pick = v;
        }
        return pick;
    };
    int last = -1;
    for (long long it = 1; it <= steps; ++it) {
        if ((it & 255) == 0 && (c.proven || timeUp())) break;
        while (s.violated.empty()) {
            s.fill(r);
            if (s.size > bestSize) {
                bestSize = s.size;
                best = s.in;
                c.publish(best, bestSize);
            }
            if (s.out.empty() || c.proven) goto done;
            const int v = cheapest(-1);
            s.add(v);
            touch(v);
        }
        {
            const Edge& e = c.E[s.violated.items[r.below(s.violated.size())]];
            int pick = -1;
            for (int pass = 0; pass < 2 && pick < 0; ++pass)
                for (int i = 0; i < e.sz; ++i) {
                    const int u = e.v[i];
                    if (pass == 0 && (!ready[u] || u == last)) continue;
                    if (pick < 0 || s.conf[u] > s.conf[pick] ||
                        (s.conf[u] == s.conf[pick] && stamp[u] < stamp[pick])) pick = u;
                }
            s.remove(pick);
            stamp[pick] = it;
            touch(pick);
            const int v = cheapest(pick);
            if (v < 0) { s.add(pick); break; }
            s.add(v);
            stamp[v] = it;
            touch(v);
            ready[v] = 0;
            last = v;
        }
        for (int e : s.violated.items) {
            ++s.w[e];
            ++totalW;
            for (int i = 0; i < c.E[e].sz; ++i) ++s.conf[c.E[e].v[i]];
        }
        if (totalW > maxW) {  // forget old weights
            totalW = 0;
            std::fill(s.conf.begin(), s.conf.end(), 0);
            for (int e = 0; e < c.m; ++e) {
                s.w[e] = std::max(1, s.w[e] * 3 / 10);
                totalW += s.w[e];
                if (s.miss[e] == 0)
                    for (int i = 0; i < c.E[e].sz; ++i) s.conf[c.E[e].v[i]] += s.w[e];
                else if (s.miss[e] == 1)
                    s.conf[s.missXor[e]] += s.w[e];
            }
        }
    }
done:
    s.load(best);
}

// ---------------------------------------------------------------- exact search
struct Exact {
    Comp& c;
    long long nodes = 0, limit;
    bool aborted = false;
    int bestH;
    std::vector<char> st;       // 0 undecided, 1 removed from A, 2 kept in A
    std::vector<int> hit, und;  // per edge: removed vertices, undecided vertices
    std::vector<int> deg;
    std::vector<double> slack;
    int h = 0;

    Exact(Comp& comp, int bestSize, long long lim)
        : c(comp), limit(lim), bestH(comp.n - bestSize), st(comp.n, 0), hit(comp.m, 0),
          und(comp.m), deg(comp.n), slack(comp.n) {
        for (int e = 0; e < c.m; ++e) und[e] = c.E[e].sz;
    }
    // Feasible dual packing of the uncovered edges: a valid lower bound on the
    // removals still needed. Also returns the branching edge (fewest choices).
    int bound(int& branch) {
        std::fill(deg.begin(), deg.end(), 0);
        branch = -1;
        for (int e = 0; e < c.m; ++e) {
            if (hit[e]) continue;
            if (und[e] == 0) { branch = e; return c.n + 1; }
            for (int i = 0; i < c.E[e].sz; ++i)
                if (!st[c.E[e].v[i]]) ++deg[c.E[e].v[i]];
        }
        std::fill(slack.begin(), slack.end(), 1.0);
        double sum = 0;
        int bestDeg = -1;
        for (int e = 0; e < c.m; ++e) {
            if (hit[e]) continue;
            int mx = 0, tot = 0;
            for (int i = 0; i < c.E[e].sz; ++i) {
                const int v = c.E[e].v[i];
                if (!st[v]) { mx = std::max(mx, deg[v]); tot += deg[v]; }
            }
            const double y = 1.0 / mx;
            sum += y;
            for (int i = 0; i < c.E[e].sz; ++i)
                if (!st[c.E[e].v[i]]) slack[c.E[e].v[i]] -= y;
            if (branch < 0 || und[e] < und[branch] || (und[e] == und[branch] && tot > bestDeg)) {
                branch = e;
                bestDeg = tot;
            }
        }
        for (int e = 0; e < c.m; ++e) {
            if (hit[e]) continue;
            double y = 1.0;
            for (int i = 0; i < c.E[e].sz; ++i)
                if (!st[c.E[e].v[i]]) y = std::min(y, slack[c.E[e].v[i]]);
            if (y <= 0) continue;
            sum += y;
            for (int i = 0; i < c.E[e].sz; ++i)
                if (!st[c.E[e].v[i]]) slack[c.E[e].v[i]] -= y;
        }
        return (int)std::ceil(sum - 1e-6);
    }
    void set(int v, int s, int sign) {
        st[v] = sign > 0 ? (char)s : 0;
        if (s == 1) h += sign;
        for (int k = c.start[v]; k < c.start[v + 1]; ++k) {
            und[c.inc[k]] -= sign;
            if (s == 1) hit[c.inc[k]] += sign;
        }
    }
    void rec() {
        if (aborted) return;
        if (++nodes > limit || ((nodes & 255) == 0 && timeUp())) { aborted = true; return; }
        int branch;
        const int lb = bound(branch);
        if (branch < 0) {
            if (h < bestH) {
                bestH = h;
                std::vector<char> a(c.n);
                for (int v = 0; v < c.n; ++v) a[v] = st[v] != 1;
                c.publish(a, c.n - h);
            }
            return;
        }
        if (h + lb >= bestH) return;
        int vs[4], k = 0;
        for (int i = 0; i < c.E[branch].sz; ++i)
            if (!st[c.E[branch].v[i]]) vs[k++] = c.E[branch].v[i];
        std::sort(vs, vs + k, [&](int a, int b) { return deg[a] != deg[b] ? deg[a] > deg[b] : a < b; });
        int done = 0;
        for (; done < k && !aborted; ++done) {
            set(vs[done], 1, +1);
            rec();
            set(vs[done], 1, -1);
            set(vs[done], 2, +1);
        }
        while (done > 0) set(vs[--done], 2, -1);
    }
    bool run() {
        rec();
        return !aborted;
    }
};

// ---------------------------------------------------------------- workers
static void initialSolve(Comp& c, Rng& r) {
    State s(c);
    for (int mode = 0; mode < 4; ++mode) {
        greedy(s, mode, r);
        if (mode == 0) c.publish(s.in, s.size);  // always leave a valid solution behind
        polish(s, r, c.n <= 400);
        c.publish(s.in, s.size);
    }
    {
        Exact root(c, 0, 1);
        int branch;
        const int ub = c.n - root.bound(branch);
        std::lock_guard<std::mutex> g(c.mu);
        c.upper = std::min(c.upper, ub);
        if (c.bestSize >= c.upper) c.proven = true;
    }
    if (c.proven || timeUp()) return;
    std::vector<char> a;
    c.snapshot(a);
    s.load(a);
    weightedTabu(s, c, 2000 + 100LL * c.n, r);
    if (c.proven || timeUp()) return;
    const int size = c.snapshot(a);
    Exact ex(c, size, 20000000LL / (c.m + 20) + 1000);
    if (ex.run()) {
        std::lock_guard<std::mutex> g(c.mu);
        c.upper = c.bestSize;
        c.proven = true;
    }
}

static void improve(Comp& c, int strategy, long long exactLimit, Rng& r) {
    State s(c);
    std::vector<char> a;
    const long long steps = 200000 + 200LL * c.n;
    if (strategy == 3) {
        const int size = c.snapshot(a);
        Exact ex(c, size, exactLimit);
        if (ex.run()) {
            std::lock_guard<std::mutex> g(c.mu);
            c.upper = c.bestSize;
            c.proven = true;
        }
        return;
    }
    if (r.below(2)) {
        c.snapshot(a);
        s.load(a);
    } else {
        greedy(s, r.below(4), r);
        polish(s, r, false);
    }
    if (strategy == 0) {
        anneal(s, c, steps, 0.25 + 0.35 * r.real(), 0.08, r);
    } else if (strategy == 1) {
        weightedTabu(s, c, steps, r);
    } else {
        anneal(s, c, steps / 2, 0.4, 0.1, r);
        weightedTabu(s, c, steps / 2, r);
    }
    polish(s, r, c.n <= 3000);
    c.publish(s.in, s.size);
}

// ---------------------------------------------------------------- output
// Independent of the hypergraph: sort all pair sums, require strict increase.
static bool verify(const std::vector<int>& A, int N) {
    for (size_t i = 0; i < A.size(); ++i)
        if (A[i] < 1 || A[i] > N || (i && A[i] <= A[i - 1])) return false;
    std::vector<u64> sums;
    sums.reserve(A.size() * (A.size() + 1) / 2);
    for (size_t i = 0; i < A.size(); ++i)
        for (size_t j = i; j < A.size(); ++j) sums.push_back(cube(A[i]) + cube(A[j]));
    std::sort(sums.begin(), sums.end());
    for (size_t i = 1; i < sums.size(); ++i)
        if (sums[i] <= sums[i - 1]) return false;
    return true;
}

static bool save(const std::string& path, int N, const std::vector<int>& A) {
    const std::string tmp = path + ".tmp";
    FILE* f = std::fopen(tmp.c_str(), "w");
    if (!f) return false;
    bool ok = std::fprintf(f, "%d %zu\n", N, A.size()) > 0;
    for (int a : A) ok = std::fprintf(f, "%d\n", a) > 0 && ok;
    ok = std::fclose(f) == 0 && ok;
    return ok && std::rename(tmp.c_str(), path.c_str()) == 0;
}

static int run(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <N> <seconds> <threads> <out_file>\n", argv[0]);
        return 1;
    }
    const long long Nin = std::atoll(argv[1]);
    const double seconds = std::atof(argv[2]);
    const int threads = std::max(1, std::min(1024, std::atoi(argv[3])));
    const std::string outFile = argv[4];
    if (Nin < 1 || Nin > 2000000 || !(seconds > 0) || seconds > 1e8) {
        std::fprintf(stderr, "error: need 1 <= N <= 2000000 (sums fit in uint64_t) and 0 < seconds <= 1e8\n");
        return 1;
    }
    const int N = (int)Nin;
    g_start = Clock::now();
    g_deadline = g_start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));

    std::vector<Edge> E = findCollisions(N, threads);
    const size_t rawEdges = E.size();
    std::vector<char> touched(N + 1, 0), forcedOut(N + 1, 0);
    for (auto& e : E)
        for (int i = 0; i < e.sz; ++i) touched[e.v[i]] = 1;
    const int active = (int)std::count(touched.begin(), touched.end(), 1);
    std::printf("N=%d collisions=%zu active=%d forced_in=%d (%.2fs)\n", N, rawEdges, active, N - active, elapsed());

    reduceHypergraph(N, E, forcedOut);
    auto comps = splitComponents(N, E);
    int kernelN = 0;
    for (auto& c : comps) kernelN += c->n;
    const int base = N - kernelN - (int)std::count(forcedOut.begin(), forcedOut.end(), 1);
    std::printf("kernel: vertices=%d edges=%zu components=%zu largest=%d (%.2fs)\n", kernelN, E.size(),
                comps.size(), comps.empty() ? 0 : comps.back()->n, elapsed());
    std::fflush(stdout);

    std::atomic<int> nextComp{(int)comps.size() - 1}, ready{0}, running{threads};
    auto worker = [&](int id) {
        Rng r(0x1206ULL * 1000003ULL + 7919ULL * (u64)id);
        for (int i; (i = nextComp.fetch_sub(1)) >= 0;) {  // largest first
            initialSolve(*comps[i], r);
            ++ready;
        }
        long long exactLimit = 200000;
        for (int round = id; !timeUp(); ++round) {
            long long total = 0;
            for (auto& c : comps)
                if (!c->proven) total += c->n;
            if (total == 0) break;
            long long x = (long long)(r.real() * (double)total);
            Comp* pick = nullptr;
            for (auto& c : comps) {
                if (c->proven) continue;
                pick = c.get();
                if ((x -= c->n) < 0) break;
            }
            // A component still in its first pass has no incumbent to start from.
            bool usable = false;
            if (pick) {
                std::lock_guard<std::mutex> g(pick->mu);
                usable = pick->bestSize >= 0;
            }
            if (!usable) {
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
                continue;
            }
            const int strategy = round % 8 == 7 ? 3 : round % 3;
            improve(*pick, strategy, exactLimit, r);
            if (strategy == 3) exactLimit = std::min(exactLimit * 2, 1LL << 40);
        }
        --running;
    };
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);

    auto collect = [&]() {
        std::vector<char> in(N + 1, 1), a;
        for (int v = 1; v <= N; ++v)
            if (forcedOut[v]) in[v] = 0;
        for (auto& c : comps) {
            const int size = c->snapshot(a);
            for (int v = 0; v < c->n; ++v) in[c->label[v]] = size >= 0 && a[v];
        }
        std::vector<int> A;
        for (int v = 1; v <= N; ++v)
            if (in[v]) A.push_back(v);
        return A;
    };

    int shown = -1, saved = -1;
    double lastSave = elapsed();
    while (running > 0) {
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
        if (ready < (int)comps.size()) continue;
        int k = base, ub = base;
        for (auto& c : comps) {
            std::lock_guard<std::mutex> g(c->mu);
            k += c->bestSize;
            ub += c->upper;
        }
        if (k > shown) {
            shown = k;
            std::printf("[%8.2fs] K=%d upper_bound=%d\n", elapsed(), k, ub);
            std::fflush(stdout);
        }
        if (k > saved && elapsed() - lastSave > 30) {  // verified checkpoint
            const std::vector<int> A = collect();
            if (verify(A, N) && save(outFile, N, A)) saved = (int)A.size();
            lastSave = elapsed();
        }
    }
    for (auto& t : pool) t.join();

    // Components the deadline skipped entirely still get one greedy pass.
    Rng r(1);
    for (auto& c : comps)
        if (c->bestSize < 0) {
            State s(*c);
            greedy(s, 0, r);
            c->publish(s.in, s.size);
        }

    const std::vector<int> A = collect();
    if (!verify(A, N)) {
        std::fprintf(stderr, "error: verification FAILED, final result not written\n");
        return 2;
    }
    if (!save(outFile, N, A)) {
        std::fprintf(stderr, "error: cannot write %s\n", outFile.c_str());
        return 3;
    }
    int ub = base;
    bool optimal = true;
    for (auto& c : comps) {
        ub += c->upper;
        optimal = optimal && c->proven;
    }
    std::printf("VERIFIED N=%d K=%zu upper_bound=%d %s (%.2fs) -> %s\n", N, A.size(), ub,
                optimal ? "OPTIMAL" : "best-found", elapsed(), outFile.c_str());
    return 0;
}

int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception& ex) {
        std::fprintf(stderr, "error: %s\n", ex.what());
        return 4;
    }
}
