// solve_714.cpp -- Erdos Problem #714 (r = 3), OEIS A400308:
// heuristic search for maximum-edge K_{3,3}-free simple graphs on n <= 64 vertices.
//
// Build:  c++ -std=c++17 -O3 -march=native -o solve_714 solve_714.cpp
// Usage:  ./solve_714 <n> <seconds> <seed> <out_file>
//         ./solve_714 --baselines <n>
//
// Output file: first line "n m", then m lines "u v" (0-indexed, u < v, lexicographic).
// Every graph written is a certified LOWER bound for ex(n; K_{3,3}) (full recheck before
// each save). Optimality is claimed only if m meets the counting upper bound.
//
// Tested (Apple clang 21, M5): matches all 20 published A400308 terms (n = 1..20) in 10 s
// per n for seeds 11 and 12. Single 30 s runs with seed 1 gave m = 141 (n=27), 176 (n=32),
// 257 (n=40), 512 (n=64). Those four are lower bounds, not proven optimal.
//
// ---- The edge-addition test ---------------------------------------------------------
// Suppose uv is a non-edge. A K_{3,3} that uses uv has parts A = {u,a1,a2} and
// B = {v,b1,b2}, so a1,a2 are in N(v)\{u}, b1,b2 are in N(u)\{v}, and every ai ~ bj.
// Hence adding uv creates a K_{3,3} iff
//     there are a1 < a2 in N(v)\{u} with |(N(u) & N(a1) & N(a2)) \ {v}| >= 2.     (*)
// The parts are automatically disjoint (ai ~ bj implies ai != bj; no loops). Exchanging
// u and v gives b1 < b2 in N(u)\{v} with |(N(v) & N(b1) & N(b2)) \ {u}| >= 2, which
// describes the SAME subgraphs from the other side. The two forms are equivalent, so
// testing ONE side is exact; we enumerate pairs on the endpoint of smaller degree.
// The number of K_{3,3} copies through uv is the sum over pairs {a1,a2} of C(c,2), where
// c is the cardinality in (*). That is the incremental delta used by the annealer.

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using Clock = std::chrono::steady_clock;

static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int lowbit(u64 x) { return __builtin_ctzll(x); }
static inline u64 bit(int i) { return u64(1) << i; }
static inline u64 fullMask(int n) { return n >= 64 ? ~u64(0) : bit(n) - 1; }

static double secondsSince(Clock::time_point t) {
    return std::chrono::duration<double>(Clock::now() - t).count();
}

// ------------------------------------------------------------------ RNG (xoshiro256**)
struct Rng {
    u64 s[4];
    explicit Rng(u64 seed) {
        for (u64& x : s) {  // splitmix64
            seed += 0x9E3779B97F4A7C15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            x = z ^ (z >> 31);
        }
    }
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        const u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
        s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int n) { return int(((next() >> 32) * u64(n)) >> 32); }
    double unit() { return double((next() >> 11) + 1) * 0x1.0p-53; }  // (0,1]
};

template <class T>
static void shuffleVec(std::vector<T>& v, Rng& rng) {
    for (int i = int(v.size()) - 1; i > 0; --i) std::swap(v[i], v[rng.below(i + 1)]);
}

// ------------------------------------------------------------------ graph
struct Graph {
    int n = 0, m = 0;
    std::array<u64, 64> a{};

    explicit Graph(int n_ = 0) : n(n_) {}
    bool has(int u, int v) const { return (a[u] >> v) & 1; }
    int deg(int u) const { return popc(a[u]); }
    void flip(int u, int v) {
        m += has(u, v) ? -1 : 1;
        a[u] ^= bit(v);
        a[v] ^= bit(u);
    }
};

// Copies of K_{3,3} that contain uv if uv is present (equivalently: that adding uv would
// create). Works whether or not uv is currently an edge. Stops once the count exceeds cap.
static inline int copiesThrough(const Graph& g, int u, int v, int cap = 1 << 30) {
    if (popc(g.a[u]) < popc(g.a[v])) std::swap(u, v);  // enumerate the smaller N(v)
    const u64 nu = g.a[u] & ~bit(v);
    u64 p[64];
    int k = 0, total = 0;
    for (u64 x = g.a[v] & ~bit(u); x; x &= x - 1) {
        const u64 c = nu & g.a[lowbit(x)];
        if ((c & (c - 1)) == 0) continue;  // needs at least two common neighbours
        for (int i = 0; i < k; ++i) {
            const int t = popc(c & p[i]);
            total += t * (t - 1) / 2;
        }
        if (total > cap) return total;
        p[k++] = c;
    }
    return total;
}

static inline bool canAdd(const Graph& g, int u, int v) { return copiesThrough(g, u, v, 0) == 0; }

// Full, independent O(n^3) verification: symmetry, no loops, range, edge count, and
// |N(u) & N(v) & N(w)| <= 2 for every triple. Shares no code with the incremental test.
static bool verifyK33Free(const Graph& g) {
    if (g.n < 1 || g.n > 64) return false;
    const u64 all = fullMask(g.n);
    int degSum = 0;
    for (int u = 0; u < g.n; ++u) {
        if ((g.a[u] & ~all) || g.has(u, u)) return false;
        for (int v = 0; v < g.n; ++v)
            if (g.has(u, v) != g.has(v, u)) return false;
        degSum += g.deg(u);
    }
    if (degSum != 2 * g.m) return false;
    for (int u = 0; u < g.n; ++u)
        for (int v = u + 1; v < g.n; ++v)
            for (int w = v + 1; w < g.n; ++w)
                if (popc(g.a[u] & g.a[v] & g.a[w]) > 2) return false;
    return true;
}

// Counting bound: sum_v C(d(v),3) <= 2*C(n,3); by convexity balanced degrees minimise it.
static int countingUpperBound(int n) {
    const long long rhs = 2LL * n * (n - 1) * (n - 2) / 6;
    auto c3 = [](long long d) { return d * (d - 1) * (d - 2) / 6; };
    int m = 0;
    for (const int top = n * (n - 1) / 2; m < top; ++m) {
        const long long d = 2LL * (m + 1) / n, r = 2LL * (m + 1) % n;
        if (r * c3(d + 1) + (n - r) * c3(d) > rhs) break;
    }
    return m;
}

static bool saveGraph(const Graph& g, const std::string& path) {
    const std::string tmp = path + ".tmp";
    {
        std::ofstream f(tmp);
        if (!f) return false;
        f << g.n << ' ' << g.m << '\n';
        for (int u = 0; u < g.n; ++u)
            for (int v = u + 1; v < g.n; ++v)
                if (g.has(u, v)) f << u << ' ' << v << '\n';
        f.flush();
        if (!f) return false;
    }
    return std::rename(tmp.c_str(), path.c_str()) == 0;
}

// ------------------------------------------------------------------ constructions
static std::vector<std::pair<int, int>> allPairs(int n) {
    std::vector<std::pair<int, int>> e;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) e.emplace_back(u, v);
    return e;
}

static void greedyAdd(Graph& g, const std::vector<std::pair<int, int>>& order) {
    for (auto [u, v] : order)
        if (!g.has(u, v) && canAdd(g, u, v)) g.flip(u, v);
}

// Exact optimum over circulants on Z_n by depth-first search over S in {1..floor(n/2)}.
// K_{3,3}-freeness is hereditary, so cutting a branch at the first violation loses
// nothing. Translations act transitively on the edges of each class {i, i+s}, so after
// adding class s it is enough to test the single edge (0,s) in the new graph.
struct CirculantSearch {
    int n, half;
    double limit;  // seconds; <= 0 means unlimited
    Clock::time_point t0 = Clock::now();
    bool complete = true;
    long long nodes = 0;
    Graph best;
    std::vector<int> bestS, cur;

    CirculantSearch(int n_, double limit_) : n(n_), half(n_ / 2), limit(limit_), best(n_) {}

    int classSize(int s) const { return 2 * s == n ? n / 2 : n; }
    Graph with(const Graph& g, int s) const {
        Graph h = g;
        for (int i = 0; i < n; ++i) {
            const int j = (i + s) % n;
            if (!h.has(i, j)) h.flip(i, j);
        }
        return h;
    }
    void dfs(const Graph& g, int s, int potential) {
        if (!complete) return;
        if ((++nodes & 1023) == 0 && limit > 0 && secondsSince(t0) > limit) {
            complete = false;
            return;
        }
        if (g.m > best.m) {
            best = g;
            bestS = cur;
        }
        if (s > half || g.m + potential <= best.m) return;
        const int rest = potential - classSize(s);
        const Graph h = with(g, s);
        if (canAdd(h, 0, s)) {  // no copy passes through (0,s) in h
            cur.push_back(s);
            dfs(h, s + 1, rest);
            cur.pop_back();
        }
        dfs(g, s + 1, rest);
    }
    void run() {
        int potential = 0;
        for (int s = 1; s <= half; ++s) potential += classSize(s);
        dfs(Graph(n), 1, potential);
    }
};

// Brown (1966): vertices F_3^3, x ~ y iff |x-y|^2 = alpha. Over F_3, alpha = 1 gives the
// sphere of size q^2 - q = 6 that contains no lines (K_{3,3}-free, 81 edges); alpha = 2
// gives size q^2 + q = 12 and does contain K_{3,3}.
static Graph brownGraph(int alpha) {
    Graph g(27);
    for (int x = 0; x < 27; ++x)
        for (int y = x + 1; y < 27; ++y) {
            const int d0 = x % 3 - y % 3, d1 = x / 3 % 3 - y / 3 % 3, d2 = x / 9 - y / 9;
            if ((d0 * d0 + d1 * d1 + d2 * d2) % 3 == alpha) g.flip(x, y);
        }
    return g;
}

// Exact densest induced k-subgraph of a VERTEX-TRANSITIVE graph (k < n): some optimal set
// avoids the last vertex, so at most C(n-1,k) subsets are enumerated, with pruning.
struct InducedSearch {
    const Graph& g;
    int k, maxDeg = 0, bestM = -1;
    u64 bestSet = 0;
    InducedSearch(const Graph& g_, int k_) : g(g_), k(k_) {
        for (int v = 0; v < g.n; ++v) maxDeg = std::max(maxDeg, g.deg(v));
        dfs(0, 0, 0, 0);
    }
    void dfs(int v, u64 set, int size, int m) {
        if (size == k) {
            if (m > bestM) { bestM = m; bestSet = set; }
            return;
        }
        if (g.n - 1 - v < k - size) return;
        int ub = m;  // the j-th vertex added gains at most min(maxDeg, j) edges
        for (int j = size; j < k; ++j) ub += std::min(maxDeg, j);
        if (ub <= bestM) return;
        dfs(v + 1, set | bit(v), size + 1, m + popc(g.a[v] & set));
        dfs(v + 1, set, size, m);
    }
};

static Graph inducedSubgraph(const Graph& g, u64 set) {
    std::vector<int> id;
    for (u64 x = set; x; x &= x - 1) id.push_back(lowbit(x));
    Graph h(int(id.size()));
    for (int i = 0; i < h.n; ++i)
        for (int j = i + 1; j < h.n; ++j)
            if (g.has(id[i], id[j])) h.flip(i, j);
    return h;
}

// Brown graph fitted to n vertices, without completion edges.
static Graph brownOn(int n) {
    const Graph b = brownGraph(1);
    if (n == 27) return b;
    if (n < 27) return inducedSubgraph(b, InducedSearch(b, n).bestSet);
    Graph g(n);
    for (int u = 0; u < 27; ++u) g.a[u] = b.a[u];
    g.m = b.m;
    return g;
}

// ------------------------------------------------------------------ local search
class Solver {
public:
    Solver(int n, double seconds, u64 seed, std::string out)
        : n_(n), limit_(seconds), rng_(seed), out_(std::move(out)), best_(n),
          pairs_(allPairs(n)), ub_(countingUpperBound(n)) {}

    bool run() {
        // Structured starts first: lexicographic greedy, Brown, best circulant found quickly.
        Graph g(n_);
        greedyAdd(g, pairs_);
        if (!offer(g)) return false;
        std::vector<Graph> seeds{g};
        g = brownOn(n_);
        seeds.push_back(randomCompletion(g));
        CirculantSearch cs(n_, std::max(0.01, std::min(2.0, 0.05 * limit_)));
        cs.run();
        seeds.push_back(randomCompletion(cs.best));
        for (const Graph& s : seeds)
            if (!offer(s)) return false;

        Graph elite = best_;  // may drift among equally good graphs
        long long sweeps = 2000;
        for (int round = 0; !done(); ++round) {
            if (round >= int(seeds.size()) && round % 2 == 0) {  // symmetric multi-start
                Graph sym(n_);
                for (int t = 0; t < 20 && !done(); ++t) {
                    const Graph h = annealSymmetric(300);
                    if (!offer(h)) return false;
                    if (h.m > sym.m) sym = h;
                }
                tabu(sym, 300 + 20 * n_);
                if (failed_) return false;
                if (sym.m >= elite.m) elite = sym;
                continue;
            }
            Graph cur(n_);
            double hot;
            const int kind = round < int(seeds.size()) ? 3 : rng_.below(4);
            if (kind == 3 && round < int(seeds.size())) {
                cur = seeds[round];
                hot = 0.30;
            } else if (kind <= 1) {  // fresh multi-start
                cur = randomCompletion(Graph(n_));
                hot = 0.60;
            } else {  // kicked elite
                cur = elite;
                kick(cur, 2 + rng_.below(std::max(2, elite.m / 6)));
                hot = 0.22 + 0.16 * rng_.unit();
            }
            anneal(cur, hot, 0.10, sweeps * (long long)pairs_.size());
            if (!offer(cur)) return false;
            tabu(cur, 300 + 20 * n_);
            if (failed_) return false;
            if (cur.m >= elite.m) elite = cur;
            if (round % 12 == 11) sweeps = std::min(sweeps * 2, 200000LL);
        }
        return !failed_;
    }

    const Graph& best() const { return best_; }
    int upperBound() const { return ub_; }

private:
    int n_;
    double limit_;
    Rng rng_;
    std::string out_;
    Graph best_;
    bool saved_ = false, failed_ = false;
    std::vector<std::pair<int, int>> pairs_;
    int ub_;
    Clock::time_point t0_ = Clock::now();

    bool done() const { return failed_ || best_.m >= ub_ || secondsSince(t0_) >= limit_; }

    // Record and save an improvement, always after the full independent check.
    bool offer(const Graph& g) {
        if (failed_) return false;
        if (saved_ && g.m <= best_.m) return true;
        if (!verifyK33Free(g)) {
            std::fprintf(stderr, "internal error: candidate with %d edges failed verification\n", g.m);
            failed_ = true;
            return false;
        }
        if (!saveGraph(g, out_)) {
            std::fprintf(stderr, "error: cannot write %s\n", out_.c_str());
            failed_ = true;
            return false;
        }
        best_ = g;
        saved_ = true;
        std::fprintf(stderr, "[%9.2fs] n=%d m=%d verified, saved\n", secondsSince(t0_), n_, g.m);
        return true;
    }

    Graph randomCompletion(Graph g) {
        std::vector<std::pair<int, int>> order = pairs_;
        shuffleVec(order, rng_);
        greedyAdd(g, order);
        return g;
    }

    // Delete one edge from a K_{3,3} at a time until none is left, then complete. Every
    // deletion destroys at least one copy, so the result has >= m - (#copies) edges.
    Graph repaired(Graph g) {
        while (true) {
            int bu = -1, bv = -1, bc = 0, ties = 0;
            for (auto [u, v] : pairs_) {
                if (!g.has(u, v)) continue;
                const int c = copiesThrough(g, u, v);
                if (c > bc) { bc = c; bu = u; bv = v; ties = 1; }
                else if (c && c == bc && rng_.below(++ties) == 0) { bu = u; bv = v; }
            }
            if (!bc) break;
            g.flip(bu, bv);
        }
        return randomCompletion(g);
    }

    // Annealing over ALL graphs with energy E = (#K_{3,3}) - m. By the remark above
    // min E = -ex(n; K_{3,3}) exactly, so the relaxation is tight. Toggling one edge
    // realises additions, deletions and (through states with one copy) free 1-1 swaps.
    void anneal(Graph& g, double hot, double cold, long long steps) {
        const int np = int(pairs_.size());
        if (np == 0) return;
        const long long block = 4096, blocks = std::max(1LL, steps / block);
        long long copies = 0;
        Graph top = g;
        for (long long b = 0; b < blocks; ++b) {
            if (done()) break;
            const double T = hot * std::pow(cold / hot, double(b) / double(blocks));
            for (int i = 0; i < block; ++i) {
                const auto [u, v] = pairs_[rng_.below(np)];
                const double slack = -T * std::log(rng_.unit());  // accept iff dE <= slack
                if (g.has(u, v)) {
                    const int c = copiesThrough(g, u, v);
                    if (1 - c > slack) continue;
                    copies -= c;
                } else {
                    const int cap = int(1.0 + slack);
                    const int c = copiesThrough(g, u, v, cap);
                    if (c > cap) continue;
                    copies += c;
                }
                g.flip(u, v);
                if (g.m - copies > top.m) {
                    top = copies ? repaired(g) : g;
                    if (top.m > best_.m && !offer(top)) return;
                }
            }
        }
        g = repaired(g);
        if (top.m > g.m) g = top;
    }

    // Annealing restricted to graphs invariant under a random permutation of order k (some
    // k-cycles, the other vertices in cycles of length dividing k). Many extremal graphs
    // are highly symmetric and form isolated optima that single-edge moves rarely reach.
    // A move toggles a whole edge orbit; the energy is the same as in anneal().
    Graph annealSymmetric(int sweeps) {
        const int k = 2 + rng_.below(std::max(1, n_ - 1));
        if (k > n_) return randomCompletion(Graph(n_));
        std::vector<int> perm(n_), divisors;
        for (int d = 1; d < k; ++d)
            if (k % d == 0) divisors.push_back(d);
        auto addCycle = [&](int from, int len) {
            for (int i = 0; i < len; ++i) perm[from + i] = from + (i + 1) % len;
        };
        int at = 0;
        for (int c = std::max(1, n_ / k - (rng_.below(4) == 0)); c > 0; --c, at += k) addCycle(at, k);
        while (at < n_) {
            const int d = divisors[rng_.below(int(divisors.size()))];
            if (at + d > n_) continue;  // d = 1 always fits
            addCycle(at, d);
            at += d;
        }
        std::vector<std::vector<std::pair<int, int>>> orbits;
        std::vector<char> seen(n_ * n_, 0);
        for (auto [u, v] : pairs_) {
            if (seen[u * n_ + v]) continue;
            orbits.emplace_back();
            int x = u, y = v;
            while (!seen[x * n_ + y]) {
                seen[x * n_ + y] = seen[y * n_ + x] = 1;
                orbits.back().push_back({x, y});
                x = perm[x];
                y = perm[y];
            }
        }
        Graph g(n_), top(n_);
        long long copies = 0;
        const int no = int(orbits.size());
        const long long steps = (long long)sweeps * no;
        for (long long i = 0; i < steps; ++i) {
            if ((i & 1023) == 0 && done()) break;
            const double T = k * 0.6 * std::pow(0.1 / 0.6, double(i) / double(steps));
            const auto& orb = orbits[rng_.below(no)];
            const double slack = -T * std::log(rng_.unit());
            const int size = int(orb.size());
            const bool present = g.has(orb[0].first, orb[0].second);
            long long delta = 0;
            int j = 0;
            for (; j < size; ++j) {
                const auto [u, v] = orb[j];
                if (present) {
                    delta -= copiesThrough(g, u, v);
                    g.flip(u, v);
                } else {
                    delta += copiesThrough(g, u, v);
                    g.flip(u, v);
                    if (double(delta - size) > slack) { ++j; break; }  // only grows: reject
                }
            }
            if (double(delta + (present ? size : -size)) > slack) {
                while (j > 0) { --j; g.flip(orb[j].first, orb[j].second); }
                continue;
            }
            copies += delta;
            if (copies == 0 && g.m > top.m) top = g;
        }
        g = repaired(g);
        top = randomCompletion(top);
        return top.m > g.m ? top : g;
    }

    // Edges lying in every K_{3,3} that adding uv would create (uv itself excluded).
    // g must be K_{3,3}-free. If adding uv creates no copy, freeEdge is set to true.
    int singleBlockers(const Graph& g, int u, int v, std::pair<int, int>* out, bool& freeEdge) const {
        int xs[64], k = 0, nb = 0;
        u64 p[64];
        freeEdge = true;
        for (u64 x = g.a[v]; x; x &= x - 1) {
            const int w = lowbit(x);
            const u64 c = g.a[u] & g.a[w];
            if ((c & (c - 1)) == 0) continue;
            for (int i = 0; i < k; ++i) {
                const u64 B0 = c & p[i];  // exactly two vertices if nontrivial
                if ((B0 & (B0 - 1)) == 0) continue;
                const u64 A = bit(u) | bit(w) | bit(xs[i]), B = B0 | bit(v);
                if (freeEdge) {
                    freeEdge = false;
                    for (u64 s = A; s; s &= s - 1)
                        for (u64 t = B; t; t &= t - 1) {
                            const int y = lowbit(s), z = lowbit(t);
                            if (y != u || z != v) out[nb++] = {std::min(y, z), std::max(y, z)};
                        }
                } else {
                    int keep = 0;
                    for (int j = 0; j < nb; ++j) {
                        const u64 y = bit(out[j].first), z = bit(out[j].second);
                        if (((A & y) && (B & z)) || ((A & z) && (B & y))) out[keep++] = out[j];
                    }
                    nb = keep;
                    if (nb == 0) return 0;
                }
            }
            xs[k] = w;
            p[k++] = c;
        }
        return nb;
    }

    // Kick: drop `count` edges, either at random, around one vertex, or preferentially at
    // high-degree vertices (degree balancing); then refill, low-degree endpoints first.
    void kick(Graph& g, int count) {
        const int mode = rng_.below(3), hub = rng_.below(n_);
        for (int t = 0; t < count && g.m > 0; ++t) {
            int u = hub;
            if (mode != 1 || !g.a[u]) {
                do u = rng_.below(n_); while (!g.a[u]);
                if (mode == 2)
                    for (int r = 0; r < 3; ++r) {
                        const int w = rng_.below(n_);
                        if (g.deg(w) > g.deg(u)) u = w;
                    }
            }
            u64 nb = g.a[u];
            for (int skip = rng_.below(popc(nb)); skip > 0; --skip) nb &= nb - 1;
            g.flip(u, lowbit(nb));
        }
        std::vector<std::pair<int, std::pair<int, int>>> order;
        for (auto [u, v] : pairs_)
            if (!g.has(u, v)) order.push_back({2 * (g.deg(u) + g.deg(v)) + rng_.below(5), {u, v}});
        std::sort(order.begin(), order.end());
        for (const auto& o : order)
            if (canAdd(g, o.second.first, o.second.second)) g.flip(o.second.first, o.second.second);
    }

    // Tabu search in the space of K_{3,3}-free graphs with full neighbourhood scans:
    // additions, 2-for-1 swaps (drop 1, add 2; improving), then degree-balanced 1-for-1
    // plateau swaps, and a kick when no admissible move exists or after stagnation.
    void tabu(Graph& g, int patience) {
        struct Swap { int f, u, v; };
        std::vector<int> until(n_ * n_, 0);
        std::vector<Swap> swaps;
        std::pair<int, int> bl[16];
        Graph top = g;
        int idle = 0, kicks = 0;
        for (int it = 1; !done(); ++it) {
            swaps.clear();
            int au = -1, av = -1, akey = 1 << 30, ties = 0;
            for (auto [u, v] : pairs_) {
                if (g.has(u, v)) continue;
                bool freeEdge;
                const int nb = singleBlockers(g, u, v, bl, freeEdge);
                if (freeEdge) {
                    const int key = g.deg(u) + g.deg(v);
                    if (key < akey) { akey = key; au = u; av = v; ties = 1; }
                    else if (key == akey && rng_.below(++ties) == 0) { au = u; av = v; }
                }
                for (int i = 0; i < nb; ++i) swaps.push_back({bl[i].first * n_ + bl[i].second, u, v});
            }
            bool moved = false;
            if (au >= 0) {
                g.flip(au, av);
                until[au * n_ + av] = it + 5 + rng_.below(8);
                moved = true;
            }
            if (!moved && !swaps.empty()) {
                std::sort(swaps.begin(), swaps.end(), [](const Swap& x, const Swap& y) { return x.f < y.f; });
                // 2-for-1: two additions unblocked by the same deletion and compatible.
                for (std::size_t i = 0; i < swaps.size() && !moved;) {
                    std::size_t j = i;
                    while (j < swaps.size() && swaps[j].f == swaps[i].f) ++j;
                    if (j - i >= 2) {
                        const int fu = swaps[i].f / n_, fv = swaps[i].f % n_;
                        g.flip(fu, fv);
                        for (std::size_t x = i; x < j && !moved; ++x) {
                            g.flip(swaps[x].u, swaps[x].v);
                            for (std::size_t y = x + 1; y < j; ++y)
                                if (canAdd(g, swaps[y].u, swaps[y].v)) {
                                    g.flip(swaps[y].u, swaps[y].v);
                                    until[swaps[i].f] = it + 10 + rng_.below(10);
                                    moved = true;
                                    break;
                                }
                            if (!moved) g.flip(swaps[x].u, swaps[x].v);
                        }
                        if (!moved) g.flip(fu, fv);
                    }
                    i = j;
                }
                if (!moved) {  // best admissible 1-for-1 swap by change in sum of deg^2
                    int bi = -1, bkey = 1 << 30, cnt = 0;
                    for (int i = 0; i < int(swaps.size()); ++i) {
                        const Swap& s = swaps[i];
                        if (until[s.f] > it || until[s.u * n_ + s.v] > it) continue;
                        const int key = g.deg(s.u) + g.deg(s.v) - g.deg(s.f / n_) - g.deg(s.f % n_) + rng_.below(4);
                        if (key < bkey) { bkey = key; bi = i; cnt = 1; }
                        else if (key == bkey && rng_.below(++cnt) == 0) bi = i;
                    }
                    if (bi >= 0) {
                        const Swap s = swaps[bi];
                        g.flip(s.f / n_, s.f % n_);
                        g.flip(s.u, s.v);
                        until[s.f] = it + 10 + rng_.below(10);
                        until[s.u * n_ + s.v] = it + 5 + rng_.below(8);
                        moved = true;
                    }
                }
            }
            if (g.m > top.m) {
                top = g;
                idle = 0;
                if (g.m > best_.m && !offer(g)) return;
            } else if (++idle >= patience || !moved) {
                if (++kicks > 3) break;
                g = top;
                kick(g, 2 + rng_.below(4 + n_ / 8));
                idle = 0;
            }
        }
        g = top;
    }
};

// ------------------------------------------------------------------ baselines
static bool report(const char* name, const Graph& g) {
    const bool ok = verifyK33Free(g);
    std::printf("%-46s m = %4d   K33-free: %s\n", name, g.m, ok ? "yes" : "NO");
    return ok;
}

static bool baselines(int n) {
    bool ok = true;
    std::printf("n = %d, counting upper bound = %d\n", n, countingUpperBound(n));

    Graph lex(n);
    greedyAdd(lex, allPairs(n));
    ok &= report("lexicographic greedy", lex);
    std::fflush(stdout);

    CirculantSearch cs(n, 0);
    cs.run();
    ok &= report("optimal circulant on Z_n (exhaustive)", cs.best);
    std::printf("    S = {");
    for (std::size_t i = 0; i < cs.bestS.size(); ++i) std::printf("%s%d", i ? "," : "", cs.bestS[i]);
    std::printf("}, %lld nodes, %.2fs\n", cs.nodes, secondsSince(cs.t0));

    const Graph b1 = brownGraph(1);
    ok &= report("Brown unit sphere on F_3^3 (n=27, alpha=1)", b1);
    std::printf("    (alpha=2 has m = %d and is %sK33-free)\n", brownGraph(2).m,
                verifyK33Free(brownGraph(2)) ? "" : "not ");

    const Graph base = brownOn(n);
    if (n < 27) ok &= report("Brown: best induced n-subgraph (exact)", base);
    if (n > 27) std::printf("Brown: extended by %d new vertices\n", n - 27);
    Rng rng(714);
    Graph top = base;
    for (int t = 0; t < 2000; ++t) {
        Graph g = base;
        std::vector<std::pair<int, int>> order = allPairs(n);
        shuffleVec(order, rng);
        greedyAdd(g, order);
        if (g.m > top.m) top = g;
    }
    ok &= report("Brown: best of 2000 greedy completions", top);
    return ok;
}

// ------------------------------------------------------------------ CLI
static int usage(const char* p) {
    std::fprintf(stderr, "usage: %s <n> <seconds> <seed> <out_file>\n       %s --baselines <n>\n"
                         "       (1 <= n <= 64)\n", p, p);
    return 2;
}

static bool parseN(const char* s, int& n) {
    char* e = nullptr;
    const long x = std::strtol(s, &e, 10);
    if (e == s || *e || x < 1 || x > 64) return false;
    n = int(x);
    return true;
}

int main(int argc, char** argv) {
    int n = 0;
    if (argc == 3 && std::string(argv[1]) == "--baselines") {
        if (!parseN(argv[2], n)) return usage(argv[0]);
        return baselines(n) ? 0 : 1;
    }
    if (argc != 5 || !parseN(argv[1], n)) return usage(argv[0]);
    char *e1 = nullptr, *e2 = nullptr;
    const double seconds = std::strtod(argv[2], &e1);
    const u64 seed = std::strtoull(argv[3], &e2, 10);
    if (e1 == argv[2] || *e1 || !(seconds > 0) || e2 == argv[3] || *e2) return usage(argv[0]);

    Solver solver(n, seconds, seed, argv[4]);
    if (!solver.run()) return 1;
    std::printf("n=%d m=%d upper_bound=%d%s file=%s\n", n, solver.best().m, solver.upperBound(),
                solver.best().m == solver.upperBound() ? " (optimal)" : "", argv[4]);
    return 0;
}
