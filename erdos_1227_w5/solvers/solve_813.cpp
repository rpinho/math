// solve_813.cpp - search for graphs related to Erdos problem #813.
//
// Finds an n-vertex simple graph G (n <= 64) with omega(G) <= k such that every
// 7-vertex subset of V(G) contains a triangle.
//
// Build: g++ -O3 -march=native -std=c++17 -pthread solve_813.cpp -o solve_813
// Usage: ./solve_813 <n> <k> <seconds> <threads> <out_file>
// Exit:  0 = verified graph written, 1 = time limit reached, 2 = usage or I/O error
//
// Energy: E(G) = wC * #K_{k+1}(G) + wT * #(triangle-free 7-subsets of G).
//
// Toggle identity for a pair {u,v}. Write S = {u,v} + T with |T| = 5.
//   uv absent : S is triangle-free iff T is triangle-free, T has no edge inside N(u)
//               and T has no edge inside N(v).
//   uv present: the same conditions, and also T misses N(u) & N(v), since a common
//               neighbour w in T would give the triangle uvw.
// So (count with uv absent) - (count with uv present) = D(u,v), the number of T that
// satisfy the "absent" conditions and meet N(u) & N(v). Subsets missing u or v do not
// change. Likewise #K_{k+1} changes by C(u,v), the number of (k-1)-cliques in
// N(u) & N(v). Neither C nor D depends on whether uv is currently an edge:
//   adding uv:   dE = +wC*C - wT*D
//   removing uv: dE = -wC*C + wT*D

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
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using i64 = std::int64_t;
using Clock = std::chrono::steady_clock;

#if defined(__GNUC__) || defined(__clang__)
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline int lowbit(u64 x) { return __builtin_ctzll(x); }  // requires x != 0
#else
static inline int popc(u64 x) {
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return int((x * 0x0101010101010101ULL) >> 56);
}
static inline int lowbit(u64 x) { return popc((x & (~x + 1)) - 1); }
#endif

static inline u64 bit(int i) { return u64(1) << i; }
static inline u64 full_mask(int n) { return n >= 64 ? ~u64(0) : bit(n) - 1; }

// ---------------------------------------------------------------- RNG (xoshiro256**)
struct Rng {
    u64 s[4];
    explicit Rng(u64 seed) {
        for (u64& x : s) {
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
    double uniform() { return double(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- Graph and counters
struct Graph {
    int n = 0;
    u64 adj[64] = {};
    explicit Graph(int n_ = 0) : n(n_) {}
    bool has(int u, int v) const { return (adj[u] >> v) & 1; }
    void toggle(int u, int v) { adj[u] ^= bit(v); adj[v] ^= bit(u); }
    void add(int u, int v) { adj[u] |= bit(v); adj[v] |= bit(u); }
    int edges() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += popc(adj[i]);
        return s / 2;
    }
};

// Number of r-cliques inside the vertex set P.
static i64 count_cliques(const u64* adj, u64 P, int r) {
    if (r == 0) return 1;
    if (r == 1) return popc(P);
    i64 total = 0;
    if (r == 2) {
        while (P) {
            const int x = lowbit(P);
            P &= P - 1;
            total += popc(P & adj[x]);
        }
        return total;
    }
    while (popc(P) >= r) {
        const int x = lowbit(P);
        P &= P - 1;
        const u64 Q = P & adj[x];
        if (popc(Q) >= r - 1) total += count_cliques(adj, Q, r - 1);
    }
    return total;
}

// Candidates left after adding x to the chosen set: drop every w that closes a triangle
// w-x-y with some chosen neighbour y of x.
static inline u64 restrict_by(const u64* adj, u64 P, u64 chosen, int x) {
    u64 around = 0;
    for (u64 Y = chosen & adj[x]; Y; Y &= Y - 1) around |= adj[lowbit(Y)];
    return P & ~(adj[x] & around);
}

// Number of R-subsets of P that extend `chosen` without creating a triangle.
// Invariant: no single vertex of P closes a triangle with two chosen vertices.
template <int R>
static i64 count_tf(const u64* adj, u64 P, u64 chosen) {
    if constexpr (R == 0) {
        return 1;
    } else if constexpr (R == 1) {
        return popc(P);
    } else {
        i64 total = 0;
        while (popc(P) >= R) {
            const int x = lowbit(P);
            P &= P - 1;
            total += count_tf<R - 1>(adj, restrict_by(adj, P, chosen, x), chosen | bit(x));
        }
        return total;
    }
}

static i64 clique_delta(const Graph& g, int k, int u, int v) {
    const u64 common = g.adj[u] & g.adj[v];
    return popc(common) < k - 1 ? 0 : count_cliques(g.adj, common, k - 1);
}

// D(u,v). T is split by its first vertex c in N(u) & N(v), so each T is counted once.
// Putting u and v in `chosen` enforces "no edge of T inside N(u) or N(v)". The pair uv
// itself is never tested, which is exactly the "uv absent" condition.
static i64 tf7_delta(const Graph& g, int u, int v) {
    const u64 chosen = bit(u) | bit(v);
    u64 pool = full_mask(g.n) & ~chosen;
    i64 total = 0;
    for (u64 C = g.adj[u] & g.adj[v]; C; C &= C - 1) {
        const int c = lowbit(C);
        pool &= ~bit(c);
        total += count_tf<4>(g.adj, restrict_by(g.adj, pool, chosen, c), chosen | bit(c));
    }
    return total;
}

static i64 total_cliques(const Graph& g, int k) {
    return k + 1 > g.n ? 0 : count_cliques(g.adj, full_mask(g.n), k + 1);
}
static i64 total_tf7(const Graph& g) { return count_tf<7>(g.adj, full_mask(g.n), 0); }

// ---------------------------------------------------------------- Sampling violations
// Random-order exhaustive searches that stop at the first hit (0 if there is none).
static inline int cyclic_pick(u64 P, int start) {
    const u64 hi = P & (~u64(0) << start);
    return lowbit(hi ? hi : P);
}

static u64 find_clique(const u64* adj, u64 P, int r, u64 chosen, Rng& rng) {
    if (r == 0) return chosen;
    const int start = rng.below(64);
    while (popc(P) >= r) {
        const int x = cyclic_pick(P, start);
        P &= ~bit(x);
        if (u64 s = find_clique(adj, P & adj[x], r - 1, chosen | bit(x), rng)) return s;
    }
    return 0;
}

static u64 find_tf(const u64* adj, u64 P, int r, u64 chosen, Rng& rng) {
    if (r == 0) return chosen;
    const int start = rng.below(64);
    while (popc(P) >= r) {
        const int x = cyclic_pick(P, start);
        P &= ~bit(x);
        if (u64 s = find_tf(adj, restrict_by(adj, P, chosen, x), r - 1, chosen | bit(x), rng))
            return s;
    }
    return 0;
}

// ---------------------------------------------------------------- Final verification
// Written separately from the counters above: plain adjacency matrix, no bitmasks.
struct Verifier {
    int n;
    std::vector<std::vector<char>> a;
    std::vector<int> st;

    explicit Verifier(const Graph& g) : n(g.n), a(g.n, std::vector<char>(g.n, 0)) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) a[i][j] = char((g.adj[i] >> j) & 1);
    }
    bool simple() const {
        for (int i = 0; i < n; ++i) {
            if (a[i][i]) return false;
            for (int j = 0; j < n; ++j)
                if (a[i][j] != a[j][i]) return false;
        }
        return true;
    }
    bool clique_from(int from, int size) {
        if (int(st.size()) == size) return true;
        for (int w = from; w < n; ++w) {
            bool ok = true;
            for (int x : st) if (!a[x][w]) { ok = false; break; }
            if (!ok) continue;
            st.push_back(w);
            const bool found = clique_from(w + 1, size);
            st.pop_back();
            if (found) return true;
        }
        return false;
    }
    bool tf_from(int from, int size) {
        if (int(st.size()) == size) return true;
        for (int w = from; w < n; ++w) {
            bool ok = true;
            for (std::size_t i = 0; ok && i < st.size(); ++i)
                if (a[st[i]][w])
                    for (std::size_t j = i + 1; j < st.size(); ++j)
                        if (a[st[j]][w] && a[st[i]][st[j]]) { ok = false; break; }
            if (!ok) continue;
            st.push_back(w);
            const bool found = tf_from(w + 1, size);
            st.pop_back();
            if (found) return true;
        }
        return false;
    }
    bool valid(int k) { return simple() && !clique_from(0, k + 1) && !tf_from(0, 7); }
};

// ---------------------------------------------------------------- Shared state
struct Shared {
    int n = 0, k = 0;
    std::string out;
    Clock::time_point start, deadline;
    std::atomic<bool> stop{false}, found{false}, io_error{false};
    std::atomic<i64> best{INT64_MAX};
    std::atomic<u64> proposals{0}, restarts{0};
    std::mutex mu;

    double elapsed() const {
        return std::chrono::duration<double>(Clock::now() - start).count();
    }
    bool expired() {
        if (stop.load(std::memory_order_relaxed)) return true;
        if (Clock::now() < deadline) return false;
        stop.store(true);
        return true;
    }
    void note_best(i64 violations, i64 cliques, i64 tf) {
        if (violations >= best.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lock(mu);
        if (violations >= best.load()) return;
        best.store(violations);
        std::cerr << "[" << elapsed() << "s] best: " << cliques << " cliques K_" << k + 1
                  << ", " << tf << " triangle-free 7-sets\n";
    }
    // Returns true if the search is over.
    bool submit(const Graph& g) {
        const bool ok = Verifier(g).valid(k);
        std::lock_guard<std::mutex> lock(mu);
        if (found.load()) return true;
        if (!ok) {
            std::cerr << "internal error: E == 0 but verification failed, graph discarded\n";
            return false;
        }
        std::ofstream f(out);
        f << n << ' ' << g.edges() << ' ' << k << '\n';
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (g.has(u, v)) f << u << ' ' << v << '\n';
        f.close();
        if (!f) {
            io_error.store(true);
            std::cerr << "error: could not write " << out << '\n';
        } else {
            found.store(true);
        }
        stop.store(true);
        return true;
    }
};

// ---------------------------------------------------------------- Initial graphs
static bool is_prime(int p) {
    if (p < 2) return false;
    for (int d = 2; d * d <= p; ++d)
        if (p % d == 0) return false;
    return true;
}

static void adjust_density(Graph& g, double density, Rng& rng) {
    const int pairs = g.n * (g.n - 1) / 2;
    const int target = int(std::lround(density * pairs));
    int m = g.edges();
    while (m != target) {
        const int u = rng.below(g.n), v = rng.below(g.n);
        if (u == v || g.has(u, v) != (m > target)) continue;
        g.toggle(u, v);
        m += m > target ? -1 : 1;
    }
}

static Graph random_circulant(int n, double density, Rng& rng) {
    Graph g(n);
    std::vector<int> d(n / 2);
    std::iota(d.begin(), d.end(), 1);
    for (int i = int(d.size()) - 1; i > 0; --i) std::swap(d[i], d[rng.below(i + 1)]);
    const int take = int(std::lround(density * double(d.size())));
    for (int i = 0; i < take; ++i)
        for (int v = 0; v < n; ++v) g.add(v, (v + d[i]) % n);
    return g;
}

// Induced subgraph of a generalized Paley graph: x ~ y iff x - y lies in one of
// `classes` chosen cosets of the e-th powers mod p (e = 2 is the Paley graph).
static bool paley_like(Graph& g, Rng& rng) {
    const int n = g.n, e = 2 + rng.below(3);
    std::vector<int> primes;
    for (int p = std::max(n, 5); p <= 2 * n + 40; ++p)
        if (p % (2 * e) == 1 && is_prime(p)) primes.push_back(p);
    if (primes.empty()) return false;
    const int p = primes[rng.below(std::min<int>(3, int(primes.size())))];

    std::vector<int> cls(p, -1);  // discrete logarithm mod e
    for (int r = 2; r < p; ++r) {
        std::fill(cls.begin(), cls.end(), -1);
        int x = 1, order = 0;
        do { cls[x] = order % e; x = x * r % p; ++order; } while (x != 1);
        if (order == p - 1) break;
    }
    const int classes = e == 2 ? 1 : e - 1, shift = rng.below(e);
    std::vector<int> vs(p);
    std::iota(vs.begin(), vs.end(), 0);
    if (rng.below(2))
        for (int i = p - 1; i > 0; --i) std::swap(vs[i], vs[rng.below(i + 1)]);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((cls[(vs[i] - vs[j] + p) % p] + shift) % e < classes) g.add(i, j);
    return true;
}

static Graph initial_graph(int n, int k, Rng& rng) {
    const double density = 0.60 + 0.15 * rng.uniform();
    Graph g(n);
    if (n < 2) return g;
    const int kind = rng.below(4);
    if (kind == 0 && paley_like(g, rng)) {
        const double d = g.edges() / (0.5 * n * (n - 1));
        if (d < 0.60 || d > 0.75) adjust_density(g, density, rng);
        return g;
    }
    if (kind == 1 && n >= 5) {  // best of several random circulants
        i64 best = INT64_MAX;
        for (int t = 0; t < 12; ++t) {
            const Graph c = random_circulant(n, 0.60 + 0.15 * rng.uniform(), rng);
            const i64 e = total_cliques(c, k) + total_tf7(c);
            if (e < best) { best = e; g = c; }
        }
        return g;
    }
    adjust_density(g, density, rng);
    return g;
}

// ---------------------------------------------------------------- Simulated annealing
class Annealer {
public:
    Annealer(Shared& sh, u64 seed) : sh_(sh), rng_(seed), n_(sh.n), k_(sh.k), g_(sh.n) {
        for (int u = 0; u < n_; ++u)
            for (int v = u + 1; v < n_; ++v) {
                id_[u][v] = id_[v][u] = int(pairs_.size());
                pairs_.push_back({u, v});
            }
        cache_.resize(pairs_.size());
    }

    void run() {
        for (u64 round = 0; !sh_.expired(); ++round) {
            load(initial_graph(n_, k_, rng_));
            sh_.restarts.fetch_add(1, std::memory_order_relaxed);
            if (solved()) return;
            if (pairs_.empty()) return;
            wC_ = 1 + rng_.below(3);
            wT_ = 1;
            // Anneals get longer as restarts accumulate, in a sawtooth pattern.
            const i64 steps = i64(pairs_.size()) * (400 << std::min<u64>(round % 6, 5));
            if (anneal(3.0, 0.15, steps)) return;
            Graph best = best_graph_;
            i64 best_e = best_e_;
            for (int fails = 0; fails < 4 && !sh_.expired();) {  // reheat from the best state
                load(best);
                if (anneal(0.6 + 0.9 * rng_.uniform(), 0.15, steps / 2)) return;
                if (best_e_ < best_e) fails = 0; else ++fails;
                if (best_e_ <= best_e) { best_e = best_e_; best = best_graph_; }
            }
        }
    }

private:
    struct Entry { u64 epoch = 0; i64 cliques = 0, tf = 0; };

    void load(const Graph& g) {
        g_ = g;
        nC_ = total_cliques(g_, k_);
        nT_ = total_tf7(g_);
        ++epoch_;
    }
    i64 energy() const { return wC_ * nC_ + wT_ * nT_; }
    bool solved() { return nC_ == 0 && nT_ == 0 && sh_.submit(g_); }

    // C(u,v) and D(u,v) stay valid until some other pair is toggled, so rejected
    // proposals become table lookups once the walk slows down.
    const Entry& deltas(int e) {
        Entry& c = cache_[e];
        if (c.epoch != epoch_) {
            const int u = pairs_[e].first, v = pairs_[e].second;
            c.cliques = clique_delta(g_, k_, u, v);
            c.tf = tf7_delta(g_, u, v);
            c.epoch = epoch_;
        }
        return c;
    }

    // Random pair inside a random violated structure. Such a toggle repairs that
    // structure whenever it removes a clique edge, or closes a triangle in a 7-set.
    int focused_pair() {
        const u64 all = full_mask(n_);
        const bool clique = nC_ > 0 && (nT_ == 0 || rng_.below(2));
        u64 S = clique ? find_clique(g_.adj, all, k_ + 1, 0, rng_)
                       : find_tf(g_.adj, all, 7, 0, rng_);
        int vs[64], m = 0;
        for (; S; S &= S - 1) vs[m++] = lowbit(S);
        if (m < 2) return rng_.below(int(pairs_.size()));
        for (int tries = 0;; ++tries) {
            const int i = rng_.below(m), j = rng_.below(m);
            if (i == j) continue;
            const int u = vs[i], v = vs[j];
            if (clique || tries >= 40 || (!g_.has(u, v) && deltas(id_[u][v]).tf > 0))
                return id_[u][v];
        }
    }

    // Returns true if the search is over.
    bool anneal(double t0, double t1, i64 steps) {
        const double cool = std::pow(t1 / t0, 256.0 / double(std::max<i64>(steps, 256)));
        double T = t0;
        best_e_ = energy();
        best_graph_ = g_;
        for (i64 it = 0; it < steps; ++it) {
            if ((it & 255) == 0) {
                if (it) T *= cool;
                sh_.proposals.fetch_add(256, std::memory_order_relaxed);
                if (sh_.expired()) return true;
            }
            const int e = (it % FOCUS) == 0 ? focused_pair() : rng_.below(int(pairs_.size()));
            const Entry c = deltas(e);
            const int u = pairs_[e].first, v = pairs_[e].second;
            const i64 sign = g_.has(u, v) ? -1 : 1;
            const i64 dE = sign * (wC_ * c.cliques - wT_ * c.tf);
            if (dE > 0 && rng_.uniform() >= std::exp(-double(dE) / T)) continue;

            g_.toggle(u, v);
            nC_ += sign * c.cliques;
            nT_ -= sign * c.tf;
            ++epoch_;
            cache_[e].epoch = epoch_;  // C(u,v) and D(u,v) do not depend on uv itself
            const i64 E = energy();
            if (E < best_e_) {
                best_e_ = E;
                best_graph_ = g_;
                sh_.note_best(nC_ + nT_, nC_, nT_);
                if (E == 0 && solved()) return true;
            }
        }
        return false;
    }

    static constexpr i64 FOCUS = 32;  // one proposal in FOCUS targets a violation
    Shared& sh_;
    Rng rng_;
    int n_, k_;
    Graph g_, best_graph_;
    i64 nC_ = 0, nT_ = 0, wC_ = 1, wT_ = 1, best_e_ = 0;
    u64 epoch_ = 1;
    int id_[64][64] = {};
    std::vector<std::pair<int, int>> pairs_;
    std::vector<Entry> cache_;
};

// ---------------------------------------------------------------- Main
static bool parse_double(const char* s, double& x) {
    char* end = nullptr;
    x = std::strtod(s, &end);
    return end != s && *end == '\0' && std::isfinite(x);
}
static bool parse_int(const char* s, int lo, int hi, int& x) {
    char* end = nullptr;
    const long v = std::strtol(s, &end, 10);
    if (end == s || *end != '\0' || v < lo || v > hi) return false;
    x = int(v);
    return true;
}

int main(int argc, char** argv) {
    int n = 0, k = 0, threads = 0;
    double seconds = 0;
    if (argc != 6 || !parse_int(argv[1], 1, 64, n) || !parse_int(argv[2], 1, 64, k) ||
        !parse_double(argv[3], seconds) || seconds <= 0 || seconds > 1e8 ||
        !parse_int(argv[4], 1, 1024, threads)) {
        std::cerr << "usage: " << (argc ? argv[0] : "solve_813")
                  << " <n 1..64> <k 1..64> <seconds> <threads> <out_file>\n";
        return 2;
    }

    Shared sh;
    sh.n = n;
    sh.k = k;
    sh.out = argv[5];
    sh.start = Clock::now();
    sh.deadline = sh.start + std::chrono::duration_cast<Clock::duration>(
                                 std::chrono::duration<double>(seconds));

    std::random_device rd;
    const u64 seed = (u64(rd()) << 32) ^ u64(rd()) ^ u64(sh.start.time_since_epoch().count());
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t)
        pool.emplace_back([&sh, seed, t] {
            Annealer(sh, seed + 0xD1342543DE82EF95ULL * u64(t + 1)).run();
        });
    for (std::thread& t : pool) t.join();

    std::cerr << "time " << sh.elapsed() << "s, restarts " << sh.restarts.load()
              << ", proposals " << sh.proposals.load() << '\n';
    if (sh.io_error.load()) return 2;
    if (sh.found.load()) {
        std::cout << "FOUND n=" << n << " k=" << k << " -> " << sh.out << '\n';
        return 0;
    }
    std::cout << "NOT FOUND n=" << n << " k=" << k << " (fewest violations " << sh.best.load()
              << ")\n";
    return 1;
}
