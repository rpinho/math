// Erdos #614 (k=3): maximise edges of a graph with no K_{2,3}, no butterfly, no C_5.
// g++ -O3 -march=native -std=c++17 solve_614.cpp -o solve_614
// ./solve_614 <n> <seconds> <seed> <out_file> [general|bipartite]
#include <algorithm>
#include <chrono>
#include <cmath>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

typedef uint64_t u64;
#define POP(x) __builtin_popcountll(x)
#define CTZ(x) __builtin_ctzll(x)
#define FOR_BITS(v, mask) for (u64 v##_m = (mask); v##_m && ((v = CTZ(v##_m)), true); v##_m &= v##_m - 1)

static inline u64 bit(int i) { return 1ULL << i; }
static inline u64 full_mask(int n) { return n >= 64 ? ~0ULL : (1ULL << n) - 1; }

// ---------------------------------------------------------------- independent exact checker
// Works straight from the definitions and shares no logic with the incremental code.
static bool is_valid_graph(int n, const u64* adj) {
    if (n < 0 || n > 64) return false;
    auto E = [&](int a, int b) { return ((adj[a] >> b) & 1ULL) != 0; };
    for (int u = 0; u < n; u++) {
        if (E(u, u) || (adj[u] & ~full_mask(n))) return false;
        for (int v = 0; v < n; v++)
            if (E(u, v) != E(v, u)) return false;
    }
    // K_{2,3}
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) {
            int c = 0;
            for (int w = 0; w < n; w++) c += (E(u, w) && E(v, w));
            if (c > 2) return false;
        }
    std::vector<std::vector<int>> nb(n);
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
            if (E(u, v)) nb[u].push_back(v);
    // butterfly: two disjoint edges inside a neighbourhood
    for (int v = 0; v < n; v++) {
        std::vector<std::pair<int, int>> in;
        for (size_t i = 0; i < nb[v].size(); i++)
            for (size_t j = i + 1; j < nb[v].size(); j++)
                if (E(nb[v][i], nb[v][j])) in.push_back({nb[v][i], nb[v][j]});
        for (size_t i = 0; i < in.size(); i++)
            for (size_t j = i + 1; j < in.size(); j++)
                if (in[i].first != in[j].first && in[i].first != in[j].second &&
                    in[i].second != in[j].first && in[i].second != in[j].second)
                    return false;
    }
    // C_5: v0-a-b-c-d-v0, all distinct
    for (int v0 = 0; v0 < n; v0++)
        for (int a : nb[v0])
            for (int b : nb[a]) {
                if (b == v0) continue;
                for (int c : nb[b]) {
                    if (c == v0 || c == a) continue;
                    for (int d : nb[c])
                        if (d != v0 && d != a && d != b && E(d, v0)) return false;
                }
            }
    return true;
}

// ---------------------------------------------------------------- rng
struct Rng {
    u64 s[2];
    explicit Rng(u64 seed) {
        for (int i = 0; i < 2; i++) {
            seed += 0x9E3779B97F4A7C15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            s[i] = z ^ (z >> 31);
        }
        if (!s[0] && !s[1]) s[0] = 1;
    }
    inline u64 next() {
        u64 a = s[0], b = s[1], r = a + b;
        s[0] = b;
        a ^= a << 23;
        s[1] = a ^ b ^ (a >> 18) ^ (b >> 5);
        return r;
    }
    inline int below(int n) { return (int)(((next() >> 32) * (u64)n) >> 32); }
    inline double real() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

typedef std::pair<uint8_t, uint8_t> Edge;

static volatile std::sig_atomic_t g_stop = 0;
static void on_signal(int) { g_stop = 1; }

// ---------------------------------------------------------------- solver
struct Solver {
    int n;
    Rng rng;
    bool bip_only;
    u64 all;
    u64 adj[64];
    u64 allowed[64];  // vertices u may ever be joined to in the current phase
    u64 side;         // bipartition, meaningful when restricted
    bool restricted;
    std::vector<Edge> el;
    int pos[64][64];

    u64 best_adj[64];
    int best_m = -1;

    std::vector<Edge> removed, added, cand;
    std::vector<std::pair<uint32_t, Edge>> keyed;

    std::chrono::steady_clock::time_point t0;
    double limit;
    u64 moves = 0;

    Solver(int n_, double lim, u64 seed, bool bip)
        : n(n_), rng(seed), bip_only(bip), all(full_mask(n_)), side(0), restricted(false), limit(lim) {
        t0 = std::chrono::steady_clock::now();
        std::memset(best_adj, 0, sizeof best_adj);
        clear_graph();
        set_general();
    }

    double elapsed() const {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    }
    bool out_of_time() const { return g_stop || elapsed() >= limit; }

    void clear_graph() {
        std::memset(adj, 0, sizeof adj);
        std::memset(pos, -1, sizeof pos);
        el.clear();
    }
    void set_general() {
        restricted = false;
        for (int u = 0; u < 64; u++) allowed[u] = u < n ? all & ~bit(u) : 0;
    }
    void set_sides(u64 s) {
        side = s & all;
        restricted = true;
        for (int u = 0; u < 64; u++) allowed[u] = u < n ? (((side >> u) & 1) ? all & ~side : side) : 0;
    }

    inline void ins(int u, int v) {
        if (u > v) std::swap(u, v);
        adj[u] |= bit(v);
        adj[v] |= bit(u);
        pos[u][v] = (int)el.size();
        el.push_back(Edge((uint8_t)u, (uint8_t)v));
    }
    inline void del(int u, int v) {
        if (u > v) std::swap(u, v);
        adj[u] &= ~bit(v);
        adj[v] &= ~bit(u);
        int p = pos[u][v];
        Edge last = el.back();
        el[p] = last;
        pos[last.first][last.second] = p;
        el.pop_back();
        pos[u][v] = -1;
    }

    // Is there an edge of H[S]?
    inline bool has_edge_in(u64 S) const {
        int x;
        FOR_BITS(x, S) if (adj[x] & S) return true;
        return false;
    }

    // Exact: H valid and uv a non-edge  =>  returns whether H+uv is valid.
    bool can_add_edge(int u, int v) const {
        const u64 Nu = adj[u], Nv = adj[v];
        int w, a, c;
        // (a) K_{2,3}: pairs (u,w), w in N(v), gain the common neighbour v; symmetrically for v.
        FOR_BITS(w, Nv) if (POP(Nu & adj[w]) >= 2) return false;
        FOR_BITS(w, Nu) if (POP(Nv & adj[w]) >= 2) return false;
        // (b) butterfly: every new triangle is uvw with w a common neighbour.
        const u64 C = Nu & Nv;
        FOR_BITS(w, C) {
            if (has_edge_in(Nu & ~bit(w))) return false;                  // centre u
            if (has_edge_in(Nv & ~bit(w))) return false;                  // centre v
            if (has_edge_in(adj[w] & ~bit(u) & ~bit(v))) return false;    // centre w
        }
        // (c) C_5: path u-a-b-c-v.
        const u64 ex = ~(bit(u) | bit(v));
        FOR_BITS(a, Nu) {
            const u64 A = adj[a] & ex;
            FOR_BITS(c, Nv & ~bit(a)) if (A & adj[c]) return false;
        }
        return true;
    }

    // vertices having >= 2 common neighbours with w
    inline u64 codeg2(int w) const {
        u64 one = 0, two = 0;
        int x;
        FOR_BITS(x, adj[w]) {
            two |= one & adj[x];
            one |= adj[x];
        }
        return two & ~bit(w);
    }

    // Bit-parallel: all v in dom such that uv closes neither a K_{2,3} nor a C_5.
    // Butterflies are left to can_add_edge.
    u64 candidates(int u, u64 dom) const {
        u64 open = dom & ~adj[u] & ~bit(u);
        if (!open) return 0;
        const u64 Nu = adj[u];
        u64 one = 0, two = 0;
        int w, b, c;
        FOR_BITS(w, Nu) {
            two |= one & adj[w];
            one |= adj[w];
        }
        FOR_BITS(w, two & ~bit(u)) open &= ~adj[w];
        if (!open) return 0;
        FOR_BITS(b, one & ~bit(u)) {
            const u64 A = Nu & adj[b];
            u64 Cs = adj[b] & ~bit(u);
            if (!(A & (A - 1))) Cs &= ~A;  // only one possible a, so c must avoid it
            u64 r = 0;
            FOR_BITS(c, Cs) r |= adj[c];
            open &= ~(r & ~bit(b));
            if (!open) return 0;
        }
        FOR_BITS(w, Nu) {
            open &= ~codeg2(w);
            if (!open) return 0;
        }
        return open;
    }

    void collect(u64 scan) {
        cand.clear();
        u64 done = 0;
        int u, v;
        FOR_BITS(u, scan) {
            u64 cs = candidates(u, allowed[u] & ~done);
            done |= bit(u);
            FOR_BITS(v, cs) cand.push_back(Edge((uint8_t)u, (uint8_t)v));
        }
    }

    // Randomised greedy completion. Validity is hereditary, so one pass gives a maximal graph.
    // policy 0: uniform; 1: low degree sum first; 2: high degree sum first.
    void repair(u64 scan, int policy, bool delay_removed) {
        collect(scan);
        if (cand.empty()) return;
        if (cand.size() > 1) {
            keyed.clear();
            for (const Edge& e : cand) {
                uint32_t k = (uint32_t)(rng.next() >> 40);  // 24 random bits
                if (policy) {
                    uint32_t d = (uint32_t)(POP(adj[e.first]) + POP(adj[e.second]));
                    if (d > 126) d = 126;
                    k = (k >> 1) + ((policy == 1 ? d : 126 - d) << 22);
                }
                if (delay_removed)
                    for (const Edge& r : removed)
                        if ((r.first == e.first && r.second == e.second) ||
                            (r.first == e.second && r.second == e.first)) {
                            k |= 0x80000000u;
                            break;
                        }
                keyed.push_back({k, e});
            }
            std::sort(keyed.begin(), keyed.end());
            for (size_t i = 0; i < keyed.size(); i++) cand[i] = keyed[i].second;
        }
        for (const Edge& e : cand)
            if (can_add_edge(e.first, e.second)) {
                ins(e.first, e.second);
                added.push_back(e);
            }
    }
    void complete_all(int policy) {
        removed.clear();
        added.clear();
        repair(all, policy, false);
    }

    void record() {
        if ((int)el.size() <= best_m) return;
        if (!is_valid_graph(n, adj)) {
            std::fprintf(stderr, "FATAL: incremental checker produced an invalid graph\n");
            std::exit(3);
        }
        best_m = (int)el.size();
        std::memcpy(best_adj, adj, sizeof adj);
        std::printf("[%8.2fs] n=%d m=%d f_ub=%d%s\n", elapsed(), n, best_m, n * (n - 1) / 2 - best_m,
                    restricted ? " (bipartite phase)" : "");
        std::fflush(stdout);
    }

    // An edge that becomes addable was blocked by a forbidden 5-vertex subgraph through a removed
    // edge xy, so one endpoint lies in N[x], N[y] or N[z] for a common neighbour z of x and y.
    inline u64 touch(int x, int y) const {
        u64 s = adj[x] | adj[y] | bit(x) | bit(y);
        int z;
        FOR_BITS(z, adj[x] & adj[y]) s |= adj[z];
        return s;
    }

    // Destroy-and-repair annealing from the current graph (which must be maximal).
    // Returns false when time is up.
    bool anneal(u64 iters, double T0, double T1) {
        const double lr = std::log(T1 / T0);
        double T = T0;
        double pr[8];
        auto set_T = [&](double t) {
            T = t;
            for (int i = 0; i < 8; i++) pr[i] = std::exp(-i / T);
        };
        set_T(T0);
        for (u64 it = 0; it < iters; it++) {
            if ((it & 127) == 0) {
                if (out_of_time()) return false;
                set_T(T0 * std::exp(lr * (double)it / (double)iters));
            }
            moves++;
            const int m0 = (int)el.size();
            if (!m0) return true;
            removed.clear();
            added.clear();
            u64 scan = 0;
            const u64 old_side = side;
            bool flipped = false;
            auto kill = [&](Edge e) {
                scan |= touch(e.first, e.second);
                del(e.first, e.second);
                removed.push_back(e);
            };

            const int r = rng.below(1000);
            if (r < 550) {  // (1,*)-swap
                kill(el[rng.below(m0)]);
            } else if (r < 780) {  // two edges sharing a vertex or close together
                Edge e = el[rng.below(m0)];
                kill(e);
                int x = rng.below(2) ? e.first : e.second;
                u64 N = adj[x];
                if (N) {
                    int k = rng.below(POP(N));
                    while (k--) N &= N - 1;
                    int y = CTZ(N);
                    if (rng.below(2) && (adj[y] & ~bit(x))) {  // step one further out
                        u64 M = adj[y] & ~bit(x);
                        int j = rng.below(POP(M));
                        while (j--) M &= M - 1;
                        x = y;
                        y = CTZ(M);
                    }
                    kill(Edge((uint8_t)std::min(x, y), (uint8_t)std::max(x, y)));
                }
            } else if (r < 960) {  // 2..5 random edges
                int k = 2 + (rng.below(2) ? 0 : rng.below(4));
                while (k-- && !el.empty()) kill(el[rng.below((int)el.size())]);
            } else {  // clear a vertex, possibly moving it across the bipartition
                int x = rng.below(n), y = rng.below(n);
                if (POP(adj[y]) < POP(adj[x])) x = y;
                u64 N = adj[x];
                scan |= bit(x);
                FOR_BITS(y, N) kill(Edge((uint8_t)std::min(x, y), (uint8_t)std::max(x, y)));
                if (restricted && rng.below(2)) {
                    set_sides(side ^ bit(x));
                    flipped = true;
                }
            }
            const int q = rng.below(8);
            repair(scan, q < 5 ? 0 : (q < 7 ? 1 : 2), rng.below(16) != 0);

            const int loss = m0 - (int)el.size();
            if (loss <= 0 || (loss < 8 && rng.real() < pr[loss])) {
                if (loss < 0 && (int)el.size() > best_m) record();
            } else {
                for (const Edge& e : added) del(e.first, e.second);
                for (const Edge& e : removed) ins(e.first, e.second);
                if (flipped) set_sides(old_side);
            }
        }
        return true;
    }

    // ------------------------------------------------------------ starting points
    u64 random_split() {
        int a = n / 2 + (rng.below(3) ? 0 : rng.below(5) - 2);
        a = std::max(0, std::min(n, a));
        u64 s = 0;
        int p[64];
        for (int i = 0; i < n; i++) p[i] = i;
        for (int i = 0; i < a; i++) {
            std::swap(p[i], p[i + rng.below(n - i)]);
            s |= bit(p[i]);
        }
        return s;
    }

    // Incidence graph of a symmetric 2-(v,k,2) design (biplane), cut down to n vertices
    // or padded with isolated ones. These are extremal K_{2,3}-free bipartite graphs.
    void start_biplane(int which) {
        std::vector<int> D;
        int v;
        bool xr = false;
        if (which == 0) { v = 7; D = {0, 3, 5, 6}; }
        else if (which == 1) { v = 11; D = {1, 3, 4, 5, 9}; }
        else if (which == 2) { v = 16; D = {0, 1, 2, 4, 8, 15}; xr = true; }
        else { v = 37; D = {1, 7, 9, 10, 12, 16, 26, 33, 34}; }
        const int N = 2 * v;
        std::vector<std::vector<char>> M(N, std::vector<char>(N, 0));
        for (int i = 0; i < v; i++)
            for (int d : D) {
                int j = v + (xr ? (i ^ d) : (i + d) % v);
                M[i][j] = M[j][i] = 1;
            }
        std::vector<int> alive(N);
        for (int i = 0; i < N; i++) alive[i] = i;
        while ((int)alive.size() > n) {  // delete a random minimum-degree vertex
            int bi = 0, bd = 1 << 30;
            uint32_t bk = 0;
            for (int i = 0; i < (int)alive.size(); i++) {
                int d = 0;
                for (int y : alive) d += M[alive[i]][y];
                uint32_t k = (uint32_t)(rng.next() >> 32);
                if (d < bd || (d == bd && k > bk)) { bd = d; bk = k; bi = i; }
            }
            alive.erase(alive.begin() + bi);
        }
        clear_graph();
        u64 s = 0;
        const int A = (int)alive.size();
        int cnt = 0;
        for (int i = 0; i < A; i++)
            if (alive[i] < v) { s |= bit(i); cnt++; }
        for (int i = A; i < n; i++)
            if (2 * cnt < n) { s |= bit(i); cnt++; }
        set_sides(s);
        for (int i = 0; i < A; i++)
            for (int j = i + 1; j < A; j++)
                if (M[alive[i]][alive[j]] && can_add_edge(i, j)) ins(i, j);
        complete_all(1);
        record();
    }

    // Local search over whole edge orbits of a Z_q action (floor(n/q) blocks of size q plus
    // fixed points). Leaves the best completed graph found over a few random q.
    void start_symmetric() {
        u64 top_adj[64], top_side = 0;
        int top_m = -1;
        bool top_restricted = false;
        for (int attempt = 0; attempt < 4 && (attempt == 0 || !out_of_time()); attempt++) {
            const int q = 2 + rng.below(std::max(1, n / 2 - 1));
            const int blocks = n / q, moved = blocks * q;
            clear_graph();
            if (bip_only || rng.below(4)) {
                u64 s = 0;
                for (int x = 0; x < n; x++)
                    if ((x < moved ? x / q : blocks + x - moved) & 1) s |= bit(x);
                set_sides(s);
            } else {
                set_general();
            }
            auto shift = [&](int x) { return x < moved ? x / q * q + (x % q + 1) % q : x; };
            std::vector<std::vector<Edge>> orb;
            std::vector<char> seen(64 * 64, 0);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    if (seen[u * 64 + v] || !((allowed[u] >> v) & 1)) continue;
                    std::vector<Edge> o;
                    int a = u, b = v;
                    while (!seen[std::min(a, b) * 64 + std::max(a, b)]) {
                        seen[std::min(a, b) * 64 + std::max(a, b)] = 1;
                        o.push_back(Edge((uint8_t)std::min(a, b), (uint8_t)std::max(a, b)));
                        a = shift(a);
                        b = shift(b);
                    }
                    orb.push_back(o);
                }
            const int K = (int)orb.size();
            if (!K) continue;
            std::vector<int> order(K);
            for (int i = 0; i < K; i++) order[i] = i;
            std::vector<char> in(K, 0), cur(K, 0), top(K, 0);
            int cur_m = -1, orb_best = -1;
            auto drop = [&](int o) {
                for (const Edge& e : orb[o]) del(e.first, e.second);
                in[o] = 0;
            };
            for (int it = 0; it < 1500; it++) {
                if ((it & 15) == 15 && out_of_time()) break;
                if (it) {
                    int k = 1 + rng.below(3);
                    while (k-- && !el.empty()) {
                        const Edge e = el[rng.below((int)el.size())];
                        for (int o = 0; o < K; o++)
                            if (in[o] && std::find(orb[o].begin(), orb[o].end(), e) != orb[o].end()) {
                                drop(o);
                                break;
                            }
                    }
                }
                for (int i = K - 1; i > 0; i--) std::swap(order[i], order[rng.below(i + 1)]);
                for (int o : order) {
                    if (in[o]) continue;
                    size_t j = 0;
                    while (j < orb[o].size() && can_add_edge(orb[o][j].first, orb[o][j].second)) {
                        ins(orb[o][j].first, orb[o][j].second);
                        j++;
                    }
                    if (j == orb[o].size()) in[o] = 1;
                    else while (j--) del(orb[o][j].first, orb[o][j].second);
                }
                const int m = (int)el.size();
                if (m > orb_best) { orb_best = m; top = in; }
                if (m >= cur_m || rng.below(50) == 0) {
                    cur_m = m;
                    cur = in;
                } else {
                    for (int o = 0; o < K; o++)
                        if (in[o] && !cur[o]) drop(o);
                    for (int o = 0; o < K; o++)
                        if (!in[o] && cur[o]) {
                            for (const Edge& e : orb[o]) ins(e.first, e.second);
                            in[o] = 1;
                        }
                }
            }
            clear_graph();
            for (int o = 0; o < K; o++)
                if (top[o]) for (const Edge& e : orb[o]) ins(e.first, e.second);
            complete_all(1);
            record();
            if ((int)el.size() > top_m) {
                top_m = (int)el.size();
                std::memcpy(top_adj, adj, sizeof adj);
                top_side = side;
                top_restricted = restricted;
            }
        }
        clear_graph();
        if (top_m >= 0) {
            int v;
            for (int u = 0; u < n; u++) FOR_BITS(v, top_adj[u]) if (u < v) ins(u, v);
            if (top_restricted) set_sides(top_side);
            else set_general();
        }
        complete_all(1);
    }

    bool general_phase(u64 iters, double T0, double T1) {
        if (bip_only) return true;
        set_general();
        complete_all(0);
        record();
        return anneal(iters, T0, T1);
    }

    void run() {
        if (n < 2) {
            best_m = 0;
            return;
        }
        // deterministic-quality seeds first, so even tiny time limits give a sensible answer
        clear_graph();
        if (bip_only) set_sides(random_split());
        complete_all(1);
        record();
        for (int w = 0; w < 4; w++) start_biplane(w);

        u64 L = 60000 + 1500ULL * n;
        for (int round = 0; !out_of_time(); round++) {
            const double T0 = 0.38 + 0.22 * rng.real(), T1 = rng.below(2) ? 0.13 : 0.16;
            const int kind = round % 8;
            bool go = true;
            if (kind == 0 || kind == 3) {  // bipartite annealing, then release
                clear_graph();
                set_sides(random_split());
                complete_all(rng.below(2));
                record();
                go = anneal(L, T0, T1) && general_phase(L / 2, 0.30, T1);
            } else if (kind == 1 || (kind == 4 && !bip_only)) {  // general from scratch
                clear_graph();
                if (bip_only) set_sides(random_split());
                else set_general();
                complete_all(rng.below(3));
                record();
                go = anneal(L, T0, T1);
            } else if (kind == 2) {  // biplane start
                int w = n <= 14 ? rng.below(2) : n <= 22 ? 1 + rng.below(2) : n <= 32 ? 2 + (rng.below(4) == 0)
                                                                    : 2 + rng.below(2);
                start_biplane(w);
                go = anneal(L / 2, 0.28, T1) && general_phase(L / 2, 0.28, T1);
            } else if (kind >= 6) {  // cyclically symmetric start
                start_symmetric();
                go = anneal(L / 2, 0.24, T1) && general_phase(L / 2, 0.24, T1);
            } else {  // intensify around the incumbent
                clear_graph();
                int v;
                for (int u = 0; u < n; u++) FOR_BITS(v, best_adj[u]) if (u < v) ins(u, v);
                u64 s = 0;
                bool two_col = two_colour(s);
                if (bip_only || (two_col && rng.below(2))) set_sides(s);
                else set_general();
                complete_all(0);
                record();
                go = anneal(L, 0.26 + 0.08 * rng.real(), T1);
            }
            if (!go) break;
            if (kind == 5) L = std::min<u64>(L + L / 2, 40000000ULL);
        }
    }

    // 2-colour the current graph; isolated pieces go to the smaller side.
    bool two_colour(u64& s) const {
        u64 seen = 0;
        s = 0;
        for (int r = 0; r < n; r++) {
            if ((seen >> r) & 1) continue;
            u64 c[2] = {bit(r), 0}, front = bit(r);
            int side_now = 0;
            while (front) {
                u64 nx = 0;
                int x;
                FOR_BITS(x, front) nx |= adj[x];
                if (nx & c[side_now]) return false;
                side_now ^= 1;
                front = nx & ~c[side_now];
                c[side_now] |= nx;
            }
            seen |= c[0] | c[1];
            const int a = POP(s), b = POP(seen) - POP(c[0] | c[1]) - a;
            const bool first_big = POP(c[0]) >= POP(c[1]);
            s |= ((a <= b) == first_big) ? c[0] : c[1];
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc < 5) {
        std::fprintf(stderr, "usage: %s <n> <seconds> <seed> <out_file> [general|bipartite]\n", argv[0]);
        return 1;
    }
    const int n = std::atoi(argv[1]);
    const double seconds = std::atof(argv[2]);
    const u64 seed = std::strtoull(argv[3], nullptr, 10);
    const std::string mode = argc > 5 ? argv[5] : "general";
    if (n < 1 || n > 64) {
        std::fprintf(stderr, "n must be in 1..64\n");
        return 1;
    }
    if (mode != "general" && mode != "bipartite") {
        std::fprintf(stderr, "mode must be 'general' or 'bipartite'\n");
        return 1;
    }
    std::signal(SIGINT, on_signal);
    std::signal(SIGTERM, on_signal);

    Solver S(n, seconds, seed, mode == "bipartite");
    S.run();

    std::vector<std::pair<int, int>> out;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++)
            if ((S.best_adj[u] >> v) & 1) out.push_back({u, v});
    if (!is_valid_graph(n, S.best_adj) || (int)out.size() != S.best_m) {
        std::fprintf(stderr, "FATAL: final graph failed verification, nothing written\n");
        return 2;
    }
    FILE* f = std::fopen(argv[4], "w");
    if (!f) {
        std::fprintf(stderr, "cannot open %s for writing\n", argv[4]);
        return 4;
    }
    std::fprintf(f, "%d %d\n", n, (int)out.size());
    for (auto& e : out) std::fprintf(f, "%d %d\n", e.first, e.second);
    if (std::fclose(f) != 0) {
        std::fprintf(stderr, "write error on %s\n", argv[4]);
        return 4;
    }
    std::printf("moves=%llu time=%.2fs\n", (unsigned long long)S.moves, S.elapsed());
    std::printf("n=%d m=%d f_ub=%d\n", n, S.best_m, n * (n - 1) / 2 - S.best_m);
    return 0;
}
