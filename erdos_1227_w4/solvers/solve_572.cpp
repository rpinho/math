// solve_572.cpp - local search for Erdos Problem #572: lower bounds on ex(n; C_6), n <= 64.
// Build: c++ -std=c++17 -O3 -march=native -pthread solve_572.cpp -o solve_572
//        (on Apple Silicon use -mcpu=native if -march=native is not accepted)
// Usage: ./solve_572 <n> <seconds> <threads> <out_file>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static inline u64 bit(int i) { return 1ULL << i; }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }
static inline int popc(u64 x) { return __builtin_popcountll(x); }
static inline u64 fullMask(int n) { return n >= 64 ? ~0ULL : (1ULL << n) - 1; }
static inline u64 above(int x) { return x >= 63 ? 0ULL : (~0ULL << (x + 1)); }

// ---------------------------------------------------------------- RNG
struct Rng {
    u64 s[4];
    static u64 splitmix(u64& x) {
        u64 z = (x += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    explicit Rng(u64 seed) {
        for (auto& w : s) w = splitmix(seed);
    }
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        const u64 r = rotl(s[1] * 5, 7) * 9;
        const u64 t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int n) { return (int)(((next() >> 32) * (u64)n) >> 32); }
    double real() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- Graph
struct Graph {
    u64 adj[64];
    int m;
    Graph() { clear(); }
    void clear() {
        std::memset(adj, 0, sizeof(adj));
        m = 0;
    }
    bool has(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    void add(int u, int v) {
        adj[u] |= bit(v);
        adj[v] |= bit(u);
        ++m;
    }
    void del(int u, int v) {
        adj[u] &= ~bit(v);
        adj[v] &= ~bit(u);
        --m;
    }
};

// Exact test: is there a simple path u-a-b-c-d-v (length 5)?
static inline bool creates_C6(const u64* adj, int u, int v) {
    if (popc(adj[u]) > popc(adj[v])) std::swap(u, v);
    const u64 uv = bit(u) | bit(v);
    const u64 Dall = adj[v] & ~uv;
    if (!Dall) return false;
    for (u64 A = adj[u] & ~uv; A; A &= A - 1) {
        const int a = ctz(A);
        const u64 usedA = uv | bit(a);
        const u64 Ball = adj[a] & ~usedA;
        if (!Ball) continue;
        // Superset of the possible c vertices reachable as a-b-c.
        u64 R = 0;
        for (u64 B = Ball; B; B &= B - 1) R |= adj[ctz(B)];
        R &= ~usedA;
        if (!R) continue;
        for (u64 D = Dall & ~bit(a); D; D &= D - 1) {
            const int d = ctz(D);
            const u64 nd = ~bit(d);
            const u64 Bd = Ball & nd;
            // c is in N(d), distinct from u, v, a, d; b is in N(a) with b ~ c.
            for (u64 C = R & adj[d] & nd; C; C &= C - 1)
                if (adj[ctz(C)] & Bd) return true;
        }
    }
    return false;
}

// ---------------------------------------------------------------- Independent verifier
// Deliberately shares no code with creates_C6: plain matrix + DFS enumeration.
struct Verifier {
    int n;
    bool M[64][64];
    bool used[64];
    int path[6];

    bool dfs(int depth) {
        const int last = path[depth - 1];
        if (depth == 6) return M[last][path[0]];
        for (int w = path[0] + 1; w < n; ++w) {
            if (used[w] || !M[last][w]) continue;
            used[w] = true;
            path[depth] = w;
            const bool found = dfs(depth + 1);
            used[w] = false;
            if (found) return true;
        }
        return false;
    }

    bool ok(const Graph& g, int n_) {
        n = n_;
        int twice = 0;
        for (int i = 0; i < 64; ++i)
            for (int j = 0; j < 64; ++j) {
                const bool e = ((g.adj[i] >> j) & 1ULL) != 0;
                M[i][j] = e;
                if (e) {
                    if (i == j || i >= n || j >= n) return false;
                    ++twice;
                }
            }
        for (int i = 0; i < 64; ++i)
            for (int j = 0; j < 64; ++j)
                if (M[i][j] != M[j][i]) return false;
        if (twice != 2 * g.m) return false;
        std::memset(used, 0, sizeof(used));
        for (int s = 0; s < n; ++s) { // s is the smallest vertex of the cycle
            path[0] = s;
            used[s] = true;
            const bool found = dfs(1);
            used[s] = false;
            if (found) return false;
        }
        return true;
    }
};

// ---------------------------------------------------------------- Shared state
struct Shared {
    int n = 0;
    double seconds = 0;
    std::string outFile;
    Clock::time_point start;
    std::mutex mtx;
    Graph best;
    std::atomic<int> bestM{-1};
    std::atomic<bool> stop{false};

    double elapsed() const {
        return std::chrono::duration<double>(Clock::now() - start).count();
    }
    bool timeUp() {
        if (stop.load(std::memory_order_relaxed)) return true;
        if (elapsed() >= seconds) {
            stop.store(true, std::memory_order_relaxed);
            return true;
        }
        return false;
    }
    bool writeFile(const Graph& g) const {
        const std::string tmp = outFile + ".tmp";
        FILE* f = std::fopen(tmp.c_str(), "w");
        if (!f) return false;
        bool good = true;
        for (int u = 0; u < n; ++u)
            for (u64 N = g.adj[u] & above(u); N; N &= N - 1)
                if (std::fprintf(f, "%d %d\n", u, ctz(N)) < 0) good = false;
        if (std::fclose(f) != 0) good = false;
        if (!good) return false;
        return std::rename(tmp.c_str(), outFile.c_str()) == 0;
    }
    void submit(const Graph& g, int tid, const char* tag) {
        if (g.m <= bestM.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lk(mtx);
        if (g.m <= bestM.load(std::memory_order_relaxed)) return;
        Verifier ver;
        if (!ver.ok(g, n)) {
            std::fprintf(stderr, "ERROR: verification failed (m=%d, thread %d, %s); rejected\n",
                         g.m, tid, tag);
            return;
        }
        best = g;
        bestM.store(g.m, std::memory_order_relaxed);
        if (!writeFile(g))
            std::fprintf(stderr, "ERROR: could not write %s\n", outFile.c_str());
        std::printf("[%9.2fs] n=%d edges=%d thread=%d via=%s verified\n", elapsed(), n, g.m, tid,
                    tag);
        std::fflush(stdout);
        if (g.m == n * (n - 1) / 2) stop.store(true, std::memory_order_relaxed);
    }
    Graph getBest() {
        std::lock_guard<std::mutex> lk(mtx);
        return best;
    }
};

// ---------------------------------------------------------------- Constructions
static void addClique(Graph& g, const std::vector<int>& vs) {
    for (size_t i = 0; i < vs.size(); ++i)
        for (size_t j = i + 1; j < vs.size(); ++j)
            if (!g.has(vs[i], vs[j])) g.add(vs[i], vs[j]);
}

// K_5 blocks all sharing vertex 0, plus one smaller clique for the remainder.
static Graph windmill(int n) {
    Graph g;
    for (int i = 1; i < n; i += 4) {
        std::vector<int> vs{0};
        for (int j = i; j < std::min(n, i + 4); ++j) vs.push_back(j);
        addClique(g, vs);
    }
    return g;
}

// ---------------------------------------------------------------- Worker
enum OrderMode { NEW_FIRST = 0, RANDOM = 1, HIGH_DEG = 2, LOW_DEG = 3 };

struct Cand {
    float key;
    uint8_t u, v;
};

struct Worker {
    Shared& S;
    const int n;
    const int tid;
    Rng rng;
    Cand buf[2016];
    std::pair<int, int> edges[2016];
    std::pair<int, int> removed[2016];
    int nRemoved = 0;
    u64 cand[64];
    u64 rem[64];

    Worker(Shared& s, int t, u64 seed) : S(s), n(s.n), tid(t), rng(seed) {
        std::memset(cand, 0, sizeof(cand));
        std::memset(rem, 0, sizeof(rem));
    }

    int listEdges(const Graph& g) {
        int k = 0;
        for (int u = 0; u < n; ++u)
            for (u64 N = g.adj[u] & above(u); N; N &= N - 1) edges[k++] = {u, ctz(N)};
        return k;
    }

    // ---- candidate generation ----
    void candAll() {
        const u64 f = fullMask(n);
        for (int i = 0; i < 64; ++i) cand[i] = i < n ? f : 0;
    }

    static void walks(const Graph& g, int p, u64 W[5]) {
        W[0] = bit(p);
        for (int i = 1; i < 5; ++i) {
            u64 r = 0;
            for (u64 X = W[i - 1]; X; X &= X - 1) r |= g.adj[ctz(X)];
            W[i] = r;
        }
    }

    // If g was maximal, any pair that becomes addable after deleting edges must have been
    // blocked by a 5-path through a deleted edge. Walk sets give a safe superset.
    // 'before' is the maximal graph prior to the deletions.
    void candFromRemoved(const Graph& before) {
        if (nRemoved > 8) {
            candAll();
            return;
        }
        std::memset(cand, 0, sizeof(cand));
        for (int k = 0; k < nRemoved; ++k) {
            const int p = removed[k].first, q = removed[k].second;
            u64 P[5], Q[5];
            walks(before, p, P);
            walks(before, q, Q);
            cand[p] |= bit(q);
            cand[q] |= bit(p);
            for (int i = 0; i < 5; ++i) {
                const u64 X = P[i], Y = Q[4 - i];
                for (u64 t = X; t; t &= t - 1) cand[ctz(t)] |= Y;
                for (u64 t = Y; t; t &= t - 1) cand[ctz(t)] |= X;
            }
        }
    }

    int collectValid(const Graph& g) {
        int k = 0;
        for (int x = 0; x < n; ++x)
            for (u64 Y = cand[x] & ~g.adj[x] & above(x); Y; Y &= Y - 1) {
                const int y = ctz(Y);
                if (!creates_C6(g.adj, x, y)) {
                    buf[k].key = 0;
                    buf[k].u = (uint8_t)x;
                    buf[k].v = (uint8_t)y;
                    ++k;
                }
            }
        return k;
    }

    // Greedy completion. One pass suffices for maximality: a blocked pair stays blocked.
    void complete(Graph& g, int mode) {
        const int k = collectValid(g);
        for (int i = 0; i < k; ++i) {
            const int u = buf[i].u, v = buf[i].v;
            float key = (float)rng.real();
            if (mode == NEW_FIRST) {
                if ((rem[u] >> v) & 1ULL) key += 2.0f;
            } else if (mode == HIGH_DEG) {
                key = 3.0f * key - 0.5f * (float)(popc(g.adj[u]) + popc(g.adj[v]));
            } else if (mode == LOW_DEG) {
                key = 3.0f * key + 0.5f * (float)(popc(g.adj[u]) + popc(g.adj[v]));
            }
            buf[i].key = key;
        }
        std::sort(buf, buf + k, [](const Cand& a, const Cand& b) { return a.key < b.key; });
        for (int i = 0; i < k; ++i)
            if (!creates_C6(g.adj, buf[i].u, buf[i].v)) g.add(buf[i].u, buf[i].v);
    }

    int randomMode() {
        const double r = rng.real();
        if (r < 0.55) return NEW_FIRST;
        if (r < 0.80) return RANDOM;
        if (r < 0.92) return HIGH_DEG;
        return LOW_DEG;
    }

    // ---- ruin moves ----
    void clearRemoved() {
        for (int i = 0; i < nRemoved; ++i) {
            rem[removed[i].first] = 0;
            rem[removed[i].second] = 0;
        }
        nRemoved = 0;
    }
    void removeEdge(Graph& g, int u, int v) {
        if (!g.has(u, v)) return;
        g.del(u, v);
        rem[u] |= bit(v);
        rem[v] |= bit(u);
        removed[nRemoved++] = {u, v};
    }
    int randomNeighbor(const Graph& g, int v) {
        u64 N = g.adj[v];
        const int d = popc(N);
        if (!d) return -1;
        for (int k = rng.below(d); k > 0; --k) N &= N - 1;
        return ctz(N);
    }
    void removeRandomEdges(Graph& g, int r) {
        const int k = listEdges(g);
        if (!k) return;
        for (int i = 0; i < r; ++i) {
            const auto e = edges[rng.below(k)];
            removeEdge(g, e.first, e.second);
        }
    }
    void removeVertex(Graph& g, int v) {
        const int d = popc(g.adj[v]);
        if (d > 12 && rng.real() < 0.95) { // usually keep hubs mostly intact
            const int r = 1 + rng.below(4);
            for (int i = 0; i < r; ++i) {
                const int w = randomNeighbor(g, v);
                if (w >= 0) removeEdge(g, v, w);
            }
            return;
        }
        for (u64 N = g.adj[v]; N; N &= N - 1) removeEdge(g, v, ctz(N));
    }
    void removeLocal(Graph& g, int r) {
        int v = rng.below(n);
        for (int i = 0; i < r; ++i) {
            const int w = randomNeighbor(g, v);
            if (w < 0) break;
            removeEdge(g, v, w);
            if (rng.next() & 1) v = w;
        }
    }
    void ruin(Graph& g) {
        const double r = rng.real();
        if (r < 0.55) {
            removeRandomEdges(g, 1 + rng.below(4));
        } else if (r < 0.78) {
            removeLocal(g, 1 + rng.below(4));
        } else if (r < 0.90) {
            removeVertex(g, rng.below(n));
        } else if (r < 0.95) {
            const int v = rng.below(n);
            const int w = randomNeighbor(g, v);
            removeVertex(g, v);
            removeVertex(g, (w >= 0 && (rng.next() & 1)) ? w : rng.below(n));
        } else {
            removeRandomEdges(g, 5 + rng.below(6));
        }
        if (!nRemoved) removeRandomEdges(g, 1);
    }

    // ---- exhaustive 1-delete / 2-add ----
    // g must be maximal. Returns true if g was improved (and is maximal again).
    bool swap12(Graph& g) {
        const int k = listEdges(g);
        for (int i = k - 1; i > 0; --i) std::swap(edges[i], edges[rng.below(i + 1)]);
        for (int t = 0; t < k; ++t) {
            if ((t & 7) == 0 && S.timeUp()) return false;
            const int p = edges[t].first, q = edges[t].second;
            Graph h = g;
            clearRemoved();
            removeEdge(h, p, q);
            candFromRemoved(g);
            // Re-adding (p,q) restores g, which is maximal, so it can never be in a gain pair.
            cand[p] &= ~bit(q);
            cand[q] &= ~bit(p);
            const int c = collectValid(h);
            for (int i = 0; i + 1 < c; ++i) {
                h.add(buf[i].u, buf[i].v);
                for (int j = i + 1; j < c; ++j) {
                    if (creates_C6(h.adj, buf[j].u, buf[j].v)) continue;
                    h.add(buf[j].u, buf[j].v);
                    candAll();
                    complete(h, RANDOM);
                    clearRemoved();
                    g = h;
                    return true;
                }
                h.del(buf[i].u, buf[i].v);
            }
        }
        clearRemoved();
        return false;
    }

    void polish(Graph& g) {
        while (swap12(g)) S.submit(g, tid, "swap12");
    }

    // ---- initial graphs ----
    Graph blockTree(int limit) {
        std::vector<int> perm(n);
        for (int i = 0; i < n; ++i) perm[i] = i;
        for (int i = n - 1; i > 0; --i) std::swap(perm[i], perm[rng.below(i + 1)]);
        const double hubProb = rng.real();
        Graph g;
        int placed = 1;
        while (placed < limit) {
            std::vector<int> vs;
            vs.push_back(rng.real() < hubProb ? perm[0] : perm[rng.below(placed)]);
            const int stopAt = std::min(limit, placed + 4);
            while (placed < stopAt) vs.push_back(perm[placed++]);
            addClique(g, vs);
        }
        return g;
    }

    Graph makeInitial(int kind, const char*& tag) {
        Graph g;
        int mode = RANDOM;
        switch (kind) {
            case 0:
                tag = "windmill";
                g = windmill(n);
                break;
            case 1:
                tag = "random";
                break;
            case 2:
                tag = "empty-greedy";
                mode = (rng.next() & 1) ? HIGH_DEG : LOW_DEG;
                break;
            case 3:
                tag = "blocktree";
                g = blockTree(n);
                break;
            case 4:
                tag = "partial-blocks";
                g = blockTree(1 + rng.below(n));
                break;
            default: {
                tag = "best-kick";
                g = S.getBest();
                clearRemoved();
                removeRandomEdges(g, rng.below(1 + std::max(1, g.m / 4)));
                clearRemoved();
                break;
            }
        }
        candAll();
        complete(g, mode);
        return g;
    }

    // ---- one annealing episode ----
    void episode(int kind, double budget) {
        const char* tag = "";
        Graph cur = makeInitial(kind, tag);
        S.submit(cur, tid, tag);
        Graph epBest = cur;

        const double t0 = S.elapsed();
        const double Thot = 0.35 + 0.55 * rng.real();
        const double Tcold = 0.10 + 0.06 * rng.real();
        double T = Thot;
        long sinceImprove = 0;

        for (u64 it = 0;; ++it) {
            if ((it & 15) == 0) {
                if (S.timeUp()) break;
                const double frac = (S.elapsed() - t0) / budget;
                if (frac >= 1.0) break;
                T = Thot * std::pow(Tcold / Thot, frac);
            }

            Graph nxt = cur;
            clearRemoved();
            ruin(nxt);
            candFromRemoved(cur);
            complete(nxt, randomMode());

            const int delta = nxt.m - cur.m;
            if (delta >= 0 || rng.real() < std::exp(delta / T)) cur = nxt;

            if (cur.m > epBest.m) {
                epBest = cur;
                sinceImprove = 0;
                S.submit(cur, tid, tag);
            } else if (++sinceImprove >= 4000) {
                sinceImprove = 0;
                if (cur.m >= epBest.m - 1) {
                    polish(cur);
                    if (cur.m > epBest.m) {
                        epBest = cur;
                        S.submit(cur, tid, "swap12");
                    }
                }
            }
        }
        clearRemoved();
        if (!S.timeUp()) polish(epBest);
        S.submit(epBest, tid, tag);
    }

    void run() {
        if (n < 2) return;
        const double base = std::min(20.0, std::max(0.25, S.seconds / 12.0));
        for (int ep = 0; !S.timeUp(); ++ep) {
            int kind;
            if (ep == 0) {
                kind = tid % 5;
            } else {
                const double r = rng.real();
                if (r < 0.35) kind = 5;
                else if (r < 0.45) kind = 0;
                else if (r < 0.60) kind = 1;
                else if (r < 0.70) kind = 2;
                else if (r < 0.85) kind = 3;
                else kind = 4;
            }
            episode(kind, base * (0.5 + rng.real()));
        }
    }
};

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <n> <seconds> <threads> <out_file>\n", argv[0]);
        return 1;
    }
    const int n = std::atoi(argv[1]);
    const double seconds = std::atof(argv[2]);
    int threads = std::atoi(argv[3]);
    if (n < 1 || n > 64) {
        std::fprintf(stderr, "error: n must be in 1..64\n");
        return 1;
    }
    if (!(seconds > 0)) {
        std::fprintf(stderr, "error: seconds must be positive\n");
        return 1;
    }
    if (threads <= 0) threads = std::max(1u, std::thread::hardware_concurrency());

    Shared S;
    S.n = n;
    S.seconds = seconds;
    S.outFile = argv[4];
    S.start = Clock::now();
    S.submit(windmill(n), -1, "windmill");

    const u64 seed = (u64)std::chrono::high_resolution_clock::now().time_since_epoch().count();
    std::vector<std::thread> pool;
    pool.reserve(threads);
    for (int t = 0; t < threads; ++t)
        pool.emplace_back([&S, t, seed]() {
            Worker w(S, t, seed ^ (0xD1342543DE82EF95ULL * (u64)(t + 1)));
            w.run();
        });
    for (auto& th : pool) th.join();

    Verifier ver;
    const bool ok = S.bestM.load() >= 0 && ver.ok(S.best, n);
    std::printf("FINAL n=%d edges=%d C6-free=%s time=%.2fs file=%s\n", n, S.bestM.load(),
                ok ? "yes" : "NO", S.elapsed(), S.outFile.c_str());
    return ok ? 0 : 2;
}
