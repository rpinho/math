// solve_576.cpp - search for maximum-edge Q_3-free graphs on n <= 64 vertices (Erdos #576).
// Build: g++ -O3 -march=native -std=c++17 -pthread solve_576.cpp -o solve_576
//        (Apple clang: clang++ -O3 -mcpu=native -std=c++17 solve_576.cpp -o solve_576)
// Usage: ./solve_576 <n> <seconds> <threads> <out_file> [seed_file]
//
// Every search state is an edge-maximal Q_3-free graph. Each non-edge stores a witness: a Q_3 that
// adding it would create. Removing an edge can only unblock non-edges whose witness used that edge,
// so a move re-tests a few dozen pairs instead of all of them, and stays exact.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <system_error>
#include <thread>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using Clock = std::chrono::steady_clock;

static constexpr int MAXN = 64;
static constexpr int MAXE = MAXN * (MAXN - 1) / 2;

static inline u64 bit(int i) { return u64(1) << i; }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }
static inline int popc(u64 x) { return __builtin_popcountll(x); }

struct Rng {  // xoshiro256**
    u64 s[4];
    explicit Rng(u64 seed) {
        for (auto& x : s) {  // splitmix64
            seed += 0x9e3779b97f4a7c15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            x = z ^ (z >> 31);
        }
    }
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    u64 next() {
        u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
        s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int k) { return int(((next() >> 32) * u64(k)) >> 32); }
    double unit() { return double(next() >> 11) * 0x1.0p-53; }
    template <class T> void shuffle(T* a, int k) {
        for (int i = k - 1; i > 0; --i) std::swap(a[i], a[below(i + 1)]);
    }
};

// ---------------------------------------------------------------- pair indexing
static int N, E;
static int EID[MAXN][MAXN];
static int EU[MAXE], EV[MAXE];

static void initPairs(int n) {
    N = n; E = 0;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v) {
            EU[E] = u; EV[E] = v;
            EID[u][v] = EID[v][u] = E++;
        }
}

// ---------------------------------------------------------------- Q_3 test
// Cube labels: u=000 v=001 a=010 c=011 b=100 d=101 e=110 f=111, so two labels are
// adjacent in the cube exactly when their xor is a power of two.
struct Witness { std::uint8_t x[8]; };

// Does edge (u,v), present or not, lie in a Q_3 of adj + uv? For each pair {a,b} in N(u)\{v} and
// each f, distinct c, d, e exist iff the three candidate sets inside N(f) satisfy Hall's condition.
// This is equivalent to testing N(c)&N(d)&N(e) over all distinct triples, but O(1) per f.
static bool findQ3(const u64* adj, int u, int v, Witness& w, u64& wmask) {
    if (popc(adj[u] & ~bit(v)) > popc(adj[v] & ~bit(u))) std::swap(u, v);
    const u64 uv = bit(u) | bit(v);
    const u64 Nv = adj[v] & ~uv;
    int A[MAXN], k = 0;
    u64 Ca[MAXN], Fa[MAXN], Na[MAXN];
    for (u64 s = adj[u] & ~uv; s; s &= s - 1) {
        const int a = ctz(s);
        const u64 c = Nv & adj[a];
        if (!c) continue;
        u64 f = 0;
        for (u64 t = c; t; t &= t - 1) f |= adj[ctz(t)];
        A[k] = a; Ca[k] = c; Na[k] = adj[a] & ~uv; Fa[k] = f & ~uv & ~bit(a);
        ++k;
    }
    for (int i = 1; i < k; ++i) {
        const int a = A[i];
        for (int j = 0; j < i; ++j) {
            const int b = A[j];
            const u64 e0 = Na[i] & Na[j];
            if (!e0) continue;
            const u64 c0 = Ca[i] & ~bit(b), d0 = Ca[j] & ~bit(a);
            if (!c0 || !d0) continue;
            for (u64 fs = Fa[i] & Fa[j] & ~(bit(a) | bit(b)); fs; fs &= fs - 1) {
                const int f = ctz(fs);
                const u64 nf = adj[f], c = c0 & nf, d = d0 & nf, e = e0 & nf;
                if (!c || !d || !e) continue;
                const u64 cd = c | d, ce = c | e, de = d | e;
                if (!(cd & (cd - 1)) || !(ce & (ce - 1)) || !(de & (de - 1))) continue;
                u64 all = cd | e;
                all &= all - 1; all &= all - 1;
                if (!all) continue;
                for (u64 cs = c; cs; cs &= cs - 1) {
                    const u64 bc = cs & (~cs + 1);
                    for (u64 ds = d & ~bc; ds; ds &= ds - 1) {
                        const u64 bd = ds & (~ds + 1);
                        const u64 es = e & ~bc & ~bd;
                        if (!es) continue;
                        const int vs[8] = {u, v, a, ctz(bc), b, ctz(bd), ctz(es), f};
                        wmask = 0;
                        for (int q = 0; q < 8; ++q) { w.x[q] = std::uint8_t(vs[q]); wmask |= bit(vs[q]); }
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

// Independent verifier: follows the literal definition and shares no code with findQ3.
static bool edgeInQ3Literal(const std::vector<u64>& adj, int u, int v) {
    for (u64 sa = adj[u] & ~bit(v); sa; sa &= sa - 1) {
        const int a = ctz(sa);
        for (u64 sb = sa & (sa - 1); sb; sb &= sb - 1) {
            const int b = ctz(sb);
            const u64 X = bit(u) | bit(v) | bit(a) | bit(b);
            const u64 C = adj[v] & adj[a] & ~X, D = adj[v] & adj[b] & ~X, F = adj[a] & adj[b] & ~X;
            for (u64 sc = C; sc; sc &= sc - 1) {
                const int c = ctz(sc);
                for (u64 sd = D & ~bit(c); sd; sd &= sd - 1) {
                    const int d = ctz(sd);
                    const u64 cd = adj[c] & adj[d] & ~X;
                    if (!cd) continue;
                    for (u64 se = F & ~bit(c) & ~bit(d); se; se &= se - 1) {
                        const int e = ctz(se);
                        if (cd & adj[e] & ~(bit(c) | bit(d) | bit(e))) return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool verifyFull(int n, const std::vector<std::pair<int, int>>& edges) {
    std::vector<u64> adj(MAXN, 0);
    for (auto [u, v] : edges) {
        if (u < 0 || u >= v || v >= n || (adj[u] & bit(v))) return false;  // malformed or duplicate
        adj[u] |= bit(v); adj[v] |= bit(u);
    }
    for (auto [u, v] : edges)
        if (edgeInQ3Literal(adj, u, v)) return false;
    return true;
}

// ---------------------------------------------------------------- shared best
struct Shared {
    std::mutex mu;
    std::atomic<int> best{-1};
    std::atomic<bool> stop{false};
    std::vector<int> bestIds;  // sorted pair ids, i.e. lexicographic edges
    std::string outFile;
    Clock::time_point start, deadline;

    void submit(std::vector<int> ids) {
        if (int(ids.size()) <= best.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lock(mu);
        const int m = int(ids.size());
        if (m <= best.load()) return;
        std::sort(ids.begin(), ids.end());
        std::vector<std::pair<int, int>> edges;
        for (int id : ids) edges.emplace_back(EU[id], EV[id]);
        if (!verifyFull(N, edges)) {
            std::fprintf(stderr, "FATAL: verification failed (Q_3 or malformed graph, m=%d); not saved\n", m);
            std::fflush(stderr);
            std::_Exit(2);
        }
        save(edges);
        bestIds = std::move(ids);
        best.store(m);
        std::fprintf(stderr, "[%9.2fs] n=%d m=%d (verified, saved)\n",
                     std::chrono::duration<double>(Clock::now() - start).count(), N, m);
        if (m == E) stop.store(true);  // complete graph, cannot improve
    }

    std::vector<int> snapshot() {
        std::lock_guard<std::mutex> lock(mu);
        return bestIds;
    }

private:
    void save(const std::vector<std::pair<int, int>>& edges) {
        const std::string tmp = outFile + ".tmp";
        bool ok;
        {
            std::ofstream o(tmp, std::ios::trunc);
            o << N << ' ' << edges.size() << '\n';
            for (auto [u, v] : edges) o << u << ' ' << v << '\n';
            o.close();
            ok = !o.fail();
        }
        std::error_code ec;
        if (ok) std::filesystem::rename(tmp, outFile, ec);  // atomic replace on POSIX
        if (!ok || ec) {
            std::fprintf(stderr, "FATAL: cannot write %s\n", outFile.c_str());
            std::fflush(stderr);
            std::_Exit(3);
        }
    }
};

// ---------------------------------------------------------------- search state
class State {
public:
    u64 adj[MAXN];
    int m = 0;
    int list[MAXE];             // edge ids currently in the graph
    std::vector<int> removed, added;

    // Greedy pass over a permutation of all pairs; the result is edge-maximal.
    void build(const std::vector<int>& order) {
        std::fill(adj, adj + MAXN, 0);
        m = 0;
        clearMove();
        for (int id : order) {
            if (findQ3(adj, EU[id], EV[id], wit[id], wmask[id])) st[id] = BLOCKED;
            else rawAdd(id);
        }
    }

    void beginMove() { clearMove(); }

    void removeEdge(int id) {
        rawRemove(id);
        st[id] = DIRTY;
        removed.push_back(id);
        const int x = EU[id], y = EV[id];
        const u64 xy = bit(x) | bit(y);
        for (int g = 0; g < E; ++g) {
            if ((wmask[g] & xy) != xy || st[g] != BLOCKED || !uses(wit[g], x, y)) continue;
            log.push_back({g, wit[g], wmask[g]});
            st[g] = DIRTY;
            dirty.push_back(g);
        }
    }

    // Re-test each unblocked candidate once: preferred, then normal, then tabu, then (unless mixed)
    // the edges just removed. Adding edges never unblocks a pair, so one pass restores maximality.
    template <class Pref>
    void refill(Rng& rng, const std::vector<long long>& tabu, long long it, bool mixRemoved, Pref pref) {
        if (mixRemoved) dirty.insert(dirty.end(), removed.begin(), removed.end());
        rng.shuffle(dirty.data(), int(dirty.size()));
        for (int pass = 0; pass < 3; ++pass)
            for (int id : dirty) {
                const int cls = pref(id) ? 0 : (tabu[id] > it ? 2 : 1);
                if (cls == pass) tryAdd(id);
            }
        if (!mixRemoved) {
            order = removed;
            rng.shuffle(order.data(), int(order.size()));
            for (int id : order) tryAdd(id);
        }
    }

    void undo() {
        for (int id : added) { rawRemove(id); st[id] = BLOCKED; }
        for (int id : removed) rawAdd(id);
        for (const Log& l : log) { wit[l.id] = l.w; wmask[l.id] = l.mask; st[l.id] = BLOCKED; }
        clearMove();
    }

    bool isEdge(int id) const { return st[id] == IN; }

    // Random edge of the stored witness of non-edge g; -1 if it no longer matches the graph.
    int witnessEdge(int g, Rng& rng) const {
        const int label = rng.below(12);
        int cnt = 0;
        for (int tries = 0; tries < 2; ++tries)
            for (int p = 0; p < 8; ++p)
                for (int b = 1; b < 8; b <<= 1) {
                    if (p & b) continue;
                    const int id = EID[wit[g].x[p]][wit[g].x[p | b]];
                    if (cnt++ >= label && st[id] == IN) return id;
                }
        return -1;
    }

    // Recompute the witness of non-edge g; false if g can now be added.
    bool refreshWitness(int g) { return findQ3(adj, EU[g], EV[g], wit[g], wmask[g]); }

    std::vector<int> ids() const { return std::vector<int>(list, list + m); }

private:
    enum : std::uint8_t { BLOCKED = 0, IN = 1, DIRTY = 2 };
    struct Log { int id; Witness w; u64 mask; };
    int pos[MAXE];
    std::uint8_t st[MAXE];
    u64 wmask[MAXE];
    Witness wit[MAXE];
    std::vector<int> dirty, order;
    std::vector<Log> log;

    void clearMove() { removed.clear(); added.clear(); dirty.clear(); log.clear(); }

    void rawAdd(int id) {
        adj[EU[id]] |= bit(EV[id]); adj[EV[id]] |= bit(EU[id]);
        pos[id] = m; list[m++] = id; st[id] = IN;
    }
    void rawRemove(int id) {
        adj[EU[id]] &= ~bit(EV[id]); adj[EV[id]] &= ~bit(EU[id]);
        const int last = list[--m];
        list[pos[id]] = last; pos[last] = pos[id];
    }
    void tryAdd(int id) {
        if (findQ3(adj, EU[id], EV[id], wit[id], wmask[id])) st[id] = BLOCKED;
        else { rawAdd(id); added.push_back(id); }
    }
    static bool uses(const Witness& w, int x, int y) {
        int px = 0, py = 0;
        for (int q = 0; q < 8; ++q) { if (w.x[q] == x) px = q; if (w.x[q] == y) py = q; }
        const int d = px ^ py;
        return (d & (d - 1)) == 0;
    }
};

// ---------------------------------------------------------------- initial orders
// Styles: 0 uniform; 1..4 that many hub vertices first (graphs with few hubs are strong for small n);
// 5 random balanced bipartition first; 6 vertex by vertex.
static constexpr int STYLES = 7;

static std::vector<int> makeOrder(int style, Rng& rng, const std::vector<int>& first) {
    std::vector<int> perm(N), ord(E), key(E, 0), out;
    for (int i = 0; i < N; ++i) perm[i] = i;
    for (int i = 0; i < E; ++i) ord[i] = i;
    rng.shuffle(perm.data(), N);  // perm[v] = random rank of v
    rng.shuffle(ord.data(), E);
    for (int id = 0; id < E; ++id) {
        const int a = perm[EU[id]], b = perm[EV[id]];
        if (style >= 1 && style <= 4) key[id] = std::min(a, b) < style ? 0 : 1;
        else if (style == 5) key[id] = ((a ^ b) & 1) ? 0 : 1;
        else if (style == 6) key[id] = std::max(a, b);
    }
    std::stable_sort(ord.begin(), ord.end(), [&](int x, int y) { return key[x] < key[y]; });
    std::vector<char> seen(E, 0);
    out.reserve(E);
    for (int id : first) if (!seen[id]) { seen[id] = 1; out.push_back(id); }
    for (int id : ord) if (!seen[id]) out.push_back(id);
    return out;
}

// ---------------------------------------------------------------- worker
static void worker(int tid, u64 seed, const std::vector<int>& seedIds, Shared& sh) {
    Rng rng(seed);
    State g;
    enum Mode { SA, LAHC, TABU };
    const Mode mode = Mode(tid % 3);
    int style = tid % STYLES;

    std::vector<int> best;  // best of the current run
    std::vector<long long> tabu(E, 0);
    long long it = 0, lastImprove = 0, cycleStart = 0;
    const long long stagnation = 30000 + 40LL * E;
    const long long cycle = 2 * stagnation;
    int kicks = 0;
    std::vector<int> hist(mode == LAHC ? 2000 : 1, 0);

    auto expired = [&] {
        if (sh.stop.load(std::memory_order_relaxed)) return true;
        if (Clock::now() < sh.deadline) return false;
        sh.stop.store(true);
        return true;
    };
    auto startRun = [&] {
        best = g.ids();
        sh.submit(best);
        std::fill(hist.begin(), hist.end(), g.m);
        lastImprove = cycleStart = it;
        kicks = 0;
    };
    auto freshStart = [&] {
        std::vector<int> top;
        for (int r = 0; r < 8; ++r) {
            g.build(makeOrder(style, rng, {}));
            if (r == 0 || g.m > int(top.size())) top = g.ids();
            if (expired()) break;
        }
        g.build(makeOrder(0, rng, top));
        startRun();
    };
    auto noPref = [](int) { return false; };

    // With a seed, three of every four threads start from it and the rest start fresh.
    if (!seedIds.empty() && tid % 4 != 3) {
        g.build(makeOrder(0, rng, seedIds));
        startRun();
    } else {
        freshStart();
    }

    while (true) {
        if ((it & 15) == 0 && expired()) break;
        ++it;
        if (g.m == 0 || g.m == E) break;  // nothing to exchange

        const int before = g.m;
        g.beginMove();
        const int r = rng.below(4096);
        if (r < 2) {
            // Occasional neighbourhood rebuild, still subject to the acceptance rule.
            const int v = rng.below(N);
            for (u64 s = g.adj[v]; s; s &= s - 1)
                if (rng.below(2)) g.removeEdge(EID[v][ctz(s)]);
            g.refill(rng, tabu, it, false, noPref);
        } else if (r < 2600) {
            // Remove one edge; it is re-added last, so any available swap is taken.
            g.removeEdge(g.list[rng.below(g.m)]);
            g.refill(rng, tabu, it, false, noPref);
        } else if (r < 3400) {
            // Force a chosen non-edge in by breaking up to two of its witnesses.
            int f = rng.below(E);
            while (g.isEdge(f)) f = rng.below(E);
            const int e1 = g.witnessEdge(f, rng);
            if (e1 >= 0) g.removeEdge(e1);
            if (g.refreshWitness(f)) {
                const int e2 = g.witnessEdge(f, rng);
                if (e2 >= 0) g.removeEdge(e2);
            }
            g.refill(rng, tabu, it, false, [f](int id) { return id == f; });
        } else {
            // Remove two edges, usually sharing a vertex.
            const int e1 = g.list[rng.below(g.m)];
            const int x = rng.below(2) ? EU[e1] : EV[e1];
            g.removeEdge(e1);
            if (g.m > 0) {
                int e2 = g.list[rng.below(g.m)];
                if (g.adj[x] && rng.below(4)) {
                    u64 s = g.adj[x];
                    for (int k = rng.below(popc(s)); k > 0; --k) s &= s - 1;
                    e2 = EID[x][ctz(s)];
                }
                g.removeEdge(e2);
            }
            g.refill(rng, tabu, it, false, noPref);
        }

        const int delta = g.m - before;
        bool accept = delta >= 0;
        if (mode == LAHC) {
            int& h = hist[std::size_t(it) % hist.size()];
            if (!accept) accept = g.m >= h;
            h = accept ? g.m : before;
        } else if (!accept) {
            double T = 0.13;  // tabu mode: mostly plateau moves
            if (mode == SA) {
                const double x = double((it - cycleStart) % cycle) / double(cycle);
                T = 0.45 * std::pow(0.10 / 0.45, x);
            }
            accept = rng.unit() < std::exp(delta / T);
        }
        if (!accept) {
            g.undo();
        } else {
            const int tenure = mode == TABU ? 40 + g.m / 2 : 10;
            for (int id : g.removed)
                if (!g.isEdge(id)) tabu[id] = it + tenure + rng.below(tenure);
        }

        if (g.m > int(best.size())) {
            best = g.ids();
            sh.submit(best);
            lastImprove = it;
            kicks = 0;
        }
        if (it - lastImprove < stagnation * (mode == SA ? 2 : 1)) continue;

        // Stagnated: kick, or after enough kicks restart elsewhere.
        lastImprove = cycleStart = it;
        if (++kicks > 12) {
            const std::vector<int> global = sh.snapshot();
            if (rng.below(2) && int(best.size()) < int(global.size())) {
                g.build(makeOrder(0, rng, global));
                startRun();
            } else {
                style = rng.below(STYLES);
                freshStart();
            }
            continue;
        }
        if (g.m < int(best.size()) - 2 || rng.below(3) == 0) g.build(makeOrder(0, rng, best));
        const int rounds = 1 + rng.below(1 + kicks / 3);
        for (int q = 0; q < rounds; ++q) {
            const int v = rng.below(N);
            int w = rng.below(N);
            if (w == v) w = (w + 1) % N;
            const bool clone = rng.below(2) != 0;
            const int keep = clone ? 0 : rng.below(60);
            const u64 target = clone ? g.adj[w] & ~bit(v) : 0;
            g.beginMove();
            for (u64 s = g.adj[v]; s; s &= s - 1)
                if (rng.below(100) >= keep) g.removeEdge(EID[v][ctz(s)]);
            // Either rebuild v's neighbourhood at random or steer it towards a copy of N(w).
            g.refill(rng, tabu, it, true, [=](int id) {
                return (EU[id] == v && (target >> EV[id] & 1)) || (EV[id] == v && (target >> EU[id] & 1));
            });
        }
        std::fill(hist.begin(), hist.end(), g.m);
        if (g.m > int(best.size())) { best = g.ids(); sh.submit(best); }
    }
}

// ---------------------------------------------------------------- main
static bool parseNum(const char* s, double& out) {
    char* end = nullptr;
    out = std::strtod(s, &end);
    return end != s && *end == '\0' && std::isfinite(out);
}

int main(int argc, char** argv) {
    double dn = 0, secs = 0, dt = 0;
    if (argc < 5 || argc > 6 || !parseNum(argv[1], dn) || !parseNum(argv[2], secs) || !parseNum(argv[3], dt) ||
        dn < 1 || dn > MAXN || dn != std::floor(dn) || secs < 0 || secs > 1e8 ||
        dt < 1 || dt > 4096 || dt != std::floor(dt)) {
        std::fprintf(stderr, "usage: %s <n 1..64> <seconds> <threads> <out_file> [seed_file]\n", argv[0]);
        return 1;
    }
    initPairs(int(dn));
    const int threads = int(dt);

    std::vector<int> seedIds;
    if (argc == 6) {
        std::ifstream in(argv[5]);
        long long sn = 0, sm = 0, u = 0, v = 0, read = 0;
        if (!(in >> sn >> sm)) {
            std::fprintf(stderr, "error: cannot read seed file %s\n", argv[5]);
            return 1;
        }
        // Edges outside 0..n-1 are skipped; edges that would complete a Q_3 are dropped by the greedy pass.
        while (read < sm && in >> u >> v) {
            ++read;
            if (u >= 0 && v >= 0 && u < N && v < N && u != v) seedIds.push_back(EID[u][v]);
        }
        if (read != sm) std::fprintf(stderr, "warning: seed header says %lld edges, read %lld\n", sm, read);
        std::fprintf(stderr, "seed: n=%lld, %zu usable edges\n", sn, seedIds.size());
    }

    Shared sh;
    sh.outFile = argv[4];
    sh.start = Clock::now();
    sh.deadline = sh.start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(secs));

    const u64 base = u64(std::chrono::system_clock::now().time_since_epoch().count());
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t)
        pool.emplace_back(worker, t, base + 0x9e3779b97f4a7c15ULL * u64(t + 1), std::cref(seedIds), std::ref(sh));
    for (auto& t : pool) t.join();

    std::printf("n=%d best_m=%d file=%s\n", N, sh.best.load(), sh.outFile.c_str());
    return 0;
}
