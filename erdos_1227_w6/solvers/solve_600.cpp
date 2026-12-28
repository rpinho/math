// solve_600.cpp - Erdos Problem #600 (r = 2), Ruzsa-Szemeredi (6,3)-problem.
// Maximise the number T of triangles in a graph on n <= 64 vertices in which
// every edge lies in exactly one triangle.
//
// Build: g++ -O3 -march=native -std=c++17 -pthread solve_600.cpp -o solve_600
// Usage: ./solve_600 <n> <seconds> <threads> <out_file>
//
// Fact used throughout: a triangle abc can be added iff a, b, c are pairwise at
// distance >= 3. With F = {pairs at distance >= 3}, the addable triangles are
// exactly the triangles of F, so they are enumerated with bitmasks.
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

static inline int ctz(u64 x) { return __builtin_ctzll(x); }
static inline int pop(u64 x) { return __builtin_popcountll(x); }
static inline u64 bit(int v) { return 1ULL << v; }

struct Rng {
    u64 s[4];
    static u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    explicit Rng(u64 seed) {
        for (auto& w : s) {
            seed += 0x9E3779B97F4A7C15ULL;
            u64 z = seed;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
            w = z ^ (z >> 31);
        }
    }
    u64 next() {
        u64 r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
        s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3];
        s[2] ^= t; s[3] = rotl(s[3], 45);
        return r;
    }
    int below(int n) { return int(((next() >> 32) * u64(n)) >> 32); }
    double real() { return double(next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Tri { uint8_t a, b, c; };

static int N;       // number of vertices
static u64 ALL;     // mask of all vertices
static Clock::time_point DEADLINE;
static std::atomic<bool> stopFlag{false};

static bool timeUp() {
    if (stopFlag.load(std::memory_order_relaxed)) return true;
    if (Clock::now() >= DEADLINE) {
        stopFlag.store(true, std::memory_order_relaxed);
        return true;
    }
    return false;
}

static const int MAXT = 700;  // T <= C(64,2)/3 = 672

struct State {
    int T = 0;
    int freeTop = 0;
    u64 adj[64];
    int16_t own[64][64];   // slot of the triangle owning an edge (valid if edge present)
    Tri tri[MAXT];
    int16_t act[MAXT];     // active slots
    int16_t pos[MAXT];     // slot -> index in act
    int16_t freeSlots[MAXT];

    State() { clear(); }
    void clear() {
        T = 0;
        std::memset(adj, 0, sizeof adj);
        std::memset(own, -1, sizeof own);
        std::memset(tri, 0, sizeof tri);
        std::memset(act, 0, sizeof act);
        std::memset(pos, 0, sizeof pos);
        freeTop = MAXT;
        for (int i = 0; i < MAXT; i++) freeSlots[i] = int16_t(MAXT - 1 - i);
    }
    bool canAdd(int a, int b, int c) const {
        return !((adj[a] >> b) & 1) && !((adj[b] >> c) & 1) && !((adj[a] >> c) & 1) &&
               !(adj[a] & adj[b]) && !(adj[b] & adj[c]) && !(adj[a] & adj[c]);
    }
    int add(int a, int b, int c) {
        int s = freeSlots[--freeTop];
        tri[s] = {uint8_t(a), uint8_t(b), uint8_t(c)};
        pos[s] = int16_t(T);
        act[T++] = int16_t(s);
        adj[a] |= bit(b) | bit(c);
        adj[b] |= bit(a) | bit(c);
        adj[c] |= bit(a) | bit(b);
        own[a][b] = own[b][a] = own[a][c] = own[c][a] = own[b][c] = own[c][b] = int16_t(s);
        return s;
    }
    Tri removeSlot(int s) {
        Tri t = tri[s];
        adj[t.a] &= ~(bit(t.b) | bit(t.c));
        adj[t.b] &= ~(bit(t.a) | bit(t.c));
        adj[t.c] &= ~(bit(t.a) | bit(t.b));
        int p = pos[s], last = act[--T];
        act[p] = int16_t(last);
        pos[last] = int16_t(p);
        freeSlots[freeTop++] = int16_t(s);
        return t;
    }
    void freeGraph(u64* F) const {
        for (int a = 0; a < N; a++) {
            u64 blocked = adj[a] | bit(a);
            for (u64 m = adj[a]; m; m &= m - 1) blocked |= adj[ctz(m)];
            F[a] = ALL & ~blocked;
        }
    }
    std::vector<Tri> list() const {
        std::vector<Tri> v;
        v.reserve(size_t(T));
        for (int i = 0; i < T; i++) v.push_back(tri[act[i]]);
        return v;
    }
    void load(const std::vector<Tri>& v) {
        clear();
        for (const Tri& t : v)
            if (canAdd(t.a, t.b, t.c)) add(t.a, t.b, t.c);
    }
};

// ---------------------------------------------------------------- global best
static std::mutex bestMutex;
static std::vector<Tri> bestTris;
static std::atomic<int> bestT{0};

static void report(const State& S) {
    if (S.T <= bestT.load(std::memory_order_relaxed)) return;
    std::lock_guard<std::mutex> lock(bestMutex);
    if (S.T <= bestT.load()) return;
    bestTris = S.list();
    bestT.store(S.T);
}
static std::vector<Tri> globalBest() {
    std::lock_guard<std::mutex> lock(bestMutex);
    return bestTris;
}

// ---------------------------------------------------------------- greedy fill
// Adds triangles until the set is maximal. If smart, choose the triangle that
// blocks the fewest currently free pairs (exact count), random tie-breaking.
static void fill(State& S, Rng& rng, bool smart) {
    u64 F[64];
    for (;;) {
        S.freeGraph(F);
        int bestScore = 1 << 30, ties = 0;
        Tri pick{0, 0, 0};
        for (int a = 0; a < N; a++) {
            for (u64 mb = F[a] & ~(bit(a) | (bit(a) - 1)); mb; mb &= mb - 1) {
                int b = ctz(mb);
                for (u64 mc = F[a] & F[b] & ~(bit(b) | (bit(b) - 1)); mc; mc &= mc - 1) {
                    int c = ctz(mc);
                    int score = 0;
                    if (smart)
                        score = pop(F[a] & (S.adj[b] | S.adj[c])) +
                                pop(F[b] & (S.adj[a] | S.adj[c])) +
                                pop(F[c] & (S.adj[a] | S.adj[b]));
                    if (score < bestScore) { bestScore = score; ties = 0; }
                    if (score == bestScore && rng.below(++ties) == 0)
                        pick = {uint8_t(a), uint8_t(b), uint8_t(c)};
                }
            }
        }
        if (!ties) return;
        S.add(pick.a, pick.b, pick.c);
    }
}

static void randomGreedy(State& S, Rng& rng) {
    S.clear();
    int tries = 20 * N;
    while (tries-- > 0) {  // cheap random phase before exhaustive completion
        int a = rng.below(N), b = rng.below(N), c = rng.below(N);
        if (a != b && b != c && a != c && S.canAdd(a, b, c)) S.add(a, b, c);
    }
    fill(S, rng, false);
}

// ------------------------------------------- insertion/ejection annealing
// Move: force a random triangle in, ejecting a hitting set of the triangles that
// conflict with it. Ejecting 1 is a plateau move; ejecting k costs k-1.
struct Ejector {
    int cnt = 0;
    int slots[8];
    bool has(int s) const {
        for (int i = 0; i < cnt; i++) if (slots[i] == s) return true;
        return false;
    }
    bool pair(const State& S, int a, int b, int limit, u64 rnd) {
        for (u64 m = S.adj[a] & S.adj[b]; m; m &= m - 1) {
            int x = ctz(m);
            int s1 = S.own[a][x], s2 = S.own[b][x];
            if (has(s1) || has(s2)) continue;
            if (cnt >= limit) return false;
            slots[cnt++] = (rnd & 1) ? s1 : s2;
            rnd >>= 1;
        }
        return true;
    }
    bool compute(const State& S, int a, int b, int c, int limit, u64 rnd) {
        cnt = 0;
        const int e[3][2] = {{a, b}, {b, c}, {a, c}};
        for (auto& p : e)
            if ((S.adj[p[0]] >> p[1]) & 1) {
                int s = S.own[p[0]][p[1]];
                if (has(s)) continue;
                if (cnt >= limit) return false;
                slots[cnt++] = s;
            }
        return pair(S, a, b, limit, rnd) && pair(S, b, c, limit, rnd >> 20) &&
               pair(S, a, c, limit, rnd >> 40);
    }
};

static void anneal(State& S, Rng& rng, double t0, double t1, u64 steps, State& best) {
    best = S;
    report(S);
    const u64 BLOCK = 4096;
    u64 blocks = std::max<u64>(1, steps / BLOCK);
    Ejector ej;
    for (u64 bl = 0; bl < blocks; bl++) {
        if (timeUp()) break;
        double temp = t0 * std::pow(t1 / t0, double(bl) / double(blocks));
        uint32_t p[3];
        for (int k = 0; k < 3; k++) p[k] = uint32_t(4294967295.0 * std::exp(-(k + 1) / temp));
        for (u64 i = 0; i < BLOCK; i++) {
            u64 r = rng.next();
            int a = int(((r & 0xFFFFF) * u64(N)) >> 20);
            int b = int((((r >> 20) & 0xFFFFF) * u64(N)) >> 20);
            int c = int((((r >> 40) & 0xFFFFF) * u64(N)) >> 20);
            if (a == b || b == c || a == c) continue;
            // Reinserting a triangle that is already present is a no-op.
            if (((S.adj[a] >> b) & 1) && ((S.adj[b] >> c) & 1) && ((S.adj[a] >> c) & 1)) continue;
            u64 r2 = rng.next();
            uint32_t q = uint32_t(r2);
            int limit = 1 + (q < p[0]) + (q < p[1]) + (q < p[2]);
            // Low bits of r2 decided the limit; use a remix for side choices.
            if (!ej.compute(S, a, b, c, limit, (r2 >> 32) * 0x9E3779B97F4A7C15ULL)) continue;
            for (int k = 0; k < ej.cnt; k++) S.removeSlot(ej.slots[k]);
            S.add(a, b, c);
            if (ej.cnt) fill(S, rng, false);
            if (S.T > best.T) {
                best = S;
                report(S);
            }
        }
    }
}

// ------------------------------------------------------- explicit swaps
// Systematic 1-for-2: remove one triangle, look for two that fit.
static bool oneForTwo(State& S, Rng& rng) {
    std::vector<Tri> order = S.list();
    for (size_t i = order.size(); i > 1; i--) std::swap(order[i - 1], order[size_t(rng.below(int(i)))]);
    std::vector<Tri> cand;
    u64 F[64];
    for (const Tri& t : order) {
        if (timeUp()) return false;
        int before = S.T;
        S.removeSlot(S.own[t.a][t.b]);
        S.freeGraph(F);
        cand.clear();
        for (int a = 0; a < N; a++)
            for (u64 mb = F[a] & ~(bit(a) | (bit(a) - 1)); mb; mb &= mb - 1) {
                int b = ctz(mb);
                for (u64 mc = F[a] & F[b] & ~(bit(b) | (bit(b) - 1)); mc; mc &= mc - 1)
                    cand.push_back({uint8_t(a), uint8_t(b), uint8_t(ctz(mc))});
            }
        for (const Tri& c : cand) {
            S.add(c.a, c.b, c.c);
            fill(S, rng, false);
            if (S.T > before) return true;
            S.removeSlot(S.own[c.a][c.b]);
        }
        S.add(t.a, t.b, t.c);
    }
    return false;
}

// Randomised 2-for-3 on nearby triangles; equal-size repackings are kept.
static bool twoForThree(State& S, Rng& rng, int attempts) {
    for (int it = 0; it < attempts && S.T >= 2; it++) {
        if ((it & 63) == 0 && timeUp()) return false;
        int before = S.T;
        int s1 = S.act[rng.below(S.T)];
        Tri t1 = S.tri[s1];
        const int vs[3] = {t1.a, t1.b, t1.c};
        int v = vs[rng.below(3)];
        // Second triangle: incident to a random vertex within distance 1 of v.
        u64 nb = S.adj[v];
        for (int k = rng.below(pop(nb)); k > 0; k--) nb &= nb - 1;
        int w = rng.below(2) ? ctz(nb) : v;
        u64 nw = S.adj[w];
        for (int k = rng.below(pop(nw)); k > 0; k--) nw &= nw - 1;
        int s2 = S.own[w][ctz(nw)];
        if (s2 == s1) s2 = S.act[rng.below(S.T)];
        if (s2 == s1) continue;
        Tri t2 = S.tri[s2];
        S.removeSlot(s1);
        S.removeSlot(s2);
        std::vector<Tri> added;
        for (int rep = 0; rep < 4; rep++) {
            int base = S.T;
            fill(S, rng, rep == 0);
            if (S.T > before) return true;
            if (rep == 3 && S.T == before) break;  // accept sideways move
            added.clear();
            for (int i = base; i < S.T; i++) added.push_back(S.tri[S.act[i]]);
            for (const Tri& t : added) S.removeSlot(S.own[t.a][t.b]);
        }
        if (S.T < before) {
            S.add(t1.a, t1.b, t1.c);
            S.add(t2.a, t2.b, t2.c);
        }
    }
    return false;
}

static void polish(State& S, Rng& rng, State& best) {
    for (;;) {
        bool up = oneForTwo(S, rng) || twoForThree(S, rng, 400);
        if (S.T > best.T) { best = S; report(S); }
        if (!up || timeUp()) return;
    }
}

static void ruinRecreate(State& S, Rng& rng, int iters, State& best) {
    State save;
    for (int it = 0; it < iters && S.T > 0; it++) {
        if (timeUp()) return;
        save = S;
        int k = 2 + rng.below(std::max(2, std::min(12, S.T / 4)));
        int mode = rng.below(3);
        if (mode == 0) {                       // random triangles
            for (int i = 0; i < k && S.T; i++) S.removeSlot(S.act[rng.below(S.T)]);
        } else if (mode == 1) {                // everything at 1-2 vertices
            for (int i = 1 + rng.below(2); i > 0; i--) {
                int v = rng.below(N);
                while (S.adj[v]) S.removeSlot(S.own[v][ctz(S.adj[v])]);
            }
        } else {                               // triangles around one vertex
            int v = rng.below(N);
            u64 ball = S.adj[v] | bit(v);
            for (int i = S.T - 1; i >= 0 && k > 0; i--) {
                if (i >= S.T) continue;
                Tri t = S.tri[S.act[i]];
                if (((bit(t.a) | bit(t.b) | bit(t.c)) & ball) && rng.below(2)) {
                    S.removeSlot(S.act[i]);
                    k--;
                }
            }
        }
        fill(S, rng, rng.below(2) == 0);
        if (S.T > best.T) { best = S; report(S); }
        if (S.T < save.T && !(S.T == save.T - 1 && rng.below(200) == 0)) S = save;
    }
}

// ------------------------------------------------------- algebraic seeds
// Tripartite seed: parts X, Y, Z = Z_m, triangles (x, x+s, x+2s), s in a set
// free of non-trivial s1 + s2 = 2 s3 (mod m). canAdd() guards every insertion.
static void behrendSeed(State& S, Rng& rng) {
    S.clear();
    int m = N / 3 + ((N % 3) ? rng.below(2) : 0);
    if (m < 1) return;
    std::vector<int> bestSet, cur, order(static_cast<size_t>(m));
    for (int i = 0; i < m; i++) order[size_t(i)] = i;
    for (int rep = 0; rep < 2000; rep++) {
        for (int i = m; i > 1; i--) std::swap(order[size_t(i - 1)], order[size_t(rng.below(i))]);
        cur.clear();
        for (int s : order) {
            cur.push_back(s);
            bool ok = true;
            for (int x : cur) {
                for (int y : cur) {
                    for (int z : cur)
                        if (!(x == y && y == z) && (x + y - 2 * z + 2 * m) % m == 0) { ok = false; break; }
                    if (!ok) break;
                }
                if (!ok) break;
            }
            if (!ok) cur.pop_back();
        }
        if (cur.size() > bestSet.size()) bestSet = cur;
    }
    std::vector<int> label(static_cast<size_t>(3 * m));  // random choice of dropped vertices
    for (int i = 0; i < 3 * m; i++) label[size_t(i)] = i;
    for (int i = 3 * m; i > 1; i--) std::swap(label[size_t(i - 1)], label[size_t(rng.below(i))]);
    for (int s : bestSet)
        for (int x = 0; x < m; x++) {
            int a = label[size_t(x)], b = label[size_t(m + (x + s) % m)],
                c = label[size_t(2 * m + (x + 2 * s) % m)];
            if (a < N && b < N && c < N && S.canAdd(a, b, c)) S.add(a, b, c);
        }
    fill(S, rng, true);
}

// Annealing restricted to graphs invariant under a cyclic group Z_m acting on
// floor(N/m) (or fewer) blocks of size m, the remaining vertices being fixed.
struct SymSearch {
    State& S;
    Rng& rng;
    int m, moved;
    struct Op { bool added; Tri t; };
    std::vector<Op> log;
    bool isNew[MAXT];

    SymSearch(State& s, Rng& r, int m_, int blocks) : S(s), rng(r), m(m_), moved(m_ * blocks) {
        std::memset(isNew, 0, sizeof isNew);
    }
    int shift(int v, int k) const { return v >= moved ? v : v - v % m + (v % m + k) % m; }

    void orbit(Tri t, std::vector<Tri>& out) const {
        out.clear();
        u64 first = bit(t.a) | bit(t.b) | bit(t.c);
        for (int k = 0; k < m; k++) {
            Tri u{uint8_t(shift(t.a, k)), uint8_t(shift(t.b, k)), uint8_t(shift(t.c, k))};
            if (k && (bit(u.a) | bit(u.b) | bit(u.c)) == first) break;
            out.push_back(u);
        }
    }
    int removeOrbit(int slot) {
        std::vector<Tri> o;
        orbit(S.tri[slot], o);
        for (const Tri& t : o) {
            S.removeSlot(S.own[t.a][t.b]);
            log.push_back({false, t});
        }
        return int(o.size());
    }
    bool insertOrbit(const std::vector<Tri>& o, int maxRemoved) {
        int removed = 0;
        for (const Tri& t : o) {
            const int e[3][2] = {{t.a, t.b}, {t.b, t.c}, {t.a, t.c}};
            for (auto& p : e) {
                if (!((S.adj[p[0]] >> p[1]) & 1)) continue;
                int s = S.own[p[0]][p[1]];
                if (isNew[s]) return false;
                removed += removeOrbit(s);
                if (removed > maxRemoved) return false;
            }
            for (auto& p : e)
                while (u64 common = S.adj[p[0]] & S.adj[p[1]]) {
                    int x = ctz(common);
                    int s1 = S.own[p[0]][x], s2 = S.own[p[1]][x];
                    if (rng.next() >> 63) std::swap(s1, s2);
                    if (isNew[s1]) std::swap(s1, s2);
                    if (isNew[s1]) return false;
                    removed += removeOrbit(s1);
                    if (removed > maxRemoved) return false;
                }
            int s = S.add(t.a, t.b, t.c);
            isNew[s] = true;
            log.push_back({true, t});
        }
        return true;
    }
    void run(int steps, State& best) {
        std::vector<Tri> o;
        best = S;
        double t0 = 0.6 * m, t1 = 0.12 * m;
        for (int i = 0; i < steps; i++) {
            if ((i & 255) == 0 && timeUp()) break;
            double temp = t0 * std::pow(t1 / t0, double(i) / steps);
            int a = rng.below(N), b = rng.below(N), c = rng.below(N);
            if (a == b || b == c || a == c) continue;
            if (((S.adj[a] >> b) & 1) && ((S.adj[b] >> c) & 1) && ((S.adj[a] >> c) & 1)) continue;
            orbit({uint8_t(a), uint8_t(b), uint8_t(c)}, o);
            int slack = int(std::min(1000.0, -temp * std::log(rng.real() + 1e-300)));
            log.clear();
            bool ok = insertOrbit(o, int(o.size()) + slack);
            for (const Op& op : log)
                if (op.added && ((S.adj[op.t.a] >> op.t.b) & 1)) isNew[S.own[op.t.a][op.t.b]] = false;
            if (!ok) {
                for (size_t k = log.size(); k-- > 0;) {
                    const Tri& t = log[k].t;
                    if (log[k].added) S.removeSlot(S.own[t.a][t.b]);
                    else S.add(t.a, t.b, t.c);
                }
            } else if (S.T > best.T) {
                best = S;
                report(S);
            }
        }
    }
};

static void symmetricSeed(State& S, Rng& rng, State& best) {
    S.clear();
    int m = 2 + rng.below(std::max(1, N - 1));
    if (rng.below(3)) m = 2 + rng.below(std::max(1, N / 2));  // favour several blocks
    if (m > N) m = N;
    int blocks = N / m;
    if (blocks > 2 && rng.below(5) == 0) blocks--;
    SymSearch sym(S, rng, m, blocks);
    sym.run(20000 + 400000 / m, best);
    S = best;
    fill(S, rng, true);
    if (S.T > best.T) best = S;
    report(best);
}

// ---------------------------------------------------------------- worker
static void worker(int id, u64 seed) {
    Rng rng(seed);
    State S, best, tmp;
    u64 base = 1000000;  // annealing length, grows slowly with the cycle count
    for (int cycle = 0; !timeUp(); cycle++) {
        int mode = (id + cycle) % 5;
        u64 steps = base * (1 + u64(cycle) / 2) * (1 + u64(rng.below(4)));
        if (mode == 0 || mode == 3) {          // from scratch
            randomGreedy(S, rng);
            report(S);
            anneal(S, rng, 0.40, 0.11, steps, best);
        } else if (mode == 1) {                // best of several symmetric seeds
            best.clear();
            for (int i = 0; i < 12 && !timeUp(); i++) {
                symmetricSeed(S, rng, tmp);
                if (tmp.T > best.T) best = tmp;
            }
            S = best;
            anneal(S, rng, 0.17, 0.10, steps / 2, best);
        } else if (mode == 2) {                // Behrend / 3-AP-free seed
            behrendSeed(S, rng);
            anneal(S, rng, 0.05 + 0.20 * rng.real(), 0.10, steps / 2, best);
        } else {                               // intensify around the incumbent
            S.load(globalBest());
            fill(S, rng, true);
            anneal(S, rng, 0.14 + 0.08 * rng.real(), 0.10, steps / 2, best);
        }
        S = best;
        polish(S, rng, best);
        ruinRecreate(S, rng, 1500, best);
    }
}

// ------------------------------------------------- output and verification
using Edges = std::vector<std::pair<int, int>>;

static Edges edgesOf(const std::vector<Tri>& tris) {
    Edges e;
    for (const Tri& t : tris) {
        const int v[3] = {t.a, t.b, t.c};
        for (int i = 0; i < 3; i++)
            for (int j = i + 1; j < 3; j++) e.push_back({std::min(v[i], v[j]), std::max(v[i], v[j])});
    }
    std::sort(e.begin(), e.end());
    return e;
}

// Independent of the search state: rebuilds everything from the edge list.
static bool verify(int n, const Edges& e, size_t T) {
    if (e.size() != 3 * T) return false;
    std::vector<u64> adj(64, 0);
    for (size_t i = 0; i < e.size(); i++) {
        int u = e[i].first, v = e[i].second;
        if (u < 0 || u >= v || v >= n) return false;
        if (i && !(e[i - 1] < e[i])) return false;  // sorted, no duplicates
        adj[size_t(u)] |= bit(v);
        adj[size_t(v)] |= bit(u);
    }
    for (auto& p : e)
        if (pop(adj[size_t(p.first)] & adj[size_t(p.second)]) != 1) return false;
    size_t count = 0;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                if (((adj[size_t(a)] >> b) & 1) && ((adj[size_t(b)] >> c) & 1) && ((adj[size_t(a)] >> c) & 1))
                    count++;
    return count == T;
}

static bool writeFile(const std::string& path, int n, const Edges& e) {
    std::string tmp = path + ".tmp";
    FILE* f = std::fopen(tmp.c_str(), "w");
    if (!f) return false;
    bool ok = std::fprintf(f, "%d %zu\n", n, e.size()) > 0;
    for (auto& p : e) ok = std::fprintf(f, "%d %d\n", p.first, p.second) > 0 && ok;
    ok = std::fclose(f) == 0 && ok;
    return ok && std::rename(tmp.c_str(), path.c_str()) == 0;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <n> <seconds> <threads> <out_file>\n", argv[0]);
        return 2;
    }
    N = std::atoi(argv[1]);
    double seconds = std::atof(argv[2]);
    int threads = std::atoi(argv[3]);
    std::string out = argv[4];
    if (N < 1 || N > 64 || !(seconds > 0) || threads < 1) {
        std::fprintf(stderr, "need 1 <= n <= 64, seconds > 0, threads >= 1\n");
        return 2;
    }
    ALL = N == 64 ? ~0ULL : bit(N) - 1;
    auto start = Clock::now();
    DEADLINE = start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));

    std::vector<std::thread> pool;
    if (N >= 3) {
        u64 seed = u64(std::chrono::system_clock::now().time_since_epoch().count());
        for (int i = 0; i < threads; i++)
            pool.emplace_back(worker, i, seed + 0xD1342543DE82EF95ULL * u64(i + 1));
        int shown = 0;
        while (!timeUp()) {  // progress log and verified checkpoints
            std::this_thread::sleep_for(std::chrono::milliseconds(50));
            if (bestT.load() <= shown) continue;
            std::vector<Tri> b = globalBest();
            shown = int(b.size());
            Edges e = edgesOf(b);
            if (verify(N, e, b.size())) writeFile(out, N, e);
            std::fprintf(stderr, "[%8.2fs] n=%d T=%d\n",
                         std::chrono::duration<double>(Clock::now() - start).count(), N, shown);
        }
        for (auto& t : pool) t.join();
    }

    std::vector<Tri> b = globalBest();
    Edges e = edgesOf(b);
    if (!verify(N, e, b.size())) {
        std::fprintf(stderr, "VERIFICATION FAILED (n=%d, T=%zu)\n", N, b.size());
        return 1;
    }
    if (!writeFile(out, N, e)) {
        std::fprintf(stderr, "cannot write %s\n", out.c_str());
        return 1;
    }
    std::printf("n=%d T=%zu edges=%zu VERIFIED -> %s\n", N, b.size(), e.size(), out.c_str());
    return 0;
}
