// solve_536.cpp - Erdos Problem #536 (OEIS A401118)
// Large A in {1..N} with no distinct a,b,c in A having lcm(a,b)=lcm(b,c)=lcm(a,c).
// Build: g++ -O3 -march=native -std=c++17 -pthread solve_536.cpp -o solve_536
// Usage: ./solve_536 <N> <seconds> <threads> <out_file>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <numeric>
#include <thread>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    uint64_t next() {  // splitmix64
        uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    uint32_t below(uint32_t n) { return (uint32_t)(((next() >> 32) * (uint64_t)n) >> 32); }
    double unit() { return ((next() >> 11) + 1) * (1.0 / 9007199254740992.0); }  // (0,1]
};

struct Inc { uint16_t u, w; uint32_t id; };  // the other two vertices, and the triple's id
struct Triple { uint16_t v[3]; };

struct Hypergraph {
    int n = 0;
    std::vector<Triple> triples;
    std::vector<size_t> off;
    std::vector<Inc> inc;
    const Inc* begin(int v) const { return inc.data() + off[v]; }
    const Inc* end(int v) const { return inc.data() + off[v + 1]; }
    size_t deg(int v) const { return off[v + 1] - off[v]; }
};

// Group all pairs by lcm, then list the triangles inside each group.
static void buildHypergraph(int n, int threads, Hypergraph& H) {
    H.n = n;
    // Pairs are split into L-ranges so each range can be sorted independently.
    // Key layout: L (32 bits) | a (16) | b (16); L <= N(N-1) < 2^32 for N <= 65535.
    const int T = std::max(1, threads);
    const int B = 256;
    const uint64_t maxL = (uint64_t)n * n + 1;
    auto bucketOf = [&](uint64_t L) {  // sqrt spacing: small L are denser
        int b = (int)(std::sqrt((double)L / (double)maxL) * B);
        return std::min(b, B - 1);
    };
    std::vector<std::vector<std::vector<uint64_t>>> part(T, std::vector<std::vector<uint64_t>>(B));
    {
        std::atomic<int> nextB{2};
        std::vector<std::thread> th;
        for (int t = 0; t < T; t++) th.emplace_back([&, t] {
            for (int b; (b = nextB.fetch_add(1)) <= n;)
                for (int a = 1; a < b; a++) {
                    uint64_t L = (uint64_t)(a / std::gcd(a, b)) * b;
                    part[t][bucketOf(L)].push_back(L << 32 | (uint64_t)a << 16 | (uint64_t)b);
                }
        });
        for (auto& x : th) x.join();
    }
    std::vector<std::vector<Triple>> found(B);
    {
        std::atomic<int> nextBucket{0};
        std::vector<std::thread> th;
        for (int t = 0; t < T; t++) th.emplace_back([&] {
            std::vector<uint64_t> e;
            std::vector<uint32_t> stamp(n + 1, 0);
            std::vector<uint32_t> start(n + 2, 0);
            uint32_t tick = 0;
            for (int k; (k = nextBucket.fetch_add(1)) < B;) {
                e.clear();
                for (auto& p : part) {
                    e.insert(e.end(), p[k].begin(), p[k].end());
                    std::vector<uint64_t>().swap(p[k]);
                }
                std::sort(e.begin(), e.end());
                for (size_t i = 0, j; i < e.size(); i = j) {
                    j = i + 1;
                    while (j < e.size() && (e[j] >> 32) == (e[i] >> 32)) j++;
                    if (j - i < 3) continue;
                    // Edges are sorted by (a,b): out-neighbours of a are contiguous.
                    for (size_t q = i; q < j; q++) {
                        int a = (e[q] >> 16) & 0xFFFF;
                        if (q == i || a != (int)((e[q - 1] >> 16) & 0xFFFF)) start[a] = (uint32_t)(q + 1);
                    }
                    for (size_t q = i, r; q < j; q = r) {
                        int a = (e[q] >> 16) & 0xFFFF;
                        ++tick;
                        for (r = q; r < j && (int)((e[r] >> 16) & 0xFFFF) == a; r++) stamp[e[r] & 0xFFFF] = tick;
                        if (r - q < 2) continue;
                        for (size_t x = q; x < r; x++) {
                            int b = e[x] & 0xFFFF;
                            if (!start[b]) continue;
                            for (size_t y = start[b] - 1; y < j && (int)((e[y] >> 16) & 0xFFFF) == b; y++) {
                                int c = e[y] & 0xFFFF;
                                if (stamp[c] == tick)
                                    found[k].push_back({{(uint16_t)a, (uint16_t)b, (uint16_t)c}});
                            }
                        }
                    }
                    for (size_t q = i; q < j; q++) start[(e[q] >> 16) & 0xFFFF] = 0;
                }
            }
        });
        for (auto& x : th) x.join();
    }
    for (auto& f : found) {
        H.triples.insert(H.triples.end(), f.begin(), f.end());
        std::vector<Triple>().swap(f);
    }
    H.off.assign(n + 2, 0);
    for (auto& t : H.triples) for (int v : t.v) H.off[v + 1]++;
    for (int v = 0; v <= n; v++) H.off[v + 1] += H.off[v];
    H.inc.resize(H.triples.size() * 3);
    std::vector<size_t> pos(H.off.begin(), H.off.end());
    for (uint32_t i = 0; i < H.triples.size(); i++) {
        auto& t = H.triples[i].v;
        H.inc[pos[t[0]]++] = {t[1], t[2], i};
        H.inc[pos[t[1]]++] = {t[0], t[2], i};
        H.inc[pos[t[2]]++] = {t[0], t[1], i};
    }
}

struct Shared {
    std::mutex mu;
    std::atomic<int> best{0};
    std::vector<uint8_t> sol;
    Clock::time_point t0, deadline;
    bool expired() const { return Clock::now() >= deadline; }
    void offer(const std::vector<uint8_t>& inA, int size, const char* who, int tid) {
        if (size <= best.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> g(mu);
        if (size <= best.load()) return;
        best = size;
        sol = inA;
        std::fprintf(stderr, "[%8.2fs] |A| = %d  (%s, thread %d)\n",
                     std::chrono::duration<double>(Clock::now() - t0).count(), size, who, tid);
    }
    int fetch(std::vector<uint8_t>& out) {
        std::lock_guard<std::mutex> g(mu);
        out = sol;
        return best.load();
    }
};

// A always valid. conf[v] = number of triples {v,u,w} with u,w both in A, so v outside A
// is free iff conf[v] == 0, and conf[v] == 0 for every v in A.
struct SetSearch {
    const Hypergraph& H;
    Shared& S;
    Rng rng;
    int tid, n, size = 0;
    std::vector<uint8_t> inA;
    std::vector<int> conf, pos, out, freed, cnt, removed, touched;
    std::vector<std::pair<int, int>> act;

    SetSearch(const Hypergraph& h, Shared& s, uint64_t seed, int t)
        : H(h), S(s), rng(seed), tid(t), n(h.n), inA(n + 1), conf(n + 1), pos(n + 1), cnt(n + 1) { clear(); }

    void clear() {
        size = 0;
        std::fill(inA.begin(), inA.end(), 0);
        std::fill(conf.begin(), conf.end(), 0);
        out.clear();
        freed.clear();
        for (int v = 1; v <= n; v++) { pos[v] = (int)out.size(); out.push_back(v); }
    }
    void add(int v) {
        inA[v] = 1;
        size++;
        int l = out.back();
        out[pos[v]] = l; pos[l] = pos[v]; out.pop_back();
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) {
            conf[p->w] += inA[p->u];
            conf[p->u] += inA[p->w];
        }
    }
    void remove(int v) {
        inA[v] = 0;
        size--;
        pos[v] = (int)out.size(); out.push_back(v);
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) {
            if (inA[p->u] && --conf[p->w] == 0 && !inA[p->w]) freed.push_back(p->w);
            if (inA[p->w] && --conf[p->u] == 0 && !inA[p->u]) freed.push_back(p->u);
        }
        if (conf[v] == 0) freed.push_back(v);
    }
    // Add whatever is still free among the recently freed vertices, in random order.
    void repack() {
        while (!freed.empty()) {
            int i = rng.below((uint32_t)freed.size()), v = freed[i];
            freed[i] = freed.back(); freed.pop_back();
            if (!inA[v] && conf[v] == 0) add(v);
        }
    }
    // Randomised min-degree greedy.
    void greedy(double noise) {
        clear();
        std::vector<std::pair<double, int>> ord;
        for (int v = 1; v <= n; v++) ord.push_back({(H.deg(v) + 1.0) * std::exp(noise * (rng.unit() - 0.5)), v});
        std::sort(ord.begin(), ord.end());
        for (auto& o : ord) if (conf[o.second] == 0) add(o.second);
    }
    void load(const std::vector<uint8_t>& s) {
        clear();
        for (int v = 1; v <= n; v++) if (s[v]) add(v);
        freed.assign(out.begin(), out.end());
        repack();
    }
    // Put into `removed` at most kmax members whose removal makes v free; false if none found.
    bool blockers(int v, int kmax) {
        removed.clear();
        int need = conf[v];
        const Inc* p = H.begin(v);
        if (kmax == 1) {  // one vertex must lie in every active triple
            int x = 0, y = 0;
            for (; need; ++p) {
                if (!(inA[p->u] & inA[p->w])) continue;
                if (need-- == conf[v]) { x = p->u; y = p->w; continue; }
                if (x != p->u && x != p->w) x = 0;
                if (y != p->u && y != p->w) y = 0;
                if (!(x | y)) return false;
            }
            removed.push_back(x && y ? ((rng.next() >> 63) ? x : y) : (x | y));
            return true;
        }
        act.clear(); touched.clear();
        for (; need; ++p) {
            if (!(inA[p->u] & inA[p->w])) continue;
            need--;
            act.push_back({p->u, p->w});
            if (!cnt[p->u]++) touched.push_back(p->u);
            if (!cnt[p->w]++) touched.push_back(p->w);
        }
        while (!act.empty() && (int)removed.size() < kmax) {
            int bv = 0, bc = 0, ties = 0;
            for (int x : touched) {
                if (cnt[x] > bc) { bc = cnt[x]; bv = x; ties = 1; }
                else if (cnt[x] == bc && bc && rng.below(++ties) == 0) bv = x;
            }
            if ((size_t)bc * (kmax - removed.size()) < act.size()) break;
            removed.push_back(bv);
            for (size_t i = 0; i < act.size();) {
                if (act[i].first == bv || act[i].second == bv) {
                    cnt[act[i].first]--; cnt[act[i].second]--;
                    act[i] = act.back(); act.pop_back();
                } else i++;
            }
        }
        for (int x : touched) cnt[x] = 0;
        return act.empty();
    }
    // Force v into A, evicting `removed`, then refill.
    void exchange(int v) {
        freed.clear();
        for (int x : removed) remove(x);
        add(v);
        repack();
    }
    void ruin(int k) {
        std::vector<int> mem;
        for (int v = 1; v <= n; v++) if (inA[v] && H.deg(v)) mem.push_back(v);
        freed.clear();
        for (int i = 0; i < k && !mem.empty(); i++) {
            int a = rng.below((uint32_t)mem.size()), b = rng.below((uint32_t)mem.size());
            if (H.deg(mem[b]) > H.deg(mem[a])) a = b;  // biased to high degree
            remove(mem[a]);
            mem[a] = mem.back(); mem.pop_back();
        }
        repack();
    }
    // Annealing over k-for-1 exchanges (k = 1 are plateau moves, freed vertices give gains).
    void run() {
        greedy(1.0);
        S.offer(inA, size, "greedy", tid);
        double cycle = 2.0;
        std::vector<uint8_t> tmp;
        while (!S.expired()) {
            auto c0 = Clock::now();
            double left = std::chrono::duration<double>(S.deadline - c0).count();
            double len = std::min(cycle, left);
            if (left - len < 0.5 * cycle) len = left;
            if (len <= 0) break;
            double hot = 0.30 + 0.25 * rng.unit(), cold = 0.09, T = hot;
            for (uint64_t it = 0;; it++) {
                if ((it & 255) == 0) {
                    double f = std::chrono::duration<double>(Clock::now() - c0).count() / len;
                    if (f >= 1) break;
                    T = hot * std::pow(cold / hot, f);
                }
                if (out.empty()) break;
                int v = out[rng.below((uint32_t)out.size())];
                if (conf[v] == 0) { add(v); }
                else {
                    int kmax = 1 + (int)std::min(6.0, -T * std::log(rng.unit()));
                    if (!blockers(v, kmax)) continue;
                    exchange(v);
                }
                if (size > S.best.load(std::memory_order_relaxed)) S.offer(inA, size, "anneal", tid);
            }
            if (out.empty()) break;
            cycle = std::min(cycle * 1.6, 120.0);
            uint32_t r = rng.below(4);
            if (r == 0) greedy(1.5);
            else if (r == 1) { S.fetch(tmp); load(tmp); ruin(1 + rng.below(1 + size / 20)); }
            else ruin(1 + rng.below(1 + size / 10));
        }
    }
};

// Weighted hitting-set local search on C = complement of A (every triple must meet C).
// Works at a target size one better than the best found, allowing violated triples.
struct CoverSearch {
    const Hypergraph& H;
    Shared& S;
    Rng rng;
    int tid, n;
    std::vector<uint8_t> inA, canAdd;
    std::vector<int> cover, pos, weight, upos;
    std::vector<int64_t> score;  // in C: weight hit only by v; in A: weight of violated triples at v
    std::vector<uint64_t> stamp;
    std::vector<uint32_t> bad;

    CoverSearch(const Hypergraph& h, Shared& s, uint64_t seed, int t)
        : H(h), S(s), rng(seed), tid(t), n(h.n), inA(n + 1), canAdd(n + 1, 1), pos(n + 1),
          weight(h.triples.size(), 1), upos(h.triples.size(), -1), score(n + 1), stamp(n + 1) {}

    void toA(int v) {  // take v out of the cover
        inA[v] = 1;
        int l = cover.back();
        cover[pos[v]] = l; pos[l] = pos[v]; cover.pop_back();
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) {
            int a = inA[p->u], b = inA[p->w];
            if (!(a | b)) continue;
            int wt = weight[p->id];
            if (a & b) {
                upos[p->id] = (int)bad.size(); bad.push_back(p->id);
                score[p->u] += wt; score[p->w] += wt;
            } else score[a ? p->w : p->u] += wt;
        }
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) canAdd[p->u] = canAdd[p->w] = 1;
    }
    void toCover(int v) {
        inA[v] = 0;
        pos[v] = (int)cover.size(); cover.push_back(v);
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) {
            int a = inA[p->u], b = inA[p->w];
            if (!(a | b)) continue;
            int wt = weight[p->id];
            if (a & b) {
                uint32_t l = bad.back();
                bad[upos[p->id]] = l; upos[l] = upos[p->id]; bad.pop_back(); upos[p->id] = -1;
                score[p->u] -= wt; score[p->w] -= wt;
            } else score[a ? p->w : p->u] -= wt;
        }
        for (const Inc *p = H.begin(v), *e = H.end(v); p != e; ++p) canAdd[p->u] = canAdd[p->w] = 1;
    }
    int cheapest(int tabu) {
        int b = 0;
        for (int v : cover) {
            if (v == tabu) continue;
            if (!b || score[v] < score[b] || (score[v] == score[b] && stamp[v] < stamp[b])) b = v;
        }
        return b;
    }
    void init(const std::vector<uint8_t>& s) {
        cover.clear(); bad.clear();
        std::fill(weight.begin(), weight.end(), 1);
        std::fill(upos.begin(), upos.end(), -1);
        std::fill(score.begin(), score.end(), 0);
        std::fill(canAdd.begin(), canAdd.end(), 1);
        inA = s;
        for (int v = 1; v <= n; v++) {
            stamp[v] = rng.below(1024);
            if (!inA[v]) { pos[v] = (int)cover.size(); cover.push_back(v); }
        }
        for (uint32_t i = 0; i < H.triples.size(); i++) {
            int c = 0, last = 0;
            for (int v : H.triples[i].v) if (!inA[v]) { c++; last = v; }
            if (c == 1) score[last]++;
        }
    }
    void run() {
        {
            SetSearch g(H, S, rng.next(), tid);
            g.greedy(1.0);
            S.offer(g.inA, g.size, "greedy", tid);
            init(g.inA);
        }
        int tabu = 0;
        for (uint64_t it = 1024;; it++) {
            if ((it & 63) == 0 && S.expired()) return;
            while (bad.empty()) {
                S.offer(inA, n - (int)cover.size(), "cover", tid);
                if (cover.empty()) return;
                int v = cheapest(0);
                toA(v); stamp[v] = it;
            }
            // Keep up with improvements made elsewhere by lowering the target size.
            while ((int)cover.size() > 1 && n - (int)cover.size() < S.best.load(std::memory_order_relaxed) + 1) {
                int v = cheapest(0);
                toA(v); stamp[v] = it;
            }
            int v = cheapest(tabu);
            if (v) { toA(v); stamp[v] = it; canAdd[v] = 0; }
            const Triple& t = H.triples[bad[rng.below((uint32_t)bad.size())]];
            int b = 0;
            for (int x : t.v)
                if (canAdd[x] && (!b || score[x] > score[b] || (score[x] == score[b] && stamp[x] < stamp[b]))) b = x;
            if (!b) b = t.v[rng.below(3)];
            toCover(b); stamp[b] = it; tabu = b;
            for (uint32_t id : bad) {
                weight[id]++;
                for (int x : H.triples[id].v) score[x]++;
            }
        }
    }
};

// Independent check, straight from the definition; shares nothing with the enumeration.
// For fixed a, sort later elements by lcm(a,x); only equal values can complete a triple.
static bool verify(const std::vector<int>& A, int n) {
    for (size_t i = 0; i < A.size(); i++)
        if (A[i] < 1 || A[i] > n || (i && A[i] <= A[i - 1])) return false;
    auto lcm64 = [](uint64_t x, uint64_t y) { return x / std::gcd(x, y) * y; };
    std::vector<std::pair<uint64_t, int>> g;
    for (size_t i = 0; i < A.size(); i++) {
        g.clear();
        for (size_t j = i + 1; j < A.size(); j++) g.push_back({lcm64(A[i], A[j]), A[j]});
        std::sort(g.begin(), g.end());
        for (size_t x = 0; x < g.size(); x++)
            for (size_t y = x + 1; y < g.size() && g[y].first == g[x].first; y++)
                if (lcm64(g[x].second, g[y].second) == g[x].first) {
                    std::fprintf(stderr, "VIOLATION: %d %d %d\n", A[i], g[x].second, g[y].second);
                    return false;
                }
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s <N> <seconds> <threads> <out_file>\n", argv[0]);
        return 2;
    }
    const int n = std::atoi(argv[1]);
    const double seconds = std::atof(argv[2]);
    const int threads = std::max(1, std::atoi(argv[3]));
    if (n < 1 || n > 65535 || !(seconds >= 0)) {
        std::fprintf(stderr, "need 1 <= N <= 65535 and seconds >= 0\n");
        return 2;
    }
    Shared S;
    S.t0 = Clock::now();
    Hypergraph H;
    buildHypergraph(n, threads, H);
    int isolated = 0;
    for (int v = 1; v <= n; v++) isolated += H.deg(v) == 0;
    std::fprintf(stderr, "N=%d: %zu forbidden triples, %d unconstrained vertices, built in %.2fs\n", n,
                 H.triples.size(), isolated, std::chrono::duration<double>(Clock::now() - S.t0).count());
    S.sol.assign(n + 1, 0);
    // The time budget covers the search, after enumeration.
    S.deadline = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));

    uint64_t seed = (uint64_t)std::chrono::system_clock::now().time_since_epoch().count();
    std::vector<std::thread> th;
    for (int t = 0; t < threads; t++) th.emplace_back([&, t] {
        uint64_t sd = Rng(seed + 1000003ULL * t).next();
        // The weighted cover search is much the stronger; every 4th thread anneals for diversity.
        if (t % 4 == 3) SetSearch(H, S, sd, t).run();
        else CoverSearch(H, S, sd, t).run();
    });
    for (auto& x : th) x.join();

    std::vector<int> A;
    for (int v = 1; v <= n; v++) if (S.sol[v]) A.push_back(v);
    if (!verify(A, n)) {
        std::fprintf(stderr, "verification FAILED, nothing written\n");
        return 1;
    }
    FILE* f = std::fopen(argv[4], "w");
    if (!f) { std::perror(argv[4]); return 1; }
    std::fprintf(f, "%d %zu\n", n, A.size());
    for (size_t i = 0; i < A.size(); i++) std::fprintf(f, "%s%d", i ? " " : "", A[i]);
    std::fprintf(f, "\n");
    if (std::fclose(f) != 0) { std::perror(argv[4]); return 1; }
    std::fprintf(stderr, "verified: N=%d |A|=%zu written to %s\n", n, A.size(), argv[4]);
    return 0;
}
