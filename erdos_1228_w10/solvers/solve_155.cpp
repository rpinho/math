// Erdos Problem #155: lower bounds F(N) >= |S| from explicit Sidon sets S in {1,...,N}.
// (Sidon <=> all pairwise differences |a-b|, a != b, are distinct <=> Golomb ruler of span <= N-1.)
//
// Build: g++ -O3 -std=c++17 solvers/solve_155.cpp -o /tmp/solve_155
// Run:   /tmp/solve_155 [witness_dir=witnesses] [threads=8]     (from the project root)
//
// Pipeline for each N
//   1. Algebraic seeds: every Singer / Bose-Chowla / Ruzsa set for q <= QMAX, under every
//      multiplier u coprime to the modulus, cut to every cyclic window of length N.
//   2. Exchange repair: exhaustively remove r elements and insert r+1 (r = 0..6).
//   3. Tabu plateau walk: r-for-r swaps (r <= 3) through unvisited sets, each followed by step 2.
//      Full algebraic windows rarely admit such swaps, so walks start with 0-3 points dropped.
//   4. Simulated annealing at fixed size best+1, minimising repeated differences, multi-start
//      from algebraic, Erdos-Turan and random sets, each followed by conflict removal and step 2.
// All budgets are iteration counts and all RNG seeds are fixed, so the output does not depend on
// timing or on the thread count. The search is heuristic: it proves lower bounds only.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using std::vector;
using Set = vector<int>;  // strictly increasing elements of {1,...,N}
using Rng = std::mt19937_64;

static constexpr int QMAX = 64;
static int gThreads = 8;

// ---------------------------------------------------------------- verification
static bool isSidon(const Set& s, int N) {
    vector<char> seen(N, 0);
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] < 1 || s[i] > N || (i && s[i] <= s[i - 1])) return false;
        for (size_t j = 0; j < i; ++j) {
            char& c = seen[s[i] - s[j]];
            if (c) return false;
            c = 1;
        }
    }
    return true;
}

static int span(const Set& s) { return s.empty() ? 0 : s.back() - s.front(); }

// Larger first, then shorter span, then lexicographic: a total order, so results are reproducible.
static bool better(const Set& a, const Set& b) {
    if (a.size() != b.size()) return a.size() > b.size();
    if (span(a) != span(b)) return span(a) < span(b);
    return a < b;
}

static Set shifted(Set s, int delta) {
    for (int& x : s) x += delta;
    return s;
}

// ---------------------------------------------------------------- parallel loop
static void parallelFor(int n, const std::function<void(int)>& f) {
    std::atomic<int> next{0};
    vector<std::thread> pool;
    for (int t = 0; t < std::min(gThreads, n); ++t)
        pool.emplace_back([&] { for (int i; (i = next++) < n;) f(i); });
    for (auto& t : pool) t.join();
}

// ---------------------------------------------------------------- bitsets on [0, BITS)
static constexpr int WORDS = 17, BITS = 64 * WORDS;
struct Bits {
    uint64_t w[WORDS] = {};
    void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
    void clear(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    bool test(int i) const { return w[i >> 6] >> (i & 63) & 1; }
    int count() const {
        int c = 0;
        for (uint64_t x : w) c += __builtin_popcountll(x);
        return c;
    }
    void orShl(const Bits& a, int s) {  // *this |= a << s
        const int q = s >> 6, r = s & 63;
        if (r == 0) { for (int i = q; i < WORDS; ++i) w[i] |= a.w[i - q]; return; }
        w[q] |= a.w[0] << r;
        for (int i = q + 1; i < WORDS; ++i) w[i] |= a.w[i - q] << r | a.w[i - q - 1] >> (64 - r);
    }
    void orShr(const Bits& a, int s) {  // *this |= a >> s
        const int q = s >> 6, r = s & 63, m = WORDS - q;
        if (r == 0) { for (int i = 0; i < m; ++i) w[i] |= a.w[i + q]; return; }
        for (int i = 0; i + 1 < m; ++i) w[i] |= a.w[i + q] >> r | a.w[i + q + 1] << (64 - r);
        w[m - 1] |= a.w[WORDS - 1] >> r;
    }
};

// A Sidon set with its difference set D, and D mirrored so "s - d" is also a shift.
struct State {
    int N;
    Set s;  // unordered while editing
    Bits D, R;
    State(int N_, const Set& init) : N(N_) { for (int x : init) push(x); }
    void push(int x) {
        for (int y : s) { int d = std::abs(x - y); D.set(d); R.set(BITS - 1 - d); }
        s.push_back(x);
    }
    void pop() { eraseAt((int)s.size() - 1); }
    void eraseAt(int i) {
        const int x = s[i];
        s[i] = s.back();
        s.pop_back();
        for (int y : s) { int d = std::abs(x - y); D.clear(d); R.clear(BITS - 1 - d); }
    }
    bool fits(int x) const {  // exact test
        Bits fresh;
        for (int y : s) {
            const int d = std::abs(x - y);
            if (d == 0 || D.test(d) || fresh.test(d)) return false;
            fresh.set(d);
        }
        return true;
    }
    // Points whose differences to s avoid D. Midpoints of pairs are left to fits().
    Bits candidates() const {
        Bits bad;
        for (int y : s) { bad.set(y); bad.orShl(D, y); bad.orShr(R, BITS - 1 - y); }
        for (uint64_t& x : bad.w) x = ~x;
        bad.clear(0);
        for (int i = N + 1; i < BITS; ++i) {
            if ((i & 63) == 0) { bad.w[i >> 6] = 0; i += 63; } else bad.clear(i);
        }
        return bad;
    }
    Set sorted() const { Set t = s; std::sort(t.begin(), t.end()); return t; }
};

// ---------------------------------------------------------------- exchange repair
// Insert `need` mutually compatible points chosen from cand.
static bool insertPoints(State& st, Bits cand, int need) {
    if (need == 0) return true;
    if (cand.count() < need) return false;
    for (int w = 0; w < WORDS; ++w)
        while (cand.w[w]) {
            const int x = 64 * w + __builtin_ctzll(cand.w[w]);
            cand.clear(x);
            if (!st.fits(x)) continue;
            st.push(x);
            Bits next;
            if (need > 1) {
                next = st.candidates();
                for (int i = 0; i < WORDS; ++i) next.w[i] &= cand.w[i];
            }
            if (insertPoints(st, next, need - 1)) return true;
            st.pop();
        }
    return false;
}

// Remove every r-subset of base in turn; try to insert `add` points that were not in base.
static bool exchangeRec(const Set& base, State& st, int from, int r, int add) {
    if (r == 0) {
        Bits cand = st.candidates();
        for (int x : base) cand.clear(x);
        return insertPoints(st, cand, add);
    }
    for (int i = from; i + r <= (int)base.size(); ++i) {
        State next = st;
        next.eraseAt(int(std::find(next.s.begin(), next.s.end(), base[i]) - next.s.begin()));
        if (exchangeRec(base, next, i + 1, r - 1, add)) { st = next; return true; }
    }
    return false;
}

// Repeat remove-r / insert-(r+1) for r = 0..rmax until none applies.
static Set exchange(Set s, int N, int rmax) {
    for (int r = 0; r <= rmax && r <= (int)s.size();) {
        State st(N, s);
        if (exchangeRec(s, st, 0, r, r + 1)) { s = st.sorted(); r = 0; } else ++r;
    }
    return s;
}

// Tabu walk by random r-for-r swaps. Each new set is also repaired by exchange; the walk moves up
// to the repaired set only if that is unvisited, so it does not fall back to where it started.
static Set plateauWalk(Set s, const Set& parent, int N, int steps, Rng& rng, std::atomic<long>& moves) {
    Set best = s;
    std::set<Set> visited{s, parent};
    for (int step = 0; step < steps; ++step) {
        bool moved = false;
        for (int attempt = 0; attempt < 3000 && !moved; ++attempt) {
            const int r = 1 + int(rng() % 3);
            State st(N, s);
            for (int i = 0; i < r; ++i) st.eraseAt(int(rng() % st.s.size()));
            Bits cand = st.candidates();
            for (int x : s) cand.clear(x);
            if (cand.count() < r) continue;
            const int cut = 1 + int(rng() % N);  // random starting point, to diversify insertions
            Bits high = cand;
            for (int x = 1; x < cut; ++x) high.clear(x);
            if (!insertPoints(st, high, r) && !insertPoints(st, cand, r)) continue;
            Set t = st.sorted();
            if (visited.insert(t).second) { s = t; moved = true; }
        }
        if (!moved) break;
        ++moves;
        const Set up = exchange(s, N, 2);
        if (better(up, best)) best = up;
        if (visited.insert(up).second) s = up;
    }
    return best;
}

// ---------------------------------------------------------------- simulated annealing
// Fixed-size set, energy = sum_d max(0, count(d) - 1). Returns a valid Sidon set: the final state
// with the most conflicted elements removed, then repaired by exchange.
static Set anneal(Set s, int N, int k, long iters, double T0, double T1, Rng& rng) {
    auto unit = [&] { return double(rng() >> 11) * 0x1p-53; };
    vector<char> in(N + 1, 0);
    s.resize(std::min<size_t>(s.size(), k));
    for (int x : s) in[x] = 1;
    while ((int)s.size() < k) {
        const int x = 1 + int(rng() % N);
        if (!in[x]) { in[x] = 1; s.push_back(x); }
    }
    vector<int> cnt(N, 0);
    int E = 0;
    auto add = [&](int x, int skip) {
        for (int j = 0; j < k; ++j) if (j != skip) E += cnt[std::abs(x - s[j])]++ >= 1;
    };
    auto del = [&](int x, int skip) {
        for (int j = 0; j < k; ++j) if (j != skip) E -= --cnt[std::abs(x - s[j])] >= 1;
    };
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < i; ++j) E += cnt[std::abs(s[i] - s[j])]++ >= 1;

    Set low = s;
    int lowE = E;
    const double cool = std::pow(T1 / T0, 1024.0 / double(iters));
    double T = T0;
    for (long it = 0; it < iters && lowE > 0; ++it) {
        if ((it & 1023) == 1023) T *= cool;
        const int i = int(rng() % k), x = s[i];
        const int y = (rng() & 1) ? 1 + int(rng() % N) : x + int(rng() % 17) - 8;
        if (y < 1 || y > N || in[y]) continue;
        const int before = E;
        del(x, i);
        add(y, i);
        if (E <= before || unit() < std::exp((before - E) / T)) {
            in[x] = 0; in[y] = 1; s[i] = y;
            if (E < lowE) { lowE = E; low = s; }
        } else {
            del(y, i);
            add(x, i);
        }
    }

    std::sort(low.begin(), low.end());
    while (!isSidon(low, N)) {
        std::fill(cnt.begin(), cnt.end(), 0);
        for (int a : low) for (int b : low) if (a > b) ++cnt[a - b];
        int worst = 0, most = -1;
        for (int i = 0; i < (int)low.size(); ++i) {
            int c = 0;
            for (int b : low) if (b != low[i]) c += cnt[std::abs(low[i] - b)] > 1;
            if (c > most) { most = c; worst = i; }
        }
        low.erase(low.begin() + worst);
    }
    return exchange(low, N, 3);
}

// ---------------------------------------------------------------- algebraic constructions
// GF(p^n) as exp/log tables; elements are base-p digit strings packed into an int.
struct Field {
    int p, n, size;
    vector<int> exp, log;
    Field(int p_, int n_) : p(p_), n(n_), size(1) {
        for (int i = 0; i < n; ++i) size *= p;
        exp.resize(size - 1);
        for (int red = 1;; ++red) {  // x^n = red(x); accept when x is primitive
            if (red % p == 0) continue;
            int v = 1, e = 0;
            do { exp[e++] = v; v = timesX(v, red); } while (v != 1 && e < size - 1);
            if (e == size - 1 && v == 1) break;
        }
        log.assign(size, -1);
        for (int e = 0; e < size - 1; ++e) log[exp[e]] = e;
    }
    int combine(int a, int c, int b) const {  // a + c*b with c in GF(p)
        int out = 0;
        for (int pw = 1; pw < size; pw *= p, a /= p, b /= p) out += (a % p + c * (b % p)) % p * pw;
        return out;
    }
    int timesX(int v, int red) const {
        const int top = size / p;
        return combine(v % top * p, v / top, red);
    }
};

struct Modular { std::string name; int mod; vector<int> a; };  // Sidon set modulo `mod`

static vector<Modular> buildAlgebraic() {
    vector<Modular> out;
    for (int q = 3; q <= QMAX; ++q) {
        int p = 2, m = 0;
        while (q % p) ++p;
        for (int t = q; t % p == 0; t /= p) ++m;
        if ((int)std::lround(std::pow(p, m)) != q) continue;
        const std::string tag = "(q=" + std::to_string(q) + ")";
        {   // Singer: exponents of trace zero in GF(q^3), modulo q^2+q+1
            const Field f(p, 3 * m);
            const long ord = f.size - 1;
            Modular s{"Singer" + tag, q * q + q + 1, {}};
            for (long i = 0; i < s.mod; ++i) {
                const int t = f.combine(f.exp[i], 1, f.exp[i * q % ord]);
                if (f.combine(t, 1, f.exp[i * q % ord * q % ord]) == 0) s.a.push_back(int(i));
            }
            out.push_back(s);
        }
        {   // Bose-Chowla: log(theta + c) for c in GF(q), modulo q^2-1
            const Field f(p, 2 * m);
            Modular s{"Bose-Chowla" + tag, q * q - 1, {1}};
            for (int j = 0; j < q - 1; ++j)
                s.a.push_back(f.log[f.combine(f.exp[1], 1, f.exp[j * (q + 1)])]);
            out.push_back(s);
        }
        if (m == 1) {  // Ruzsa: x = i mod p-1, x = g^i mod p, modulo p(p-1)
            const Field f(p, 1);
            Modular s{"Ruzsa" + tag, p * (p - 1), {}};
            for (int i = 0; i < p - 1; ++i)
                s.a.push_back((p * i + (p - 1) * (p - f.exp[i])) % s.mod);
            out.push_back(s);
        }
    }
    for (const Modular& s : out) {  // check the modular Sidon property itself
        vector<char> seen(s.mod, 0);
        for (int x : s.a) for (int y : s.a) if (x != y) {
            char& c = seen[(x - y + s.mod) % s.mod];
            if (c) { std::fprintf(stderr, "BUG: %s is not Sidon\n", s.name.c_str()); std::exit(1); }
            c = 1;
        }
    }
    return out;
}

struct Seed { Set s; std::string origin; };

// All distinct windows of length N with at least (max-1) points, best first. Multipliers u and -u
// are mirror images, so u <= mod/2 suffices.
static vector<Seed> algebraicWindows(const vector<Modular>& cons, int N, size_t cap) {
    vector<Seed> seeds;
    size_t top = 0;
    for (const Modular& c : cons)
        for (int u = 1; u <= c.mod / 2; ++u) {
            if (std::gcd(u, c.mod) != 1) continue;
            const int k = (int)c.a.size();
            Set x(2 * k);
            for (int i = 0; i < k; ++i) x[i] = int((long)c.a[i] * u % c.mod);
            std::sort(x.begin(), x.begin() + k);
            for (int i = 0; i < k; ++i) x[i + k] = x[i] + c.mod;
            for (int i = 0, j = 0; i < k; ++i) {
                const int prev = j;
                while (j < i + k && x[j] - x[i] <= N - 1) ++j;
                if (i && j == prev) continue;  // subset of the previous window
                if (size_t(j - i) + 1 < top) continue;
                top = std::max(top, size_t(j - i));
                seeds.push_back({shifted(Set(x.begin() + i, x.begin() + j), 1 - x[i]),
                                 c.name + " u=" + std::to_string(u)});
            }
        }
    std::sort(seeds.begin(), seeds.end(), [](const Seed& a, const Seed& b) { return better(a.s, b.s); });
    seeds.erase(std::unique(seeds.begin(), seeds.end(),
                            [](const Seed& a, const Seed& b) { return a.s == b.s; }), seeds.end());
    while (!seeds.empty() && (seeds.size() > cap || seeds.back().s.size() + 1 < top)) seeds.pop_back();
    return seeds;
}

// ---------------------------------------------------------------- elementary baselines
static Set greedyFill(const Set& start, int N) {  // add 1,2,...,N in order whenever possible
    State st(N, start);
    for (int x = 1; x <= N; ++x) if (st.fits(x)) st.push(x);
    return st.sorted();
}

// Best 2p*i + ((c i^2 + b i + e) mod p), i = 0..p-1, cut to N, over all odd primes p and all c,b,e.
// Starting at another i only changes b and e, so prefixes are enough.
static Set erdosTuran(int N) {
    Set best;
    for (int p = 3; p <= 61; p += 2) {
        bool prime = true;
        for (int d = 3; d * d <= p; d += 2) prime &= p % d != 0;
        if (!prime) continue;
        for (int c = 1; c < p; ++c) for (int b = 0; b < p; ++b) for (int e = 0; e < p; ++e) {
            Set s;
            for (int i = 0; i < p; ++i) {
                const int x = 2 * p * i + (c * i * i + b * i + e) % p;
                if (i && x - s[0] > N - 1) break;
                s.push_back(x);
            }
            s = shifted(s, 1 - s[0]);
            if (better(s, best)) best = s;
        }
    }
    return best;
}

// The optimal 28-mark Golomb ruler (OGR-28, length 585). Used only for baseline (d).
static const Set OGR28 = {0,   3,   15,  41,  66,  95,  97,  106, 142, 152, 220, 221, 225, 242,
                          295, 330, 338, 354, 382, 388, 402, 415, 486, 504, 523, 546, 553, 585};

// Greedy extension of OGR-28 inside {1..N}. `plain` is the unshifted ruler; the return value is
// the best over both orientations and all shifts.
static Set ogrLift(int N, Set& plain) {
    Set mirror;
    for (auto it = OGR28.rbegin(); it != OGR28.rend(); ++it) mirror.push_back(585 - *it);
    plain = greedyFill(shifted(OGR28, 1), N);
    Set best = plain;
    for (const Set& base : {OGR28, mirror})
        for (int t = 1; t + 585 <= N; ++t) {
            const Set s = greedyFill(shifted(base, t), N);
            if (better(s, best)) best = s;
        }
    return best;
}

// ---------------------------------------------------------------- full search
struct Result {
    Set best, algebraic, unseeded;
    std::string algebraicOrigin, stage;
};

static Result search(const vector<Modular>& cons, int N) {
    Result res;
    const vector<Seed> seeds = algebraicWindows(cons, N, 3000);
    res.algebraic = res.best = seeds.front().s;
    res.algebraicOrigin = seeds.front().origin;
    res.stage = "algebraic seed";
    const Set et = erdosTuran(N);

    // Run n independent tasks and fold their results in index order.
    auto stage = [&](const char* name, int n, const std::function<Set(int)>& f) {
        const auto t0 = std::chrono::steady_clock::now();
        vector<Set> r(n);
        parallelFor(n, [&](int i) { r[i] = f(i); });
        Set top;
        for (const Set& s : r) {
            if (!isSidon(s, N)) { std::fprintf(stderr, "BUG: invalid set from %s\n", name); std::exit(1); }
            if (better(s, top)) top = s;
        }
        if (better(top, res.best)) { res.best = top; res.stage = name; }
        std::printf("    %-34s tasks=%-5d best k=%zu span=%d  (%.1fs)\n", name, n, top.size(), span(top),
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
        std::fflush(stdout);
        return top;
    };

    // Every placement inside {1..N} of the best windows: slack on each side admits new points.
    vector<Set> placed;
    for (const Seed& sd : seeds)
        for (int t = 0; sd.s.size() == seeds.front().s.size() && t + span(sd.s) + 1 <= N; ++t)
            if (placed.size() < 48) placed.push_back(shifted(sd.s, t));
    // The remaining windows are tried left-aligned, centred or right-aligned in rotation.
    auto place = [&](int i) {
        const Set& s = seeds[i % seeds.size()].s;
        return shifted(s, (N - 1 - span(s)) * (i % 3) / 2);
    };

    for (size_t before = 0; before < res.best.size();) {
        before = res.best.size();
        const int target = (int)before + 1;
        stage("exchange r<=4, all windows", (int)seeds.size(), [&](int i) { return exchange(place(i), N, 4); });
        stage("exchange r<=5, top placements", (int)placed.size(), [&](int i) { return exchange(placed[i], N, 5); });
        stage("exchange r<=6, best set", 1, [&](int) { return exchange(res.best, N, 6); });
        std::atomic<long> moves{0};
        stage("tabu plateau walk", 64, [&](int i) {
            Rng rng(1000003ULL * N + i);
            const Set parent = place(i);
            Set s = parent;
            for (int d = 0; d < i % 4; ++d) s.erase(s.begin() + rng() % s.size());
            return plateauWalk(s, parent, N, 150, rng, moves);
        });
        std::printf("      (%ld tabu moves)\n", moves.load());
        stage("SA from algebraic seeds", 32, [&](int i) {
            Rng rng(2000003ULL * N + i);
            return anneal(place(i), N, target, 2000000, 0.45, 0.12, rng);
        });
        stage("SA from Erdos-Turan seeds", 8, [&](int i) {
            Rng rng(3000017ULL * N + i);
            return anneal(et, N, target, 2000000, 0.6, 0.12, rng);
        });
    }
    // Ablation: how far annealing gets with no algebraic input, at sizes below the best.
    const int k = (int)res.best.size();
    res.unseeded = stage("SA from random sets (ablation)", 12, [&](int i) {
        Rng rng(4000037ULL * N + i);
        return anneal({}, N, k - i % 6, 4000000, 0.9, 0.12, rng);
    });
    return res;
}

// ---------------------------------------------------------------- witness files
static std::string writeWitness(const std::string& dir, const Set& s, int N) {
    const std::string path = dir + "/e155_n" + std::to_string(N) + "_k" + std::to_string(s.size()) + ".txt";
    {
        std::ofstream f(path);
        f << N << ' ' << s.size() << '\n';
        for (size_t i = 0; i < s.size(); ++i) f << (i ? " " : "") << s[i];
        f << '\n';
    }
    std::ifstream f(path);  // verify what is on disk, not what is in memory
    int n = 0;
    size_t k = 0;
    f >> n >> k;
    Set t;
    for (int x; f >> x;) t.push_back(x);
    if (n != N || k != t.size() || t != s || !isSidon(t, N)) {
        std::fprintf(stderr, "FAILED to write a valid witness to %s\n", path.c_str());
        std::exit(1);
    }
    return path;
}

int main(int argc, char** argv) {
    const std::string dir = argc > 1 ? argv[1] : "witnesses";
    if (argc > 2) gThreads = std::max(1, std::atoi(argv[2]));
    const vector<Modular> cons = buildAlgebraic();
    std::printf("%zu algebraic Sidon sets built and checked (q <= %d)\n", cons.size(), QMAX);

    // Calibration. F(586) = 28 is proven, so 27 means a weak search and 29 means a broken verifier.
    std::printf("\nCalibration N=586 (known F(586)=28)\n");
    const Result cal = search(cons, 586);
    const bool ok = cal.best.size() == 28 && isSidon(cal.best, 586);
    std::printf("  found k=%zu span=%d via %s [%s] -> %s\n", cal.best.size(), span(cal.best), cal.stage.c_str(),
                cal.algebraicOrigin.c_str(), ok ? "PASS" : "FAIL");
    if (!ok) return 1;

    std::ostringstream table;
    for (int N : {650, 750, 850, 950, 1050}) {
        std::printf("\nN=%d\n", N);
        const Set mc = greedyFill({}, N), et = erdosTuran(N);
        Set plain;
        const Set lift = ogrLift(N, plain);
        const Result r = search(cons, N);
        for (const Set& s : {mc, et, plain, lift, r.algebraic, r.best})
            if (!isSidon(s, N)) { std::fprintf(stderr, "BUG: invalid set at N=%d\n", N); return 1; }
        const std::string path = writeWitness(dir, r.best, N);
        const int elementary = (int)std::max({mc.size(), et.size(), lift.size()});
        char line[400];
        std::snprintf(line, sizeof line, "%5d %5zu %5zu %5zu %6zu/%-4zu %7zu %5zu %5d %+8d %+7d  %s\n", N, mc.size(),
                      et.size(), r.algebraic.size(), plain.size(), lift.size(), r.unseeded.size(), r.best.size(),
                      span(r.best), int(r.best.size()) - elementary, int(r.best.size()) - int(r.algebraic.size()),
                      path.c_str());
        table << line;
        std::printf("  best k=%zu span=%d via %s [algebraic: %s]\n", r.best.size(), span(r.best), r.stage.c_str(),
                    r.algebraicOrigin.c_str());
    }
    std::printf("\nSummary. (a) Mian-Chowla, (b) Erdos-Turan, (c) best algebraic window, (d) OGR-28 greedy lift\n"
                "(unshifted/best shift), SA0 = annealing without algebraic seeds, k = witness size.\n"
                "vs_elem = k - max(a,b,d); vs_alg = k - c.\n"
                "    N   (a)   (b)   (c)     (d)         SA0     k  span  vs_elem  vs_alg  witness\n%s",
                table.str().c_str());
}
