// solve_142.cpp -- lower-bound witnesses for r_3(N) (OEIS A003002, context of Erdos Problem #142).
//
// Finds large 3-AP-free subsets of {1..N}. These are finite LOWER BOUNDS; they do not settle
// Erdos #142, which asks for an asymptotic formula for r_k(N).
//
// Method: simulated annealing maximising f(S) = |S| - #AP3(S).
//   Deleting one element per progression turns any S into a 3-AP-free set of size >= f(S), so
//   max f = r_3(N): the relaxation is exact and infeasible intermediate states are harmless.
//   Moves flip one orbit of an imposed symmetry: none, reflection x -> L+1-x (L <= N),
//   translation x -> x+m, or both. Promising states are repaired and completed inside {1..N}.
//
//   Stage 2 reheats the best distinct sets without symmetry for a few rounds.
//
// Every task is seeded by its index and results are merged in index order, so for given options
// the output does not depend on thread count or timing.
//
// Build: g++ -O3 -std=c++17 -o solve_142 solve_142.cpp
// Usage: solve_142 [--out DIR] [--threads T] [--runs R] [--steps MILLIONS] [--rounds K]
//                  [--elites E] [--children C] [--only N (tuning, writes nothing)]
//        solve_142 --verify FILE...
// Out-of-range or malformed option values are rejected with exit status 2.

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using Set = std::vector<int>;

// ---------------------------------------------------------------- verification
// Independent of the search bookkeeping: checks the definition directly. The 3-AP test runs in
// 64 bits, so it cannot overflow for any elements that fit in an int.
static bool verify(const Set& s, int N, size_t k, std::string& why) {
    if (s.size() != k) { why = "size mismatch"; return false; }
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] < 1 || s[i] > N) { why = "element out of range"; return false; }
        if (i && s[i] <= s[i - 1]) { why = "not strictly increasing"; return false; }
    }
    for (size_t i = 0; i < s.size(); ++i)
        for (size_t j = i + 1; j < s.size(); ++j)
            for (size_t l = j + 1; l < s.size(); ++l)
                if (int64_t(s[i]) + int64_t(s[l]) == 2LL * int64_t(s[j])) {
                    why = "3-AP " + std::to_string(s[i]) + "," + std::to_string(s[j]) + "," + std::to_string(s[l]);
                    return false;
                }
    why = "ok";
    return true;
}

static void require(const Set& s, int N, const char* what) {
    std::string why;
    if (!verify(s, N, s.size(), why)) {
        std::cerr << "FATAL: " << what << " at N=" << N << ": " << why << "\n";
        std::exit(1);
    }
}

// Canonical format is enforced byte for byte by re-serialising.
static std::string serialize(const Set& s, int N) {
    std::string t = std::to_string(N) + " " + std::to_string(s.size()) + "\n";
    for (size_t i = 0; i < s.size(); ++i) { if (i) t += ' '; t += std::to_string(s[i]); }
    return t + "\n";
}

// The header is read in 64 bits and must satisfy 1 <= k <= N <= INT_MAX before it is used.
static bool verifyFile(const std::string& path, int64_t& N, int64_t& k, std::string& bytes, std::string& why) {
    std::ifstream f(path, std::ios::binary);
    if (!f) { why = "cannot open"; return false; }
    std::stringstream ss; ss << f.rdbuf(); bytes = ss.str();
    std::istringstream in(bytes);
    if (!(in >> N >> k)) { why = "bad header"; return false; }
    if (N < 1 || N > std::numeric_limits<int>::max()) { why = "header N out of range"; return false; }
    if (k < 1 || k > N) { why = "header k out of range"; return false; }
    Set s; int x;
    while (in >> x) s.push_back(x);
    if (!verify(s, int(N), size_t(k), why)) return false;
    if (serialize(s, int(N)) != bytes) { why = "not canonical format"; return false; }
    return true;
}

// ---------------------------------------------------------------- SHA-256 (FIPS 180-4)
static std::string sha256(const std::string& msg) {
    static const uint32_t K[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
    uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    std::string m = msg;
    m += char(0x80);
    while (m.size() % 64 != 56) m += char(0);
    uint64_t bits = uint64_t(msg.size()) * 8;
    for (int i = 7; i >= 0; --i) m += char((bits >> (8 * i)) & 0xff);
    auto rot = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
    for (size_t o = 0; o < m.size(); o += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = uint32_t(uint8_t(m[o+4*i])) << 24 | uint32_t(uint8_t(m[o+4*i+1])) << 16 |
                   uint32_t(uint8_t(m[o+4*i+2])) << 8 | uint32_t(uint8_t(m[o+4*i+3]));
        for (int i = 16; i < 64; ++i)
            w[i] = w[i-16] + (rot(w[i-15],7) ^ rot(w[i-15],18) ^ (w[i-15] >> 3)) + w[i-7] +
                   (rot(w[i-2],17) ^ rot(w[i-2],19) ^ (w[i-2] >> 10));
        uint32_t v[8];
        std::copy(h, h + 8, v);
        for (int i = 0; i < 64; ++i) {
            uint32_t t1 = v[7] + (rot(v[4],6) ^ rot(v[4],11) ^ rot(v[4],25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + K[i] + w[i];
            uint32_t t2 = (rot(v[0],2) ^ rot(v[0],13) ^ rot(v[0],22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            for (int j = 7; j > 0; --j) v[j] = v[j-1];
            v[4] += t1; v[0] = t1 + t2;
        }
        for (int i = 0; i < 8; ++i) h[i] += v[i];
    }
    char buf[65];
    for (int i = 0; i < 8; ++i) std::snprintf(buf + 8 * i, 9, "%08x", h[i]);
    return buf;
}

// ---------------------------------------------------------------- incremental state
struct Rng {                                   // splitmix64
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    uint64_t next() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
};

// c[x] = number of pairs {a,b} in S\{x} that form a 3-AP together with x (x in S or not).
struct State {
    int N;
    std::vector<int> c, pos, mem;              // pos[x] = index in mem, or -1
    explicit State(int n) : N(n), c(n + 1, 0), pos(n + 1, -1) { mem.reserve(n); }
    bool has(int x) const { return x >= 1 && x <= N && pos[x] >= 0; }
    void touch(int y, int d) {                 // y is not in mem while this runs
        for (int z : mem) {
            int a = 2 * z - y, b = 2 * y - z;
            if (a >= 1 && a <= N) c[a] += d;
            if (b >= 1 && b <= N) c[b] += d;
            if (((y + z) & 1) == 0) c[(y + z) / 2] += d;
        }
    }
    void add(int y) { touch(y, 1); pos[y] = int(mem.size()); mem.push_back(y); }
    void remove(int y) {
        int p = pos[y], q = mem.back();
        mem[p] = q; pos[q] = p; mem.pop_back(); pos[y] = -1;
        touch(y, -1);
    }
    Set sorted() const { Set s = mem; std::sort(s.begin(), s.end()); return s; }
};

// Lexicographic greedy: scan lo..N and keep everything that creates no 3-AP.
static Set greedyExtend(const Set& start, int lo, int N) {
    State st(N);
    for (int x : start) st.add(x);
    for (int x = lo; x <= N; ++x) if (!st.has(x) && st.c[x] == 0) st.add(x);
    return st.sorted();
}

// ---------------------------------------------------------------- baselines
static Set stanley(int N) {                    // 1 + {n : base-3 digits of n in {0,1}}
    Set s;
    for (int n = 0; n < N; ++n) {
        bool ok = true;
        for (int m = n; m; m /= 3) ok &= (m % 3 != 2);
        if (ok) s.push_back(n + 1);
    }
    return s;
}

// Best sphere {digits x_i in [0,d), sum x_i^2 = R, base 2d-1} over all d, dimensions and R,
// translated to the best window of length N.
static Set behrend(int N, std::string& params) {
    Set best;
    for (int d = 2; 2 * d - 1 <= 4 * N; ++d) {
        const int base = 2 * d - 1;
        for (int dim = 2; dim <= 12; ++dim) {
            double span = std::pow(double(base), dim - 1);
            if (span > 4.0 * N) break;         // higher digits could not vary usefully
            std::map<int, Set> shell;
            int top = int(std::min(span * base, 8.0 * N));
            for (int v = 0; v < top; ++v) {
                int m = v, R = 0; bool ok = true;
                for (int i = 0; i < dim; ++i) { int t = m % base; m /= base; if (t >= d) { ok = false; break; } R += t * t; }
                if (ok) shell[R].push_back(v);
            }
            for (auto& [R, vs] : shell)
                for (size_t i = 0, j = 0; i < vs.size(); ++i) {
                    while (j < vs.size() && vs[j] - vs[i] < N) ++j;
                    if (j - i > best.size()) {
                        best.clear();
                        for (size_t t = i; t < j; ++t) best.push_back(vs[t] - vs[i] + 1);
                        params = "d=" + std::to_string(d) + ",n=" + std::to_string(dim) + ",R=" + std::to_string(R);
                    }
                }
        }
    }
    return best;
}

// ---------------------------------------------------------------- annealing
static Set repairAndFill(const State& src, Rng& rng) {
    State st = src;
    for (;;) {                                 // delete the element in most progressions
        int worst = -1, w = 0;
        for (int x : st.mem) if (st.c[x] > w) { w = st.c[x]; worst = x; }
        if (worst < 0) break;
        st.remove(worst);
    }
    int off = int(rng.next() % st.N);
    for (int i = 0; i < st.N; ++i) {
        int x = (i + off) % st.N + 1;
        if (!st.has(x) && st.c[x] == 0) st.add(x);
    }
    return st.sorted();
}

// Symmetry imposed on S by a restart. Translation pairs x with x+m for L/2 <= m < L, i.e. S is a
// window of an m-periodic set, which is how many of the best published nonaveraging sets look.
// FOLD is reflection plus a short shift x -> x+m acting inside each half (0.18 L <= m < 0.34 L),
// giving four copies of one block.
// PRODUCT is the classical product A + m*{0,1,3,4}, A a subset of {1..m}, cut off at L.
enum Mode { FREE = 0, REFLECT = 1, TRANSLATE = 2, BOTH = 3, FOLD = 4, PRODUCT = 5, MODES = 6 };

struct Options {
    // Start/end temperature per flipped element (see scale below), indexed by Mode.
    double tHi[MODES] = {0.30, 0.35, 0.50, 0.50, 0.50, 0.50}, tLo[MODES] = {0.14, 0.18, 0.28, 0.30, 0.28, 0.28};
    double reheat = 0.24;                      // start temperature of stage 2
    int64_t steps = 40000000;                  // proposals per restart, before divisor[]
    int slack = 1;                             // symmetric restarts live in {1..L}, L in [N-slack, N]
    int mode = -1;                             // -1 = mixed schedule
    int rounds = 1, elites = 8, children = 4; // stage 2: reheat the best distinct sets without symmetry
};

struct Orbit { int n; int x[4]; int aps; };   // aps = 3-APs inside the orbit itself

static std::vector<Orbit> makeOrbits(int L, int m, int mode) {
    std::vector<char> seen(L + 1, 0);
    std::vector<Orbit> out;
    auto finish = [&](Orbit o) {
        for (int a = 0; a < o.n; ++a) for (int b = 0; b < o.n; ++b) for (int c = 0; c < o.n; ++c)
            if (o.x[a] < o.x[b] && o.x[b] < o.x[c] && o.x[a] + o.x[c] == 2 * o.x[b]) ++o.aps;
        out.push_back(o);
    };
    if (mode == PRODUCT) {
        for (int s = 1; s <= std::min(m, L); ++s) {
            Orbit o{0, {0, 0, 0, 0}, 0};
            for (int b : {0, 1, 3, 4}) if (s + b * m <= L) o.x[o.n++] = s + b * m;
            finish(o);
        }
        return out;
    }
    for (int s = 1; s <= L; ++s) {
        if (seen[s]) continue;
        Orbit o{1, {s, 0, 0, 0}, 0};
        seen[s] = 1;
        for (int i = 0; i < o.n; ++i) {        // closure; size <= 4 since no point can shift twice
            const int x = o.x[i];
            int img[3] = {0, 0, 0};
            if (mode == REFLECT || mode == BOTH || mode == FOLD) img[0] = L + 1 - x;
            if (mode == TRANSLATE || mode == BOTH) { img[1] = x + m; img[2] = x - m; }
            if (mode == FOLD) {                // shift within {1..h}; the mirror half follows
                const int h = std::min(L / 2, 2 * m);
                if (x <= h) { if (x + m <= h) img[1] = x + m; img[2] = x - m; }
            }
            for (int y : img) if (y >= 1 && y <= L && !seen[y]) {
                if (o.n == 4) { std::cerr << "FATAL: orbit too large\n"; std::exit(1); }
                seen[y] = 1; o.x[o.n++] = y;
            }
        }
        finish(o);
    }
    return out;
}

static Set anneal(int N, uint64_t run, const Options& o, const Set* start = nullptr) {
    Rng rng(0x142ULL * 1000003ULL + uint64_t(N) * 7919ULL + run * 0x9e3779b9ULL);
    for (int i = 0; i < 4; ++i) rng.next();
    // 16-slot schedule; the shifted modes sweep their shift m systematically, L = N first.
    static const int schedule[16] = {BOTH, FREE, BOTH, BOTH, PRODUCT, BOTH, BOTH, FOLD,
                                     BOTH, BOTH, REFLECT, BOTH, PRODUCT, BOTH, BOTH, BOTH};
    const int mode = start ? FREE : o.mode >= 0 ? o.mode : schedule[run % 16];
    uint64_t idx = run;                        // index of this restart within its mode
    if (o.mode < 0) { idx = 0; for (uint64_t i = 0; i < 16; ++i) if (schedule[i] == mode) idx += (run + 15 - i) / 16; }
    // Shift range as fractions of N: [from, from + width). Sixteen passes over it before L
    // drops, since a good shift succeeds in at most some 20% of restarts. The BOTH range is a
    // heuristic: in test runs the productive shifts were near 0.58 N and 0.61 N.
    static const double from[MODES]  = {0, 0, 0.50, 0.55, 0.18, 0.18};
    static const double width[MODES] = {0, 0, 0.30, 0.11, 0.16, 0.08};
    const int shifts = std::max(1, int(width[mode] * N));
    const int m = std::max(1, int(std::ceil(from[mode] * N)) + int(idx % uint64_t(shifts)));
    const int L = mode == FREE ? N : N - int(idx / uint64_t(width[mode] > 0 ? 16 * shifts : 1) % uint64_t(o.slack + 1));
    const std::vector<Orbit> orb = makeOrbits(L, m, mode);
    double avg = 0;
    for (auto& q : orb) avg += q.n;
    avg /= double(orb.size());
    const double scale = 0.4 + 0.6 * avg;      // flipping k elements changes f by about k times as much
    static const int divisor[MODES] = {2, 2, 8, 10, 20, 20};   // restarts of small search spaces are shorter

    State st(N);
    int f = 0, bestF = 0;
    Set best;
    if (start) { for (int x : *start) st.add(x); f = bestF = int(start->size()); best = *start; }
    const double hi = start ? o.reheat : o.tHi[mode], cold = o.tLo[mode];
    const int LV = 64;                         // acceptance probabilities for losses 0..63
    uint32_t acc[LV];
    const int64_t block = 10000, blocks = std::max<int64_t>(1, o.steps / divisor[mode] / block);
    for (int64_t b = 0; b < blocks; ++b) {
        double T = scale * hi * std::pow(cold / hi, double(b) / double(blocks));
        for (int i = 0; i < LV; ++i) acc[i] = uint32_t(std::min(4294967295.0, 4294967296.0 * std::exp(-i / T)));
        for (int64_t it = 0; it < block; ++it) {
            uint64_t r = rng.next();
            const Orbit& q = orb[size_t(((r >> 32) * orb.size()) >> 32)];
            const bool in = st.pos[q.x[0]] >= 0;
            int sum = 0, two = 0;              // two counts pairs in the orbit with third point in S
            for (int i = 0; i < q.n; ++i) sum += st.c[q.x[i]];
            for (int i = 0; i < q.n; ++i)
                for (int j = i + 1; j < q.n; ++j) {
                    int x = q.x[i], y = q.x[j];
                    two += int(st.has(2 * x - y)) + int(st.has(2 * y - x));
                    if (((x + y) & 1) == 0) two += int(st.has((x + y) / 2));
                }
            // With n1, n2, n3 = APs having 1, 2, 3 points in the orbit and the rest in S:
            //   absent:  sum = n1,               two = n2
            //   present: sum = n1 + 2 n2 + 3 n3, two = n2 + 3 n3
            const int lost = (in ? sum - two : sum + two) + q.aps;
            const int delta = in ? lost - q.n : q.n - lost;
            if (delta < 0 && (-delta >= LV || uint32_t(r) >= acc[-delta])) continue;
            for (int i = 0; i < q.n; ++i) { if (in) st.remove(q.x[i]); else st.add(q.x[i]); }
            f += delta;
            if (delta > 0 && f >= bestF && f + 2 >= int(best.size())) {
                bestF = f;
                Set s = repairAndFill(st, rng);
                if (s.size() > best.size() || (start && s.size() == best.size())) best = s;
            }
        }
    }
    return best;
}

// Runs task(0..n-1) on a thread pool; results are indexed by task, so timing never matters.
template <class Task>
static std::vector<Set> parallelMap(int n, int threads, Task task) {
    std::vector<Set> res(n);
    std::atomic<int> next{0};
    std::vector<std::thread> pool;
    for (int i = 0; i < std::min(threads, n); ++i)
        pool.emplace_back([&] { for (int t; (t = next++) < n;) res[t] = task(t); });
    for (auto& t : pool) t.join();
    return res;
}

static void histogram(const char* tag, const std::vector<Set>& v) {
    std::map<size_t, int> h;
    for (auto& s : v) h[s.size()]++;
    std::fprintf(stderr, "  %s:", tag);
    for (auto& [k, c] : h) std::fprintf(stderr, " %zu:%d", k, c);
    std::fprintf(stderr, "\n");
}

static Set search(int N, int runs, int threads, const Options& o, bool verbose) {
    auto larger = [](const Set& a, const Set& b) { return a.size() != b.size() ? a.size() > b.size() : a < b; };
    std::vector<Set> pool = parallelMap(runs, threads, [&](int t) { return anneal(N, uint64_t(t), o); });
    if (verbose) histogram("stage 1", pool);
    for (int round = 0;; ++round) {
        std::sort(pool.begin(), pool.end(), larger);
        pool.erase(std::unique(pool.begin(), pool.end()), pool.end());
        if (pool.empty()) { std::cerr << "FATAL: no restarts at N=" << N << ", empty pool\n"; std::exit(1); }
        if (round >= o.rounds) return pool.front();
        if (int(pool.size()) > o.elites) pool.resize(size_t(o.elites));
        const std::vector<Set> parents = pool;
        std::vector<Set> kids = parallelMap(int(parents.size()) * o.children, threads, [&](int t) {
            uint64_t id = 1000000ULL * uint64_t(round + 1) + uint64_t(t);
            return anneal(N, id, o, &parents[size_t(t) % parents.size()]);
        });
        if (verbose) histogram("reheat ", kids);
        pool.insert(pool.end(), kids.begin(), kids.end());
    }
}

// Calibration: unsymmetric restarts in fixed batches until the target size appears.
static Set calibrate(int N, size_t target, int maxRuns, int threads, Options o, int& used) {
    o.mode = FREE;
    o.steps *= 2;                              // the optimal 43-sets are rare: anneal more slowly
    Set best;
    const int batch = 32;
    for (used = 0; used < maxRuns && best.size() < target; used += batch)
        for (Set& s : parallelMap(batch, threads, [&](int t) { return anneal(N, uint64_t(used + t), o); }))
            if (s.size() > best.size()) best = s;
    return best;
}

// ---------------------------------------------------------------- option parsing
// The whole string must be a number in the stated range; anything else exits with status 2.
[[noreturn]] static void badValue(const std::string& name, const char* text, const std::string& want) {
    std::cerr << "invalid value '" << text << "' for " << name << ": expected " << want << "\n";
    std::exit(2);
}
static int parseInt(const std::string& name, const char* text, int lo, int hi) {
    char* end = nullptr;
    errno = 0;
    const long long v = std::strtoll(text, &end, 10);
    if (end == text || *end || errno == ERANGE || v < lo || v > hi)
        badValue(name, text, "an integer in [" + std::to_string(lo) + ", " + std::to_string(hi) + "]");
    return int(v);
}
static double parsePositive(const std::string& name, const char* text, int hi) {
    char* end = nullptr;
    const double v = std::strtod(text, &end);
    if (end == text || *end || !(v > 0 && v <= hi))      // the negated test also rejects NaN
        badValue(name, text, "a number in (0, " + std::to_string(hi) + "]");
    return v;
}
// Restart ids below MAX_RUNS belong to stage 1; stage 2 uses blocks of MAX_RUNS ids per round, so
// elites * children must not exceed it either. MAX_N keeps all index arithmetic far inside int.
static const int MAX_N = 100000, MAX_RUNS = 1000000, MAX_THREADS = 1024, MAX_FAMILY = 1000, MAX_ROUNDS = 10000;
static const int MAX_MEGASTEPS = 1000000, MAX_TEMP = 1000;
static const int MIN_PIPELINE_N = 250;                   // smallest N searched by the default pipeline

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    std::string out = "witnesses";
    int threads = std::max(1u, std::thread::hardware_concurrency()), runs = 960, calRuns = 960, only = 0;
    Options opt;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--verify") {
            bool all = i + 1 < argc;
            for (++i; i < argc; ++i) {
                int64_t N = 0, k = 0; std::string bytes, why;
                bool ok = verifyFile(argv[i], N, k, bytes, why);
                all &= ok;
                std::cout << (ok ? "PASS " : "FAIL ") << argv[i] << " N=" << N << " k=" << k << " " << why
                          << " sha256=" << sha256(bytes) << "\n";
            }
            return all ? 0 : 1;
        }
        if (i + 1 >= argc) { std::cerr << "missing value for " << a << "\n"; return 2; }
        const char* v = argv[++i];
        if (a == "--out") out = v;
        else if (a == "--threads") threads = parseInt(a, v, 1, MAX_THREADS);
        else if (a == "--runs") runs = parseInt(a, v, 1, MAX_RUNS);
        else if (a == "--cal-runs") calRuns = parseInt(a, v, 1, MAX_RUNS);
        else if (a == "--steps") opt.steps = int64_t(parsePositive(a, v, MAX_MEGASTEPS) * 1e6);
        else if (a == "--thi") std::fill(opt.tHi, opt.tHi + MODES, parsePositive(a, v, MAX_TEMP));
        else if (a == "--tlo") std::fill(opt.tLo, opt.tLo + MODES, parsePositive(a, v, MAX_TEMP));
        else if (a == "--mode") opt.mode = parseInt(a, v, -1, MODES - 1);
        else if (a == "--reheat") opt.reheat = parsePositive(a, v, MAX_TEMP);
        else if (a == "--rounds") opt.rounds = parseInt(a, v, 0, MAX_ROUNDS);
        else if (a == "--elites") opt.elites = parseInt(a, v, 1, MAX_FAMILY);
        else if (a == "--children") opt.children = parseInt(a, v, 1, MAX_FAMILY);
        else if (a == "--slack") opt.slack = parseInt(a, v, 0, MAX_N - 1);
        else if (a == "--only") only = parseInt(a, v, 1, MAX_N);
        else { std::cerr << "unknown option " << a << "\n"; return 2; }
    }
    // Symmetric restarts live in {1..L} with L >= N - slack, which must not be empty.
    const int minN = only ? only : MIN_PIPELINE_N;
    if (opt.slack >= minN) {
        std::cerr << "invalid --slack " << opt.slack << ": must be less than N=" << minN << "\n";
        return 2;
    }
    if (sha256("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") {
        std::cerr << "FATAL: SHA-256 self-test\n"; return 1;
    }
    auto t0 = std::chrono::steady_clock::now();
    auto secs = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };

    if (only) {                                // tuning mode: no files written
        Set s = search(only, runs, threads, opt, true);
        require(s, only, "search");
        std::printf("N=%d best=%zu time=%.1fs:", only, s.size(), secs());
        for (int x : s) std::printf(" %d", x);
        std::printf("\n");
        return 0;
    }

    // calibration against the exact value r_3(211) = 43
    int used;
    Set cal = calibrate(211, 43, calRuns, threads, opt, used);
    require(cal, 211, "calibration");
    std::printf("Calibration N=211: k=%zu (exact r_3(211)=43) %s [%d restarts, %.1fs]\n", cal.size(),
                cal.size() == 43 ? "PASS" : "FAIL", used, secs());
    std::printf("  witness:"); for (int x : cal) std::printf(" %d", x); std::printf("\n\n");
    if (cal.size() != 43) return 1;
    std::fflush(stdout);

    struct Row { int N; size_t st, be, li, k; std::string par, sha, file; double t; };
    std::vector<Row> rows;
    bool allOk = true;
    for (int N : {MIN_PIPELINE_N, 300, 350, 400, 450}) {
        double ts = secs();
        Row r; r.N = N;
        Set a = stanley(N), b = behrend(N, r.par), c = greedyExtend(cal, 212, N);
        require(a, N, "Stanley"); require(b, N, "Behrend"); require(c, N, "lifted");
        if (a != greedyExtend({}, 1, N)) { std::cerr << "FATAL: Stanley != lexicographic greedy\n"; return 1; }
        r.st = a.size(); r.be = b.size(); r.li = c.size();
        Set s = search(N, runs, threads, opt, false);
        require(s, N, "search");
        r.k = s.size();
        r.file = out + "/e142_n" + std::to_string(N) + "_k" + std::to_string(r.k) + ".txt";
        { std::ofstream f(r.file, std::ios::binary); f << serialize(s, N); if (!f.flush()) { std::cerr << "FATAL: cannot write " << r.file << "\n"; return 1; } }
        int64_t n2 = 0, k2 = 0; std::string bytes, why;      // verify what is actually on disk
        bool ok = verifyFile(r.file, n2, k2, bytes, why) && n2 == N && size_t(k2) == r.k && r.k > std::max({r.st, r.be, r.li});
        if (!ok) { std::cerr << "FAIL " << r.file << ": " << why << "\n"; allOk = false; }
        r.sha = sha256(bytes);
        r.t = secs() - ts;
        rows.push_back(r);
    }
    std::printf("%4s | %7s | %7s %-14s | %6s | %5s | %6s | %5s | sha256\n", "N", "Stanley", "Behrend", "(params)", "Lifted", "k", "margin", "sec");
    for (auto& r : rows)
        std::printf("%4d | %7zu | %7zu %-14s | %6zu | %5zu | %+6d | %5.1f | %s\n", r.N, r.st, r.be, r.par.c_str(), r.li, r.k,
                    int(r.k) - int(std::max({r.st, r.be, r.li})), r.t, r.sha.c_str());
    std::printf("\nAll witnesses re-read from disk, verified, and above every baseline: %s   total %.1fs, %d threads\n",
                allOk ? "PASS" : "FAIL", secs(), threads);
    return allOk ? 0 : 1;
}
