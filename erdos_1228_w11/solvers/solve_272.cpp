// Erdos Problem #272 (OEIS A401861): large families of distinct subsets of {1..N} whose pairwise
// intersections are all non-empty arithmetic progressions (sizes 1 and 2 count as progressions).
//
// Build: g++ -O3 -std=c++17 -o solve_272 solve_272.cpp
// Run:   ./solve_272 [witness_dir=.] [threads=4] [scale=1] [only=0]
//        threads is an integer in 1..1024. scale is a number in (0, 1000] that multiplies the
//        local-search step budgets. Output is deterministic for a fixed scale.
//        only=15 runs just the calibration, only=16..20 just that N (so parts can run side by side).
//        Out-of-range or malformed argument values are rejected with exit status 2.
//
// What it does
//   1. Calibration at N=15: blind local search from the empty family (no construction given to it).
//   2. Baselines at N=16..20: central intervals, the size<=3 star at 1, greedy lift of a 109-set N=15 family.
//   3. Szabo's construction (Europ. J. Combin. 20 (1999); see arXiv:2607.23004 Sec. 2):
//        c = ceil(N/2), k = floor((N-1)/4). Start from all sets of size <=3 containing c. For d=1..k remove
//        the triples {c-2d,c,c+d}, {c-d,c,c+2d} and add P, P\{c+2d}, P\{c-2d}, P = {c-2d,c-d,c,c+d,c+2d}.
//        Each d is a net +1, so t = C(N,2) + 1 + k.
//   4. Local search trying to beat it: blind, started from Szabo, and restricted to families with NO common
//      element (families with a common element cannot beat Szabo, arXiv:2607.23004 Thm 1.4).
//   5. Writes the best family for each N, reads the file back, and verifies every pair independently.
//
// Sets are bitmasks: element e is bit e-1.
#include <algorithm>
#include <array>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using Family = std::vector<u32>;

static int popc(u32 x) { return __builtin_popcount(x); }

static bool isAP(u32 m) {  // non-empty arithmetic progression
    if (!m) return false;
    int prev = -1, diff = 0;
    for (; m; m &= m - 1) {
        int e = __builtin_ctz(m);
        if (prev >= 0) {
            if (!diff) diff = e - prev;
            else if (e - prev != diff) return false;
        }
        prev = e;
    }
    return true;
}

static std::vector<u8> apTable(int N) {
    std::vector<u8> t(size_t(1) << N);
    for (u32 m = 0; m < t.size(); ++m) t[m] = isAP(m);
    return t;
}

static int choose2(int n) { return n * (n - 1) / 2; }
static int szaboSize(int N) { return choose2(N) + 1 + (N - 1) / 4; }

static u32 commonElements(const Family& F) {
    u32 a = ~0u;
    for (u32 s : F) a &= s;
    return a;
}

// ---------- constructions ----------
static Family intervalsThroughMiddle(int N) {
    int m = (N + 1) / 2;
    Family F;
    for (int a = 1; a <= m; ++a)
        for (int b = m; b <= N; ++b) F.push_back(((1u << b) - 1) & ~((1u << (a - 1)) - 1));
    return F;
}

static Family star3(int N, int c) {
    Family F;
    u32 C = 1u << (c - 1);
    for (u32 m = 1; m < (1u << N); ++m)
        if ((m & C) && popc(m) <= 3) F.push_back(m);
    return F;
}

static Family szabo(int N) {
    int c = (N + 1) / 2, k = (N - 1) / 4;
    auto b = [&](int off) { return 1u << (c + off - 1); };
    Family base = star3(N, c);
    std::set<u32> F(base.begin(), base.end());
    for (int d = 1; d <= k; ++d) {
        F.erase(b(-2 * d) | b(0) | b(d));
        F.erase(b(-d) | b(0) | b(2 * d));
        u32 P = b(-2 * d) | b(-d) | b(0) | b(d) | b(2 * d);
        F.insert(P);
        F.insert(P & ~b(2 * d));
        F.insert(P & ~b(-2 * d));
    }
    return Family(F.begin(), F.end());
}

// Scan every subset of {1..N} by (size, bitmask) and keep whatever is compatible with all kept so far.
static Family greedyExtend(int N, Family F, const std::vector<u8>& ap) {
    std::set<u32> have(F.begin(), F.end());
    for (int sz = 1; sz <= N; ++sz)
        for (u32 m = 1; m < (1u << N); ++m) {
            if (popc(m) != sz || have.count(m)) continue;
            bool ok = true;
            for (u32 s : F)
                if (!ap[s & m]) { ok = false; break; }
            if (ok) { F.push_back(m); have.insert(m); }
        }
    return F;
}

// ---------- local search (tabu search for a maximum clique in the compatibility graph) ----------
// Pool: every non-empty subset for N<=16; for larger N all subsets of size <=5 plus every progression.
static Family makePool(int N, const std::vector<u8>& ap) {
    const int cap = N <= 16 ? N : 5;
    Family P;
    for (u32 m = 1; m < (1u << N); ++m)
        if (popc(m) <= cap || ap[m]) P.push_back(m);
    return P;
}

static Family tabu(const Family& fullPool, const std::vector<u8>& ap, const Family& start, const Family& locked,
                   long steps, u64 seed, size_t target) {
    std::mt19937_64 rng(seed);
    Family pool;  // vertices compatible with every locked set; locked sets are kept outside the pool
    for (u32 v : fullPool) {
        bool ok = true;
        for (u32 l : locked)
            if (v == l || !ap[v & l]) { ok = false; break; }
        if (ok) pool.push_back(v);
    }
    const int n = int(pool.size());
    if (!n) return locked;
    std::vector<int> conf(n, 0), where(n, -1), K;
    std::vector<long> tabuUntil(n, 0);
    auto put = [&](int v) {
        where[v] = int(K.size());
        K.push_back(v);
        u32 s = pool[v];
        for (int i = 0; i < n; ++i) conf[i] += !ap[pool[i] & s];
        conf[v] -= !ap[s];  // a set is never in conflict with itself
    };
    auto drop = [&](int v) {
        int p = where[v], last = K.back();
        K[p] = last; where[last] = p; K.pop_back(); where[v] = -1;
        u32 s = pool[v];
        for (int i = 0; i < n; ++i) conf[i] -= !ap[pool[i] & s];
        conf[v] += !ap[s];
    };
    auto force = [&](int v, long it) {
        for (size_t j = 0; j < K.size();) {
            int w = K[j];
            if (!ap[pool[w] & pool[v]]) { drop(w); tabuUntil[w] = it + 7 + long(rng() % 13); }
            else ++j;
        }
        put(v);
    };
    if (!start.empty()) {
        std::set<u32> s(start.begin(), start.end());
        for (int i = 0; i < n; ++i)
            if (s.count(pool[i]) && conf[i] == 0) put(i);
    }
    std::vector<int> best = K;
    long lastGain = 0;
    size_t localBest = K.size();
    for (long it = 1; it <= steps && best.size() + locked.size() < target; ++it) {
        int pick = -1, pickConf = 1 << 30;
        u32 ties = 0;
        for (int i = 0; i < n; ++i) {
            if (where[i] >= 0 || conf[i] > pickConf) continue;
            if (conf[i] && tabuUntil[i] > it) continue;
            if (conf[i] < pickConf) { pickConf = conf[i]; pick = i; ties = 1; }
            else if (u32((u64(u32(rng())) * ++ties) >> 32) == 0) pick = i;
        }
        if (pick < 0) continue;
        force(pick, it);
        if (K.size() > localBest) { localBest = K.size(); lastGain = it; }
        if (K.size() > best.size()) best = K;
        if (it - lastGain > 1500) {  // stuck: kick with a few random sets
            int kicks = 1 + int(rng() % 4);
            for (int q = 0; q < kicks; ++q) {
                int v = int(rng() % n);
                if (where[v] < 0) force(v, it);
            }
            localBest = K.size();
            lastGain = it;
        }
    }
    Family out = locked;
    for (int v : best) out.push_back(pool[v]);
    return out;
}

// Three pairwise compatible pool sets with no element common to all three.
static Family coreWithoutCommonElement(const Family& pool, const std::vector<u8>& ap, std::mt19937_64& rng) {
    // Half of the cores use progressions only, where large members are plausible.
    Family aps;
    for (u32 v : pool)
        if (ap[v] && popc(v) >= 2) aps.push_back(v);
    const Family& src = (rng() & 1) ? aps : pool;
    for (;;) {
        u32 a = src[rng() % src.size()], b = src[rng() % src.size()], c = src[rng() % src.size()];
        if (a == b || b == c || a == c || (a & b & c)) continue;
        if (ap[a & b] && ap[a & c] && ap[b & c]) return {a, b, c};
    }
}

// ---------- canonical file format, SHA-256, independent verification ----------
static std::string serialize(int N, const Family& F) {
    std::vector<std::string> L;
    for (u32 s : F) {
        std::string l;
        for (int e = 1; e <= N; ++e)
            if (s >> (e - 1) & 1) l += (l.empty() ? "" : " ") + std::to_string(e);
        L.push_back(l);
    }
    std::sort(L.begin(), L.end());  // bytewise line order, i.e. LC_ALL=C sort
    std::string o = std::to_string(N) + " " + std::to_string(F.size()) + "\n";
    for (auto& l : L) o += l + "\n";
    return o;
}

static std::string sha256(const std::string& in) {
    static const u32 k[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
    u32 h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    auto rot = [](u32 x, int r) { return (x >> r) | (x << (32 - r)); };
    std::string m = in;
    m += char(0x80);
    while (m.size() % 64 != 56) m += char(0);
    for (int i = 7; i >= 0; --i) m += char((u64(in.size()) * 8) >> (8 * i));
    for (size_t p = 0; p < m.size(); p += 64) {
        u32 w[64], v[8];
        for (int i = 0; i < 16; ++i)
            w[i] = u32(u8(m[p+4*i])) << 24 | u32(u8(m[p+4*i+1])) << 16 | u32(u8(m[p+4*i+2])) << 8 | u8(m[p+4*i+3]);
        for (int i = 16; i < 64; ++i)
            w[i] = w[i-16] + w[i-7] + (rot(w[i-15],7) ^ rot(w[i-15],18) ^ (w[i-15] >> 3))
                 + (rot(w[i-2],17) ^ rot(w[i-2],19) ^ (w[i-2] >> 10));
        std::copy(h, h + 8, v);
        for (int i = 0; i < 64; ++i) {
            u32 t1 = v[7] + (rot(v[4],6) ^ rot(v[4],11) ^ rot(v[4],25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + k[i] + w[i];
            u32 t2 = (rot(v[0],2) ^ rot(v[0],13) ^ rot(v[0],22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            for (int j = 7; j > 0; --j) v[j] = v[j-1];
            v[4] += t1;
            v[0] = t1 + t2;
        }
        for (int i = 0; i < 8; ++i) h[i] += v[i];
    }
    char buf[65];
    for (int i = 0; i < 8; ++i) std::snprintf(buf + 8 * i, 9, "%08x", h[i]);
    return std::string(buf, 64);
}

// Parses the text itself and uses explicit element lists: shares no code with the search.
static bool verifyText(const std::string& text, int wantN, size_t wantT, std::string& err) {
    if (text.empty() || text.back() != '\n') { err = "no trailing newline"; return false; }
    std::istringstream in(text);
    std::string line;
    std::getline(in, line);
    if (line != std::to_string(wantN) + " " + std::to_string(wantT)) { err = "bad header"; return false; }
    std::vector<std::vector<int>> S;
    std::string prev;
    while (std::getline(in, line)) {
        if (!S.empty() && !(prev < line)) { err = "lines not strictly sorted"; return false; }
        prev = line;
        std::istringstream ls(line);
        std::vector<int> v;
        std::string again;
        for (int x; ls >> x;) { v.push_back(x); again += (again.empty() ? "" : " ") + std::to_string(x); }
        if (v.empty() || again != line) { err = "empty or non-canonical line"; return false; }
        for (size_t i = 0; i < v.size(); ++i)
            if (v[i] < 1 || v[i] > wantN || (i && v[i] <= v[i-1])) { err = "bad element"; return false; }
        S.push_back(v);
    }
    if (S.size() != wantT) { err = "wrong number of sets"; return false; }
    if (std::set<std::vector<int>>(S.begin(), S.end()).size() != wantT) { err = "duplicate set"; return false; }
    for (size_t i = 0; i < S.size(); ++i)
        for (size_t j = i + 1; j < S.size(); ++j) {
            std::vector<int> x;
            std::set_intersection(S[i].begin(), S[i].end(), S[j].begin(), S[j].end(), std::back_inserter(x));
            bool ok = !x.empty();
            for (size_t q = 2; q < x.size(); ++q) ok = ok && x[q] - x[q-1] == x[1] - x[0];
            if (!ok) { err = "bad pair " + std::to_string(i) + "," + std::to_string(j); return false; }
        }
    return true;
}

static void die(const std::string& m) { std::cerr << "FATAL: " << m << "\n"; std::exit(1); }

static void checkFamily(int N, const Family& F, const char* what) {
    std::string err;
    if (!verifyText(serialize(N, F), N, F.size(), err)) die(std::string(what) + " N=" + std::to_string(N) + ": " + err);
}

template <class Fn>
static void parallelFor(int jobs, int threads, Fn fn) {
    std::atomic<int> next{0};
    std::vector<std::thread> T;
    for (int t = 0; t < threads; ++t)
        T.emplace_back([&] { for (int j; (j = next++) < jobs;) fn(j); });
    for (auto& t : T) t.join();
}

// ---------- argument parsing ----------
// The whole string must be a number in the stated range; anything else exits with status 2.
[[noreturn]] static void badValue(const char* name, const char* text, const char* want) {
    std::cerr << "invalid value '" << text << "' for " << name << ": expected " << want << "\n";
    std::exit(2);
}

static bool startsWithSpace(const char* text) { return std::isspace(static_cast<unsigned char>(*text)) != 0; }

static bool parseLong(const char* text, long& v) {
    char* end = nullptr;
    errno = 0;
    v = std::strtol(text, &end, 10);
    return end != text && *end == '\0' && errno == 0 && !startsWithSpace(text);
}

static bool parseDouble(const char* text, double& v) {
    char* end = nullptr;
    errno = 0;
    v = std::strtod(text, &end);
    return end != text && *end == '\0' && errno == 0 && !startsWithSpace(text);
}

static int parseThreads(const char* text) {
    long v = 0;
    if (!parseLong(text, v) || v < 1 || v > 1024) badValue("threads", text, "an integer in [1, 1024]");
    return int(v);
}

static double parseScale(const char* text) {
    double v = 0;
    if (!parseDouble(text, v) || !std::isfinite(v) || !(v > 0.0 && v <= 1000.0))
        badValue("scale", text, "a number in (0, 1000]");
    return v;
}

static int parseOnly(const char* text) {
    long v = 0;
    if (!parseLong(text, v) || (v != 0 && (v < 15 || v > 20))) badValue("only", text, "0 or an integer in [15, 20]");
    return int(v);
}

// base * scale rounded down, checked before the conversion (an out-of-range double-to-long cast is undefined).
static long stepBudget(long base, double scale) {
    const double v = double(base) * scale;
    if (!std::isfinite(v) || v < 0.0 || v > double(std::numeric_limits<int32_t>::max())) die("step budget out of range");
    return long(v);
}

int main(int argc, char** argv) {
    if (argc > 5) {
        std::cerr << "too many arguments: expected at most 4 ([dir] [threads] [scale] [only])\n";
        return 2;
    }
    std::string dir = argc > 1 ? argv[1] : ".";
    const int threads = argc > 2 ? parseThreads(argv[2]) : 4;
    const double scale = argc > 3 ? parseScale(argv[3]) : 1.0;
    const int only = argc > 4 ? parseOnly(argv[4]) : 0;
    const long calSteps = stepBudget(60000, scale), mainSteps = stepBudget(40000, scale), coreSteps = stepBudget(6000, scale);

    // ----- 1. calibration -----
    Family cal;
    if (!only || only == 15) {
        const int N = 15, runs = 8;
        auto ap = apTable(N);
        Family pool = makePool(N, ap);
        std::vector<Family> R(runs);
        parallelFor(runs, threads, [&](int j) { R[j] = tabu(pool, ap, {}, {}, calSteps, 1000 + j, 1 << 30); });
        std::cout << "Calibration N=15 (exact a(15)=109), blind search from the empty family, best per seed:";
        for (auto& f : R) { checkFamily(N, f, "blind"); std::cout << ' ' << f.size(); if (f.size() > cal.size()) cal = f; }
        Family z = szabo(N);
        checkFamily(N, z, "szabo");
        std::cout << "\n  blind best = " << cal.size() << ", Szabo construction = " << z.size() << "\n" << std::flush;
        if (z.size() != 109) die("construction does not reach 109");
        if (cal.size() > 109) die("exceeded the exact value a(15): bug");
        for (int n = 1; n <= 15; ++n) checkFamily(n, szabo(n), "szabo");
    }

    // ----- 2-5. N = 16..20 -----
    struct Row { int N, a, b, c, sz, blind, polish, nocommon, t; std::string sha; };
    std::vector<Row> rows;
    for (int N = 16; N <= 20; ++N) {
        if (only && only != N) continue;
        Row r{};
        r.N = N;
        auto ap = apTable(N);
        Family pool = makePool(N, ap);

        Family A = intervalsThroughMiddle(N), B = star3(N, 1), C = greedyExtend(N, szabo(15), ap), Z = szabo(N);
        checkFamily(N, A, "intervals"); checkFamily(N, B, "star"); checkFamily(N, C, "lift"); checkFamily(N, Z, "szabo");
        r.a = int(A.size()); r.b = int(B.size()); r.c = int(C.size()); r.sz = int(Z.size());
        if (r.sz != szaboSize(N)) die("size formula mismatch");

        const int blind = 4, polish = 4, nocommon = 200;
        std::vector<Family> R(blind + polish + nocommon);
        parallelFor(int(R.size()), threads, [&](int j) {
            u64 seed = u64(N) * 100000 + j;
            if (j < blind) R[j] = tabu(pool, ap, {}, {}, mainSteps, seed, 1 << 30);
            else if (j < blind + polish) R[j] = tabu(pool, ap, Z, {}, mainSteps, seed, 1 << 30);
            else {
                std::mt19937_64 rng(seed ^ 0x9e3779b97f4a7c15ULL);
                Family core = coreWithoutCommonElement(pool, ap, rng);
                R[j] = tabu(pool, ap, {}, core, coreSteps, seed, 1 << 30);
            }
        });
        Family best = Z;
        for (int j = 0; j < int(R.size()); ++j) {
            checkFamily(N, R[j], "search");
            int s = int(R[j].size());
            int& slot = j < blind ? r.blind : j < blind + polish ? r.polish : r.nocommon;
            slot = std::max(slot, s);
            if (j >= blind + polish && commonElements(R[j])) die("no-common-element run has a common element");
            if (s > int(best.size())) best = R[j];
        }
        r.t = int(best.size());

        std::string text = serialize(N, best);
        std::string path = dir + "/e272_n" + std::to_string(N) + "_t" + std::to_string(r.t) + ".txt";
        { std::ofstream o(path, std::ios::binary); o << text; if (!o.flush()) die("cannot write " + path); }
        std::ifstream i(path, std::ios::binary);
        std::string back((std::istreambuf_iterator<char>(i)), std::istreambuf_iterator<char>());
        std::string err;
        if (!verifyText(back, N, best.size(), err)) die(path + ": " + err);
        r.sha = sha256(back);
        rows.push_back(r);
        std::cout << "N=" << N << " done: t=" << r.t << " (file re-read and all " << choose2(r.t) << " pairs verified)\n" << std::flush;
    }

    if (rows.empty()) return 0;
    std::printf("\n%3s %9s %8s %9s %7s | %6s %6s %9s | %4s  %s\n", "N", "intervals", "C(N,2)+1", "lift(109)", "Szabo",
                "blind", "polish", "no-common", "t", "sha256");
    for (auto& r : rows)
        std::printf("%3d %9d %8d %9d %7d | %6d %6d %9d | %4d  %s\n", r.N, r.a, r.b, r.c, r.sz, r.blind, r.polish,
                    r.nocommon, r.t, r.sha.c_str());
    for (auto& r : rows) {
        int m = std::max({r.a, r.b, r.c});
        std::printf("N=%d: t - max(baselines) = %d%s\n", r.N, r.t - m, r.t > m ? "" : "   <-- TIES the lifted baseline");
    }
}
