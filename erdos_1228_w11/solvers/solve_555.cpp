// Erdos Problem #555, case C_4: constructive lower bounds for R_k(C_4).
//
// A k-edge-colouring of K_M in which every colour class is C_4-free proves R_k(C_4) >= M + 1.
// A colour class is C_4-free iff every pair of distinct vertices has at most one common neighbour
// in that colour.
//
// Build:  g++ -O3 -std=c++17 -pthread solve_555.cpp -o solve_555
// Run:    ./solve_555 OUTDIR                          calibration, baselines, witnesses, table
//         ./solve_555 verify FILE...                  re-verify witness files
//         ./solve_555 search k M secs threads seed L  annealing over random symmetry types
//                                                     (L = order of the symmetry, 0 = random)
//                                                     1 <= k <= 10, 2 <= M <= 100, L <= M; malformed or
//                                                     out-of-range arguments exit with status 1
//
// Published values (Radziszowski, Small Ramsey Numbers, DS1 rev. 18): R_4 = 18, 27 <= R_5 <= 29,
// 34 <= R_6 <= 38, R_k >= k^2 + 2 for prime powers k, R_k <= k^2 + k + 1, R_k <= k^2 + k - 1 for even k.
// R_6 >= 37 was first made public by D. Kirtchakov (doi:10.5281/zenodo.24992468, 9 Dec 2026) from a
// partition of Z_36 into six Sidon sets; sidonPartition() below uses the same idea, with its own search.
#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <array>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;

struct Coloring {
    int k = 0, M = 0;
    vector<int> c;  // M*M, symmetric, -1 on the diagonal
    Coloring() {}
    Coloring(int k_, int M_) : k(k_), M(M_), c(size_t(M_) * M_, -1) {}
    int get(int u, int v) const { return c[size_t(u) * M + v]; }
    void set(int u, int v, int x) { c[size_t(u) * M + v] = c[size_t(v) * M + u] = x; }
};

// ---------------------------------------------------------------- verification
// Works from the raw definition; shares nothing with the search code.
static bool verifyColoring(const Coloring& g, string* why = nullptr) {
    auto fail = [&](const string& s) { if (why) *why = s; return false; };
    for (int u = 0; u < g.M; u++)
        for (int v = 0; v < g.M; v++) {
            if (u == v) continue;
            int x = g.get(u, v);
            if (x < 0 || x >= g.k) return fail("colour out of range");
            if (x != g.get(v, u)) return fail("asymmetric");
        }
    for (int col = 0; col < g.k; col++)
        for (int a = 0; a < g.M; a++)
            for (int b = a + 1; b < g.M; b++) {
                int common = 0;
                for (int w = 0; w < g.M; w++)
                    if (w != a && w != b && g.get(a, w) == col && g.get(b, w) == col) common++;
                if (common > 1) return fail("monochromatic C4 in colour " + to_string(col));
            }
    return true;
}

static string canonicalText(const Coloring& g) {
    ostringstream o;
    o << g.k << ' ' << g.M << '\n';
    for (int u = 0; u < g.M; u++)
        for (int v = u + 1; v < g.M; v++) o << u << ' ' << v << ' ' << g.get(u, v) << '\n';
    return o.str();
}

// Strict: the bytes must be exactly the canonical serialisation, so each edge appears exactly once
// in lexicographic order.
static bool verifyText(const string& text, Coloring& g, string& why) {
    istringstream in(text);
    long long k, M;
    if (!(in >> k >> M) || k < 1 || k > 1000 || M < 1 || M > 5000) { why = "bad header"; return false; }
    g = Coloring(int(k), int(M));
    for (int u = 0; u < M; u++)
        for (int v = u + 1; v < M; v++) {
            long long a, b, c;
            if (!(in >> a >> b >> c)) { why = "too few lines"; return false; }
            if (a != u || b != v) { why = "edge missing, repeated or out of order"; return false; }
            if (c < 0 || c >= k) { why = "colour out of range"; return false; }
            g.set(u, v, int(c));
        }
    if (canonicalText(g) != text) { why = "not in canonical form"; return false; }
    return verifyColoring(g, &why);
}

static string readFile(const string& p) {
    ifstream f(p, ios::binary);
    if (!f) { cerr << "cannot read " << p << "\n"; exit(1); }
    stringstream s; s << f.rdbuf();
    return s.str();
}

static string sha256(const string& msg) {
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
    auto rr = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
    string m = msg;
    uint64_t bits = uint64_t(msg.size()) * 8;
    m += char(0x80);
    while (m.size() % 64 != 56) m += char(0);
    for (int i = 7; i >= 0; i--) m += char((bits >> (8 * i)) & 0xff);
    for (size_t off = 0; off < m.size(); off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++)
            w[i] = uint32_t(uint8_t(m[off + 4 * i])) << 24 | uint32_t(uint8_t(m[off + 4 * i + 1])) << 16 |
                   uint32_t(uint8_t(m[off + 4 * i + 2])) << 8 | uint32_t(uint8_t(m[off + 4 * i + 3]));
        for (int i = 16; i < 64; i++)
            w[i] = w[i - 16] + (rr(w[i - 15], 7) ^ rr(w[i - 15], 18) ^ (w[i - 15] >> 3)) + w[i - 7] +
                   (rr(w[i - 2], 17) ^ rr(w[i - 2], 19) ^ (w[i - 2] >> 10));
        uint32_t s[8];
        memcpy(s, h, sizeof s);
        for (int i = 0; i < 64; i++) {
            uint32_t t1 = s[7] + (rr(s[4], 6) ^ rr(s[4], 11) ^ rr(s[4], 25)) + ((s[4] & s[5]) ^ (~s[4] & s[6])) + K[i] + w[i];
            uint32_t t2 = (rr(s[0], 2) ^ rr(s[0], 13) ^ rr(s[0], 22)) + ((s[0] & s[1]) ^ (s[0] & s[2]) ^ (s[1] & s[2]));
            for (int j = 7; j > 0; j--) s[j] = s[j - 1];
            s[4] += t1;
            s[0] = t1 + t2;
        }
        for (int i = 0; i < 8; i++) h[i] += s[i];
    }
    char buf[65];
    for (int i = 0; i < 8; i++) snprintf(buf + 8 * i, 9, "%08x", h[i]);
    return buf;
}

// ---------------------------------------------------------------- finite fields GF(p^e)
struct Field {
    int q = 0, p = 0, e = 0;
    vector<int> A, X;  // addition and multiplication tables
    int add(int a, int b) const { return A[a * q + b]; }
    int mul(int a, int b) const { return X[a * q + b]; }
    int neg(int a) const { for (int b = 0; b < q; b++) if (add(a, b) == 0) return b; return -1; }
    int sub(int a, int b) const { return add(a, neg(b)); }
};
static bool primePower(int q, int& p, int& e) {
    if (q < 2) return false;
    for (p = 2; q % p; p++) {}
    e = 0;
    while (q % p == 0) { q /= p; e++; }
    return q == 1;
}
static Field makeField(int q) {
    Field F;
    F.q = q;
    if (!primePower(q, F.p, F.e)) { cerr << "not a prime power\n"; exit(1); }
    int p = F.p, e = F.e;
    auto dig = [&](int a) { vector<int> d(e); for (int i = 0; i < e; i++) { d[i] = a % p; a /= p; } return d; };
    auto und = [&](const vector<int>& d) { int a = 0; for (int i = e - 1; i >= 0; i--) a = a * p + d[i]; return a; };
    F.A.assign(q * q, 0);
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
        auto x = dig(a), y = dig(b);
        for (int i = 0; i < e; i++) x[i] = (x[i] + y[i]) % p;
        F.A[a * q + b] = und(x);
    }
    for (int tail = 0; tail < q; tail++) {  // monic modulus x^e + tail; accept iff no zero divisors
        auto t = dig(tail);
        F.X.assign(q * q, 0);
        bool ok = true;
        for (int a = 0; a < q && ok; a++) for (int b = 0; b < q && ok; b++) {
            auto x = dig(a), y = dig(b);
            vector<int> r(2 * e, 0);
            for (int i = 0; i < e; i++) for (int j = 0; j < e; j++) r[i + j] = (r[i + j] + x[i] * y[j]) % p;
            for (int i = 2 * e - 1; i >= e; i--) {
                int c = r[i];
                r[i] = 0;
                for (int j = 0; j < e; j++) r[i - e + j] = ((r[i - e + j] - c * t[j]) % p + p) % p;
            }
            r.resize(e);
            int v = und(r);
            F.X[a * q + b] = v;
            if (a && b && v == 0) ok = false;
        }
        if (ok) return F;
    }
    cerr << "no field\n";
    exit(1);
}

// ---------------------------------------------------------------- algebraic constructions
// q colours on q^2 + 1 vertices, every prime power q (bound of Lazebnik-Woldar for odd q, extended
// to all q by Ling and by Lazebnik-Mubayi).
// Vertices (x,y) in F_q^2 plus w.  Colour of {(x,y),(x',y')} is y + y' - x x'; colour of {w,(x,y)} is x.
//  * (a,b) != (a',b') have a common c-neighbour (x,y) iff y = ax + c - b = a'x + c - b':
//    at most one solution, and none when a = a'.
//  * w's c-neighbours all have x = c, so two of them have no other common c-neighbour, and any (a,b)
//    has at most one c-neighbour with x = c.
static Coloring affinePlusOne(int q) {
    Field F = makeField(q);
    Coloring g(q, q * q + 1);
    for (int i = 0; i < q * q; i++) {
        for (int j = i + 1; j < q * q; j++)
            g.set(i, j, F.sub(F.add(i % q, j % q), F.mul(i / q, j / q)));
        g.set(i, q * q, i / q);
    }
    return g;
}

// Chung-Graham / Irving: q + 1 colours on q^2 + q + 1 vertices.  With D a Singer difference set mod
// n = q^2+q+1, the sums x + y in D + t define C_4-free graphs; q + 1 translates cover all of Z_n
// as sums whenever the t's satisfy D + T = Z_n.  T = -D works since every residue is a difference.
static vector<int> differenceSet(int q) {
    int n = q * q + q + 1;
    vector<int> D = {0, 1};
    vector<char> used(n, 0);
    used[1] = used[n - 1] = 1;
    struct R {
        static bool go(vector<int>& D, vector<char>& used, int n, int q) {
            if (int(D.size()) == q + 1) return true;
            for (int x = D.back() + 1; x < n; x++) {
                vector<int> mk;
                bool ok = true;
                for (int d : D) {
                    int a = x - d, b = n - a;
                    if (used[a] || used[b] || a == b) { ok = false; break; }
                    used[a] = used[b] = 1;
                    mk.push_back(a); mk.push_back(b);
                }
                if (ok) { D.push_back(x); if (go(D, used, n, q)) return true; D.pop_back(); }
                for (int m : mk) used[m] = 0;
            }
            return false;
        }
    };
    if (!R::go(D, used, n, q)) { cerr << "no difference set\n"; exit(1); }
    return D;
}
static Coloring chungGraham(int k) {
    int q = k - 1, n = q * q + q + 1;
    auto D = differenceSet(q);
    vector<int> cl(n, -1);
    for (int i = 0; i <= q; i++) for (int d : D) { int r = ((d - D[i]) % n + n) % n; if (cl[r] < 0) cl[r] = i; }
    Coloring g(k, n);
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) g.set(u, v, cl[(u + v) % n]);
    return g;
}

// Partition Z_n into n/s Sidon sets of size s, by exact cover over all Sidon s-sets of Z_n (n <= 63).
// Colouring {u,v} by the class of u + v is C_4-free: a 4-cycle u,v,w,x in one class would give
// (u+v) - (v+w) = (x+u) - (w+x), a repeated difference u - w inside that class.
struct SidonCover {
    int n, s;
    vector<vector<uint64_t>> by;  // Sidon sets indexed by least element
    vector<uint64_t> sol;
    vector<int> cur;
    void gen(uint64_t mask, uint64_t diffs) {
        if (int(cur.size()) == s) { by[cur[0]].push_back(mask); return; }
        for (int x = cur.back() + 1; x < n; x++) {
            uint64_t d = diffs;
            bool ok = true;
            for (int y : cur) {
                uint64_t p = 1ULL << (x - y), m = 1ULL << (n - x + y);
                if (p == m || (d & (p | m))) { ok = false; break; }
                d |= p | m;
            }
            if (ok) { cur.push_back(x); gen(mask | 1ULL << x, d); cur.pop_back(); }
        }
    }
    bool cover(uint64_t used) {
        if (used == (1ULL << n) - 1) return true;
        int x = 0;
        while (used >> x & 1) x++;
        for (uint64_t b : by[x]) if (!(b & used)) {
            sol.push_back(b);
            if (cover(used | b)) return true;
            sol.pop_back();
        }
        return false;
    }
};
static Coloring sidonPartition(int n, int s) {
    SidonCover S;
    S.n = n; S.s = s; S.by.resize(n);
    for (int f = 0; f < n; f++) { S.cur = {f}; S.gen(1ULL << f, 0); }
    if (!S.cover(0)) { cerr << "no Sidon partition\n"; exit(1); }
    vector<int> cl(n);
    printf("  Z_%d into Sidon sets:", n);
    for (size_t i = 0; i < S.sol.size(); i++) {
        printf(" {");
        bool first = true;
        for (int x = 0; x < n; x++) if (S.sol[i] >> x & 1) { cl[x] = int(i); printf(first ? "%d" : ",%d", x); first = false; }
        printf("}");
    }
    printf("\n");
    Coloring g(n / s, n);
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) g.set(u, v, cl[(u + v) % n]);
    return g;
}

// ---------------------------------------------------------------- deterministic baselines
static bool createsC4(const Coloring& g, int n, int u, int v, int c) {  // path u-a-b-v in colour c?
    for (int a = 0; a < n; a++) {
        if (a == u || a == v || g.get(u, a) != c) continue;
        for (int b = 0; b < n; b++)
            if (b != u && b != v && b != a && g.get(a, b) == c && g.get(b, v) == c) return true;
    }
    return false;
}
static bool greedyEdge(Coloring& g, int n, int u, int v) {
    for (int c = 0; c < g.k; c++) if (!createsC4(g, n, u, v, c)) { g.set(u, v, c); return true; }
    return false;
}
// First fit, no backtracking.  byVertex: edges ordered (v,u), u < v, so K_M is grown vertex by vertex.
// Otherwise for each M the edges of K_M are taken in order (u,v); largest M that completes, scanning
// every M up to the Chung-Graham upper bound k^2 + k (success is not monotone in M).
static int greedyM(int k, bool byVertex) {
    int cap = k * k + k, best = 1;
    if (byVertex) {
        Coloring g(k, cap);
        for (int v = 1; v < cap; v++) {
            for (int u = 0; u < v; u++) if (!greedyEdge(g, v + 1, u, v)) return v;
        }
        return cap;
    }
    for (int M = 2; M <= cap; M++) {
        Coloring g(k, M);
        bool ok = true;
        for (int u = 0; u < M && ok; u++) for (int v = u + 1; v < M && ok; v++) ok = greedyEdge(g, M, u, v);
        if (ok) best = M;
    }
    return best;
}
// Any two distinct connection elements a != +-b give the 4-cycle 0,a,a+b,b, so a class is a single
// {a,-a} (which itself is bad iff a has order 4).  Hence K_M needs floor(M/2) classes: exact optimum
// by direct count over M.
static int circulantM(int k) {
    int best = 1;
    for (int M = 2; M <= 4 * k + 4; M++) {
        bool ok = M / 2 <= k;
        for (int a = 1; a <= M / 2; a++) if ((4 * a) % M == 0 && (2 * a) % M != 0) ok = false;
        if (ok) best = M;
    }
    return best;
}

// ---------------------------------------------------------------- simulated annealing with symmetry
// Impose a vertex permutation pi (fixed points followed by cycles of length L) composed with a colour
// permutation sigma whose cycle lengths divide L.  Colourings with col(pi e) = sigma(col e) are given
// by one free colour per edge orbit.  Energy = number of monochromatic 4-cycles.
struct Sym { int L = 1, fixed = 0; vector<int> colorCycles; };

struct Annealer {
    int k, M;
    static const int MX = 100, KX = 10;
    uint8_t cd[KX][MX][MX];   // common neighbour counts
    uint8_t nb[KX][MX][MX], dg[KX][MX];
    struct Orbit { vector<array<uint8_t, 2>> e; vector<array<uint8_t, KX>> col; vector<int> allowed; int cur = 0; };
    vector<Orbit> orb;
    long long energy = 0;
    mt19937_64 rng;

    int removeE(int u, int v, int c) {
        int d = 0;
        for (int i = 0; i < dg[c][u]; i++) if (nb[c][u][i] != v) d += cd[c][nb[c][u][i]][v] - 1;
        auto del = [&](int a, int b) { int i = 0; while (nb[c][a][i] != b) i++; nb[c][a][i] = nb[c][a][--dg[c][a]]; };
        del(u, v); del(v, u);
        for (int i = 0; i < dg[c][u]; i++) { int a = nb[c][u][i]; cd[c][a][v]--; cd[c][v][a]--; }
        for (int i = 0; i < dg[c][v]; i++) { int a = nb[c][v][i]; cd[c][a][u]--; cd[c][u][a]--; }
        return -d;
    }
    int addE(int u, int v, int c) {
        int d = 0;
        for (int i = 0; i < dg[c][u]; i++) d += cd[c][nb[c][u][i]][v];
        for (int i = 0; i < dg[c][u]; i++) { int a = nb[c][u][i]; cd[c][a][v]++; cd[c][v][a]++; }
        for (int i = 0; i < dg[c][v]; i++) { int a = nb[c][v][i]; cd[c][a][u]++; cd[c][u][a]++; }
        nb[c][u][dg[c][u]++] = v; nb[c][v][dg[c][v]++] = u;
        return d;
    }
    // The tables above have fixed size and build() indexes them unchecked, so reject anything that
    // does not fit, including a symmetry that is not a permutation of {0..M-1} and {0..k-1}.
    static void checkArgs(int k, int M, const Sym& s) {
        auto fail = [](const string& why) { cerr << "invalid search parameters: " << why << "\n"; exit(1); };
        if (k < 1 || k > KX) fail("k=" + to_string(k) + " not in [1, " + to_string(KX) + "]");
        if (M < 2 || M > MX) fail("M=" + to_string(M) + " not in [2, " + to_string(MX) + "]");
        if (s.L < 1 || s.L > M) fail("L=" + to_string(s.L) + " not in [1, M=" + to_string(M) + "]");
        if (s.fixed < 0 || s.fixed > M) fail("fixed=" + to_string(s.fixed) + " not in [0, M=" + to_string(M) + "]");
        int sum = 0;
        for (int l : s.colorCycles) {
            if (l < 1 || l > k - sum || s.L % l) fail("colour cycles must divide L and sum to k");
            sum += l;
        }
        if (sum != k) fail("colour cycles must divide L and sum to k");
    }
    bool build(int k_, int M_, const Sym& s, uint64_t seed) {
        checkArgs(k_, M_, s);
        k = k_; M = M_; rng.seed(seed);
        vector<int> pi(M), sg(k);
        iota(pi.begin(), pi.end(), 0); iota(sg.begin(), sg.end(), 0);
        for (int i = s.fixed; i + s.L <= M; i += s.L) for (int j = 0; j < s.L; j++) pi[i + j] = i + (j + 1) % s.L;
        int at = 0;
        for (int l : s.colorCycles) { for (int j = 0; j < l; j++) sg[at + j] = at + (j + 1) % l; at += l; }
        vector<char> seen(size_t(M) * M, 0);
        orb.clear();
        for (int u = 0; u < M; u++) for (int v = u + 1; v < M; v++) {
            if (seen[u * M + v]) continue;
            Orbit o;
            array<uint8_t, KX> cur{};
            for (int c = 0; c < k; c++) cur[c] = c;
            int a = u, b = v;
            do {
                seen[min(a, b) * M + max(a, b)] = 1;
                o.e.push_back({uint8_t(a), uint8_t(b)});
                o.col.push_back(cur);
                a = pi[a]; b = pi[b];
                for (int c = 0; c < k; c++) cur[c] = sg[cur[c]];
            } while (min(a, b) != u || max(a, b) != v);
            for (int c = 0; c < k; c++) if (cur[c] == c) o.allowed.push_back(c);
            if (o.allowed.empty()) return false;
            orb.push_back(o);
        }
        randomise();
        return true;
    }
    void randomise() {
        memset(cd, 0, sizeof cd); memset(dg, 0, sizeof dg);
        energy = 0;
        for (auto& o : orb) {
            o.cur = o.allowed[rng() % o.allowed.size()];
            for (size_t i = 0; i < o.e.size(); i++) energy += addE(o.e[i][0], o.e[i][1], o.col[i][o.cur]);
        }
    }
    void load(const Coloring& g) {  // only for the trivial symmetry
        if (g.k != k || g.M != M) { cerr << "invalid colouring: size differs from the annealer's\n"; exit(1); }
        for (auto& o : orb) {
            int x = g.get(o.e[0][0], o.e[0][1]);
            if (o.e.size() != 1 || x < 0 || x >= k) { cerr << "invalid colouring: symmetric orbit or colour out of range\n"; exit(1); }
        }
        memset(cd, 0, sizeof cd); memset(dg, 0, sizeof dg);
        energy = 0;
        for (auto& o : orb) { o.cur = g.get(o.e[0][0], o.e[0][1]); energy += addE(o.e[0][0], o.e[0][1], o.cur); }
    }
    // Geometric cooling T0 -> T1 over `steps` proposals; true when a C4-free colouring is reached.
    bool anneal(long long steps, double T0, double T1, const atomic<bool>* stop, long long* lowest) {
        double T = T0, f = pow(T1 / T0, 1024.0 / double(steps));
        *lowest = energy;
        for (long long it = 0; it < steps && energy > 0; it++) {
            if ((it & 1023) == 1023) { T *= f; if (stop && stop->load(memory_order_relaxed)) return false; }
            Orbit& o = orb[rng() % orb.size()];
            if (o.allowed.size() < 2) continue;
            int c = o.allowed[rng() % o.allowed.size()];
            if (c == o.cur) continue;
            int d = 0;
            size_t n = o.e.size();
            for (size_t i = 0; i < n; i++) d += removeE(o.e[i][0], o.e[i][1], o.col[i][o.cur]);
            for (size_t i = 0; i < n; i++) d += addE(o.e[i][0], o.e[i][1], o.col[i][c]);
            if (d <= 0 || double(rng() >> 11) * 0x1.0p-53 < exp(-d / T)) {
                o.cur = c; energy += d;
                if (energy < *lowest) *lowest = energy;
            } else {
                for (size_t i = n; i-- > 0;) removeE(o.e[i][0], o.e[i][1], o.col[i][c]);
                for (size_t i = n; i-- > 0;) addE(o.e[i][0], o.e[i][1], o.col[i][o.cur]);
            }
        }
        return energy == 0;
    }
    Coloring result() const {
        Coloring g(k, M);
        for (auto& o : orb) for (size_t i = 0; i < o.e.size(); i++) g.set(o.e[i][0], o.e[i][1], o.col[i][o.cur]);
        return g;
    }
};

static string symText(const Sym& s) {
    string t = "L=" + to_string(s.L) + " fixed=" + to_string(s.fixed) + " colourCycles=";
    for (int c : s.colorCycles) t += to_string(c) + ",";
    t.pop_back();
    return t;
}

static int searchMode(int k, int M, double secs, int threads, uint64_t seed, int wantL,
                      double tHi, double tLo) {
    atomic<bool> stop{false};
    mutex mu;
    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    struct Rec { long long e; string s; };
    vector<Rec> top;
    Coloring found;
    vector<thread> th;
    for (int t = 0; t < threads; t++) th.emplace_back([&, t] {
        mt19937_64 r(seed * 1000003 + t);
        auto A = make_unique<Annealer>(), B = make_unique<Annealer>();
        while (!stop && el() < secs) {
            Sym s;
            static const int Ls[] = {2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16};
            s.L = wantL ? wantL : Ls[r() % 11];
            if (s.L > M) continue;
            s.fixed = M % s.L;
            if (r() % 4 == 0 && s.fixed + s.L <= 6) s.fixed += s.L;
            int left = k;
            while (left) { int l = 1 + r() % left; if (s.L % l == 0) { s.colorCycles.push_back(l); left -= l; } }
            sort(s.colorCycles.rbegin(), s.colorCycles.rend());
            uint64_t sd = r();
            if (!A->build(k, M, s, sd)) continue;
            long long steps = (long long)(A->orb.size()) * (20000LL << (r() % 4));
            double T0 = tHi * s.L, T1 = tLo * s.L;
            long long low;
            bool ok = A->anneal(steps, T0, T1, &stop, &low);
            string extra;
            if (!ok && A->energy <= 12 && !stop) {  // near miss: drop the symmetry and repair
                Coloring near = A->result();
                long long e0 = A->energy;
                for (int rep = 0; rep < 4 && !ok && !stop; rep++) {
                    B->build(k, M, Sym{1, 0, vector<int>(k, 1)}, sd + rep);
                    B->load(near);
                    long long l2;
                    ok = B->anneal(6000000, 0.16 + 0.03 * rep, 0.10, &stop, &l2);
                    low = min(low, l2);
                }
                extra = " symE=" + to_string(e0);
                if (ok) swap(A, B), extra += " REPAIRED";
            }
            lock_guard<mutex> lk(mu);
            char b[300];
            snprintf(b, sizeof b, "%s seed=%llu steps=%lld%s", symText(s).c_str(), (unsigned long long)sd, steps, extra.c_str());
            if (ok && !stop) {
                stop = true; found = A->result();
                printf("FOUND k=%d M=%d %s t=%.1f\n", k, M, b, el());
            }
            top.push_back({low, b});
        }
    });
    for (auto& x : th) x.join();
    sort(top.begin(), top.end(), [](const Rec& a, const Rec& b) { return a.e < b.e; });
    printf("k=%d M=%d runs=%zu t=%.0f\n", k, M, top.size(), el());
    for (size_t i = 0; i < top.size() && i < 8; i++) printf("  C4s=%lld %s\n", top[i].e, top[i].s.c_str());
    if (found.M) {
        string why;
        if (!verifyColoring(found, &why)) { printf("VERIFY FAILED %s\n", why.c_str()); return 1; }
        ofstream("found_k" + to_string(k) + "_M" + to_string(M) + ".txt", ios::binary) << canonicalText(found);
        return 0;
    }
    return 2;
}

// ---------------------------------------------------------------- main pipeline
static Coloring circulantColoring(int k) {  // M = 2k + 1, colour = |u - v| cyclic distance - 1
    int M = 2 * k + 1;
    Coloring g(k, M);
    for (int u = 0; u < M; u++) for (int v = u + 1; v < M; v++) g.set(u, v, min(v - u, M - v + u) - 1);
    return g;
}
static void require(const Coloring& g, const string& what) {
    string why;
    if (!verifyColoring(g, &why)) { cerr << "INVALID " << what << ": " << why << "\n"; exit(1); }
}
// Annealing from a recorded seed, then from fresh seeds should floating point differ elsewhere.
static Coloring annealed(int k, int M, const Sym& s, uint64_t seed, long long steps, double hi, double lo) {
    auto A = make_unique<Annealer>();
    for (int t = 0; t < 200; t++) {
        long long low;
        if (A->build(k, M, s, seed + t) && A->anneal(steps, hi * s.L, lo * s.L, nullptr, &low)) {
            printf("  annealed k=%d M=%d: %s seed=%llu\n", k, M, symText(s).c_str(), (unsigned long long)(seed + t));
            return A->result();
        }
    }
    cerr << "annealing failed\n";
    exit(1);
}

// Command-line numbers: the whole string must be a number in the stated range, else exit(1).
[[noreturn]] static void badArg(const char* name, const char* text, const string& want) {
    cerr << "invalid value '" << text << "' for " << name << ": expected " << want << "\n";
    exit(1);
}
static int parseInt(const char* name, const char* text, int lo, int hi) {
    char* end = nullptr;
    errno = 0;
    long long v = strtoll(text, &end, 10);
    if (end == text || *end || errno == ERANGE || v < lo || v > hi)
        badArg(name, text, "an integer in [" + to_string(lo) + ", " + to_string(hi) + "]");
    return int(v);
}
static uint64_t parseSeed(const char* name, const char* text) {
    char* end = nullptr;
    errno = 0;
    unsigned long long v = strtoull(text, &end, 10);
    if (end == text || *end || errno == ERANGE || strchr(text, '-')) badArg(name, text, "an unsigned 64-bit integer");
    return v;
}
static double parsePositive(const char* name, const char* text, int hi) {
    char* end = nullptr;
    double v = strtod(text, &end);
    if (end == text || *end || !(v > 0 && v <= hi))  // the negated test also rejects NaN
        badArg(name, text, "a number in (0, " + to_string(hi) + "]");
    return v;
}

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc >= 8 && argc <= 10 && string(argv[1]) == "search") {
        const int k = parseInt("k", argv[2], 1, Annealer::KX), M = parseInt("M", argv[3], 2, Annealer::MX);
        const double secs = parsePositive("secs", argv[4], 100000000);
        const int threads = parseInt("threads", argv[5], 1, 1024);
        const uint64_t seed = parseSeed("seed", argv[6]);
        const int L = parseInt("L", argv[7], 0, M);
        const double tHi = argc > 8 ? parsePositive("Thi", argv[8], 1000) : 0.35;
        const double tLo = argc > 9 ? parsePositive("Tlo", argv[9], 1000) : 0.15;
        return searchMode(k, M, secs, threads, seed, L, tHi, tLo);
    }
    if (argc >= 3 && string(argv[1]) == "verify") {
        bool all = true;
        for (int i = 2; i < argc; i++) {
            string t = readFile(argv[i]), why;
            Coloring g;
            bool ok = verifyText(t, g, why);
            all &= ok;
            printf("%s k=%d M=%d %s %s\n", ok ? "OK  " : "FAIL", g.k, g.M, ok ? sha256(t).c_str() : why.c_str(), argv[i]);
        }
        return all ? 0 : 1;
    }
    if (argc != 2 || string(argv[1]) == "search") { cerr << "usage: solve_555 OUTDIR | verify FILE... | search k M secs threads seed L [Thi Tlo]\n"; return 1; }
    string out = argv[1];

    printf("Calibration k=4 (R_4(C_4) = 18, so M = 17)\n");
    Coloring cal = annealed(4, 17, Sym{4, 1, {2, 1, 1}}, 12634614035977637413ULL, 1440000, 0.8, 0.12);
    require(cal, "calibration (annealed)");
    require(affinePlusOne(4), "calibration (algebraic)");
    printf("  annealed and algebraic 4-colourings of K_17 both have zero monochromatic C4\n\n");

    struct Row { int k, gv, gr, ci, cgTask, cg, M; string file, sha; };
    vector<Row> rows;
    for (int k = 5; k <= 9; k++) {
        Row r;
        r.k = k;
        r.gv = greedyM(k, true);
        r.gr = greedyM(k, false);
        r.ci = circulantM(k);
        if (r.ci != 2 * k + 1) { cerr << "circulant optimum mismatch\n"; return 1; }
        require(circulantColoring(k), "circulant");
        int q = k - 1, p, e;
        while (!primePower(q, p, e)) q--;
        Coloring cg = chungGraham(q + 1);
        require(cg, "Chung-Graham");
        r.cgTask = max(17, q * q - q + 1);
        r.cg = max(17, cg.M);
        Coloring g = primePower(k, p, e)
            ? affinePlusOne(k)
            : sidonPartition(36, 6);  // k = 6
        require(g, "witness");
        r.M = g.M;
        r.file = "e555_k" + to_string(k) + "_v" + to_string(g.M) + ".txt";
        {
            ofstream f(out + "/" + r.file, ios::binary);
            f << canonicalText(g);
            if (!f) { cerr << "cannot write " << r.file << "\n"; return 1; }
        }
        string text = readFile(out + "/" + r.file), why;  // verify what is on disk
        Coloring back;
        if (!verifyText(text, back, why)) { cerr << r.file << ": " << why << "\n"; return 1; }
        r.sha = sha256(text);
        rows.push_back(r);
    }
    printf("\nBaselines: greedy (vertex order / row-lex order), circulant, max(17, q^2-q+1), max(17, q^2+q+1)\n");
    printf("%2s | %7s %7s | %5s | %8s %8s | %3s | %-14s | %s\n", "k", "greedyV", "greedyL", "circ", "q^2-q+1",
           "q^2+q+1", "M", "bound", "sha256  file");
    for (auto& r : rows)
        printf("%2d | %7d %7d | %5d | %8d %8d | %3d | R_%d(C4) >= %2d | %s  %s\n", r.k, r.gv, r.gr, r.ci, r.cgTask, r.cg,
               r.M, r.k, r.M + 1, r.sha.c_str(), r.file.c_str());
    return 0;
}
