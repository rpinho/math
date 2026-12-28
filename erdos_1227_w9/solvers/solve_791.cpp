// solve_791.cpp -- Erdos Problem #791: small finite additive 2-bases of {0..n}.
//
// g(n) = min |S|, S subset {0..n}, with every t in {0..n} equal to a+b, a,b in S (a=b allowed).
//
// Build: clang++ -O3 -std=c++17 solve_791.cpp -o /tmp/solve_791
// Usage: solve_791 [--out DIR] [--seed U64] [--tail SEC] [--try N K]
//   --out DIR   save the 5 witnesses there (omitted: nothing is written)
//   --tail SEC  CPU seconds spent trying to go one below the best k when that is not excluded
//               (default 5; 0 skips it)
//   --try N K   only search for a K-element basis of {0..N} for --tail seconds (run several in parallel)
//
// Single threaded. All times are CPU seconds (wall time is printed once at the end).
//
// Search modes (all simulated annealing on the number of uncovered targets):
//   AP   symmetric S = M-S: free prefix + arithmetic-progression middle + mirrored prefix (Mrose-like)
//   SYM  symmetric S = M-S, all mirrored pairs free
//   GEN  no symmetry, all elements free
//   APG  AP middle, no symmetry, everything outside the AP free
//   DROP best (k+1)-basis minus its least useful element, reannealed without symmetry
// If S = M-S then S+S is symmetric about M, so covering {0..M} covers {0..2M}; M >= n/2 is enough.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Set;

static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    uint64_t next() {  // splitmix64
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int below(int n) { return int((next() >> 32) * uint64_t(n) >> 32); }
    double unit() { return double(next() >> 11) * 0x1.0p-53; }
};

// Checker, deliberately independent of the incremental engine.
static bool verify(const Set& S, int n) {
    for (size_t i = 0; i < S.size(); i++) {
        if (S[i] < 0 || S[i] > n) return false;
        if (i && S[i] <= S[i - 1]) return false;
    }
    for (int t = 0; t <= n; t++) {
        bool ok = false;
        for (int a : S) if (binary_search(S.begin(), S.end(), t - a)) { ok = true; break; }
        if (!ok) return false;
    }
    return true;
}

// ---------------------------------------------------------------- annealing engine
struct Engine {
    int T, M, lo, hi;           // cover {0..T}; mirror x -> M-x if M>=0; free elements live in [lo,hi]
    vector<int> cnt, el, pos;   // representation counts, elements, index of each element (-1: absent)
    int unc;
    vector<int> fr;             // free elements (one per mirrored pair)

    Engine(int T_, int M_, int maxv, int lo_, int hi_)
        : T(T_), M(M_), lo(lo_), hi(hi_), cnt(2 * maxv + 1, 0), pos(maxv + 1, -1), unc(T_ + 1) {}
    void add1(int x) {
        pos[x] = int(el.size());
        el.push_back(x);
        for (int a : el) if (cnt[a + x]++ == 0 && a + x <= T) unc--;
    }
    void rem1(int x) {
        for (int a : el) if (--cnt[a + x] == 0 && a + x <= T) unc++;
        int p = pos[x], last = el.back();
        el[p] = last; pos[last] = p;
        el.pop_back(); pos[x] = -1;
    }
    bool has(int x) const { return pos[x] >= 0; }
    void fix(int x) { if (!has(x)) add1(x); }
    void add(int x) { add1(x); if (M >= 0 && M - x != x) add1(M - x); }
    void rem(int x) { rem1(x); if (M >= 0 && M - x != x) rem1(M - x); }
    // A legal new free element: in range, absent, and never the self-mirrored point (keeps |S| fixed).
    bool legal(int y) const { return y >= lo && y <= hi && !has(y) && (M < 0 || 2 * y != M); }
    bool fill(int count, Rng& r) {
        for (int tries = 0; int(fr.size()) < count; tries++) {
            if (tries > 4000) return false;
            int y = lo + r.below(hi - lo + 1);
            if (legal(y)) { fr.push_back(y); add(y); }
        }
        return true;
    }
    int propose(int x, Rng& r) {
        int u = r.below(100);
        if (u < 50) return x + (r.below(2) ? 1 : -1) * (1 + r.below(3));    // shift
        if (u < 80 && unc > 0) {                                           // guided: hit an uncovered t
            int t = r.below(T + 1);
            while (cnt[t]) t = t == T ? 0 : t + 1;
            int y = t - el[r.below(int(el.size()))];
            if (M >= 0 && y > hi) y = M - y;
            return y;
        }
        return lo + r.below(hi - lo + 1);                                   // swap for a random element
    }
    // Returns true as soon as everything is covered.
    bool anneal(long iters, double T0, double T1, Rng& r) {
        if (unc == 0) return true;
        if (fr.empty()) return false;
        double temp = T0, mul = pow(T1 / T0, 1.0 / double(iters));
        int F = int(fr.size());
        for (long it = 0; it < iters; it++, temp *= mul) {
            int moves = (F > 1 && r.below(100) < 20) ? 2 : 1;               // 2-element perturbation
            int idx[2], old[2], done = 0, before = unc;
            for (int m = 0; m < moves; m++) {
                int i = r.below(F), x = fr[i], y = propose(x, r);
                if (!legal(y)) continue;
                rem(x); add(y); fr[i] = y;
                idx[done] = i; old[done++] = x;
            }
            if (!done) continue;
            if (unc == 0) return true;
            int d = unc - before;
            if (d > 0 && r.unit() >= exp(-d / temp))
                while (done--) { int i = idx[done]; rem(fr[i]); add(old[done]); fr[i] = old[done]; }
        }
        return false;
    }
    Set result() const { Set s = el; sort(s.begin(), s.end()); return s; }
};

struct ApCfg { int M, d, L, c; };

// AP modes: 0,1 fixed, AP c, c+d, ..., c+(L-1)d fixed, M = 2c+(L-1)d.
static vector<ApCfg> apConfigs(int n, int k) {
    vector<ApCfg> v;
    int h = (n + 1) / 2;
    for (int M = h; M <= h + 8; M++)
        for (int d = 2; d <= 16; d++)
            for (int L = 2 + k % 2; k - L >= 4; L += 2) {
                int twoC = M - (L - 1) * d, p = (k - L) / 2;
                if (twoC % 2 || twoC / 2 <= p) continue;
                // the prefix alone must be able to reach c-1 (crude feasibility cut)
                if (p * (p + 1) / 2 + p < d || twoC / 2 > M / 2) continue;
                v.push_back({M, d, L, twoC / 2});
            }
    return v;
}

struct Found { Set S; string mode; double secs = 0; };

static bool search(int n, int k, double budget, Rng& r, const Set* bigger, bool symOK, Found& out) {
    double t0 = cpu();
    int h = (n + 1) / 2;
    auto finish = [&](const Engine& e, const char* mode) {
        Set s = e.result();
        if (int(s.size()) != k || !verify(s, n)) { fprintf(stderr, "internal error: bad %s basis\n", mode); exit(1); }
        out.S = s; out.mode = mode; out.secs = cpu() - t0;
        return true;
    };
    auto late = [&] { return cpu() - t0 > budget; };
    vector<ApCfg> cfg = apConfigs(n, k);
    size_t ci = cfg.size();
    auto nextCfg = [&]() -> ApCfg {
        if (ci >= cfg.size()) {
            for (size_t i = cfg.size(); i > 1; i--) swap(cfg[i - 1], cfg[r.below(int(i))]);
            ci = 0;
        }
        return cfg[ci++];
    };
    while (!late()) {
        if (symOK) {
            for (int j = 0; j < 40 && !cfg.empty() && !late(); j++) {       // AP
                ApCfg q = nextCfg();
                Engine e(q.M, q.M, q.M, 2, q.c - 1);
                e.fix(0); e.fix(1); e.fix(q.M); e.fix(q.M - 1);
                for (int i = 0; i < q.L; i++) e.fix(q.c + i * q.d);
                int F = (k - q.L) / 2 - 2;
                if (e.fill(F, r) && e.anneal(3000L * (F + 1), 2.0, 0.3, r)) return finish(e, "AP");
            }
            int M = h + r.below(4);                                         // SYM
            if (k % 2 && M % 2) M++;
            Engine e(M, M, M, 2, M / 2);
            e.fix(0); e.fix(1); e.fix(M); e.fix(M - 1);
            if (k % 2) e.fix(M / 2);
            if (!late() && e.fill((k - int(e.el.size())) / 2, r) && e.anneal(150000, 2.0, 0.25, r))
                return finish(e, "SYM");
        }
        if (!late()) {                                                      // GEN
            Engine e(n, -1, n, 2, min(n, h + 10));
            e.fix(0); e.fix(1);
            if (e.fill(k - 2, r) && e.anneal(150000, 2.0, 0.25, r)) return finish(e, "GEN");
        }
        if (!symOK) {
            for (int j = 0; j < 4 && !cfg.empty() && !late(); j++) {        // APG
                ApCfg q = nextCfg();
                Engine e(n, -1, n, 2, min(n, q.M + 6));
                e.fix(0); e.fix(1);
                for (int i = 0; i < q.L; i++) e.fix(q.c + i * q.d);
                if (e.fill(k - int(e.el.size()), r) && e.anneal(60000, 2.0, 0.25, r)) return finish(e, "APG");
            }
            if (bigger && !late()) {                                        // DROP
                Engine e(n, -1, n, 2, min(n, bigger->back() + 6));
                for (int x : *bigger) { e.add1(x); if (x > 1) e.fr.push_back(x); }
                size_t bi = 0; int bu = 1 << 30;
                for (size_t i = 0; i < e.fr.size(); i++) {
                    int x = e.fr[i];
                    e.rem1(x);
                    if (e.unc < bu || (e.unc == bu && r.below(2))) { bu = e.unc; bi = i; }
                    e.add1(x);
                }
                e.rem1(e.fr[bi]); e.fr.erase(e.fr.begin() + long(bi));
                if (e.anneal(150000, 1.0, 0.25, r)) return finish(e, "DROP");
            }
        }
    }
    out.secs = cpu() - t0;
    return false;
}

// ---------------------------------------------------------------- deterministic baselines
static Set uniq(Set s, int n) {
    sort(s.begin(), s.end());
    s.erase(unique(s.begin(), s.end()), s.end());
    while (!s.empty() && s.back() > n) s.pop_back();
    return s;
}
static void keep(Set& best, const Set& s, int n) {
    if ((best.empty() || s.size() < best.size()) && verify(s, n)) best = s;
}
static Set baseB(int n, int* bOut) {
    Set best;
    for (int b = 1; b <= n; b++) {
        Set s;
        for (int i = 0; i < b; i++) s.push_back(i);
        for (int x = b; x <= n; x += b) s.push_back(x);
        size_t was = best.empty() ? size_t(1) << 30 : best.size();
        keep(best, s, n);
        if (best.size() < was) *bOut = b;
    }
    return best;
}
// B = {0..b-1} U multiples of b up to M covers {0..M}; B U (M-B) covers {0..2M}. Min over b and M >= n/2.
static Set rohrbach(int n, int* bOut, int* mOut) {
    Set best;
    int h = (n + 1) / 2;
    for (int b = 1; b <= h; b++)
        for (int M = h; M < h + b && M <= n; M++) {
            Set s;
            for (int i = 0; i < b; i++) { s.push_back(i); s.push_back(M - i); }
            for (int x = b; x <= M; x += b) { s.push_back(x); s.push_back(M - x); }
            size_t was = best.empty() ? size_t(1) << 30 : best.size();
            keep(best, uniq(s, n), n);
            if (best.size() < was) { *bOut = b; *mOut = M; }
        }
    return best;
}
static Set greedy(int n) {
    Set s{0};
    vector<char> cov(2 * n + 1, 0), in(n + 1, 0);
    cov[0] = in[0] = 1;
    for (int left = n; left > 0;) {
        int bx = -1, bg = -1;
        for (int x = 1; x <= n; x++) {
            if (in[x]) continue;
            int g = (2 * x <= n && !cov[2 * x]);
            for (int a : s) g += (a + x <= n && !cov[a + x]);
            if (g > bg) { bg = g; bx = x; }
        }
        in[bx] = 1; s.push_back(bx);
        for (int a : s) cov[a + bx] = 1;
        left -= bg;
    }
    return uniq(s, n);
}
// All symmetric 13-element bases for n=64 (S = 32-S), by exhaustion; returned in lexicographic order.
static vector<Set> bases64() {
    vector<Set> v;
    for (int m = 0; m < (1 << 14); m++) {
        if (__builtin_popcount(unsigned(m)) != 4) continue;
        Set s{0, 1, 16, 31, 32};
        for (int i = 0; i < 14; i++) if (m >> i & 1) { s.push_back(i + 2); s.push_back(30 - i); }
        s = uniq(s, 64);
        if (s.size() == 13 && verify(s, 64)) v.push_back(s);
    }
    sort(v.begin(), v.end());
    return v;
}
// S = A + s*D, D a smallest set with D+D covering the needed block indices, shift s <= 65.
// raw: union only. pruned: then drop redundant elements, largest first.
static void lifted(int n, const Set& A, Set& raw, Set& pruned) {
    const vector<Set> Ds = {{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 3, 4}};
    for (const Set& D : Ds)
        for (int s = 1; s <= 65; s++) {
            Set u;
            for (int d : D) for (int a : A) u.push_back(a + s * d);
            u = uniq(u, n);
            if (!verify(u, n)) continue;
            keep(raw, u, n);
            for (int i = int(u.size()) - 1; i > 0; i--) {
                Set w = u;
                w.erase(w.begin() + i);
                if (verify(w, n)) u = w;
            }
            keep(pruned, u, n);
        }
}

// ---------------------------------------------------------------- driver
// A001212(i) = largest n reachable with i nonzero elements (OEIS, exact for i <= 24).
static const int A001212[] = {2, 4, 8, 12, 16, 20, 26, 32, 40, 46, 54, 64, 72, 80, 92, 104, 116, 128, 140, 152, 164, 180, 196, 212};
// Literature lower bound on g(n); exact when n <= 212, otherwise just "more than 25 elements".
static int knownLB(int n, bool& exact) {
    for (int i = 0; i < 24; i++) if (A001212[i] >= n) { exact = true; return i + 2; }
    exact = false;
    return 26;
}
// A006638(i): best span 2*max(S) with i nonzero elements (exact). Symmetric search below this is hopeless.
static const map<int, int> A006638 = {{25, 228}, {26, 244}, {27, 262}, {28, 280}, {29, 298}, {30, 316}};

static string show(const Set& s) {
    ostringstream o;
    for (size_t i = 0; i < s.size(); i++) o << (i ? " " : "") << s[i];
    return o.str();
}

int main(int argc, char** argv) {
    string out;
    uint64_t seed = 791;
    double tail = 5;
    int tryN = 0, tryK = 0;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (i + 1 < argc && a == "--out") out = argv[++i];
        else if (i + 1 < argc && a == "--seed") seed = strtoull(argv[++i], nullptr, 10);
        else if (i + 1 < argc && a == "--tail") tail = atof(argv[++i]);
        else if (i + 2 < argc && a == "--try") { tryN = atoi(argv[++i]); tryK = atoi(argv[++i]); }
        else { fprintf(stderr, "usage: %s [--out DIR] [--seed U64] [--tail SEC] [--try N K]\n", argv[0]); return 2; }
    }
    auto wall0 = chrono::steady_clock::now();
    Rng r(seed);

    if (tryN) {
        auto it = A006638.find(tryK - 1);
        bool symOK = it == A006638.end() || it->second >= tryN;
        Found big, f;
        bool haveBig = search(tryN, tryK + 1, 10, r, nullptr, true, big);   // seed for DROP
        bool ok = search(tryN, tryK, tail, r, haveBig ? &big.S : nullptr, symOK, f);
        printf("try n=%d k=%d %s cpu=%.1fs seed=%llu %s\n", tryN, tryK, ok ? "FOUND" : "not found", f.secs,
               (unsigned long long)seed, show(f.S).c_str());
        return ok ? 0 : 1;
    }

    printf("== Calibration (not saved) ==\n");
    const int cal[2][2] = {{64, 13}, {65, 14}};
    for (auto& c : cal) {
        Found f;
        bool ok = search(c[0], c[1], 20, r, nullptr, true, f);
        printf("n=%d k=%d %s mode=%s cpu=%.4fs  %s\n", c[0], c[1], ok ? "FOUND" : "FAILED", f.mode.c_str(), f.secs, show(f.S).c_str());
        if (!ok) return 1;
    }
    vector<Set> b64 = bases64();
    if (b64.empty()) { printf("no symmetric n=64 basis\n"); return 1; }
    printf("exhaustive symmetric n=64,k=13 bases: %zu; lexicographically first: %s\n", b64.size(), show(b64[0]).c_str());

    const vector<int> N = {100, 150, 200, 250, 300};
    printf("\n== Deterministic baselines ==\n");
    printf("%4s %14s %20s %7s %12s %14s\n", "n", "base-b (b)", "Rohrbach (b,M)", "greedy", "lifted raw", "lifted pruned");
    map<int, int> start;
    for (int n : N) {
        int b = 0, rb = 0, rm = 0;
        Set B = baseB(n, &b), R = rohrbach(n, &rb, &rm), G = greedy(n), L, P;
        lifted(n, b64[0], L, P);
        for (const Set* s : {&B, &R, &G, &L, &P})
            if (!verify(*s, n)) { printf("baseline failed verification at n=%d\n", n); return 1; }
        printf("%4d %8zu (%2d) %11zu (%2d,%3d) %7zu %12zu %14zu\n", n, B.size(), b, R.size(), rb, rm, G.size(), L.size(), P.size());
        start[n] = int(min({B.size(), R.size(), G.size(), P.size()}));
    }

    printf("\n== Search ==\n");
    struct Row { int n, lb; bool exact; Set S; };
    vector<Row> rows;
    for (int n : N) {
        bool exact;
        int lb = knownLB(n, exact);
        Set best;
        for (int k = start[n] - 1; k >= lb; k--) {
            auto it = A006638.find(k - 1);
            bool symOK = it == A006638.end() || it->second >= n;
            if (!symOK && tail <= 0) break;
            Found f;
            bool ok = search(n, k, symOK ? 30 : tail, r, best.empty() ? nullptr : &best, symOK, f);
            printf("n=%d k=%d %s cpu=%.3fs%s%s\n", n, k, ok ? "FOUND" : "not found", f.secs, ok ? " mode=" : "", ok ? f.mode.c_str() : "");
            fflush(stdout);
            if (!ok) break;
            best = f.S;
        }
        if (best.empty()) { printf("n=%d: nothing below the baselines\n", n); return 1; }
        rows.push_back({n, lb, exact, best});
    }

    printf("\n== Best bases ==\n%4s %4s %10s %8s  %s\n", "n", "k", "k/sqrt(n)", "g(n)", "file");
    for (auto& w : rows) {
        int k = int(w.S.size());
        string path = "(not saved)";
        if (!out.empty()) {
            path = out + "/e791_n" + to_string(w.n) + "_k" + to_string(k) + ".txt";
            ofstream(path) << "# problem=791 n=" << w.n << " k=" << k << "\n" << show(w.S) << "\n";
            ifstream in(path);                       // re-read and re-verify what is on disk
            string head, line, tok;
            getline(in, head); getline(in, line);
            Set back; istringstream is(line);
            for (int x; is >> x;) back.push_back(x);
            if (int(back.size()) != k || !verify(back, w.n)) { printf("bad file %s\n", path.c_str()); return 1; }
        }
        printf("%4d %4d %10.4f %s%d  %s\n", w.n, k, k / sqrt(double(w.n)), w.exact ? "    = " : "   >= ", w.lb, path.c_str());
        printf("     %s\n", show(w.S).c_str());
    }
    printf("\ntotal cpu=%.1fs wall=%.1fs seed=%llu\n", cpu(),
           chrono::duration<double>(chrono::steady_clock::now() - wall0).count(), (unsigned long long)seed);
}
