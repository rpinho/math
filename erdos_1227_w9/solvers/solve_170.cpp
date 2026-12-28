// Erdos Problem #170: sparse rulers (restricted difference bases) of {0..N}. OEIS A046693.
// F(N) = min |A|, A subset {0..N}, with {a-b : a>b in A} = {1..N}.
//
// Build: clang++ -O3 -std=c++17 solvers/solve_170.cpp -o /tmp/solve_170
// Run:   /tmp/solve_170 [witness_dir] [seconds_per_N] [threads] [calibration_seconds]
//
// 1. calibration at N=213 (k=25), 2. deterministic baselines, 3. simulated annealing
// on the uncovered-difference count while decrementing k, 4. verified witness files.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using namespace std;
typedef vector<int> Ruler;
typedef chrono::steady_clock Clock;

static double secs_since(Clock::time_point t0) {
    return chrono::duration<double>(Clock::now() - t0).count();
}

// Independent verifier: strictly increasing, a0=0, last=N, all differences 1..N present.
static bool verify(const Ruler& a, int N) {
    if (a.size() < 2 || a.front() != 0 || a.back() != N) return false;
    for (size_t i = 1; i < a.size(); i++) if (a[i] <= a[i - 1]) return false;
    vector<char> seen(N + 1, 0);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = i + 1; j < a.size(); j++) seen[a[j] - a[i]] = 1;
    for (int d = 1; d <= N; d++) if (!seen[d]) return false;
    return true;
}

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL) { next(); next(); }
    inline uint64_t next() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
    inline uint32_t below(uint32_t n) { return (uint32_t)(((next() >> 32) * (uint64_t)n) >> 32); }
    inline double unit() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------- greedy completion: add marks maximizing newly covered differences ----------
static Ruler greedy_complete(Ruler a, int N) {
    vector<char> in(N + 1, 0), cov(N + 1, 0);
    for (int x : a) in[x] = 1;
    if (!in[0]) { in[0] = 1; a.push_back(0); }
    if (!in[N]) { in[N] = 1; a.push_back(N); }
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = 0; j < a.size(); j++) cov[abs(a[i] - a[j])] = 1;
    int unc = 0;
    for (int d = 1; d <= N; d++) unc += !cov[d];
    vector<int> stamp(N + 1, -1);
    int tick = 0;
    while (unc > 0) {
        int best = -1, bestGain = -1;
        for (int p = 1; p < N; p++) {
            if (in[p]) continue;
            int gain = 0;
            for (int x : a) {
                int d = abs(p - x);
                if (!cov[d] && stamp[d] != tick) { stamp[d] = tick; gain++; }
            }
            tick++;
            if (gain > bestGain) { bestGain = gain; best = p; }  // tie-break: smallest p
        }
        for (int x : a) { int d = abs(best - x); if (!cov[d]) { cov[d] = 1; unc--; } }
        in[best] = 1;
        a.push_back(best);
    }
    sort(a.begin(), a.end());
    return a;
}

// ---------- baseline 1: base-b two-block ruler ----------
static Ruler two_block(int N, int* bestB) {
    Ruler best;
    for (int b = 1; b <= N; b++) {
        vector<char> in(N + 1, 0);
        for (int i = 0; i < b; i++) in[i] = 1;
        for (int j = 0; N - j * b >= 0; j++) in[N - j * b] = 1;
        Ruler a;
        for (int x = 0; x <= N; x++) if (in[x]) a.push_back(x);
        if (verify(a, N) && (best.empty() || a.size() < best.size())) { best = a; *bestB = b; }
    }
    return best;
}

// ---------- Wichmann family ----------
// Generalized difference pattern 1^a, (r+1), (2r+1)^b, (4r+3)^s, (2r+2)^c, 1^d.
// The classic Wichmann ruler W(r,s) is a=r, b=r, c=r+1, d=r:
// length 4r(r+s+2)+3(s+1), marks 4r+s+3.
static Ruler wich_general(int r, int a, int b, int s, int c, int d) {
    Ruler m; int x = 0; m.push_back(0);
    for (int i = 0; i < a; i++) m.push_back(x += 1);
    m.push_back(x += r + 1);
    for (int i = 0; i < b; i++) m.push_back(x += 2 * r + 1);
    for (int i = 0; i < s; i++) m.push_back(x += 4 * r + 3);
    for (int i = 0; i < c; i++) m.push_back(x += 2 * r + 2);
    for (int i = 0; i < d; i++) m.push_back(x += 1);
    return m;
}
static Ruler wichmann(int r, int s) { return wich_general(r, r, r, s, r + 1, r); }
static int wich_len(int r, int s) { return 4 * r * (r + s + 2) + 3 * (s + 1); }

struct WichResult { Ruler classic; string classicDesc; Ruler general; string generalDesc; };

static WichResult wichmann_baseline(int N) {
    WichResult R;
    char buf[160];
    // (a) classic W(r,s) with L <= N extended by marks at steps of <= r+1 (0..r are marks,
    //     so a new mark at L+t, t<=r+1, covers L+1..L+t); and classic W(r,s) with L > N
    //     clipped to [0,N] and repaired by greedy completion.
    for (int r = 1; r <= 40; r++)
        for (int s = 0; s <= N; s++) {
            int L = wich_len(r, s);
            if (L > 2 * N + 50) break;
            Ruler a;
            const char* how;
            if (L <= N) {
                a = wichmann(r, s);
                int x = L;
                while (x < N) { x = min(N, x + r + 1); a.push_back(x); }
                how = (L == N) ? "exact" : "extended";
            } else {
                Ruler w = wichmann(r, s), c;
                for (int v : w) if (v <= N) c.push_back(v);
                a = greedy_complete(c, N);
                how = "clipped+greedy";
            }
            if (verify(a, N) && (R.classic.empty() || a.size() < R.classic.size())) {
                R.classic = a;
                snprintf(buf, sizeof buf, "W(r=%d,s=%d) L=%d %s", r, s, L, how);
                R.classicDesc = buf;
            }
        }
    // (b) generalized multiplicities with exact length N, brute-force verified.
    for (int r = 1; r <= 30; r++)
        for (int a = 0; a <= 2 * r + 2; a++)
            for (int b = 0; b <= 2 * r + 4; b++)
                for (int c = 0; c <= 2 * r + 4; c++)
                    for (int d = 0; d <= 2 * r + 2; d++) {
                        int rest = a + (r + 1) + b * (2 * r + 1) + c * (2 * r + 2) + d;
                        int rem = N - rest;
                        if (rem < 0 || rem % (4 * r + 3)) continue;
                        int s = rem / (4 * r + 3);
                        int k = a + b + c + d + s + 2;
                        if (!R.general.empty() && k >= (int)R.general.size()) continue;
                        Ruler m = wich_general(r, a, b, s, c, d);
                        if (verify(m, N)) {
                            R.general = m;
                            snprintf(buf, sizeof buf, "1^%d,%d,%d^%d,%d^%d,%d^%d,1^%d", a, r + 1,
                                     2 * r + 1, b, 4 * r + 3, s, 2 * r + 2, c, d);
                            R.generalDesc = buf;
                        }
                    }
    return R;
}

// Near-valid generalized-pattern rulers of exact length N with kmin..kmax marks, sorted by
// number of uncovered differences (used only as annealing seeds).
static int count_uncovered(const Ruler& a, int N) {
    vector<char> seen(N + 1, 0);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = i + 1; j < a.size(); j++) seen[a[j] - a[i]] = 1;
    int u = 0;
    for (int d = 1; d <= N; d++) u += !seen[d];
    return u;
}
static vector<Ruler> family_seeds(int N, int kmin, int kmax, int maxUnc, size_t keep) {
    vector<pair<int, Ruler>> all;
    for (int r = 1; r <= 14; r++)
        for (int a = 0; a <= 2 * r + 2; a++)
            for (int b = 0; b <= 2 * r + 4; b++)
                for (int c = 0; c <= 2 * r + 4; c++)
                    for (int d = 0; d <= 2 * r + 2; d++) {
                        int rem = N - (a + (r + 1) + b * (2 * r + 1) + c * (2 * r + 2) + d);
                        if (rem < 0 || rem % (4 * r + 3)) continue;
                        int s = rem / (4 * r + 3);
                        int k = a + b + c + d + s + 2;
                        if (k < kmin || k > kmax) continue;
                        Ruler m = wich_general(r, a, b, s, c, d);
                        int u = count_uncovered(m, N);
                        if (u <= maxUnc) all.push_back(make_pair(u * 100 + k, m));
                    }
    sort(all.begin(), all.end());
    vector<Ruler> out;
    for (size_t i = 0; i < all.size() && i < keep; i++) out.push_back(all[i].second);
    return out;
}

// ---------- baseline 4: lift from an N=213, k=25 ruler ----------
static Ruler lift_greedy(const Ruler& base, int N) { return greedy_complete(base, N); }
static Ruler lift_block(const Ruler& base, int N) {
    // base contains 0..t consecutively -> step t+1 keeps every new difference covered
    int t = 0;
    while (t + 1 < (int)base.size() && base[t + 1] == t + 1) t++;
    Ruler a = base;
    int x = base.back();
    while (x < N) { x = min(N, x + t + 1); a.push_back(x); }
    return a;
}

// ---------- simulated annealing at fixed (N, k) ----------
struct SA {
    int N, k;
    vector<int> pos;   // pos[0]=0, pos[1]=N fixed; others free
    vector<char> in;
    vector<int> cnt;
    int unc;
    void init(int N_, const Ruler& a) {
        N = N_; k = (int)a.size();
        pos.clear(); pos.push_back(0); pos.push_back(N);
        for (int x : a) if (x != 0 && x != N) pos.push_back(x);
        in.assign(N + 1, 0); cnt.assign(N + 1, 0);
        for (int x : pos) in[x] = 1;
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++) cnt[abs(pos[i] - pos[j])]++;
        unc = 0;
        for (int d = 1; d <= N; d++) unc += (cnt[d] == 0);
    }
    Ruler sorted() const { Ruler a = pos; sort(a.begin(), a.end()); return a; }
    // returns true if a zero-cost state was reached
    bool run(Rng& rng, long iters, double T0, double T1, const atomic<bool>& stop,
             Clock::time_point deadline) {
        if (unc == 0) return true;
        if (k < 3) return false;
        const int* P = pos.data();
        int* C = cnt.data();
        double T = T0;
        const long chunk = 4096;
        double alpha = pow(T1 / T0, (double)chunk / (double)iters);
        double thr[8];
        for (int i = 0; i < 8; i++) thr[i] = exp(-(double)i / T);
        for (long it = 0; it < iters; it++) {
            if ((it & (chunk - 1)) == 0) {
                if (it) { T *= alpha; for (int i = 0; i < 8; i++) thr[i] = exp(-(double)i / T); }
                if ((it & 0xFFFF) == 0 && (stop.load(memory_order_relaxed) || Clock::now() > deadline))
                    return false;
            }
            int i = 2 + (int)rng.below(k - 2);
            int old = P[i], p;
            uint32_t m = rng.below(16);
            if (m < 6) { p = old + (int)rng.below(7) - 3; }
            else if (m < 9) { p = old + (int)rng.below(41) - 20; }
            else p = 1 + (int)rng.below(N - 1);
            if (p <= 0 || p >= N || in[p]) continue;
            int u = unc;
            for (int j = 0; j < k; j++) {
                if (j == i) continue;
                int d = old - P[j]; if (d < 0) d = -d;
                if (--C[d] == 0) u++;
            }
            for (int j = 0; j < k; j++) {
                if (j == i) continue;
                int d = p - P[j]; if (d < 0) d = -d;
                if (C[d]++ == 0) u--;
            }
            int delta = u - unc;
            bool acc = delta <= 0 || (delta < 8 && rng.unit() < thr[delta]);
            if (acc) {
                in[old] = 0; in[p] = 1; pos[i] = p; unc = u;
                if (u == 0) return true;
            } else {
                for (int j = 0; j < k; j++) {
                    if (j == i) continue;
                    int d = p - P[j]; if (d < 0) d = -d;
                    C[d]--;
                    d = old - P[j]; if (d < 0) d = -d;
                    C[d]++;
                }
            }
        }
        return false;
    }
};

// make a k-mark start state from a seed set: clip to [0,N], drop / add random marks
static Ruler make_start(const Ruler& seed, int N, int k, Rng& rng) {
    vector<char> in(N + 1, 0);
    Ruler a;
    for (int x : seed) if (x > 0 && x < N && !in[x]) { in[x] = 1; a.push_back(x); }
    while ((int)a.size() > k - 2) {
        int i = (int)rng.below((uint32_t)a.size());
        in[a[i]] = 0; a[i] = a.back(); a.pop_back();
    }
    while ((int)a.size() < k - 2) {
        int p = 1 + (int)rng.below(N - 1);
        if (!in[p]) { in[p] = 1; a.push_back(p); }
    }
    a.push_back(0); a.push_back(N);
    sort(a.begin(), a.end());
    return a;
}

struct SearchResult { Ruler best; double tBest = 0; long runs = 0; int minUncBelow = -1; int kTried = 0; };

// Multi-threaded search: starting from a valid ruler `start`, repeatedly try k-1.
// If start is empty, search for exactly kTarget from random / structured seeds only.
static SearchResult search(int N, Ruler start, int kTarget, const vector<Ruler>& seeds,
                           double budget, int threads, uint64_t seedBase, bool randomOnly) {
    SearchResult R;
    R.best = start;
    mutex mu;
    atomic<int> target(start.empty() ? kTarget : (int)start.size() - 1);
    atomic<bool> done(false);
    atomic<long> runs(0);
    atomic<int> minUnc(1 << 30);
    Clock::time_point t0 = Clock::now();
    Clock::time_point deadline = t0 + chrono::duration_cast<Clock::duration>(chrono::duration<double>(budget));
    auto worker = [&](int tid) {
        Rng rng(seedBase + 7919ULL * (uint64_t)(tid + 1));
        SA sa;
        long runIdx = 0;
        while (!done.load() && Clock::now() < deadline) {
            int k = target.load();
            if (k < 3) break;
            Ruler cur;
            { lock_guard<mutex> g(mu); cur = R.best; }
            Ruler st;
            int mode = randomOnly ? 2 : (int)((runIdx + tid) % 4);
            bool cold = false;
            if (mode == 0 && !cur.empty()) st = make_start(cur, N, k, rng);      // drop marks from incumbent
            else if (mode == 2 || seeds.empty()) st = make_start(Ruler(), N, k, rng);  // random restart
            else {                                                               // structured seed
                size_t pick = rng.below((uint32_t)seeds.size());
                for (int tries = 0; tries < 30; tries++) {   // prefer seeds whose size is close to k
                    int inside = 0;
                    for (int v : seeds[pick]) inside += (v > 0 && v < N);
                    if (abs(inside + 2 - k) <= 2) break;
                    pick = rng.below((uint32_t)seeds.size());
                }
                st = make_start(seeds[pick], N, k, rng);
                cold = (mode == 1);
            }
            sa.init(N, st);
            long iters = (runIdx % 3 == 0) ? 1500000L : (runIdx % 3 == 1 ? 4000000L : 12000000L);
            double T0 = 0.55 + 0.25 * rng.unit(), T1 = 0.12 + 0.06 * rng.unit();
            if (cold) { T0 = 0.24 + 0.14 * rng.unit(); iters = (runIdx % 2) ? 700000L : 2000000L; }  // keep the seed's structure
            atomic<bool> dummy(false);
            // abort this run early if another thread lowered the target
            bool ok = false;
            long sliceIters = 500000;
            double Tcur = T0;
            double sliceAlpha = pow(T1 / T0, (double)sliceIters / (double)iters);
            int runMin = sa.unc;
            for (long doneIt = 0; doneIt < iters; doneIt += sliceIters) {
                double Tnext = Tcur * sliceAlpha;
                ok = sa.run(rng, sliceIters, Tcur, Tnext, dummy, deadline);
                Tcur = Tnext;
                if (sa.unc < runMin) runMin = sa.unc;
                if (ok || target.load() != k || done.load() || Clock::now() > deadline) break;
            }
            runIdx++; runs++;
            if (target.load() == k) { int m = minUnc.load(); while (runMin < m && !minUnc.compare_exchange_weak(m, runMin)) {} }
            if (ok) {
                Ruler a = sa.sorted();
                if (verify(a, N)) {
                    lock_guard<mutex> g(mu);
                    if (R.best.empty() || a.size() < R.best.size()) {
                        R.best = a; R.tBest = secs_since(t0);
                        target.store((int)a.size() - 1);
                        minUnc.store(1 << 30);
                        if (randomOnly) done.store(true);
                    }
                }
            }
        }
    };
    vector<thread> th;
    for (int t = 0; t < threads; t++) th.emplace_back(worker, t);
    for (auto& t : th) t.join();
    R.runs = runs.load();
    R.kTried = target.load();
    R.minUncBelow = minUnc.load() == (1 << 30) ? -1 : minUnc.load();
    return R;
}

static void print_ruler(const Ruler& a) {
    for (size_t i = 0; i < a.size(); i++) printf("%s%d", i ? " " : "", a[i]);
    printf("\n");
}

int main(int argc, char** argv) {
    string outDir = argc > 1 ? argv[1] : "witnesses";
    double perN = argc > 2 ? atof(argv[2]) : 15.0;
    int threads = argc > 3 ? atoi(argv[3]) : (int)thread::hardware_concurrency();
    double calBudget = argc > 4 ? atof(argv[4]) : 10.0;
    if (threads < 1) threads = 1;
    Clock::time_point tAll = Clock::now();
    printf("Erdos #170 sparse rulers | threads=%d perN=%.1fs calibration budget=%.1fs\n\n", threads, perN, calBudget);

    // ---- 1. calibration at N=213, k=25 ----
    Clock::time_point tc = Clock::now();
    Ruler w213 = wichmann(4, 6);
    double tW = secs_since(tc);
    bool w213ok = verify(w213, 213) && w213.size() == 25;
    printf("[calibration] N=213 k=25 Wichmann W(4,6): %s (%.6fs)\n  ", w213ok ? "VALID" : "INVALID", tW);
    print_ruler(w213);
    SearchResult cal = search(213, Ruler(), 25, vector<Ruler>(), calBudget, threads, 20261227ULL, true);
    bool calOk = !cal.best.empty() && cal.best.size() == 25 && verify(cal.best, 213);
    if (calOk) {
        printf("[calibration] N=213 k=25 annealing from random starts: FOUND in %.2fs wall (%ld runs)\n  ", cal.tBest, cal.runs);
        print_ruler(cal.best);
    } else {
        printf("[calibration] N=213 k=25 annealing from random starts: NOT found in %.1fs (%ld runs, best uncovered=%d)\n",
               calBudget, cal.runs, cal.minUncBelow);
    }
    if (!w213ok) { printf("calibration failed\n"); return 1; }
    printf("\n");

    // ---- 2 + 3 ----
    const int Ns[5] = {250, 300, 350, 400, 450};
    int onlyN = argc > 5 ? atoi(argv[5]) : 0;   // optional: run a single N (tuning)
    struct Row { int N; int kTwo, b; int kGreedy; int kWc; string wcDesc; int kWg; string wgDesc; int kLiftG, kLiftB;
                 int kSA; double tSA; int kTried, minUnc; long runs; string file; };
    vector<Row> rows;
    for (int idx = 0; idx < 5; idx++) {
        int N = Ns[idx];
        if (onlyN && N != onlyN) continue;
        Row r; r.N = N; r.b = 0;
        Ruler tb = two_block(N, &r.b); r.kTwo = (int)tb.size();
        Ruler gr = greedy_complete(Ruler{0, N}, N); r.kGreedy = verify(gr, N) ? (int)gr.size() : -1;
        WichResult wr = wichmann_baseline(N);
        r.kWc = (int)wr.classic.size(); r.wcDesc = wr.classicDesc;
        r.kWg = wr.general.empty() ? -1 : (int)wr.general.size(); r.wgDesc = wr.generalDesc;
        Ruler lg = lift_greedy(w213, N), lb = lift_block(w213, N);
        r.kLiftG = verify(lg, N) ? (int)lg.size() : -1;
        r.kLiftB = verify(lb, N) ? (int)lb.size() : -1;
        // incumbent = best baseline ruler
        vector<Ruler> cands = {tb, gr, wr.classic, lg, lb};
        if (!wr.general.empty()) cands.push_back(wr.general);
        Ruler inc;
        for (auto& c : cands) if (verify(c, N) && (inc.empty() || c.size() < inc.size())) inc = c;
        // structured seeds: Wichmann rulers of nearby length (and mirrored / shifted clips)
        vector<Ruler> seeds;
        for (int rr = 1; rr <= 12; rr++)
            for (int s = 0; s <= N; s++) {
                int L = wich_len(rr, s);
                if (L < N - 40) continue;
                if (L > N + 60) break;
                Ruler w = wichmann(rr, s), mir, sh;
                seeds.push_back(w);
                for (int v : w) { mir.push_back(L - v); if (v - (L - N) >= 0) sh.push_back(v - (L - N)); }
                seeds.push_back(mir);
                if (L > N) seeds.push_back(sh);
            }
        {
            vector<Ruler> fs = family_seeds(N, (int)inc.size() - 3, (int)inc.size(), 14, 60);
            printf("[N=%d] %zu near-valid family seeds\n", N, fs.size());
            // weight them heavily
            size_t base = seeds.size();
            for (int rep = 0; rep < 3 && !fs.empty(); rep++)
                for (size_t i = 0; i < fs.size() && seeds.size() < base * 2 + 200; i++) seeds.push_back(fs[i]);
        }
        printf("[N=%d] baselines: two-block k=%d (b=%d) | greedy k=%d | Wichmann classic k=%d [%s] | Wichmann generalized k=%d [%s] | lift213 greedy k=%d, block k=%d\n",
               N, r.kTwo, r.b, r.kGreedy, r.kWc, r.wcDesc.c_str(), r.kWg, r.wgDesc.c_str(), r.kLiftG, r.kLiftB);
        fflush(stdout);
        SearchResult sr = search(N, inc, 0, seeds, perN, threads, 1000003ULL * N, false);
        Ruler best = sr.best;
        if (!verify(best, N)) { printf("  INTERNAL ERROR: invalid result\n"); return 1; }
        r.kSA = (int)best.size(); r.tSA = sr.tBest; r.kTried = sr.kTried; r.minUnc = sr.minUncBelow; r.runs = sr.runs;
        char path[512];
        snprintf(path, sizeof path, "%s/e170_n%d_k%d.txt", outDir.c_str(), N, r.kSA);
        FILE* f = fopen(path, "w");
        if (!f) { printf("  cannot write %s\n", path); return 1; }
        fprintf(f, "# problem=170 n=%d k=%d\n", N, r.kSA);
        for (size_t i = 0; i < best.size(); i++) fprintf(f, "%s%d", i ? " " : "", best[i]);
        fprintf(f, "\n");
        fclose(f);
        r.file = path;
        printf("  search: start k=%d -> final k=%d (improved at %.2fs); k=%d not reached: best uncovered=%d over %ld runs\n  ",
               (int)inc.size(), r.kSA, r.tSA, r.kTried, r.minUnc, r.runs);
        print_ruler(best);
        fflush(stdout);
        rows.push_back(r);
    }

    printf("\n==== SUMMARY ====\n");
    printf("calibration N=213 k=25: Wichmann W(4,6) valid (%.6fs); annealing from random: %s\n", tW,
           calOk ? (string("found in ") + to_string(cal.tBest) + "s").c_str() : "not found in budget");
    printf("%5s | %9s | %6s | %10s | %10s | %10s | %10s | %8s | %9s | %s\n", "N", "two-block", "greedy", "Wich.class", "Wich.gen",
           "lift213 gr", "lift213 bl", "FINAL k", "k/sqrt(N)", "witness");
    for (auto& r : rows)
        printf("%5d | %9d | %6d | %10d | %10d | %10d | %10d | %8d | %9.4f | %s\n", r.N, r.kTwo, r.kGreedy, r.kWc, r.kWg,
               r.kLiftG, r.kLiftB, r.kSA, r.kSA / sqrt((double)r.N), r.file.c_str());
    printf("total wall time %.1fs\n", secs_since(tAll));
    return 0;
}
