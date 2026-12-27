// solve_176.cpp - parallel local search for Erdos Problem #176 (OEIS A398541)
//
// Finds f: {1..N} -> {-1,+1} such that every k-term AP in {1..N} (k odd) has
// |sum| <= 1. A coloring of length N proves N(k,2) >= N+1.
//
// Build: clang++ -O3 -std=c++17 -pthread solve_176.cpp -o solve_176
// Usage: ./solve_176 <k> <N_start> <seconds> <threads> <output_prefix>
//   <seconds> is the total wall-clock budget over all N; threads <= 0 = all cores.
// Exit:  0 = at least one coloring found, 1 = none found, 2 = usage/IO error,
//        3 = internal self-check failure.
//
// Each thread runs restarts that rotate through three weighted searches:
//   global tabu, focused tabu (random violated AP), focused Boltzmann/ProbSAT.
// delta[i] (weighted penalty change if i is flipped) is maintained incrementally.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <limits>
#include <mutex>
#include <random>
#include <stdexcept>
#include <string>
#include <system_error>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;
using Bits = std::vector<uint8_t>;  // 1 means +1, 0 means -1

// ---------------------------------------------------------------- RNG
struct Rng {
    uint64_t s[4];

    static uint64_t splitmix(uint64_t& x) {
        uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    explicit Rng(uint64_t seed) {
        for (auto& v : s) v = splitmix(seed);
    }
    static uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }

    uint64_t next() {  // xoshiro256**
        const uint64_t result = rotl(s[1] * 5, 7) * 9;
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return result;
    }
    uint32_t below(uint32_t n) {  // uniform in [0, n), n >= 1
        return static_cast<uint32_t>(((next() >> 32) * static_cast<uint64_t>(n)) >> 32);
    }
    double unit() { return static_cast<double>(next() >> 11) * 0x1.0p-53; }
};

// ---------------------------------------------------------------- Problem
struct Ap {
    int32_t a;  // 0-based first term
    int32_t d;  // common difference
};

struct Problem {
    int k = 0;
    int N = 0;
    int M = 0;                       // number of k-term APs
    std::vector<Ap> aps;
    std::vector<uint32_t> occStart;  // CSR offsets, size N+1
    std::vector<int32_t> occ;        // AP indices containing each position

    Problem(int k_, int N_) : k(k_), N(N_) {
        int64_t count = 0;
        for (int64_t d = 1; (k - 1) * d <= N - 1; ++d) count += N - (k - 1) * d;
        if (count * k > 2000000000LL)
            throw std::runtime_error("instance too large (more than 2e9 incidences)");
        M = static_cast<int>(count);
        aps.reserve(static_cast<size_t>(M));
        for (int64_t d = 1; (k - 1) * d <= N - 1; ++d)
            for (int64_t a = 0; a + (k - 1) * d < N; ++a)
                aps.push_back({static_cast<int32_t>(a), static_cast<int32_t>(d)});

        occStart.assign(static_cast<size_t>(N) + 1, 0);
        for (const Ap& ap : aps)
            for (int t = 0; t < k; ++t) ++occStart[ap.a + t * ap.d + 1];
        for (int i = 0; i < N; ++i) occStart[i + 1] += occStart[i];

        occ.resize(static_cast<size_t>(M) * static_cast<size_t>(k));
        std::vector<uint32_t> cursor(occStart.begin(), occStart.end() - 1);
        for (int p = 0; p < M; ++p)
            for (int t = 0; t < k; ++t)
                occ[cursor[aps[p].a + t * aps[p].d]++] = p;
    }
};

// ---------------------------------------------------------------- Self-check
// Deliberately shares nothing with Problem/State: works from the text form only.
static bool verifyColoring(const std::string& s, int k) {
    const int64_t n = static_cast<int64_t>(s.size());
    for (char c : s)
        if (c != '+' && c != '-') return false;
    for (int64_t first = 1; first <= n; ++first) {
        for (int64_t diff = 1; first + (k - 1) * diff <= n; ++diff) {
            int sum = 0;
            for (int64_t t = 0; t < k; ++t)
                sum += (s[static_cast<size_t>(first + t * diff - 1)] == '+') ? 1 : -1;
            if (sum > 1 || sum < -1) return false;
        }
    }
    return true;
}

static std::string toText(const Bits& b) {
    std::string s(b.size(), '-');
    for (size_t i = 0; i < b.size(); ++i)
        if (b[i]) s[i] = '+';
    return s;
}

// ---------------------------------------------------------------- Search state
static constexpr int BASE_W = 8;  // initial AP weight; bumps are small integers

struct ApState {
    int32_t ap_sum;
    int32_t weight;
};

class State {
public:
    const Problem& P;
    Bits b;
    std::vector<ApState> st;
    std::vector<int64_t> delta;  // weighted cost change if position is flipped
    std::vector<int32_t> viol;   // violated AP indices
    std::vector<int32_t> vpos;   // index into viol, or -1
    int64_t cost = 0;            // sum of weight * pen(ap_sum)

    explicit State(const Problem& p)
        : P(p), b(p.N), st(p.M), delta(p.N), vpos(p.M, -1),
          penT(2 * p.k + 1), dPlusT(2 * p.k + 1), dMinusT(2 * p.k + 1) {}

    void setPenalty(bool quadratic) {
        auto pen = [&](int s) {
            const int e = std::max(0, (std::abs(s) - 1) / 2);
            return quadratic ? e * e : e;
        };
        for (int s = -P.k; s <= P.k; ++s) {
            penT[s + P.k] = pen(s);
            dPlusT[s + P.k] = pen(s - 2) - pen(s);   // flipping a +1 member
            dMinusT[s + P.k] = pen(s + 2) - pen(s);  // flipping a -1 member
        }
    }

    // Load a coloring and reset all weights.
    void load(const Bits& init) {
        b = init;
        viol.clear();
        for (int p = 0; p < P.M; ++p) {
            const Ap ap = P.aps[p];
            int s = 0;
            for (int t = 0, j = ap.a; t < P.k; ++t, j += ap.d) s += b[j] ? 1 : -1;
            st[p] = {s, BASE_W};
            vpos[p] = -1;
            if (std::abs(s) >= 3) addViol(p);
        }
        rebuildDeltas();
    }

    void flip(int i) {
        const int k = P.k;
        const int step = b[i] ? -2 : 2;
        const int64_t oldDelta = delta[i];
        const int32_t* pen = penT.data() + k;
        const int32_t* dp = dPlusT.data() + k;
        const int32_t* dm = dMinusT.data() + k;
        const uint8_t* bits = b.data();
        int64_t* dl = delta.data();

        for (uint32_t q = P.occStart[i], e = P.occStart[i + 1]; q < e; ++q) {
            const int p = P.occ[q];
            ApState& x = st[p];
            const int s = x.ap_sum;
            const int s2 = s + step;
            x.ap_sum = s2;
            const int64_t w = x.weight;
            cost += w * (pen[s2] - pen[s]);

            const bool was = (s >= 3 || s <= -3);
            const bool now = (s2 >= 3 || s2 <= -3);
            if (was != now) {
                if (now) addViol(p);
                else removeViol(p);
            }

            const int64_t c[2] = {w * (dm[s2] - dm[s]), w * (dp[s2] - dp[s])};
            if ((c[0] | c[1]) != 0) {
                const Ap ap = P.aps[p];
                for (int t = 0, j = ap.a; t < k; ++t, j += ap.d) dl[j] += c[bits[j]];
            }
        }
        b[i] ^= 1;
        delta[i] = -oldDelta;  // flipping back undoes exactly this change
    }

    void bumpViolated(int inc) {
        const int k = P.k;
        for (int32_t p : viol) {
            ApState& x = st[p];
            x.weight += inc;
            cost += static_cast<int64_t>(inc) * penT[x.ap_sum + k];
            const int64_t c[2] = {static_cast<int64_t>(inc) * dMinusT[x.ap_sum + k],
                                  static_cast<int64_t>(inc) * dPlusT[x.ap_sum + k]};
            const Ap ap = P.aps[p];
            for (int t = 0, j = ap.a; t < k; ++t, j += ap.d) delta[j] += c[b[j]];
        }
    }

    void decayWeights(double rho) {
        for (ApState& x : st)
            x.weight = BASE_W + static_cast<int32_t>((x.weight - BASE_W) * rho);
        rebuildDeltas();
    }

private:
    std::vector<int32_t> penT, dPlusT, dMinusT;  // indexed by ap_sum + k

    void addViol(int p) {
        vpos[p] = static_cast<int32_t>(viol.size());
        viol.push_back(p);
    }
    void removeViol(int p) {
        const int32_t at = vpos[p];
        const int32_t last = viol.back();
        viol[at] = last;
        vpos[last] = at;
        viol.pop_back();
        vpos[p] = -1;
    }
    void rebuildDeltas() {
        const int k = P.k;
        std::fill(delta.begin(), delta.end(), 0);
        cost = 0;
        for (int p = 0; p < P.M; ++p) {
            const int s = st[p].ap_sum;
            const int64_t w = st[p].weight;
            cost += w * penT[s + k];
            const int64_t c[2] = {w * dMinusT[s + k], w * dPlusT[s + k]};
            const Ap ap = P.aps[p];
            for (int t = 0, j = ap.a; t < k; ++t, j += ap.d) delta[j] += c[b[j]];
        }
    }
};

// ---------------------------------------------------------------- Shared data
struct Shared {
    std::atomic<bool> stop{false};
    std::atomic<int> bestViol{std::numeric_limits<int>::max()};
    std::atomic<uint64_t> steps{0};
    std::atomic<uint64_t> restarts{0};

    std::mutex mu;  // guards everything below
    std::condition_variable cv;
    Bits bestColoring;
    bool solved = false;
    Bits solution;
};

// ---------------------------------------------------------------- Initial colorings
// Extend a valid coloring by one cell: variants 0/1 append, 2/3 prepend.
static Bits extendColoring(const Bits& prev, int variant) {
    Bits r;
    r.reserve(prev.size() + 1);
    const uint8_t v = static_cast<uint8_t>(variant & 1);
    if (variant & 2) r.push_back(v);
    r.insert(r.end(), prev.begin(), prev.end());
    if (!(variant & 2)) r.push_back(v);
    return r;
}

static void perturb(Bits& b, Rng& rng, int flips) {
    for (int i = 0; i < flips; ++i) b[rng.below(static_cast<uint32_t>(b.size()))] ^= 1;
}

static Bits freshColoring(int N, Rng& rng) {
    Bits b(N);
    for (auto& x : b) x = static_cast<uint8_t>(rng.next() >> 63);
    switch (rng.below(4)) {
        case 0:  // uniformly random
            break;
        case 1: {  // symmetric or antisymmetric under reflection
            const uint8_t twist = static_cast<uint8_t>(rng.below(2));
            for (int i = 0; i < N / 2; ++i) b[N - 1 - i] = b[i] ^ twist;
            break;
        }
        case 2: {  // periodic or antiperiodic
            const int period = 2 + static_cast<int>(rng.below(static_cast<uint32_t>(N / 2 + 1)));
            const uint8_t twist = static_cast<uint8_t>(rng.below(2));
            for (int i = period; i < N; ++i) b[i] = b[i - period] ^ twist;
            break;
        }
        default:  // balanced on consecutive pairs
            for (int i = 0; i + 1 < N; i += 2) b[i + 1] = b[i] ^ 1;
            break;
    }
    return b;
}

static uint64_t luby(uint64_t i) {  // i >= 1: 1 1 2 1 1 2 4 ...
    while (true) {
        uint64_t len = 1;
        while (len < i) len = 2 * len + 1;
        if (len == i) return (len + 1) / 2;
        i -= (len - 1) / 2;
    }
}

// ---------------------------------------------------------------- Worker
enum class Mode { GlobalTabu, FocusedTabu, FocusedBoltzmann };

static void worker(const Problem& P, Shared& sh, const Bits& warm, int tid, uint64_t seed) {
    const int N = P.N;
    const int k = P.k;
    Rng rng(seed);
    State S(P);
    std::vector<uint64_t> tabuUntil(N), lastFlip(N);
    std::vector<int> cand(k);
    std::vector<double> prob(k);
    const bool haveWarm = static_cast<int>(warm.size()) == N - 1 && N > 1;

    auto report = [&]() {
        const int v = static_cast<int>(S.viol.size());
        if (v < sh.bestViol.load(std::memory_order_relaxed)) {
            std::lock_guard<std::mutex> lock(sh.mu);
            if (v < sh.bestViol.load(std::memory_order_relaxed)) {
                sh.bestViol.store(v, std::memory_order_relaxed);
                sh.bestColoring = S.b;
            }
        }
        if (v == 0) {
            {
                std::lock_guard<std::mutex> lock(sh.mu);
                if (!sh.solved) {
                    sh.solved = true;
                    sh.solution = S.b;
                }
                sh.stop.store(true);
            }
            sh.cv.notify_all();
        }
    };

    for (uint64_t r = 0; !sh.stop.load(std::memory_order_relaxed); ++r) {
        // ---- starting point
        Bits init;
        const uint32_t u = rng.below(100);
        const bool useWarm = haveWarm && (r == 0 ? (tid < 4 || tid % 4 != 3) : u < 40);
        if (useWarm) {
            init = extendColoring(warm, static_cast<int>((tid + r) & 3));
            if (r > 0 || tid >= 4)
                perturb(init, rng, 1 + static_cast<int>(rng.below(N / 12 + 1)));
        } else if (r > 0 && u < 55) {
            {
                std::lock_guard<std::mutex> lock(sh.mu);
                init = sh.bestColoring;
            }
            if (static_cast<int>(init.size()) == N)
                perturb(init, rng, 1 + static_cast<int>(rng.below(N / 8 + 1)));
        }
        if (static_cast<int>(init.size()) != N) init = freshColoring(N, rng);

        // ---- randomized parameters for this restart
        static constexpr Mode kModes[4] = {Mode::GlobalTabu, Mode::FocusedTabu,
                                           Mode::FocusedBoltzmann, Mode::GlobalTabu};
        const Mode mode = kModes[(tid + r) & 3];
        S.setPenalty(rng.below(2) == 1);
        const int inc = 1 + static_cast<int>(rng.below(4));
        const double bumpProb = 0.01 * std::pow(100.0, rng.unit());  // 0.01 .. 1
        const double rho = 0.4 + 0.5 * rng.unit();
        const double temperature = BASE_W * (0.15 + 1.85 * rng.unit());
        const int decayEvery = std::max(50, 4 * N / (k - 1));
        uint32_t tenMin, tenSpan;
        if (mode == Mode::GlobalTabu) {
            tenMin = 1 + rng.below(N / 20 + 2);
            tenSpan = 2 + rng.below(N / 6 + 2);
        } else {
            tenMin = 1 + rng.below(4);
            tenSpan = 2 + rng.below(N / 10 + 3);
        }

        S.load(init);
        std::fill(tabuUntil.begin(), tabuUntil.end(), 0);
        std::fill(lastFlip.begin(), lastFlip.end(), 0);
        report();
        sh.restarts.fetch_add(1, std::memory_order_relaxed);

        size_t runBest = S.viol.size();
        int64_t bestCost = S.cost;  // aspiration level under the current weights
        int bumps = 0;
        uint64_t lastImprove = 0;
        const uint64_t patience = luby(r + 1) * (20000ULL + 100ULL * static_cast<uint64_t>(N));

        uint64_t it = 1;
        for (; !S.viol.empty() && it - lastImprove <= patience; ++it) {
            if (sh.stop.load(std::memory_order_relaxed)) break;
            if ((it & 1023) == 0) sh.steps.fetch_add(1024, std::memory_order_relaxed);

            int pick = -1;
            int64_t pickDelta = std::numeric_limits<int64_t>::max();

            if (mode == Mode::GlobalTabu) {
                uint32_t ties = 0;
                for (int j = 0; j < N; ++j) {
                    const int64_t dj = S.delta[j];
                    if (dj > pickDelta) continue;
                    if (tabuUntil[j] > it && S.cost + dj >= bestCost) continue;
                    if (dj < pickDelta) {
                        pickDelta = dj;
                        pick = j;
                        ties = 1;
                    } else if (rng.below(++ties) == 0) {
                        pick = j;
                    }
                }
            }

            if (pick < 0) {
                // Focused selection: majority-sign members of a random violated AP.
                const int p = S.viol[rng.below(static_cast<uint32_t>(S.viol.size()))];
                const Ap ap = P.aps[p];
                const uint8_t major = S.st[p].ap_sum > 0 ? 1 : 0;
                int nc = 0;
                for (int t = 0, j = ap.a; t < k; ++t, j += ap.d)
                    if (S.b[j] == major) cand[nc++] = j;

                if (mode == Mode::FocusedBoltzmann) {
                    int64_t mn = std::numeric_limits<int64_t>::max();
                    for (int c = 0; c < nc; ++c) mn = std::min(mn, S.delta[cand[c]]);
                    double total = 0;
                    for (int c = 0; c < nc; ++c) {
                        prob[c] = std::exp(-static_cast<double>(S.delta[cand[c]] - mn) / temperature);
                        total += prob[c];
                    }
                    double x = rng.unit() * total;
                    int c = 0;
                    while (c + 1 < nc && (x -= prob[c]) >= 0) ++c;
                    pick = cand[c];
                    pickDelta = mn;  // local-minimum test uses the best candidate
                } else {
                    int oldest = cand[0];
                    for (int c = 0; c < nc; ++c) {
                        const int j = cand[c];
                        if (lastFlip[j] < lastFlip[oldest]) oldest = j;
                        const int64_t dj = S.delta[j];
                        if (tabuUntil[j] > it && S.cost + dj >= bestCost) continue;
                        if (dj < pickDelta || (dj == pickDelta && lastFlip[j] < lastFlip[pick])) {
                            pickDelta = dj;
                            pick = j;
                        }
                    }
                    if (pick < 0) {  // everything tabu: least recently flipped
                        pick = oldest;
                        pickDelta = S.delta[pick];
                    }
                }
            }

            // Local minimum: reweight violated APs, with periodic decay.
            if (pickDelta >= 0 && rng.unit() < bumpProb) {
                S.bumpViolated(inc);
                if (++bumps >= decayEvery) {
                    S.decayWeights(rho);
                    bumps = 0;
                }
                bestCost = S.cost;
            }

            S.flip(pick);
            lastFlip[pick] = it;
            tabuUntil[pick] = it + 1 + tenMin + rng.below(tenSpan);
            bestCost = std::min(bestCost, S.cost);

            if (S.viol.size() < runBest) {
                runBest = S.viol.size();
                lastImprove = it;
                report();
            }
        }
        sh.steps.fetch_add(it & 1023, std::memory_order_relaxed);
        if (S.viol.empty()) return;  // already reported
    }
}

// ---------------------------------------------------------------- Output
static bool saveColoring(const std::string& prefix, int k, const std::string& s,
                         std::string& path) {
    path = prefix + "_k" + std::to_string(k) + "_n" + std::to_string(s.size()) + ".txt";
    std::ofstream out(path, std::ios::trunc);
    out << s << '\n';
    out.close();
    return !out.fail();
}

static bool parseInt(const char* text, long lo, long hi, int& out) {
    char* end = nullptr;
    const long v = std::strtol(text, &end, 10);
    if (end == text || *end != '\0' || v < lo || v > hi) return false;
    out = static_cast<int>(v);
    return true;
}

// ---------------------------------------------------------------- Main
int main(int argc, char** argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: %s <k> <N_start> <seconds> <threads> <output_prefix>\n", argv[0]);
        return 2;
    }
    int k = 0, N = 0, threads = 0;
    char* end = nullptr;
    const double seconds = std::strtod(argv[3], &end);
    const bool secondsOk = end != argv[3] && *end == '\0' && seconds > 0 && seconds < 1e9;
    if (!parseInt(argv[1], 3, 100001, k) || k % 2 == 0 ||
        !parseInt(argv[2], 1, 10000000, N) || !secondsOk ||
        !parseInt(argv[4], -1, 4096, threads)) {
        std::fprintf(stderr, "error: need odd k >= 3, N_start >= 1, seconds > 0, threads <= 4096\n");
        return 2;
    }
    if (threads <= 0) threads = static_cast<int>(std::max(1u, std::thread::hardware_concurrency()));
    const std::string prefix = argv[5];

    const std::filesystem::path parent = std::filesystem::path(prefix).parent_path();
    if (!parent.empty()) {
        std::error_code ec;
        std::filesystem::create_directories(parent, ec);
        if (ec) {
            std::fprintf(stderr, "error: cannot create %s: %s\n", parent.string().c_str(),
                         ec.message().c_str());
            return 2;
        }
    }

    const auto start = Clock::now();
    const auto deadline =
        start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    auto elapsed = [&]() { return std::chrono::duration<double>(Clock::now() - start).count(); };

    std::random_device rd;
    Rng master((static_cast<uint64_t>(rd()) << 32) ^ rd() ^
               static_cast<uint64_t>(start.time_since_epoch().count()));

    Bits warm;       // last valid coloring (length N-1), empty at the start
    int bestN = 0;

    try {
        for (; Clock::now() < deadline; ++N) {
            Bits found;

            // Fast path: does a one-cell extension already work?
            if (!warm.empty()) {
                for (int v = 0; v < 4 && found.empty(); ++v) {
                    Bits c = extendColoring(warm, v);
                    if (verifyColoring(toText(c), k)) found = std::move(c);
                }
            }

            if (found.empty()) {
                const Problem P(k, N);
                Shared sh;
                std::fprintf(stderr, "[t=%.1f] k=%d N=%d searching: %d APs, %d threads\n",
                             elapsed(), k, N, P.M, threads);

                std::vector<std::thread> pool;
                pool.reserve(static_cast<size_t>(threads));
                for (int t = 0; t < threads; ++t)
                    pool.emplace_back(worker, std::cref(P), std::ref(sh), std::cref(warm), t,
                                      master.next());
                {
                    std::unique_lock<std::mutex> lock(sh.mu);
                    while (!sh.solved && Clock::now() < deadline) {
                        const auto wake = std::min(deadline, Clock::now() + std::chrono::seconds(2));
                        if (sh.cv.wait_until(lock, wake, [&] { return sh.solved; })) break;
                        const int bv = sh.bestViol.load();
                        std::fprintf(stderr,
                                     "[t=%.1f] k=%d N=%d best_viol=%d steps=%llu restarts=%llu\n",
                                     elapsed(), k, N,
                                     bv == std::numeric_limits<int>::max() ? -1 : bv,
                                     static_cast<unsigned long long>(sh.steps.load()),
                                     static_cast<unsigned long long>(sh.restarts.load()));
                    }
                    sh.stop.store(true);
                }
                for (auto& th : pool) th.join();

                if (!sh.solved) {
                    const int bv = sh.bestViol.load();
                    std::fprintf(stderr, "[t=%.1f] k=%d N=%d best_viol=%d time limit reached\n",
                                 elapsed(), k, N,
                                 bv == std::numeric_limits<int>::max() ? -1 : bv);
                    break;
                }
                found = std::move(sh.solution);
            }

            const std::string text = toText(found);
            if (static_cast<int>(text.size()) != N || !verifyColoring(text, k)) {
                std::fprintf(stderr, "FATAL: self-check failed for k=%d N=%d; nothing saved\n", k, N);
                return 3;
            }
            std::string path;
            if (!saveColoring(prefix, k, text, path)) {
                std::fprintf(stderr, "error: cannot write %s\ncoloring: %s\n", path.c_str(),
                             text.c_str());
                return 2;
            }
            std::fprintf(stderr, "[t=%.1f] k=%d N=%d best_viol=0 VERIFIED => N(%d,2) >= %d  %s\n",
                         elapsed(), k, N, k, N + 1, path.c_str());
            bestN = N;
            warm = std::move(found);
        }
    } catch (const std::exception& e) {
        std::fprintf(stderr, "error: %s\n", e.what());
        if (bestN == 0) return 2;
    }

    if (bestN == 0) {
        std::printf("k=%d: no valid coloring found\n", k);
        return 1;
    }
    std::printf("k=%d: longest verified coloring N=%d, so N(%d,2) >= %d\n", k, bestN, k, bestN + 1);
    return 0;
}
