#include "graph.hpp"
#include <random>
using namespace std;

// Independent subset DP. ends[S] encodes every possible other endpoint
// of a spanning path in S starting at its least vertex.
bool dpBad(const Graph &g) {
    if (g.n > 22)
        throw runtime_error("DP restricted to n<=22");
    vector<Mask> ends(bit(g.n));
    for (Mask s = 1; s < bit(g.n); s++) {
        int u = first(s);
        if (!(s & (s - 1))) {
            ends[s] = s;
            continue;
        }
        for (Mask b = s & (s - 1); b; b &= b - 1) {
            int v = first(b);
            if (ends[s ^ bit(v)] & g.adj[v])
                ends[s] |= bit(v);
        }
        if ((ends[s] & g.adj[u]) && count(s) >= 3 && g.edges(s) >= 2 * count(s))
            return true;
    }
    return false;
}
void require(bool ok) {
    if (!ok)
        throw runtime_error("verification failed");
}
void tests() {
    mt19937 rng(642);
    for (int n = 0; n <= 7; n++) {
        int best = -1;
        long long accepted = 0;
        for (int mask = 0; mask < (1 << (n * (n - 1) / 2)); mask++) {
            Graph g(n);
            int k = 0;
            for (int i = 1; i < n; i++)
                for (int j = 0; j < i; j++, k++)
                    if (mask & bit(k))
                        g.add(i, j);
            bool bad = Checker(g).bad();
            if (n <= 6)
                require(dpBad(g) == bad);
            if (!bad) {
                best = max(best, g.m);
                ++accepted;
            }
        }
        require(best == baseline(n).m);
        cerr << "exhaustive " << n << " " << best << " " << accepted << endl;
    }
    for (int trial = 0; trial < 10000; trial++) {
        int n = 7 + rng() % 7, d = rng() % 101;
        Graph g(n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if (int(rng() % 100) < d)
                    g.add(i, j);
        require(Checker(g).bad() == dpBad(g));
    }
    for (int n = 6; n <= 32; n++) {
        Graph g = baseline(n);
        g.drop(0, 1);
        g.drop(0, 2);
        require(!Checker(g).bad() && g.m == 3 * n - 9);
        g.add(0, 1);
        g.add(0, 2);
        g.add(1, 2);
        require(Checker(g).bad());
    }
    Graph k(8);
    for (int i = 0; i < 4; i++)
        for (int j = 4; j < 8; j++)
            k.add(i, j);
    require(Checker(k).bad());
}
int main(int argc, char **argv) {
    try {
        if (argc > 1) {
            bool ok = true;
            for (int i = 1; i < argc; i++) {
                Graph g = Graph::read(argv[i]);
                Checker check(g);
                cout << argv[i] << " ";
                if (check.bad()) {
                    ok = false;
                    cout << "INVALID length " << check.length << " cycle";
                    for (int j = 0; j < check.length; j++)
                        cout << " " << check.path[j];
                    cout << "\n";
                } else
                    cout << "VALID n=" << g.n << " m=" << g.m << " cycles=" << check.cycles / 2
                         << "\n";
            }
            return ok ? 0 : 1;
        }
        auto begin = Timer::now();
        tests();
        cerr << "test_seconds " << seconds(begin) << endl;
        for (int n = 0; n <= 32; n++) {
            auto g = baseline(n);
            auto file = g.save();
            auto h = Graph::read(file);
            require(h.adj == g.adj && h.m == g.m);
            auto t = Timer::now();
            Checker check(h);
            require(!check.bad());
            auto elapsed = seconds(t);
            if (n <= 22)
                require(!dpBad(h));
            cout << n << " " << h.m << " " << check.cycles / 2 << " " << check.longest << " "
                 << check.maxExcess << " " << check.nodes << " " << elapsed << " " << file << endl;
        }
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 2;
    }
}
