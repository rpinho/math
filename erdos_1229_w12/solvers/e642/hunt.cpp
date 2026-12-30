#include "graph.hpp"
#include <atomic>
#include <mutex>
#include <random>
#include <thread>
using namespace std;
const int orders[] = {19, 20, 21, 22, 23, 24, 25, 28, 30, 32};
mutex output;
struct Stats {
    long long trials = 0, maximal = 0;
    int best = 0, core = 0;
};
void search(int worker, int duration) {
    mt19937 rng(642000 + worker);
    auto start = Timer::now();
    Stats stats[10];
    int round = 0;
    do {
        int id = (round + worker) % 10, n = orders[id], mode = (round / 10 + worker) % 4;
        ++round;
        Stats &s = stats[id];
        Graph g(n);
        vector<pair<int, int>> domain;
        int left = 4 + rng() % (n / 2 - 3);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (mode == 1 && !(i < left && j >= left))
                    continue;
                if (mode == 2 && i >= left)
                    continue;
                domain.emplace_back(i, j);
            }
        if (mode == 3)
            g = baseline(n);
        for (int iter = 0; iter < 10; iter++) {
            Graph old = g;
            if (iter || mode == 3) {
                int del = 2 + rng() % 9;
                shuffle(domain.begin(), domain.end(), rng);
                for (auto [a, b] : domain)
                    if (g.has(a, b)) {
                        g.drop(a, b);
                        if (!--del)
                            break;
                    }
            }
            shuffle(domain.begin(), domain.end(), rng);
            for (auto [a, b] : domain)
                if (!g.has(a, b)) {
                    ++s.trials;
                    g.add(a, b);
                    if (Checker(g).badAfterAdd(a, b))
                        g.drop(a, b);
                }
            ++s.maximal;
            int delta = n;
            for (int i = 0; i < n; i++)
                delta = min(delta, count(g.adj[i]));
            if (g.m > s.best || (delta >= 4 && g.m > s.core) || g.m > 3 * n - 7) {
                if (Checker(g).bad())
                    abort();
                s.best = max(s.best, g.m);
                if (delta >= 4)
                    s.core = max(s.core, g.m);
                if (g.m > 3 * n - 7) {
                    lock_guard<mutex> lock(output);
                    g.save();
                }
            }
            if (g.m < old.m && rng() % 5)
                g = old;
            if (seconds(start) >= duration)
                break;
        }
    } while (seconds(start) < duration);
    double elapsed = seconds(start);
    lock_guard<mutex> lock(output);
    for (int i = 0; i < 10; i++) {
        auto s = stats[i];
        cout << worker << " " << orders[i] << " " << s.trials << " " << s.maximal << " " << s.best
             << " " << s.core << " " << elapsed << endl;
    }
}
int main(int argc, char **argv) {
    int duration = argc > 1 ? stoi(argv[1]) : 360, workers = argc > 2 ? stoi(argv[2]) : 4;
    vector<thread> pool;
    for (int i = 0; i < workers; i++)
        pool.emplace_back(::search, i, duration);
    for (auto &t : pool)
        t.join();
}
