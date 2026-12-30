#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = uint64_t;
inline Mask bit(int i) {
    return Mask(1) << i;
}
inline int count(Mask a) {
    return __builtin_popcountll(a);
}
inline int first(Mask a) {
    return __builtin_ctzll(a);
}
using Timer = std::chrono::steady_clock;
inline double seconds(Timer::time_point t) {
    return std::chrono::duration<double>(Timer::now() - t).count();
}
struct Graph {
    int n, m = 0;
    std::array<Mask, 64> adj{};
    explicit Graph(int n = 0) : n(n) {
        if (n < 0 || n > 63)
            throw std::runtime_error("requires 0 <= n <= 63");
    }
    bool has(int i, int j) const { return adj[i] & bit(j); }
    void add(int i, int j) {
        if (i < 0 || j < 0 || i >= n || j >= n || i == j || has(i, j))
            throw std::runtime_error("invalid edge");
        adj[i] |= bit(j);
        adj[j] |= bit(i);
        ++m;
    }
    void drop(int i, int j) {
        adj[i] &= ~bit(j);
        adj[j] &= ~bit(i);
        --m;
    }
    int edges(Mask s) const {
        int e = 0;
        while (s) {
            int i = first(s);
            s &= s - 1;
            e += count(adj[i] & s);
        }
        return e;
    }
    std::string save() const {
        std::string file = "witness_e642_n" + std::to_string(n) + "_m" + std::to_string(m) + ".txt";
        std::ofstream f(file);
        f << n << " " << m << "\n";
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (has(i, j))
                    f << i << " " << j << "\n";
        f.close();
        if (!f)
            throw std::runtime_error("write failed");
        return file;
    }
    static Graph read(const std::string &file) {
        std::ifstream f(file);
        int n, m, i, j;
        if (!(f >> n >> m) || m < 0)
            throw std::runtime_error("bad header");
        Graph g(n);
        while (m--) {
            if (!(f >> i >> j))
                throw std::runtime_error("short file");
            g.add(i, j);
        }
        f >> std::ws;
        if (!f.eof())
            throw std::runtime_error("extra data");
        return g;
    }
};
// Traverse paths with a fixed smallest vertex. Track e(induced) - 2*length.
// When a known valid graph gains uv, any new violation contains BOTH u and v
// (the edge might be a chord), so fixing the root at u is sufficient.
struct Checker {
    const Graph &g;
    uint64_t nodes = 0, cycles = 0;
    int path[64]{}, length = 0, longest = 0, maxExcess = -128;
    int limit;
    Mask required = 0;
    explicit Checker(const Graph &g, int limit = 63) : g(g), limit(limit) {}
    bool dfs(int u, Mask used, Mask allowed, int depth, int excess) {
        ++nodes;
        path[depth - 1] = u;
        if (depth >= 3 && g.has(u, path[0]) && (used & required) == required) {
            ++cycles;
            longest = std::max(longest, depth);
            maxExcess = std::max(maxExcess, excess);
            if (excess >= 0 || depth > limit) {
                length = depth;
                return true;
            }
        }
        for (Mask b = g.adj[u] & allowed & ~used; b; b &= b - 1) {
            int v = first(b);
            if (dfs(v, used | bit(v), allowed, depth + 1, excess + count(g.adj[v] & used) - 2))
                return true;
        }
        return false;
    }
    bool bad() {
        Mask all = bit(g.n) - 1;
        for (int i = 0; i < g.n; i++) {
            all &= ~bit(i);
            if (count(all & g.adj[i]) >= 2 && dfs(i, bit(i), all, 1, -2))
                return true;
        }
        return false;
    }
    bool badAfterAdd(int u, int v) {
        required = bit(v);
        return dfs(u, bit(u), bit(g.n) - 1, 1, -2);
    }
};
inline Graph baseline(int n) {
    Graph g(n);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if (n <= 5 ? !(n == 5 && i == 3 && j == 4) : i < 3 && !(i == 1 && j == 2))
                g.add(i, j);
        }
    return g;
}
