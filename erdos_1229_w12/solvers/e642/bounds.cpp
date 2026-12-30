#include "graph.hpp"
#include <numeric>
#include <unordered_map>
using namespace std;
using V = vector<int>;
const int exact[] = {0, 0, 1, 3, 6, 9, 11, 14, 17, 20, 23};
const int connected[] = {0, 1, 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571};
struct Part {
    V adj, hit;
    int surplus, sites;
    bool canonical;
    int size() const { return int(hit.size()); }
};
struct Bound {
    int n, c, t, full;
    vector<Part> parts;
    V masks, canon, cap, chosen;
    int maxSurplus[11][40]{}, nextGroup[11]{};

    vector<V> allow;
    Graph g;
    long long prefixes = 0, leaves = 0, passed = 0, open = 0;
    Bound(int n, int c) : n(n), c(c), t(n - c), full((1 << c) - 1), cap(t + 1), g(c) {
        for (int i = 0; i < c; i++)
            g.add(i, (i + 1) % c);
    }
    int rot(int x, int k) const { return int(((Mask(x) << k) | (x >> (c - k))) & full); }
    int flip(int x) const {
        int y = 0;
        for (; x; x &= x - 1)
            y |= 1 << (c - 1 - first(x));
        return y;
    }
    int upper(int r) const {
        // Across two different component vertices, a common site needs
        // a gap of three, a single site needs at least two.
        return exact[r] + (r == 1 ? c / 2 : r * (2 * c / 3) / 2) - 3 * r;
    }
    void generate(int r, int need) {
        if (upper(r) < need)
            return;
        if (r == 1) {
            for (int x : masks)
                if (count(x) >= 3 + need && (count(x) - 2) * count(rot(x, 1) & rot(x, c - 1)) < c)
                    parts.push_back({{0}, {x}, count(x) - 3, x, canon[x] == x});
            return;
        }
        ifstream in("references/graphs/e642-" + to_string(r) + ".g6");
        string line;
        int ng = 0;
        V a(r), perm(r), hits(r);
        int dist[10][10]{};
        while (in >> line) {
            if (line[0] != 63 + r || int(line.size()) != 1 + (r * (r - 1) / 2 + 5) / 6)
                throw runtime_error("bad graph6");
            ++ng;
            fill(a.begin(), a.end(), 0);
            int e = 0, p = 0;
            for (int j = 1; j < r; j++)
                for (int i = 0; i < j; i++, p++)
                    if ((line[1 + p / 6] - 63) & (32 >> (p % 6))) {
                        a[i] |= 1 << j;
                        a[j] |= 1 << i;
                        ++e;
                    }
            if (e > exact[r] || e + r * (2 * c / 3) / 2 < 3 * r + need)
                continue;
            iota(perm.begin(), perm.end(), 0);
            stable_sort(perm.begin(), perm.end(), [&](int i, int j) { return count(a[i]) < count(a[j]); });
            bool fail = false;
            for (int i : perm) {
                fill(dist[i], dist[i] + r, 0);
                auto walk = [&](auto &&self, int u, int seen, int len) -> void {
                    dist[i][u] = max(dist[i][u], len);
                    if (i != u && len >= c / 2 && count(a[i]) <= 2 && count(a[u]) <= 3)
                        fail = true;
                    for (int b = a[u] & ~seen; b && !fail; b &= b - 1)
                        self(self, first(b), seen | (b & -b), len + 1);
                };
                walk(walk, i, 1 << i, 1);
                if (fail)
                    break;
            }
            if (fail)
                continue;
            // At least two internal vertices must have distinct sites between them.
            int viable = 0;
            for (int i = 0; i < r; i++)
                for (int j = 0; j < r; j++)
                    if (i != j && dist[i][j] < c / 2)
                        viable |= 1 << i;
            if (count(viable) < 2)
                continue;
            auto assign = [&](auto &&self, int j, int sites, int surplus) -> void {
                if (surplus + (r - j) * (c / 2) < need)
                    return;
                if (j == r) {
                    if (count(sites) < 3)
                        return;
                    int sub = (1 << r) - 1;
                    for (int b = 1; b < sub; b++) {
                        int out = 0, ext = 0, sum = 0, inside = 0;
                        for (int q = b; q; q &= q - 1) {
                            int i = first(q);
                            out |= a[i];
                            ext |= hits[i];
                            sum += count(a[i]) + count(hits[i]);
                            inside += count(a[i] & b);
                        }
                        if (count(out & ~b) + count(ext) < 3 || sum - inside / 2 <= 3 * count(b))
                            return;
                    }
                    parts.push_back({a, hits, surplus, sites, canon[sites] == sites});
                    return;
                }
                int i = perm[j], avail = full;
                for (int l = 0; l < j; l++) {
                    int h = perm[l];
                    avail &= allow[min(c / 2, dist[i][h])][hits[h]];
                }
                int lo = max(0, 4 - count(a[i]));
                if (count(avail) < lo)
                    return;
                for (int x = avail;; x = (x - 1) & avail) {
                    if (!(x & rot(x, 1)) && count(x) >= lo &&
                        (count(x) - 2) * count(rot(x, 1) & rot(x, c - 1)) < c) {
                        hits[i] = x;
                        self(self, j + 1, sites | x, surplus + count(x));
                    }
                    if (!x)
                        break;
                }
            };
            assign(assign, 0, 0, e - 3 * r);
        }
        if (ng != connected[r])
            throw runtime_error("missing connected graphs");
    }
    bool longPath(int u, int target, Mask used, int len) {
        if (len >= c && g.has(u, target))
            return true;
        for (Mask b = g.adj[u] & ~used; b; b &= b - 1)
            if (longPath(first(b), target, used | (b & -b), len + 1))
                return true;
        return false;
    }
    // Cover among cycle vertices. Branch on either endpoint of an uncovered
    // possible edge. Edges ruled out by the path test stay impossible.
    bool cover(int left, int k, Mask *excluded) {
        if (k < 0)
            return false;
        if (count(left) <= k + 1)
            return true;
        for (int b = left; b; b &= b - 1) {
            int x = first(b);
            for (int ymask = (b & (b - 1)) & ~excluded[x]; ymask; ymask &= ymask - 1) {
                int y = first(ymask);
                if (!g.has(x, y) && longPath(x, y, bit(x) | bit(y), 1)) {
                    excluded[x] |= bit(y);
                    continue;
                }
                return k > 0 && (cover(left ^ (1 << x), k - 1, excluded) ||
                                 cover(left ^ (1 << y), k - 1, excluded));
            }
        }
        return true;
    }
    void finish(int sites, bool independent) {
        ++passed;
        Mask excluded[32]{};
        int k = min(8, (n - 1) / 2);
        if (independent && count(sites) <= k && cover(full ^ sites, k - count(sites), excluded))
            return;
        ++open;
        if (open <= 3) {
            cerr << "unresolved " << n << " " << c << " " << g.m << " ";
            for (int i = c; i < n; i++)
                cerr << g.adj[i] << " ";
            cerr << endl;
        }
    }
    // Two disjoint exterior paths between alternating pairs replace
    // two arcs of total length <= 3 by at least four edges.
    bool conflict(int x, int y) const {
        int one = rot(x, 1) & y;
        if (!one)
            return false;
        return (one & (one - 1)) || ((rot(x, 2) & y) & ~one);
    }
    // Endpoints of a path of c edges cannot be adjacent on the cycle
    // or joined by a chord. Cache this implication for pairs of rows.
    using Table = array<unsigned, 24>;
    unordered_map<Mask, Table> cache;
    const Table &forbidden(int i, int j) {
        Mask key = (Mask(i) << 32) | j;
        auto [it, fresh] = cache.try_emplace(key, Table{});
        Table &ban = it->second;
        if (fresh) {
            Graph h(c + 2);
            int sites = parts[i].sites | parts[j].sites;
            for (int u = 0; u < c; u++)
                h.add(u, (u + 1) % c);
            for (int k = 0; k < 2; k++)
                for (int b = parts[k ? j : i].sites; b; b &= b - 1)
                    h.add(c + k, first(b));
            for (int a = full ^ sites; a; a &= a - 1) {
                int x = first(a);
                auto path = [&](auto &&self, int u, Mask used, int len) -> void {
                    if (len >= c && u < c) {
                        ban[x] |= 1u << u;
                        ban[u] |= 1u << x;
                    }
                    for (Mask b = h.adj[u] & ~used; b; b &= b - 1)
                        self(self, first(b), used | (b & -b), len + 1);
                };
                path(path, x, bit(x), 0);
            }
        }
        return ban;
    }
    // A cycle vertex outside all possible sites has degree >=4 into
    // the column set once every other outside neighbor is excluded.
    bool forcedRows(int sites) {
        int k = count(sites);
        if (k > 8 || c >= 18)
            return false;
        int missing = k + (k >= 7) - t;
        if (missing <= 0)
            return true;
        int left = full ^ sites;
        Table ban{};
        for (int a = 1; a < int(chosen.size()); a++)
            for (int b = 0; b < a; b++) {
                auto &f = forbidden(chosen[b], chosen[a]);
                for (int u = left; u; u &= u - 1) {
                    int x = first(u);
                    ban[x] |= f[x];
                    if (!(left & ~(ban[x] | bit(x)))) {
                        if (--missing <= 0)
                            return true;
                        // Once forced, x cannot be a neighbor of any other
                        // cycle vertex outside the column set.
                        left ^= 1 << x;
                    }
                }
            }
        return false;
    }
    // Each extension consists of sorted singletons once the first
    // singleton has been selected. Maintain pair-compatible candidates.
    vector<V> options = vector<V>(25);
    bool narrow(int i, int rem, int need, int sites) {
        if (!rem)
            return forcedRows(sites);
        auto &prev = options[rem + 1];
        auto &next = options[rem];
        next.clear();
        int possible = sites;
        for (int j : prev) {
            if (j < i)
                continue;
            if (parts[j].surplus + (rem - 1) * parts[i].surplus < need)
                break;
            int x = parts[i].sites, y = parts[j].sites;
            if (!conflict(x, y) && !conflict(y, x)) {
                possible |= y;
                next.push_back(j);
            }
        }
        if (next.empty())
            return true;
        // Every remaining row contributes at most the current surplus.
        return forcedRows(possible);
    }
    // Chords forced by exchanging each gap vertex with a vertex off C.
    bool overBudget(int available) {
        if (available < 0)
            return true;
        int demand[32]{};
        for (int i : chosen)
            for (int x : parts[i].hit) {
                int d = count(x) - 2;
                int gaps = rot(x, 1) & rot(x, c - 1);
                if (count(gaps) * d > available)
                    return true;
                for (int b = gaps; b; b &= b - 1)
                    demand[first(b)] = max(demand[first(b)], d);
            }
        for (int i : chosen) {
            int a = parts[i].sites;
            for (int gap : {rot(a, 1), rot(a, c - 1)}) {
                int need = 0;
                for (int b = gap; b; b &= b - 1)
                    need += demand[first(b)];
                if (need > available)
                    return true;
            }
        }
        return false;
    }
    bool rowsBad(int ns) {
        if (chosen.size() < 4)
            return false;
        if (count(ns) > 9)
            return false; // optional pruning only
        for (int cols = ns; cols; cols = (cols - 1) & ns) {
            int k = count(cols);
            if (k < 4 || k > 6 || k > int(chosen.size()))
                continue;
            if (count(parts[chosen.back()].sites & cols) < 4)
                continue;
            int hits = 0;
            for (int j : chosen)
                if (count(parts[j].sites & cols) >= 4 && ++hits >= k)
                    return true;
        }
        return false;
    }
    // Test cycles through a new internal edge first, so a long detour
    // can be found before enumerating cycles that use just one endpoint.
    bool detour(int off, int r) {
        for (int v = off; v < off + r; v++) {
            for (Mask b = g.adj[v] & ~(bit(off) - 1) & (bit(v) - 1); b; b &= b - 1) {
                Checker check(g, c);
                check.path[0] = v;
                if (check.dfs(first(b), bit(v) | (b & -b), bit(g.n) - 1, 2, -3))
                    return true;
            }
        }
        return false;
    }
    void visit(int start, int rem, int need, int sites, bool independent) {
        bool filtered = independent && rem < t;
        for (int it = filtered ? 0 : start;
             it < (filtered ? int(options[rem].size()) : int(parts.size())); it++) {
            int i = filtered ? options[rem][it] : it;
            const auto &a = parts[i];
            int r = a.size();
            if (r > rem) {
                it = nextGroup[r] - 1;
                continue;
            }
            if (rem == t && !a.canonical)
                continue;
            if (a.surplus + maxSurplus[r][rem - r] < need) {
                if (filtered)
                    break;
                it = nextGroup[r] - 1;
                continue;
            }
            if (r == 1 && a.surplus * rem < need)
                break;
            bool incompatible = false;
            if (!filtered)
                for (int j : chosen)
                    if (conflict(parts[j].sites, a.sites) || conflict(a.sites, parts[j].sites)) {
                        incompatible = true;
                        break;
                    }
            if (incompatible)
                continue;

            int ns = sites | a.sites;
            bool ind = independent && r == 1;
            if (ind && ((count(ns) <= 6 && count(ns) <= t - rem + 1) ||
                        (count(ns) <= 8 && count(ns) < t - rem + 1)))
                continue;
            chosen.push_back(i);
            int available = min(c - 1, c - 1 + need - a.surplus - (rem > r ? 1 : 0));
            if (overBudget(available) || (ind && rowsBad(ns)) ||
                (ind && narrow(i, rem - r, need - a.surplus, ns))) {
                chosen.pop_back();
                continue;
            }
            ++prefixes;
            int off = g.n;
            g.n += r;
            for (int j = 0; j < r; j++) {
                g.adj[off + j] = a.hit[j] | (Mask(a.adj[j]) << off);
                for (int h = a.hit[j]; h; h &= h - 1)
                    g.adj[first(h)] |= bit(off + j);
            }
            g.m += a.surplus + 3 * r;
            if (rem == r)
                ++leaves;
            // A new violation must meet a newly introduced vertex.
            Checker check(g, c);
            bool bad = r > 1 && detour(off, r);
            if (!ind || (ns & rot(ns, 1)) || rem == r) {
                for (int v = g.n - 1; v >= off && !bad; v--)
                    bad = check.dfs(v, bit(v), bit(v) - 1, 1, -2);
            }
            if (!bad) {
                if (rem == r) {
                    if (!Checker(g, c).bad())
                        finish(ns, ind);
                } else
                    visit(i, rem - r, need - a.surplus, ns, ind);
            }
            chosen.pop_back();
            g.n = off;
            g.m -= a.surplus + 3 * r;
            for (int h = a.sites; h; h &= h - 1)
                g.adj[first(h)] &= bit(off) - 1;
        }
    }
    void run() {
        auto begin = Timer::now();
        int maxr = min(t, c <= 11 ? 5 : (c <= 13 ? 9 : 10));
        if (maxr > 9)
            throw runtime_error("component size unsupported");
        for (int s = 1; s <= t; s++)
            for (int r = 1; r <= min(s, maxr); r++)
                cap[s] = max(cap[s], cap[s - r] + upper(r));
        if (cap[t] >= c - 5) {
            canon.resize(full + 1);
            allow.assign(c / 2 + 1, V(full + 1, full));
            for (int x = 1; x <= full; x++)
                if (!(x & rot(x, 1))) {
                    masks.push_back(x);
                    canon[x] = x;
                    for (int k = 0, y = flip(x); k < c; k++)
                        canon[x] = min({canon[x], rot(x, k), rot(y, k)});
                    for (int k = 1; k <= c / 2; k++)
                        allow[k][x] = allow[k - 1][x] & ~(rot(x, k) | rot(x, c - k));
                }
            for (int r = 1; r <= maxr; r++)
                generate(r, max(1, c - 5 - cap[t - r]));
            stable_sort(parts.begin(), parts.end(), [](const Part &a, const Part &b) {
                if (a.size() != b.size())
                    return a.size() > b.size();
                if (a.surplus != b.surplus)
                    return a.surplus > b.surplus;
                return a.sites < b.sites;
            });
            V best(t + 1);
            for (int i = 0; i < int(parts.size()); i++) {
                auto &a = parts[i];
                if (a.size() == 1)
                    options[t].push_back(i);
                nextGroup[a.size()] = i + 1;
                best[a.size()] = max(best[a.size()], a.surplus);
            }
            for (int r = 1; r <= maxr; r++)
                for (int i = 1; i <= t; i++) {
                    for (int j = 1; j <= min(i, r); j++)
                        maxSurplus[r][i] = max(maxSurplus[r][i], maxSurplus[r][i - j] + best[j]);
                }
            visit(0, t, c - 5, 0, true);
        }
        cout << n << " " << c << " " << parts.size() << " " << prefixes << " " << leaves << " "
             << passed << " " << open << " " << seconds(begin) << endl;
    }
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    int n = stoi(argv[1]), c = stoi(argv[2]);
    if (n < 7 || n > 23 || c < 8 || c >= n)
        return 2;
    Bound b(n, c);

    b.run();
    return b.open ? 1 : 0;
}
