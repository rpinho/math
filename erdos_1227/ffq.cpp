// Fully Frustrated Hypercube Spin-Glass Solver for Erdős #86: ex(Q_n, C_4)
// Designed by Claude Opus 5.6
// clang++ -O3 -std=c++17 -pthread ffq.cpp -o ffq && ./ffq 10 60 18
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

int n, N;
long M, cap;
vector<int8_t> sg, best;
long bestE = -1;
mutex mu;
atomic<bool> stop_{false};
chrono::steady_clock::time_point endT;

void work(uint64_t r) {
  auto rnd = [&] {
    r ^= r >> 12;
    r ^= r << 25;
    r ^= r >> 27;
    return uint32_t((r * 2685821657736338717ULL) >> 32);
  };
  vector<int8_t> s(N);
  vector<int> h(N);
  long sweeps = 2000;
  while (!stop_) {
    for (auto& v : s) v = (rnd() & 1) ? 1 : -1;
    long E = 0;
    for (int x = 0; x < N; x++) {
      h[x] = 0;
      for (int i = 0; i < n; i++) h[x] += sg[x * n + i] * s[x] * s[x ^ (1 << i)];
      E += h[x];
    }
    E /= 2;
    for (long t = 0; t < sweeps && !stop_; t++) {
      double T = 2.5 + (0.15 - 2.5) * t / sweeps;
      uint32_t p[32];
      for (int k = 0; k <= n; k++) p[k] = uint32_t(exp(-2.0 * k / T) * 4294967295.0);
      for (int x = 0; x < N; x++) {
        if (h[x] > 0 && rnd() > p[h[x]]) continue;
        E -= 2 * h[x];
        for (int i = 0; i < n; i++) {
          int y = x ^ (1 << i);
          h[y] -= 2 * sg[x * n + i] * s[x] * s[y];
        }
        h[x] = -h[x];
        s[x] = -s[x];
      }
      if (t * 2 > sweeps && E > bestE) {
        lock_guard<mutex> g(mu);
        if (E > bestE) {
          bestE = E;
          best = s;
          printf("[Q_%d] edges %ld / spin-glass ceiling %ld\n", n, (M + E) / 2, cap);
          fflush(stdout);
          if ((M + E) / 2 >= cap) stop_ = true;
        }
      }
      if ((t & 63) == 0 && chrono::steady_clock::now() > endT) stop_ = true;
    }
    if (sweeps < 500000) sweeps *= 2;
  }
}

int main(int c, char** v) {
  if (c < 4) {
    puts("usage: ffq n seconds threads [out_prefix]");
    return 1;
  }
  n = atoi(v[1]);
  N = 1 << n;
  M = (long)n * N / 2;
  cap = M;
  for (int a = n % 2; a <= n; a += 2)
    cap = min(cap, (long)(N / 4) * (n * (2 * a + 2) + n + a * (a + 2)) / (2 * a + 2));
  sg.resize((size_t)N * n);
  for (int x = 0; x < N; x++)
    for (int i = 0; i < n; i++)
      sg[x * n + i] = __builtin_parity(x & ((1 << i) - 1)) ? -1 : 1;
  endT = chrono::steady_clock::now() + chrono::seconds(atoi(v[2]));
  string pref = (c >= 5) ? v[4] : ("ffq_q" + to_string(n));

  vector<thread> th;
  for (int t = 0; t < atoi(v[3]); t++)
    th.emplace_back(work, 88172645463325252ULL + 7919ULL * t + 1000003ULL * n);
  for (auto& t : th) t.join();
  if (best.empty()) {
    puts("no result; allow more time");
    return 1;
  }
  vector<char> e((size_t)N * n);
  for (int x = 0; x < N; x++)
    for (int i = 0; i < n; i++)
      e[x * n + i] = sg[x * n + i] * best[x] * best[x ^ (1 << i)] > 0;
  // Try leaving the spin-glass class by greedily adding any legal C_4-free edges
  for (int x = 0; x < N; x++)
    for (int i = 0; i < n; i++)
      if (!e[x * n + i]) {
        int y = x ^ (1 << i);
        bool ok = true;
        for (int j = 0; j < n; j++)
          if (j != i && e[x * n + j] && e[y * n + j] && e[(x ^ (1 << j)) * n + i]) ok = false;
        if (ok) e[x * n + i] = e[y * n + i] = 1;
      }
  long cnt = 0, bad = 0;
  string fname = pref + ".txt";
  FILE* f = fopen(fname.c_str(), "w");
  if (!f) {
    perror("output");
    return 1;
  }
  for (int x = 0; x < N; x++)
    for (int i = 0; i < n; i++) {
      int y = x ^ (1 << i);
      if (x < y && e[x * n + i]) {
        cnt++;
        fprintf(f, "%d %d\n", x, y);
      }
      for (int j = i + 1; j < n; j++)
        bad += e[x * n + i] && e[x * n + j] && e[y * n + j] && e[(x ^ (1 << j)) * n + i];
    }
  fclose(f);
  printf("FINAL n=%d edges=%ld C4s=%ld -> %s\n", n, cnt, bad, fname.c_str());
  return 0;
}
