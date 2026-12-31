// Erdős #901: exhaustive search for 5-uniform non-2-colourable hypergraphs obtained from
// Abbott–Hanson AH51 by removing k edges and adding a new 5-sets on vertices {0..v-1}.
// Usage: radius                        self-checks, then r=1 and r=2 for v=17 and v=18
//        radius run <r> <v> [s n]      remove r+1, add r (removal sets with index % n == s)
#include "hb.hpp"
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <set>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "CHECK FAILED line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

struct Search {
  int v;
  HG base;                                 // AH51 (on v vertices)
  u64 freem;                               // colourings are subsets of bits [0,v-1); vertex v-1 blue
  std::vector<int> cnt, dec;               // mono-edge count per colouring; scratch decrements
  std::vector<std::vector<uint32_t>> U;    // uncovered colourings per DFS depth
  std::vector<u64> removed, added;
  bool allow_readd = false;
  unsigned long long cand = 0, nodes = 0, maxU = 0;
  std::set<std::vector<u64>> sols;         // distinct non-colourable edge sets found

  Search(int v_) : v(v_) {
    base = abbott_hanson(fano(), 5);
    CHECK(base.v == 17 && base.e.size() == 51);
    CHECK(std::set<u64>(base.e.begin(), base.e.end()).size() == 51);
    base.v = v;
    freem = (1ULL << (v - 1)) - 1;
    cnt.assign(freem + 1, 0); dec.assign(freem + 1, 0);
    for (u64 c = 0; c <= freem; ++c) {
      for (u64 e : base.e) cnt[c] += mono(e, c);
      CHECK(cnt[c] >= 1);                  // AH51 is non-2-colourable
    }
    U.resize(8);
  }

  // call f(c) for every colouring under which e is monochromatic
  template <class F> void for_mono(u64 e, F f) const {
    u64 rest = freem & ~e;
    if ((e & freem) == e)                  // red-mono: c = e | s
      for (u64 s = rest;; s = (s - 1) & rest) { f(e | s); if (!s) break; }
    for (u64 s = rest;; s = (s - 1) & rest) { f(s); if (!s) break; }   // blue-mono: c = s
  }

  // colourings that become proper after removing `removed`
  void compute_U(std::vector<uint32_t>& out) {
    out.clear();
    for (u64 e : removed) for_mono(e, [&](u64 c) { if (++dec[c] == cnt[c]) out.push_back((uint32_t)c); });
    for (u64 e : removed) for_mono(e, [&](u64 c) { dec[c] = 0; });
  }

  bool forbidden(u64 e) const {
    for (u64 x : added) if (x == e) return true;
    bool rem = false;
    for (u64 x : removed) if (x == e) rem = true;
    if (rem) return !allow_readd;
    for (u64 x : base.e) if (x == e) return true;
    return false;
  }

  // call f(e) for every 5-subset of set
  template <class F> static void for_5(u64 set, F f) {
    int p[64], n = 0;
    for (; set; set &= set - 1) p[n++] = std::countr_zero(set);
    for (int a = 0; a < n; ++a) { u64 A = 1ULL << p[a];
      for (int b = a + 1; b < n; ++b) { u64 B = A | 1ULL << p[b];
        for (int c = b + 1; c < n; ++c) { u64 C = B | 1ULL << p[c];
          for (int d = c + 1; d < n; ++d) { u64 D = C | 1ULL << p[d];
            for (int e = d + 1; e < n; ++e) f(D | 1ULL << p[e]); }}}}
  }

  void record() {
    std::vector<u64> E;
    for (u64 x : base.e) if (std::find(removed.begin(), removed.end(), x) == removed.end()) E.push_back(x);
    E.insert(E.end(), added.begin(), added.end());
    std::sort(E.begin(), E.end());
    E.erase(std::unique(E.begin(), E.end()), E.end());
    sols.insert(E);
  }

  // add `left` more edges killing every colouring in U[d]
  void dfs(int d, int left) {
    ++nodes;
    const std::vector<uint32_t>& u = U[d];
    if (u.empty()) { record(); return; }
    if (!left) return;
    const u64 all = (1ULL << v) - 1;
    static const long long C5[20] = {0,0,0,0,0,1,6,21,56,126,252,462,792,1287,2002,3003,4368,6188,8568,11628};
    long long best = -1; u64 bc = 0;
    for (uint32_t c : u) {
      int k = std::popcount(c);
      long long o = C5[k] + C5[v - k];
      if (best < 0 || o < best) { best = o; bc = c; }
    }
    auto tryedge = [&](u64 e) {
      if (forbidden(e)) return;
      ++cand;
      if (left == 1) {                     // must kill all of U[d]
        for (uint32_t c : u) if (!mono(e, c)) return;
        added.push_back(e); record(); added.pop_back();
        return;
      }
      std::vector<uint32_t>& nx = U[d + 1];
      nx.clear();
      for (uint32_t c : u) if (!mono(e, c)) nx.push_back(c);
      added.push_back(e); dfs(d + 1, left - 1); added.pop_back();
    };
    for_5(bc, tryedge);                    // e inside red class
    for_5(all & ~bc, tryedge);             // e inside blue class
  }

  // remove k edges, add a
  void run(int k, int a, int shard = 0, int nshards = 1) {
    int idx[8];
    for (int i = 0; i < k; ++i) idx[i] = i;
    long long n = 0;
    for (;;) {
      if (n % nshards == shard) {
        removed.clear();
        for (int i = 0; i < k; ++i) removed.push_back(base.e[idx[i]]);
        compute_U(U[0]);
        maxU = std::max<unsigned long long>(maxU, U[0].size());
        dfs(0, a);
      }
      ++n;
      int i = k - 1;
      while (i >= 0 && idx[i] == 51 - k + i) --i;
      if (i < 0) break;
      ++idx[i];
      for (int j = i + 1; j < k; ++j) idx[j] = idx[j - 1] + 1;
    }
    removed.clear();
  }
};

static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

static void report_solutions(const Search& s, int v) {
  for (auto& E : s.sols) {
    HG h; h.v = v; h.e = E;
    bool nc = !colourable(h), bn = brute_noncolourable(h);
    printf("SOLUTION m=%zu colourable()=%d brute_noncolourable()=%d\n", E.size(), !nc, bn);
    print_hg(stdout, h, "SOL");
    CHECK(nc && bn);
  }
}

static void main_run(int r, int v, int shard, int nshards) {
  double t = now();
  Search s(v);
  s.run(r + 1, r, shard, nshards);
  printf("r=%d v=%d shard %d/%d (remove %d add %d): candidates=%llu dfs_nodes=%llu max|U|=%llu solutions=%zu time=%.2fs\n",
         r, v, shard, nshards, r + 1, r, s.cand, s.nodes, s.maxU, s.sols.size(), now() - t);
  report_solutions(s, v);
  fflush(stdout);
}

static void self_checks(int v) {
  Search s(v);
  // (a) criticality: removing any single edge makes AH51 colourable
  for (u64 e : s.base.e) {
    s.removed = {e}; s.compute_U(s.U[0]); CHECK(!s.U[0].empty());
    HG h = s.base; h.e.erase(std::find(h.e.begin(), h.e.end(), e));
    u64 w = 0; CHECK(colourable(h, &w) && proper(h, w) && !brute_noncolourable(h));
    for (uint32_t c : s.U[0]) CHECK(proper(h, c));
  }
  printf("check (a) v=%d: all 51 single-edge removals colourable\n", v);
  // (c) remove k, re-add k (re-adding removed edges allowed) must rediscover AH51
  std::vector<u64> ah = s.base.e; std::sort(ah.begin(), ah.end());
  s.allow_readd = true;
  for (int k = 1; k <= 2; ++k) {
    std::set<std::vector<u64>> all;
    for (int i = 0; i < 51; ++i) for (int j = i + (k == 2); j < (k == 2 ? 51 : i + 1); ++j) {
      s.removed = {s.base.e[i]}; if (k == 2) s.removed.push_back(s.base.e[j]);
      s.sols.clear(); s.compute_U(s.U[0]); s.dfs(0, k);
      CHECK(s.sols.count(ah));
      all.insert(s.sols.begin(), s.sols.end());
    }
    printf("check (c) v=%d: remove %d/add %d rediscovers AH51 for every removal set; other non-colourable sets found: %zu\n",
           v, k, k, all.size() - 1);
    all.erase(ah);
    int shown = 0;
    for (auto& E : all) {
      HG h; h.v = v; h.e = E;
      CHECK(!colourable(h) && brute_noncolourable(h));
      if (shown++ < 2) print_hg(stdout, h, "OTHER");
    }
  }
  fflush(stdout);
}

int main(int argc, char** argv) {
  if (argc >= 4 && !strcmp(argv[1], "run")) {
    int r = atoi(argv[2]), v = atoi(argv[3]);
    int sh = argc > 5 ? atoi(argv[4]) : 0, ns = argc > 5 ? atoi(argv[5]) : 1;
    CHECK(r >= 0 && r <= 5 && v >= 17 && v <= 19 && ns >= 1 && sh >= 0 && sh < ns);
    main_run(r, v, sh, ns);
    return 0;
  }
  for (int v : {17, 18}) self_checks(v);
  for (int r = 0; r <= 2; ++r) for (int v : {17, 18}) main_run(r, v, 0, 1);
  return 0;
}
