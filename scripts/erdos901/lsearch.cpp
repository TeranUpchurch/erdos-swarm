// Erdős #901 phase D: weighted local search for non-2-colourable n-uniform hypergraphs with E edges
// on v vertices (no symmetry assumed).
//
// Implicit-hitting-set local search: a pool P of 2-colourings with weights. A hypergraph kills c if
// some edge is monochromatic under c. Minimise the weight of un-killed pool colourings by swapping
// edges (add an n-set monochromatic under an un-killed colouring, remove the edge whose loss costs
// least). When every pool colouring is killed, run DPLL: a proper colouring joins the pool;
// otherwise the hypergraph is non-2-colourable -> verify, print, and try E-1.
// Weights of colourings that stay un-killed grow (clause weighting), to escape local minima.
//
// Usage: lsearch <n> <v> <E> <seed> <seconds> [init: rand|ah]
#include "hb.hpp"
#include <chrono>
#include <random>
#include <unordered_set>
#include <unordered_map>
#include <cstring>

int n, v, E; std::mt19937_64 rng;
std::vector<u64> pool; std::vector<double> wt; std::vector<int> cnt;  // cnt[c] = #edges mono under c
std::vector<u64> ed;  std::unordered_set<u64> edset;
u64 ALL;

static u64 rand_nset_in(u64 cls) {  // random n-subset of the class mask (needs popcount >= n)
  int k = std::popcount(cls); if (k < n) return 0;
  int idx[64], m = 0; for (u64 y = cls; y; y &= y - 1) idx[m++] = std::countr_zero(y);
  u64 r = 0;
  for (int i = 0; i < n; ++i) { int j = i + rng() % (m - i); std::swap(idx[i], idx[j]); r |= 1ULL << idx[i]; }
  return r;
}
static u64 rand_nset() { return rand_nset_in(ALL); }

static void add_col(u64 c) {
  pool.push_back(c); wt.push_back(1.0); int k = 0;
  for (u64 e : ed) if (mono(e, c)) ++k;
  cnt.push_back(k);
}
static void set_edge(int i, u64 e) {
  u64 old = ed[i]; edset.erase(old); ed[i] = e; edset.insert(e);
  for (size_t c = 0; c < pool.size(); ++c) { cnt[c] -= mono(old, pool[c]); cnt[c] += mono(e, pool[c]); }
}

int main(int argc, char** argv) {
  if (argc < 6) { fprintf(stderr, "usage: lsearch n v E seed seconds [rand|ah]\n"); return 2; }
  n = atoi(argv[1]); v = atoi(argv[2]); E = atoi(argv[3]); u64 seed = strtoull(argv[4], 0, 10); double secs = atof(argv[5]);
  std::string init = argc > 6 ? argv[6] : "rand";
  rng.seed(seed * 1000003ULL + v * 1009ULL + E);
  ALL = (v == 64) ? ~0ULL : ((1ULL << v) - 1);
  auto t0 = std::chrono::steady_clock::now();
  auto el = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };

  if (init == "ah" && n == 5 && v >= 17) {  // Abbott–Hanson 51 minus random edges (+ isolated extra vertices)
    HG ah = abbott_hanson(fano(), 5);
    std::shuffle(ah.e.begin(), ah.e.end(), rng);
    for (int i = 0; i < E && i < (int)ah.e.size(); ++i) { ed.push_back(ah.e[i]); edset.insert(ah.e[i]); }
  }
  while ((int)ed.size() < E) { u64 e = rand_nset(); if (edset.insert(e).second) ed.push_back(e); }
  for (int i = 0; i < 256; ++i) { u64 c = rng() & ALL; add_col(c); }

  long long steps = 0, dpll = 0; int bestU = 1 << 30;
  std::vector<int> tabu_until_rm(0);  // per edge slot
  std::unordered_map<u64, long long> tabu_add;
  tabu_until_rm.assign(E, 0);
  std::vector<double> crit(E);
  printf("START n=%d v=%d E=%d seed=%llu init=%s\n", n, v, E, (unsigned long long)seed, init.c_str()); fflush(stdout);
  double last_report = 0;
  while (el() < secs) {
    ++steps;
    // collect un-killed colourings
    std::vector<int> unk; double U = 0;
    for (size_t c = 0; c < pool.size(); ++c) if (cnt[c] == 0) { unk.push_back((int)c); U += wt[c]; }
    if ((int)unk.size() < bestU) bestU = (int)unk.size();
    if (unk.empty()) {
      HG h; h.v = v; h.e = ed; u64 w = 0; ++dpll;
      if (!colourable(h, &w)) {
        bool bf = v <= 32 ? brute_noncolourable(h) : true;
        printf("FOUND n=%d v=%d m=%d brute_verified=%d steps=%lld time=%.1fs\n", n, v, E, (int)(v <= 32 && bf), steps, el());
        print_hg(stdout, h, "HG"); fflush(stdout);
        if (!bf) { printf("ERROR brute force disagrees\n"); return 1; }
        // try one fewer edge: drop the edge with least critical weight
        int drop = 0; ed.erase(ed.begin() + drop); --E; edset.clear(); for (u64 e : ed) edset.insert(e);
        for (size_t c = 0; c < pool.size(); ++c) { int k = 0; for (u64 e : ed) k += mono(e, pool[c]); cnt[c] = k; }
        tabu_until_rm.assign(E, 0); crit.assign(E, 0);
        continue;
      }
      add_col(w);
      continue;
    }
    // clause weighting
    if (steps % 50 == 0) for (int c : unk) wt[c] += 1.0;
    // pick a target un-killed colouring
    int tc = unk[rng() % unk.size()]; u64 c = pool[tc];
    // candidate additions: n-sets monochromatic under c
    u64 bestAdd = 0; double bestGain = -1;
    for (int t = 0; t < 40; ++t) {
      u64 cls = (rng() & 1) ? (c & ALL) : (~c & ALL);
      if (std::popcount(cls) < n) cls = (cls == (c & ALL)) ? (~c & ALL) : (c & ALL);
      u64 e = rand_nset_in(cls);
      if (!e || edset.count(e)) continue;
      auto it = tabu_add.find(e); if (it != tabu_add.end() && it->second > steps) continue;
      double g = 0; for (int u : unk) if (mono(e, pool[u])) g += wt[u];
      if (g > bestGain) { bestGain = g; bestAdd = e; }
    }
    if (!bestAdd) continue;
    // removal cost: weight of colourings killed only by that edge (excluding those the new edge kills)
    std::fill(crit.begin(), crit.end(), 0.0);
    for (size_t q = 0; q < pool.size(); ++q) {
      if (cnt[q] != 1 || mono(bestAdd, pool[q])) continue;
      for (int i = 0; i < E; ++i) if (mono(ed[i], pool[q])) { crit[i] += wt[q]; break; }
    }
    int rm = -1; double rc = 1e300;
    for (int i = 0; i < E; ++i) { if (tabu_until_rm[i] > steps) continue; double x = crit[i] + 1e-9 * (rng() % 1000); if (x < rc) { rc = x; rm = i; } }
    if (rm < 0) rm = rng() % E;
    tabu_add[ed[rm]] = steps + 10 + rng() % 10;
    set_edge(rm, bestAdd); tabu_until_rm[rm] = steps + 3 + rng() % 4;
    if (pool.size() > 30000) {  // prune: drop low-weight killed colourings
      std::vector<u64> np; std::vector<double> nw; std::vector<int> nc;
      for (size_t q = 0; q < pool.size(); ++q) if (wt[q] > 1.5 || q % 2 == 0) { np.push_back(pool[q]); nw.push_back(wt[q]); nc.push_back(cnt[q]); }
      pool.swap(np); wt.swap(nw); cnt.swap(nc);
    }
    if (el() - last_report > 60) { last_report = el(); printf("PROGRESS t=%.0fs steps=%lld pool=%zu unkilled=%zu best_unkilled=%d dpll=%lld\n", el(), steps, pool.size(), unk.size(), bestU, dpll); fflush(stdout); }
  }
  printf("END n=%d v=%d E=%d steps=%lld pool=%zu dpll=%lld best_unkilled=%d\n", n, v, E, steps, pool.size(), dpll, bestU);
  return 0;
}
