// Erdős #901 phase D (exact-table local search).
// Keeps, for EVERY 2-colouring c of v vertices (vertex v-1 fixed blue => 2^(v-1) colourings),
//   cnt[c] = number of edges monochromatic under c,  xr[c] = XOR of (edge index + 1) over those edges.
// Uncovered colourings (cnt == 0) are exactly the proper 2-colourings. The hypergraph is
// non-2-colourable iff there are none, so no SAT solver is needed in the loop.
// One edge touches only 2^(v-n) colourings (it is red-mono or blue-mono), so a swap is cheap.
// Moves: pick an uncovered colouring (weighted), add the best of K candidate n-sets monochromatic
// under it, and remove the edge whose removal uncovers the least weight (crit, kept incrementally via xr).
// On success: verify (DPLL + brute force), print, drop one edge, continue (descent in E).
//
// Usage: xsearch <n> <v> <E> <seed> <seconds> [init: rand|ah|ahp]  (v <= 24)
#include "hb.hpp"
#include <chrono>
#include <random>
#include <unordered_set>
#include <unordered_map>

static int n, v, E; static std::mt19937_64 rng;
static u64 M;                                // free colouring bits: vertices 0..v-2
static std::vector<uint8_t> cnt; static std::vector<uint8_t> xr; static std::vector<uint32_t> wt;
static std::vector<u64> ed; static std::unordered_set<u64> edset;
static std::vector<double> crit;              // crit[i] = sum wt over colourings killed only by edge i
static std::vector<uint32_t> unc, upos;       // uncovered colourings set
static const uint32_t NONE = 0xffffffffu;
static double BIAS = -1; static int deg[64];

template <class F> static inline void for_mono(u64 e, F f) {
  // colourings c (subsets of M, bit = red) under which e is monochromatic
  u64 free_ = M & ~e;
  if (!(e >> (v - 1) & 1)) { u64 base = e; u64 s = 0; do { f(base | s); s = (s - free_) & free_; } while (s); }  // all red
  { u64 s = 0; do { f(s); s = (s - free_) & free_; } while (s); }                                                    // all blue
}
static inline void unc_add(uint32_t c) { upos[c] = (uint32_t)unc.size(); unc.push_back(c); }
static inline void unc_del(uint32_t c) { uint32_t p = upos[c], last = unc.back(); unc[p] = last; upos[last] = p; unc.pop_back(); upos[c] = NONE; }

static void toggle(int i, u64 e, int sign) {  // add (+1) or remove (-1) edge e at slot i
  uint8_t id = (uint8_t)(i + 1);
  for (u64 y = e; y; y &= y - 1) deg[std::countr_zero(y)] += sign;
  for_mono(e, [&](u64 c) {
    uint8_t before = cnt[c], bx = xr[c];
    if (before == 1) crit[bx - 1] -= wt[c];
    if (sign > 0) { if (before == 0) unc_del((uint32_t)c); cnt[c] = before + 1; }
    else { cnt[c] = before - 1; if (before == 1) unc_add((uint32_t)c); }
    xr[c] = bx ^ id;
    if (cnt[c] == 1) crit[xr[c] - 1] += wt[c];
  });
}

static u64 rand_nset_in(u64 cls) {
  if (BIAS >= 0) {  // sample without replacement with weight deg+BIAS
    int idx[64], m = 0; double w[64], W = 0;
    for (u64 y = cls; y; y &= y - 1) { int i = std::countr_zero(y); idx[m] = i; w[m] = deg[i] + BIAS; W += w[m]; ++m; }
    if (m < n) return 0; u64 r = 0;
    for (int k = 0; k < n; ++k) {
      double x = std::uniform_real_distribution<double>(0, W)(rng); int j = 0;
      while (j < m - 1 && x >= w[j]) { x -= w[j]; ++j; }
      r |= 1ULL << idx[j]; W -= w[j]; w[j] = w[m - 1]; idx[j] = idx[m - 1]; --m;
    }
    return r;
  }
  int idx[64], m = 0; for (u64 y = cls; y; y &= y - 1) idx[m++] = std::countr_zero(y);
  if (m < n) return 0; u64 r = 0;
  for (int i = 0; i < n; ++i) { int j = i + rng() % (m - i); std::swap(idx[i], idx[j]); r |= 1ULL << idx[i]; }
  return r;
}

int main(int argc, char** argv) {
  if (argc < 6) { fprintf(stderr, "usage: xsearch n v E seed seconds [rand|ah]\n"); return 2; }
  n = atoi(argv[1]); v = atoi(argv[2]); E = atoi(argv[3]); u64 seed = strtoull(argv[4], 0, 10); double secs = atof(argv[5]);
  std::string init = argc > 6 ? argv[6] : "rand";
  if (v > 26 || E > 254) { fprintf(stderr, "v<=26, E<=254\n"); return 2; }
  rng.seed(seed * 7919ULL + v * 131ULL + E);
  M = (1ULL << (v - 1)) - 1;
  size_t NC = 1ULL << (v - 1);
  cnt.assign(NC, 0); xr.assign(NC, 0); wt.assign(NC, 1); upos.assign(NC, NONE); unc.reserve(NC);
  for (uint32_t c = 0; c < NC; ++c) unc_add(c);
  crit.assign(256, 0.0);
  auto t0 = std::chrono::steady_clock::now();
  auto el = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  u64 ALL = (1ULL << v) - 1;

  std::vector<u64> start;
  if ((init == "ah" || init == "ahp") && n == 5 && v >= 17) {
    HG ah = abbott_hanson(fano(), 5);
    if (init == "ahp") {  // random relabelling of the 17 AH vertices into [0,v)
      std::vector<int> p(v); for (int i = 0; i < v; ++i) p[i] = i; std::shuffle(p.begin(), p.end(), rng);
      for (auto& e : ah.e) { u64 r = 0; for (u64 y = e; y; y &= y - 1) r |= 1ULL << p[std::countr_zero(y)]; e = r; }
    }
    std::shuffle(ah.e.begin(), ah.e.end(), rng);
    for (int i = 0; i < E && i < (int)ah.e.size(); ++i) start.push_back(ah.e[i]);
  }
  for (u64 e : start) if (edset.insert(e).second) ed.push_back(e);
  while ((int)ed.size() < E) { u64 e = rand_nset_in(ALL); if (edset.insert(e).second) ed.push_back(e); }
  for (int i = 0; i < E; ++i) toggle(i, ed[i], +1);

  printf("START n=%d v=%d E=%d seed=%llu init=%s uncovered=%zu\n", n, v, E, (unsigned long long)seed, init.c_str(), unc.size()); fflush(stdout);
  std::unordered_map<u64, long long> tabu_add; std::vector<long long> tabu_rm(256, 0);
  long long steps = 0; size_t best = unc.size(); double last = 0;
  if (getenv("XS_BIAS")) BIAS = atof(getenv("XS_BIAS"));
  int K = getenv("XS_K") ? atoi(getenv("XS_K")) : 12;
  int BUMP = getenv("XS_BUMP") ? atoi(getenv("XS_BUMP")) : 0;      // every BUMP steps, +1 weight to all uncovered (0 = off)
  int SPLIT = getenv("XS_SPLIT") ? atoi(getenv("XS_SPLIT")) : 0;   // 1 = prefer the larger colour class for candidates
  while (el() < secs) {
    ++steps;
    if (unc.empty()) {
      HG h; h.v = v; h.e = ed;
      bool ok = !colourable(h) && brute_noncolourable(h);
      printf("FOUND n=%d v=%d m=%d verified=%d steps=%lld time=%.1fs\n", n, v, E, (int)ok, steps, el());
      print_hg(stdout, h, "HG"); fflush(stdout);
      if (!ok) { printf("ERROR verification failed\n"); return 1; }
      // drop the edge with least crit (move the last edge into its slot)
      int rm = 0; for (int i = 1; i < E; ++i) if (crit[i] < crit[rm]) rm = i;
      toggle(rm, ed[rm], -1); edset.erase(ed[rm]);
      int last_i = E - 1;
      if (rm != last_i) { toggle(last_i, ed[last_i], -1); ed[rm] = ed[last_i]; toggle(rm, ed[rm], +1); }
      ed.pop_back(); --E; best = unc.size();
      continue;
    }
    // target: random uncovered colouring, bump its weight
    if (BUMP && steps % BUMP == 0 && unc.size() < 20000) for (uint32_t q : unc) wt[q] += 1;
    uint32_t tc = unc[rng() % unc.size()];
    wt[tc] += 1;
    u64 c = tc;                       // bit = red, vertex v-1 blue
    u64 red = c & ALL, blue = ~c & ALL;
    u64 bestAdd = 0; double bestGain = -1;
    for (int t = 0; t < K; ++t) {
      u64 cls = (rng() & 1) ? red : blue;
      if (SPLIT && std::popcount(red) != std::popcount(blue)) cls = (std::popcount(red) > std::popcount(blue)) ? red : blue;
      if (std::popcount(cls) < n) cls = (cls == red) ? blue : red;
      u64 e = rand_nset_in(cls);
      if (!e || edset.count(e)) continue;
      auto it = tabu_add.find(e); if (it != tabu_add.end() && it->second > steps) continue;
      double g = 0; for_mono(e, [&](u64 q) { if (cnt[q] == 0) g += wt[q]; });
      if (g > bestGain) { bestGain = g; bestAdd = e; }
    }
    if (!bestAdd) continue;
    int rm = -1; double rc = 1e300;
    for (int i = 0; i < E; ++i) { if (tabu_rm[i] > steps) continue; double x = crit[i] + (rng() % 1000) * 1e-6; if (x < rc) { rc = x; rm = i; } }
    if (rm < 0) rm = rng() % E;
    tabu_add[ed[rm]] = steps + 8 + rng() % 8;
    toggle(rm, ed[rm], -1); edset.erase(ed[rm]);
    ed[rm] = bestAdd; edset.insert(bestAdd); toggle(rm, bestAdd, +1);
    tabu_rm[rm] = steps + 2 + rng() % 3;
    if (unc.size() < best) best = unc.size();
    if (tabu_add.size() > 200000) tabu_add.clear();
    if (el() - last > 60) { last = el(); printf("PROGRESS t=%.0fs E=%d steps=%lld uncovered=%zu best=%zu\n", el(), E, steps, unc.size(), best); fflush(stdout); }
  }
  printf("END n=%d v=%d E=%d steps=%lld uncovered=%zu best=%zu\n", n, v, E, steps, unc.size(), best);
  return 0;
}
