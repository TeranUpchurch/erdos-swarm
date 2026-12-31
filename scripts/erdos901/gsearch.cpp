// Erdős #901: symmetric exact-table local search. Like xsearch, but the hypergraph is a union of
// orbits of a permutation group G (e.g. a single involution, order-3/4/6 element), and moves add or
// remove whole orbits. Exact tables over all 2^(v-1) colourings: cnt[c] = #edges mono under c.
// Non-2-colourable <=> no colouring has cnt == 0. Any hit is re-verified by DPLL + brute force.
//
// Usage: gsearch <n> <Emax> <groupspec> <seed> <seconds>
#include "groups.hpp"
#include <chrono>
#include <random>

static int n, v, Emax; static std::mt19937_64 rng; static u64 M, ALL;
static std::vector<std::vector<u64>> orb; static std::unordered_map<u64, int> orbOf;
static std::vector<uint8_t> cnt; static std::vector<uint16_t> xr; static std::vector<uint32_t> wt;
static std::vector<uint32_t> unc, upos; static const uint32_t NONE = 0xffffffffu;
static std::vector<char> inS; static std::vector<int> chosen; static int total = 0;
static std::vector<double> crit;  // per orbit: weight of colourings killed by exactly one edge, of this orbit

template <class F> static inline void for_mono(u64 e, F f) {
  u64 free_ = M & ~e;
  if (!(e >> (v - 1) & 1)) { u64 s = 0; do { f(e | s); s = (s - free_) & free_; } while (s); }
  { u64 s = 0; do { f(s); s = (s - free_) & free_; } while (s); }
}
static inline void unc_add(uint32_t c) { upos[c] = (uint32_t)unc.size(); unc.push_back(c); }
static inline void unc_del(uint32_t c) { uint32_t p = upos[c], last = unc.back(); unc[p] = last; upos[last] = p; unc.pop_back(); upos[c] = NONE; }

static void toggle_orbit(int o, int sign) {
  uint16_t id = (uint16_t)(o + 1);
  for (u64 e : orb[o]) for_mono(e, [&](u64 c) {
    uint8_t b = cnt[c];
    if (b == 1 && xr[c]) crit[xr[c] - 1] -= wt[c];
    if (sign > 0) { if (b == 0) unc_del((uint32_t)c); cnt[c] = b + 1; }
    else { cnt[c] = b - 1; if (b == 1) unc_add((uint32_t)c); }
    xr[c] ^= id;
    if (cnt[c] == 1 && xr[c]) crit[xr[c] - 1] += wt[c];
  });
  if (sign > 0) { inS[o] = 1; chosen.push_back(o); total += (int)orb[o].size(); }
  else { inS[o] = 0; chosen.erase(std::find(chosen.begin(), chosen.end(), o)); total -= (int)orb[o].size(); }
}

static u64 rand_nset_in(u64 cls) {
  int idx[64], m = 0; for (u64 y = cls; y; y &= y - 1) idx[m++] = std::countr_zero(y);
  if (m < n) return 0; u64 r = 0;
  for (int i = 0; i < n; ++i) { int j = i + rng() % (m - i); std::swap(idx[i], idx[j]); r |= 1ULL << idx[i]; }
  return r;
}

int main(int argc, char** argv) {
  if (argc < 6) { fprintf(stderr, "usage: gsearch n Emax groupspec seed seconds\n"); return 2; }
  n = atoi(argv[1]); Emax = atoi(argv[2]); std::string spec = argv[3]; u64 seed = strtoull(argv[4], 0, 10); double secs = atof(argv[5]);
  Group G; if (!parse_group(spec, G)) { fprintf(stderr, "bad group\n"); return 2; }
  v = G.v; if (v > 26 || v < 2 * n - 1 || Emax > 250) { printf("SKIP group=%s v=%d\n", spec.c_str(), v); return 0; }
  rng.seed(seed * 7919ULL + v * 131ULL + Emax);
  for (auto& o : nset_orbits(G, n)) if ((int)o.size() <= Emax) orb.push_back(o);
  if (orb.size() >= 65535) { printf("SKIP too many orbits\n"); return 0; }
  for (int i = 0; i < (int)orb.size(); ++i) for (u64 e : orb[i]) orbOf[e] = i;
  M = (1ULL << (v - 1)) - 1; ALL = (1ULL << v) - 1;
  size_t NC = 1ULL << (v - 1);
  cnt.assign(NC, 0); xr.assign(NC, 0); wt.assign(NC, 1); upos.assign(NC, NONE); unc.reserve(NC);
  for (uint32_t c = 0; c < NC; ++c) unc_add(c);
  crit.assign(orb.size(), 0.0); inS.assign(orb.size(), 0);
  auto t0 = std::chrono::steady_clock::now();
  auto el = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); };
  // random start up to Emax edges
  for (int t = 0; t < 100000 && total < Emax; ++t) { int o = rng() % orb.size(); if (!inS[o] && total + (int)orb[o].size() <= Emax) toggle_orbit(o, +1); }
  printf("START group=%s v=%d orbits=%zu Emax=%d seed=%llu total=%d uncovered=%zu\n", spec.c_str(), v, orb.size(), Emax, (unsigned long long)seed, total, unc.size()); fflush(stdout);
  std::vector<long long> tabu(orb.size(), 0);
  long long steps = 0; size_t best = unc.size(); double last = 0;
  while (el() < secs) {
    ++steps;
    if (unc.empty()) {
      HG h; h.v = v; for (int o : chosen) for (u64 e : orb[o]) h.e.push_back(e);
      bool ok = !colourable(h) && brute_noncolourable(h);
      printf("FOUND n=%d group=%s v=%d m=%d verified=%d steps=%lld time=%.1fs\n", n, spec.c_str(), v, total, (int)ok, steps, el());
      print_hg(stdout, h, "HG"); fflush(stdout);
      if (!ok) { printf("ERROR verification failed\n"); return 1; }
      Emax = total - 1;
      while (total > Emax) {  // drop least critical orbit
        int rm = -1; double rc = 1e300;
        for (int o : chosen) { double x = crit[o] / orb[o].size(); if (x < rc) { rc = x; rm = o; } }
        toggle_orbit(rm, -1);
      }
      best = unc.size();
      continue;
    }
    uint32_t tc = unc[rng() % unc.size()]; wt[tc] += 1;
    u64 c = tc, red = c & ALL, blue = ~c & ALL;
    int bestO = -1; double bg = -1;
    for (int t = 0; t < 10; ++t) {
      u64 cls = (rng() & 1) ? red : blue;
      if (std::popcount(cls) < n) cls = (cls == red) ? blue : red;
      u64 e = rand_nset_in(cls); if (!e) continue;
      auto it = orbOf.find(e); if (it == orbOf.end()) continue;
      int o = it->second; if (inS[o] || tabu[o] > steps) continue;
      double g = 0; for (u64 f : orb[o]) for_mono(f, [&](u64 q) { if (cnt[q] == 0) g += wt[q]; });
      g /= orb[o].size();
      if (g > bg) { bg = g; bestO = o; }
    }
    if (bestO < 0) continue;
    toggle_orbit(bestO, +1); tabu[bestO] = steps + 2;
    while (total > Emax) {
      int rm = -1; double rc = 1e300;
      for (int o : chosen) { if (o == bestO || tabu[o] > steps) continue; double x = crit[o] / orb[o].size() + (rng() % 1000) * 1e-6; if (x < rc) { rc = x; rm = o; } }
      if (rm < 0) { for (int o : chosen) if (o != bestO) { rm = o; break; } }
      if (rm < 0) break;
      toggle_orbit(rm, -1); tabu[rm] = steps + 6 + rng() % 6;
    }
    if (unc.size() < best) best = unc.size();
    if (el() - last > 60) { last = el(); printf("PROGRESS t=%.0fs Emax=%d total=%d steps=%lld uncovered=%zu best=%zu\n", el(), Emax, total, steps, unc.size(), best); fflush(stdout); }
  }
  printf("END group=%s v=%d Emax=%d steps=%lld uncovered=%zu best=%zu\n", spec.c_str(), v, Emax, steps, unc.size(), best);
  return 0;
}
