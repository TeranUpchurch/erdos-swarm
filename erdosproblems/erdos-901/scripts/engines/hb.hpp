// Erdős #901 / Property B: core hypergraph tools (v <= 64 vertices, edges as uint64 masks).
#pragma once
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <bit>
#include <string>

using u64 = uint64_t;

struct HG {
  int v = 0;
  std::vector<u64> e;
};

static inline bool mono(u64 e, u64 red) { u64 x = e & red; return x == e || x == 0; }

// Is `red` (bit set = red, rest of [0,v) blue) a proper 2-colouring?
static inline bool proper(const HG& h, u64 red) {
  for (u64 x : h.e) if (mono(x, red)) return false;
  return true;
}

// ---------------- DPLL 2-colourability solver ----------------
struct Dpll {
  const HG* h;
  u64 all;
  long long nodes = 0;
  long long node_limit = -1;  // -1 = unlimited
  bool aborted = false;
  // returns true if a proper colouring was found (stored in sol)
  u64 sol = 0;

  // unit propagation; returns false on conflict
  bool propagate(u64& R, u64& B) const {
    bool changed = true;
    while (changed) {
      changed = false;
      for (u64 x : h->e) {
        u64 r = x & R, b = x & B;
        if (r == x || b == x) return false;
        u64 un = x & ~(R | B);
        if (un && !(un & (un - 1))) {   // exactly one unassigned
          if (b == 0) { B |= un; changed = true; }        // rest red -> last must be blue
          else if (r == 0) { R |= un; changed = true; }   // rest blue -> last must be red
        }
      }
    }
    return true;
  }
  bool rec(u64 R, u64 B) {
    if (aborted) return false;
    if (node_limit >= 0 && ++nodes > node_limit) { aborted = true; return false; }
    if (!propagate(R, B)) return false;
    u64 un = all & ~(R | B);
    // pick branching vertex: max occurrences in edges not yet bichromatic
    int score[64] = {0};
    bool any_active = false;
    for (u64 x : h->e) {
      if ((x & R) && (x & B)) continue;
      any_active = true;
      u64 y = x & un;
      while (y) { score[std::countr_zero(y)]++; y &= y - 1; }
    }
    if (!any_active || !un) { sol = R | 0; return true; }  // every edge bichromatic (unassigned -> blue is fine)
    int best = -1, bs = -1;
    for (u64 y = un; y; y &= y - 1) { int i = std::countr_zero(y); if (score[i] > bs) { bs = score[i]; best = i; } }
    u64 bit = 1ULL << best;
    if (rec(R | bit, B)) return true;
    return rec(R, B | bit);
  }
  // true = colourable
  bool solve(const HG& g, long long limit = -1) {
    h = &g; all = (g.v == 64) ? ~0ULL : ((1ULL << g.v) - 1);
    nodes = 0; node_limit = limit; aborted = false;
    if (g.v == 0) { sol = 0; return g.e.empty(); }
    return rec(1ULL, 0);  // vertex 0 red by symmetry
  }
};

static inline bool colourable(const HG& h, u64* witness = nullptr) {
  Dpll d; bool r = d.solve(h);
  if (r && witness) *witness = d.sol;
  return r;
}

// ---------------- independent brute-force verifier ----------------
// Checks all 2^(v-1) colourings (vertex v-1 fixed blue). Returns true iff NON-colourable.
static inline bool brute_noncolourable(const HG& h, u64* witness = nullptr) {
  if (h.v > 40) { fprintf(stderr, "brute: v too large\n"); return false; }
  const u64 lim = 1ULL << (h.v - 1);
  for (u64 c = 0; c < lim; ++c) {
    bool ok = true;
    for (u64 x : h.e) { u64 y = x & c; if (y == x || y == 0) { ok = false; break; } }
    if (ok) { if (witness) *witness = c; return false; }
  }
  return true;
}

// ---------------- constructions ----------------
static inline u64 setmask(std::initializer_list<int> s) { u64 m = 0; for (int i : s) m |= 1ULL << i; return m; }

static inline HG fano() {
  HG h; h.v = 7;
  int L[7][3] = {{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,0},{5,6,1},{6,0,2}};
  for (auto& l : L) h.e.push_back(setmask({l[0], l[1], l[2]}));
  return h;
}

// Abbott–Hanson: from an (n-2)-uniform non-2-colourable core, n odd, build n-uniform with
// 2^(n-1) + n*|core| edges on |V_core| + 2n vertices.
static inline HG abbott_hanson(const HG& core, int n) {
  HG h; int c = core.v; h.v = c + 2 * n;
  auto a = [&](int j) { return 1ULL << (c + j); };      // j = 0..n-1
  auto b = [&](int j) { return 1ULL << (c + n + j); };
  for (u64 x : core.e) for (int j = 0; j < n; ++j) h.e.push_back(x | a(j) | b(j));
  for (u64 K = 0; K < (1ULL << n); ++K) {
    int k = std::popcount(K);
    if (2 * k > n - 1) continue;
    u64 m = 0;
    for (int j = 0; j < n; ++j) {
      bool in = (K >> j) & 1;
      if (k % 2 == 1) m |= in ? a(j) : b(j);
      else            m |= in ? b(j) : a(j);
    }
    h.e.push_back(m);
  }
  return h;
}

static inline HG complete(int v, int n) {
  HG h; h.v = v;
  for (u64 m = 0; m < (1ULL << v); ++m) if (std::popcount(m) == n) h.e.push_back(m);
  return h;
}

static inline void print_hg(FILE* f, const HG& h, const char* tag) {
  fprintf(f, "%s v=%d m=%zu edges:", tag, h.v, h.e.size());
  for (u64 x : h.e) {
    fprintf(f, " {");
    bool first = true;
    for (u64 y = x; y; y &= y - 1) { fprintf(f, first ? "%d" : ",%d", std::countr_zero(y)); first = false; }
    fprintf(f, "}");
  }
  fprintf(f, "\n");
}
