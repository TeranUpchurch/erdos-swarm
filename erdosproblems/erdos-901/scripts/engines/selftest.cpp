// Self-tests for the Property B toolkit. Exit code != 0 on any failure.
#include "hb.hpp"
#include <random>

static int fails = 0;
#define CHECK(c, msg) do { if (!(c)) { printf("FAIL: %s\n", msg); ++fails; } else printf("ok:   %s\n", msg); } while (0)

static bool critical(const HG& h) {  // non-colourable, and removing any edge makes it colourable
  if (colourable(h)) return false;
  for (size_t i = 0; i < h.e.size(); ++i) {
    HG g = h; g.e.erase(g.e.begin() + i);
    if (!colourable(g)) return false;
  }
  return true;
}

int main() {
  HG f = fano();
  CHECK(!colourable(f) && brute_noncolourable(f), "Fano plane (m(3)=7) is non-2-colourable");
  CHECK(critical(f), "Fano plane is edge-critical");

  HG k1; k1.v = 1; k1.e = {1};  // m(1)=1 core
  HG ah3 = abbott_hanson(k1, 3);
  CHECK(ah3.e.size() == 7 && !colourable(ah3) && brute_noncolourable(ah3), "Abbott-Hanson(3) from K1: 7 edges, non-colourable");

  HG ah5 = abbott_hanson(f, 5);
  bool distinct = true;
  { auto s = ah5.e; std::sort(s.begin(), s.end()); distinct = std::adjacent_find(s.begin(), s.end()) == s.end(); }
  bool unif = std::all_of(ah5.e.begin(), ah5.e.end(), [](u64 x) { return std::popcount(x) == 5; });
  CHECK(ah5.v == 17 && ah5.e.size() == 51 && distinct && unif, "Abbott-Hanson(5): 17 vertices, 51 distinct 5-edges");
  CHECK(!colourable(ah5), "Abbott-Hanson(5) non-colourable (DPLL)");
  CHECK(brute_noncolourable(ah5), "Abbott-Hanson(5) non-colourable (brute force 2^16)");
  print_hg(stdout, ah5, "AH51");

  HG ah7 = abbott_hanson(ah5, 7);
  CHECK(ah7.e.size() == 64 + 7 * 51 && !colourable(ah7), "Abbott-Hanson(7): 421 edges, non-colourable (DPLL)");

  HG k95 = complete(9, 5);
  CHECK(k95.e.size() == 126 && !colourable(k95) && brute_noncolourable(k95), "K_9^(5) non-colourable");
  CHECK(critical(k95), "K_9^(5) is edge-critical");
  HG k84 = complete(8, 5);
  CHECK(colourable(k84), "K_8^(5) colourable (4+4 split)");

  // random cross-check DPLL vs brute force near the threshold
  std::mt19937_64 rng(901);
  int agree = 0, nonc = 0, N = 3000;
  for (int t = 0; t < N; ++t) {
    HG h; int r = 3 + t % 2; h.v = (r == 3 ? 7 : 9) + rng() % 6;
    int m = (r == 3 ? 7 : 20) + rng() % (r == 3 ? 30 : 60);
    for (int i = 0; i < m; ++i) {
      u64 x = 0; while (std::popcount(x) < r) x |= 1ULL << (rng() % h.v);
      h.e.push_back(x);
    }
    u64 w = 0;
    bool c1 = colourable(h, &w);
    bool c2 = !brute_noncolourable(h);
    if (c1 == c2 && (!c1 || proper(h, w))) ++agree;
    if (!c1) ++nonc;
  }
  printf("random: %d/%d agree (%d non-colourable)\n", agree, N, nonc);
  CHECK(agree == N && nonc > 0, "DPLL agrees with brute force on random instances");

  printf(fails ? "SELFTEST FAILED (%d)\n" : "SELFTEST PASSED\n", fails);
  return fails ? 1 : 0;
}
