// Erdős #901 phase B: exhaustive search for non-2-colourable n-uniform hypergraphs that are
// unions of orbits of a permutation group G, with at most E edges.
//
// Method: weighted set cover with lazy constraint generation (CEGAR).
//   * A pool P of 2-colourings is kept. An orbit "kills" a colouring if one of its edges is
//     monochromatic under it (orbit kill sets are G-invariant, so one representative suffices).
//   * A union U is non-2-colourable  <=>  U kills every colouring.
//   * Branch and bound: pick a pool colouring not yet killed, branch over the orbits that kill it
//     (forbidding earlier siblings, so every union is visited at most once). When every pool
//     colouring is killed, run the DPLL solver on U: either U is non-colourable (FOUND) or the
//     returned proper colouring joins the pool and the search continues at the same node.
//   * Adding constraints only strengthens pruning, so a completed run is an exhaustive proof that
//     no G-invariant union with <= E edges is non-2-colourable.
//
// Usage: orbsearch <configfile> <shard> <nshards> <seconds_per_config>
// Config line:  <n> <E> <groupspec>      e.g.  "5 50 cyc:13"  or  "5 50 semi:5:2+fix:7"
// Group spec factors: cyc:v  dih:v  aff:p:d (x->ax+b, a of order d mod prime p)  psl:p (PSL(2,p) on p+1)
//   semi:k:t (Z_k acting diagonally on t cycles of length k)  fix:f (f fixed points)
//   prod:a:b (Z_a x Z_b regular)  ;  "X+Y" = direct product on disjoint union.
#include "hb.hpp"
#include <chrono>
#include <fstream>
#include <sstream>
#include <unordered_map>
#include <random>
#include <numeric>

using Perm = std::vector<int>;
struct Group { int v = 0; std::vector<Perm> gens; std::string name; };

static long long modpow(long long b, long long e, long long m) { long long r = 1; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }

static bool factor(const std::string& s, Group& g) {
  std::vector<int> a; std::string kind;
  { std::stringstream ss(s); std::string tok; std::getline(ss, kind, ':'); if (kind != "G") while (std::getline(ss, tok, ':')) a.push_back(std::stoi(tok)); }
  g.gens.clear();
  if (kind == "cyc") { int v = a[0]; g.v = v; Perm p(v); for (int i = 0; i < v; ++i) p[i] = (i + 1) % v; g.gens.push_back(p); }
  else if (kind == "dih") { int v = a[0]; g.v = v; Perm p(v), q(v); for (int i = 0; i < v; ++i) { p[i] = (i + 1) % v; q[i] = (v - i) % v; } g.gens = {p, q}; }
  else if (kind == "aff") {
    int p = a[0], d = a[1]; g.v = p; Perm t(p); for (int i = 0; i < p; ++i) t[i] = (i + 1) % p; g.gens.push_back(t);
    if (d > 1) {  // element of order exactly d
      int w = -1;
      for (int x = 2; x < p && w < 0; ++x) { long long y = modpow(x, (p - 1) / d, p); bool ok = true; for (int k = 1; k < d; ++k) if (modpow(y, k, p) == 1) ok = false; if (ok && modpow(y, d, p) == 1) w = (int)y; }
      if (w < 0) return false;
      Perm m(p); for (int i = 0; i < p; ++i) m[i] = (int)((long long)w * i % p); g.gens.push_back(m);
    }
  }
  else if (kind == "psl") {  // points 0..p-1 and p = infinity
    int p = a[0]; g.v = p + 1; Perm t(p + 1), s(p + 1);
    for (int i = 0; i < p; ++i) t[i] = (i + 1) % p; t[p] = p;
    s[0] = p; s[p] = 0; for (int i = 1; i < p; ++i) s[i] = (int)((p - modpow(i, p - 2, p)) % p);  // x -> -1/x
    g.gens = {t, s};
  }
  else if (kind == "semi") { int k = a[0], t = a[1]; g.v = k * t; Perm p(g.v); for (int c = 0; c < t; ++c) for (int i = 0; i < k; ++i) p[c * k + i] = c * k + (i + 1) % k; g.gens.push_back(p); }
  else if (kind == "fix") { g.v = a[0]; }
  else if (kind == "G") {  // explicit generators  G:v:<perm>/<perm>/...  perm = comma-separated 0-based images
    std::string rest = s.substr(2); size_t c = rest.find(':'); g.v = std::stoi(rest.substr(0, c));
    std::stringstream ps(rest.substr(c + 1)); std::string pp;
    while (std::getline(ps, pp, '/')) { Perm q; std::stringstream qs(pp); std::string t; while (std::getline(qs, t, ',')) q.push_back(std::stoi(t)); if ((int)q.size() != g.v) return false; g.gens.push_back(q); }
  }
  else if (kind == "prod") { int x = a[0], y = a[1]; g.v = x * y; Perm p(g.v), q(g.v); for (int i = 0; i < x; ++i) for (int j = 0; j < y; ++j) { p[i * y + j] = ((i + 1) % x) * y + j; q[i * y + j] = i * y + (j + 1) % y; } g.gens = {p, q}; }
  else return false;
  return true;
}

static bool parse_group(const std::string& spec, Group& G) {
  G = Group(); G.name = spec;
  std::stringstream ss(spec); std::string part;
  std::vector<Group> fs;
  while (std::getline(ss, part, '+')) { Group f; if (!factor(part, f)) return false; fs.push_back(f); }
  for (auto& f : fs) G.v += f.v;
  int off = 0;
  for (auto& f : fs) {
    for (auto& p : f.gens) { Perm q(G.v); std::iota(q.begin(), q.end(), 0); for (int i = 0; i < f.v; ++i) q[off + i] = off + p[i]; G.gens.push_back(q); }
    off += f.v;
  }
  return G.v <= 64;
}

static u64 apply(const Perm& p, u64 m) { u64 r = 0; for (u64 y = m; y; y &= y - 1) r |= 1ULL << p[std::countr_zero(y)]; return r; }

struct Orbit { std::vector<u64> edges; };

static std::vector<Orbit> orbits(const Group& G, int n) {
  std::vector<u64> all;
  // enumerate n-subsets of [0,v) via Gosper's hack
  if (n > G.v) return {};
  u64 x = (1ULL << n) - 1, lim = (G.v == 64) ? 0 : (1ULL << G.v);
  while (x < lim || (G.v == 64 && x)) { all.push_back(x); u64 c = x & -x, r = x + c; if (r == 0) break; x = (((r ^ x) >> 2) / c) | r; }
  std::unordered_map<u64, int> idx; idx.reserve(all.size() * 2);
  for (int i = 0; i < (int)all.size(); ++i) idx[all[i]] = i;
  std::vector<char> seen(all.size(), 0);
  std::vector<Orbit> out;
  for (int i = 0; i < (int)all.size(); ++i) {
    if (seen[i]) continue;
    Orbit o; std::vector<u64> st = {all[i]}; seen[i] = 1;
    while (!st.empty()) { u64 m = st.back(); st.pop_back(); o.edges.push_back(m); for (auto& p : G.gens) { u64 q = apply(p, m); int j = idx[q]; if (!seen[j]) { seen[j] = 1; st.push_back(q); } } }
    out.push_back(std::move(o));
  }
  return out;
}

struct Search {
  int n, E, v; std::string gname; size_t total_orbits = 0;
  std::vector<Orbit> orb;
  std::vector<int> osz;
  std::vector<u64> pool;
  std::vector<std::vector<int>> killedBy;   // orbit -> pool indices it kills
  std::vector<std::vector<int>> killers;    // pool index -> orbits that kill it
  std::vector<int> cnt;                     // pool index -> # chosen orbits killing it
  std::vector<int> byHard;                  // pool indices sorted by #killers ascending
  std::vector<int> mark; int stamp = 0;
  std::vector<char> forb, chosen;
  std::vector<int> cur; int curE = 0;
  int best = 1 << 30; std::vector<int> bestU;
  long long nodes = 0, dpll_calls = 0;
  std::chrono::steady_clock::time_point t0; double tlimit; bool timeout = false;

  bool kills(int k, u64 c) const { for (u64 e : orb[k].edges) if (mono(e, c)) return true; return false; }

  void add_colouring(u64 c) {
    int id = (int)pool.size(); pool.push_back(c); killers.emplace_back(); int cc = 0;
    for (int k = 0; k < (int)orb.size(); ++k) if (kills(k, c)) { killedBy[k].push_back(id); killers[id].push_back(k); if (chosen[k]) ++cc; }
    cnt.push_back(cc);
    auto pos = std::lower_bound(byHard.begin(), byHard.end(), id, [&](int a, int b) { return killers[a].size() < killers[b].size(); });
    byHard.insert(pos, id);
  }
  // Hard colourings: greedily grow a set of orbits that a single colouring leaves un-killed.
  // Such colourings are killed by few orbits, giving tight covering rows.
  void harden(int count, std::mt19937_64& rng) {
    std::vector<int> ord(orb.size()); std::iota(ord.begin(), ord.end(), 0);
    double t_end = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() + tlimit * 0.25;
    for (int it = 0; it < count; ++it) {
      if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > t_end) break;
      std::shuffle(ord.begin(), ord.end(), rng);
      HG h; h.v = v; u64 c = 0; for (int j = 0; j < v; ++j) if (rng() & 1) c |= 1ULL << j;
      int tries = 0;
      for (int k : ord) {
        if (!kills(k, c)) { for (u64 e : orb[k].edges) h.e.push_back(e); continue; }
        if (tries >= 40) continue;
        ++tries;
        size_t old = h.e.size(); for (u64 e : orb[k].edges) h.e.push_back(e);
        Dpll d; if (d.solve(h, 20000)) c = d.sol; else h.e.resize(old);
      }
      add_colouring(c);
    }
  }
  void choose(int k) { chosen[k] = 1; cur.push_back(k); curE += osz[k]; for (int c : killedBy[k]) ++cnt[c]; }
  void unchoose(int k) { chosen[k] = 0; cur.pop_back(); curE -= osz[k]; for (int c : killedBy[k]) --cnt[c]; }

  HG build() const { HG h; h.v = v; for (int k : cur) for (u64 e : orb[k].edges) h.e.push_back(e); return h; }

  void dfs() {
    if (timeout) return;
    if ((++nodes & 1023) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > tlimit) { timeout = true; return; }
    int budget = std::min(E, best - 1) - curE;
    for (;;) {
      // pick the uncovered pool colouring with fewest eligible killers
      int pick = -1, pickN = 1 << 30, seen = 0;
      for (int c = 0; c < (int)pool.size() && seen < 48; ++c) {
        if (cnt[c]) continue;
        ++seen; int m = 0;
        for (int k : killers[c]) if (!forb[k] && !chosen[k] && osz[k] <= budget) ++m;
        if (m < pickN) { pickN = m; pick = c; if (m == 0) break; }
      }
      if (pick < 0) {  // every pool colouring is killed: test the union
        ++dpll_calls;
        HG h = build(); u64 w = 0;
        if (!colourable(h, &w)) {
          best = curE; bestU = cur;
          printf("FOUND m=%d v=%d group=%s\n", curE, v, gname.c_str());
          print_hg(stdout, h, "  HG"); fflush(stdout);
          return;
        }
        add_colouring(w);
        continue;  // new constraint at the same node
      }
      if (pickN == 0) return;
      // packing lower bound: uncovered colourings with pairwise-disjoint eligible killer sets
      if (pickN > 1) {
        ++stamp; int lbE = 0, looked = 0;
        for (int c : byHard) {
          if (cnt[c]) continue;
          if (++looked > 256) break;
          if ((int)killers[c].size() > 4000) break;
          bool clash = false; int mn = 1 << 30;
          for (int k : killers[c]) { if (forb[k] || chosen[k] || osz[k] > budget) continue; if (mark[k] == stamp) { clash = true; break; } mn = std::min(mn, osz[k]); }
          if (clash) continue;
          if (mn == (1 << 30)) return;  // cannot be covered
          for (int k : killers[c]) mark[k] = stamp;
          lbE += mn;
          if (lbE > budget) return;
        }
      }
      std::vector<int> br;
      for (int k : killers[pick]) if (!forb[k] && !chosen[k] && osz[k] <= budget) br.push_back(k);
      std::sort(br.begin(), br.end(), [&](int a, int b) { return (double)killedBy[a].size() / osz[a] > (double)killedBy[b].size() / osz[b]; });
      std::vector<int> undo;
      for (int k : br) {
        if (osz[k] > std::min(E, best - 1) - curE) { forb[k] = 1; undo.push_back(k); continue; }
        choose(k); dfs(); unchoose(k);
        if (timeout) break;
        forb[k] = 1; undo.push_back(k);
      }
      for (int k : undo) forb[k] = 0;
      return;
    }
  }
};

int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage: orbsearch cfg shard nshards seconds\n"); return 2; }
  int shard = atoi(argv[2]), ns = atoi(argv[3]); double secs = atof(argv[4]); int hard = argc > 5 ? atoi(argv[5]) : 300;
  std::ifstream in(argv[1]); std::string line; int li = 0;
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == '#') continue;
    if (li++ % ns != shard) continue;
    std::stringstream ss(line); int n, E; std::string spec; ss >> n >> E >> spec;
    Group G; if (!parse_group(spec, G)) { printf("CONFIG %s: bad group\n", line.c_str()); continue; }
    Search S; S.n = n; S.E = E; S.v = G.v; S.gname = spec; S.tlimit = secs; S.t0 = std::chrono::steady_clock::now();
    { auto all = orbits(G, n); size_t tot = all.size();
      for (auto& o : all) if ((int)o.edges.size() <= E) S.orb.push_back(std::move(o));
      S.total_orbits = tot; }
    for (auto& o : S.orb) S.osz.push_back((int)o.edges.size());
    S.killedBy.resize(S.orb.size()); S.forb.assign(S.orb.size(), 0); S.chosen.assign(S.orb.size(), 0); S.mark.assign(S.orb.size(), 0);
    int small = 0; for (int s : S.osz) if (s <= E) ++small;
    printf("CONFIG n=%d E=%d group=%s v=%d orbits=%zu usable=%d\n", n, E, spec.c_str(), G.v, S.total_orbits, small); fflush(stdout);
    std::mt19937_64 rng(12345);
    for (int i = 0; i < 16; ++i) { u64 c = 0; for (int j = 0; j < G.v; ++j) if (rng() & 1) c |= 1ULL << j; S.add_colouring(c); }
    if (!S.orb.empty()) {
      // quick exit: if the union of ALL usable orbits is 2-colourable, nothing can work
      S.cur.clear(); for (int k = 0; k < (int)S.orb.size(); ++k) S.cur.push_back(k);
      HG all = S.build(); S.cur.clear();
      if (colourable(all)) { printf("RESULT EXHAUSTED n=%d E=%d group=%s v=%d best=-1 reason=all_usable_colourable usable=%zu\n", n, E, spec.c_str(), G.v, S.orb.size()); fflush(stdout); continue; }
      S.harden(hard, rng);
    }
    S.dfs();
    double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - S.t0).count();
    const char* st = S.timeout ? "TIMEOUT" : (S.best < (1 << 30) ? "FOUND_OPT" : "EXHAUSTED");
    printf("RESULT %s n=%d E=%d group=%s v=%d best=%d nodes=%lld dpll=%lld pool=%zu time=%.1fs\n",
           st, n, E, spec.c_str(), G.v, S.best < (1 << 30) ? S.best : -1, S.nodes, S.dpll_calls, S.pool.size(), t);
    if (S.best < (1 << 30)) {
      HG h; h.v = G.v; for (int k : S.bestU) for (u64 e : S.orb[k].edges) h.e.push_back(e);
      bool bf = G.v <= 34 ? brute_noncolourable(h) : !colourable(h);
      printf("VERIFY %s brute_or_dpll_noncolourable=%d\n", spec.c_str(), (int)bf);
      print_hg(stdout, h, "BEST");
    }
    fflush(stdout);
  }
  return 0;
}
