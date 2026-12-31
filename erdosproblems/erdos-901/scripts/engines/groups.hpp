// Permutation groups from a compact spec language (shared by orbsearch / gsearch).
#pragma once
#include "hb.hpp"
#include <sstream>
#include <numeric>
#include <unordered_map>
using Perm = std::vector<int>;
struct Group { int v = 0; std::vector<Perm> gens; std::string name; };

static long long modpow(long long b, long long e, long long m) { long long r = 1; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }

static bool factor(const std::string& s, Group& g) {
  std::vector<int> a; std::string kind;
  { std::stringstream ss(s); std::string tok; std::getline(ss, kind, ':'); if (kind != "G" && kind != "ct") while (std::getline(ss, tok, ':')) a.push_back(std::stoi(tok)); }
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
  else if (kind == "ct") {  // one permutation with the given cycle type, e.g. ct:4.4.2.1.1
    std::string rest = s.substr(3); std::stringstream cs(rest); std::string t; std::vector<int> L;
    while (std::getline(cs, t, '.')) L.push_back(std::stoi(t));
    int tot = 0; for (int x : L) tot += x; g.v = tot; Perm p(tot); int off = 0;
    for (int x : L) { for (int i = 0; i < x; ++i) p[off + i] = off + (i + 1) % x; off += x; }
    g.gens.push_back(p);
  }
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


static std::vector<std::vector<u64>> nset_orbits(const Group& G, int n) {
  std::vector<u64> all;
  u64 x = (1ULL << n) - 1, lim = 1ULL << G.v;
  while (x < lim) { all.push_back(x); u64 c = x & -x, r = x + c; x = (((r ^ x) >> 2) / c) | r; }
  std::unordered_map<u64, int> idx; idx.reserve(all.size() * 2);
  for (int i = 0; i < (int)all.size(); ++i) idx[all[i]] = i;
  std::vector<char> seen(all.size(), 0); std::vector<std::vector<u64>> out;
  for (int i = 0; i < (int)all.size(); ++i) {
    if (seen[i]) continue;
    std::vector<u64> o, st = {all[i]}; seen[i] = 1;
    while (!st.empty()) { u64 m = st.back(); st.pop_back(); o.push_back(m); for (auto& p : G.gens) { u64 q = apply(p, m); int j = idx[q]; if (!seen[j]) { seen[j] = 1; st.push_back(q); } } }
    out.push_back(std::move(o));
  }
  return out;
}
