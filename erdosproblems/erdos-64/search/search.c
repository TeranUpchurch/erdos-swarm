// Erdos 64 counterexample search: cubic graphs (Z_m voltage lifts of small cubic
// base multigraphs) with no cycle of length 2^k (k >= 2).
// Usage:
//   search igraph M_LO M_HI SHARD NSHARDS
//   search random SEED COUNT BMAX MMIN MMAX
//   search circ M_LO M_HI
// Prints one line per graph surviving the C4/C8/C16 filter, with the status of
// longer power-of-two lengths (1 = present, 0 = absent (exhaustive), ? = budget hit).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXV 4096
static int n, adj[MAXV][3], deg[MAXV];
static int nb, mm; // base size, modulus: vertex id = b*mm + level
static int dist_[MAXV], vis[MAXV], allowed[MAXV];
static long long budget, used;
static int target_len, startv;

static uint64_t rs = 88172645463325252ULL;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static int add_edge(int a, int b) {
  if (a == b) return 0;
  for (int i = 0; i < deg[a]; i++) if (adj[a][i] == b) return 0;
  if (deg[a] >= 3 || deg[b] >= 3) return 0;
  adj[a][deg[a]++] = b; adj[b][deg[b]++] = a; return 1;
}

static int connected(void) {
  static int q[MAXV]; memset(vis, 0, sizeof(int) * n);
  int h = 0, t = 0; q[t++] = 0; vis[0] = 1;
  while (h < t) { int u = q[h++]; for (int i = 0; i < 3; i++) { int w = adj[u][i]; if (!vis[w]) { vis[w] = 1; q[t++] = w; } } }
  return t == n;
}

static int bipartite(void) {
  static int col[MAXV], q[MAXV]; for (int i = 0; i < n; i++) col[i] = -1;
  int h = 0, t = 0; q[t++] = 0; col[0] = 0;
  while (h < t) { int u = q[h++]; for (int i = 0; i < 3; i++) { int w = adj[u][i];
    if (col[w] < 0) { col[w] = col[u] ^ 1; q[t++] = w; } else if (col[w] == col[u]) return 0; } }
  return 1;
}

// DFS: at vertex u, having used `len` edges; need to close at startv with exactly target_len edges.
static int dfs(int u, int len) {
  if (++used > budget) return -1;
  int rem = target_len - len;
  for (int i = 0; i < 3; i++) {
    int w = adj[u][i];
    if (w == startv) { if (rem == 1 && len >= 2) return 1; continue; }
    if (!allowed[w] || vis[w]) continue;
    if (dist_[w] > rem - 1) continue;
    vis[w] = 1; int r = dfs(w, len + 1); vis[w] = 0;
    if (r) return r;
  }
  return 0;
}

static void bfs_allowed(int s) {
  static int q[MAXV]; for (int i = 0; i < n; i++) dist_[i] = 1 << 28;
  int h = 0, t = 0; q[t++] = s; dist_[s] = 0;
  while (h < t) { int u = q[h++]; for (int i = 0; i < 3; i++) { int w = adj[u][i];
    if ((allowed[w] || w == s) && dist_[w] > dist_[u] + 1) { dist_[w] = dist_[u] + 1; q[t++] = w; } } }
}

// returns 1 present, 0 absent, -1 unknown
static int has_cycle(int L, long long bud) {
  budget = bud; used = 0; target_len = L;
  int unknown = 0;
  for (int b = 0; b < nb; b++) {
    int s = b * mm;
    for (int v = 0; v < n; v++) allowed[v] = (v / mm) >= b;
    allowed[s] = 0;
    bfs_allowed(s);
    memset(vis, 0, sizeof(int) * n);
    startv = s; vis[s] = 1;
    int r = dfs(s, 0);
    if (r == 1) return 1;
    if (r == -1) { unknown = 1; used = 0; }
  }
  return unknown ? -1 : 0;
}

// base multigraph darts: edges (u,v,volt); loops have u==v.
static int be_u[64], be_v[64], be_a[64], nbe;

static int build_lift(void) {
  n = nb * mm; if (n > MAXV) return 0;
  memset(deg, 0, sizeof(int) * n);
  for (int e = 0; e < nbe; e++) {
    int u = be_u[e], v = be_v[e], a = be_a[e];
    if (u == v) {
      if ((2 * a) % mm == 0) { // semi-edge: perfect matching i ~ i+a
        if (a % mm == 0) return 0;
        for (int i = 0; i < mm; i++) { int j = (i + a) % mm; if (i < j) if (!add_edge(u * mm + i, u * mm + j)) return 0; }
      } else {
        for (int i = 0; i < mm; i++) if (!add_edge(u * mm + i, u * mm + (i + a) % mm)) return 0;
      }
    } else {
      for (int i = 0; i < mm; i++) if (!add_edge(u * mm + i, v * mm + (i + a) % mm)) return 0;
    }
  }
  for (int i = 0; i < n; i++) if (deg[i] != 3) return 0;
  return connected();
}

static long long tested, survivors, stage8;

static void report(const char *tag) {
  tested++;
  if (n < 5) return;
  if (has_cycle(4, 1LL << 40) != 0) return;
  if (n >= 8 && has_cycle(8, 1LL << 40) != 0) return;
  stage8++;
  if (n >= 16 && has_cycle(16, 1LL << 32) != 0) return;
  survivors++;
  printf("SURV %s n=%d bip=%d", tag, n, bipartite());
  int all_absent = 1;
  for (int L = 32; L <= n; L *= 2) {
    int r = has_cycle(L, 2000000000LL);
    printf(" C%d=%c", L, r == 1 ? '1' : r == 0 ? '0' : '?');
    if (r != 0) all_absent = 0;
  }
  printf(" base=");
  for (int e = 0; e < nbe; e++) printf("%d-%d:%d,", be_u[e], be_v[e], be_a[e]);
  printf(" m=%d%s\n", mm, all_absent ? " COUNTEREXAMPLE" : "");
  fflush(stdout);
}

// random cubic multigraph on b vertices (b even unless semi-edges); configuration model
static int random_base(int b) {
  int stubs[64], ns = 0;
  for (int v = 0; v < b; v++) for (int k = 0; k < 3; k++) stubs[ns++] = v;
  // allow one semi-edge per odd count: if ns odd, last stub becomes semi-edge
  for (int i = ns - 1; i > 0; i--) { int j = rnd() % (i + 1); int t = stubs[i]; stubs[i] = stubs[j]; stubs[j] = t; }
  nbe = 0;
  int i = 0;
  // optionally convert some stubs to semi-edges (each semi-edge uses one stub)
  int semis = (ns % 2) + 2 * (rnd() % 2 ? 0 : (int)(rnd() % 2));
  for (int s = 0; s < semis && i < ns; s++, i++) { be_u[nbe] = be_v[nbe] = stubs[i]; be_a[nbe] = -1; nbe++; }
  for (; i + 1 < ns; i += 2) { be_u[nbe] = stubs[i]; be_v[nbe] = stubs[i + 1]; be_a[nbe] = 0; nbe++; }
  return i == ns;
}


static int naive_has[64];
static void naive_dfs(int s,int u,int len){ for(int i=0;i<3;i++){int w=adj[u][i]; if(w==s&&len>=2){ if(len+1<64) naive_has[len+1]=1; continue;} if(w<=s||vis[w])continue; vis[w]=1; naive_dfs(s,w,len+1); vis[w]=0;} }
static int selftest(long long count){ int bad=0; for(long long c=0;c<count;c++){ nb=1+rnd()%6; mm=2+rnd()%5; if(!random_base(nb))continue;
 for(int e=0;e<nbe;e++){ if(be_a[e]==-1){ if(mm%2) goto sk; be_a[e]=mm/2;} else if(be_u[e]==be_v[e]) be_a[e]=1+rnd()%(mm-1); else be_a[e]=rnd()%mm; }
 if(!build_lift()||n>22) continue; memset(naive_has,0,sizeof naive_has);
 for(int s=0;s<n;s++){ memset(vis,0,sizeof(int)*n); vis[s]=1; naive_dfs(s,s,0);} 
 tested++; for(int L=3;L<=n;L++){ int r=has_cycle(L,1LL<<40); if(r!=naive_has[L]){bad++; printf("MISMATCH n=%d L=%d fast=%d naive=%d\n",n,L,r,naive_has[L]);} }
 sk:; } printf("selftest bad=%d graphs=%lld\n",bad,tested); return bad; }

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  if (!strcmp(argv[1], "selftest")) return selftest(atoll(argv[2]));
  if (!strcmp(argv[1], "igraph")) {
    int mlo = atoi(argv[2]), mhi = atoi(argv[3]), shard = atoi(argv[4]), ns = atoi(argv[5]);
    nb = 2; long long idx = 0;
    for (mm = mlo; mm <= mhi; mm++)
      for (int j = 1; j <= mm / 2; j++) for (int k = j; k <= mm / 2; k++) {
        if (idx++ % ns != shard) continue;
        nbe = 3; be_u[0] = be_v[0] = 0; be_a[0] = j; be_u[1] = be_v[1] = 1; be_a[1] = k;
        be_u[2] = 0; be_v[2] = 1; be_a[2] = 0;
        if (build_lift()) report("igraph");
      }
  } else if (!strcmp(argv[1], "circ")) {
    int mlo = atoi(argv[2]), mhi = atoi(argv[3]); nb = 1;
    for (mm = mlo; mm <= mhi; mm += 1) { if (mm % 2) continue;
      for (int a = 1; a < mm / 2; a++) { nbe = 2; be_u[0] = be_v[0] = 0; be_a[0] = a; be_u[1] = be_v[1] = 0; be_a[1] = mm / 2;
        if (build_lift()) report("circ"); } }
  } else if (!strcmp(argv[1], "random")) {
    rs ^= (uint64_t)atoll(argv[2]) * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 10; i++) rnd();
    long long count = atoll(argv[3]); int bmax = atoi(argv[4]), mmin = atoi(argv[5]), mmax = atoi(argv[6]);
    for (long long c = 0; c < count; c++) {
      nb = 1 + rnd() % bmax; mm = mmin + rnd() % (mmax - mmin + 1);
      if (nb * mm > MAXV) continue;
      if (!random_base(nb)) continue;
      for (int e = 0; e < nbe; e++) {
        if (be_a[e] == -1) { if (mm % 2) goto skip; be_a[e] = mm / 2; }
        else if (be_u[e] == be_v[e]) be_a[e] = 1 + rnd() % (mm - 1);
        else be_a[e] = rnd() % mm;
      }
      if (build_lift()) report("random");
      skip:;
    }
  }
  fprintf(stderr, "tested=%lld noC4C8=%lld survivors=%lld\n", tested, stage8, survivors);
  return 0;
}
