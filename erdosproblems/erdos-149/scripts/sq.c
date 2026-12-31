// Erdos 149 search: graphs with max degree D, maximise strong chromatic index sq(G)=chi(L(G)^2).
// Counterexample iff sq(G) > floor(5 D^2 / 4).  Exact chi via DSATUR branch & bound.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define MAXN 20
#define MAXM 64
static int n,D; static int adj[MAXN][MAXN];
static int m, eu[MAXM], ev[MAXM]; static uint64_t H[MAXM]; // conflict graph rows
static int best, col[MAXM]; static long long nodes, nodecap;
static int popc(uint64_t x){return __builtin_popcountll(x);}
static void build(){ m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){eu[m]=i;ev[m]=j;m++;}
  for(int a=0;a<m;a++){H[a]=0;}
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){int x=eu[a],y=ev[a],u=eu[b],v=ev[b];
    int c= x==u||x==v||y==u||y==v||adj[x][u]||adj[x][v]||adj[y][u]||adj[y][v];
    if(c){H[a]|=1ULL<<b;H[b]|=1ULL<<a;}}}
static void dsat(int colored,int k){
  if(++nodes>nodecap)return;
  if(k>=best)return;
  if(colored==m){best=k;return;}
  // pick uncolored vertex with max saturation
  int bv=-1,bs=-1,bd=-1; uint64_t bsat=0;
  for(int a=0;a<m;a++)if(col[a]<0){uint64_t s=0;uint64_t r=H[a];while(r){int b=__builtin_ctzll(r);r&=r-1;if(col[b]>=0)s|=1ULL<<col[b];}
    int ss=popc(s),dd=popc(H[a]); if(ss>bs||(ss==bs&&dd>bd)){bs=ss;bd=dd;bv=a;bsat=s;}}
  for(int c=0;c<k;c++)if(!(bsat>>c&1)){col[bv]=c;dsat(colored+1,k);col[bv]=-1;if(k>=best)return;}
  if(k+1<best){col[bv]=k;dsat(colored+1,k+1);col[bv]=-1;}
}
static int greedy_clique(){ // lower bound
  int bestc=0; for(int s=0;s<m;s++){uint64_t cand=H[s];int c=1;while(cand){int b=-1,bd=-1;uint64_t r=cand;while(r){int x=__builtin_ctzll(r);r&=r-1;int d=popc(H[x]&cand);if(d>bd){bd=d;b=x;}}c++;cand&=H[b];}if(c>bestc)bestc=c;} return bestc;}
static int sq(int target){ // returns exact chi, or -1 if node cap hit
  build(); if(m==0)return 0; for(int a=0;a<m;a++)col[a]=-1; best=m+1; nodes=0; dsat(0,0);
  if(nodes>nodecap)return -1; return best;}
static int deg(int v){int d=0;for(int j=0;j<n;j++)d+=adj[v][j];return d;}
static unsigned rs; static unsigned rnd(){rs^=rs<<13;rs^=rs>>17;rs^=rs<<5;return rs;}
int main(int argc,char**argv){
  D=atoi(argv[1]); int nmin=atoi(argv[2]),nmax=atoi(argv[3]); int secs=atoi(argv[4]); rs=argc>5?atoi(argv[5]):12345;
  nodecap=2000000; int lim=5*D*D/4; time_t t0=time(0); int gbest=0; long iters=0;
  while(time(0)-t0<secs){
    n=nmin+rnd()%(nmax-nmin+1); memset(adj,0,sizeof adj);
    // seed: random D-bounded graph, greedily add edges
    for(int t=0;t<n*D*4;t++){int a=rnd()%n,b=rnd()%n;if(a!=b&&!adj[a][b]&&deg(a)<D&&deg(b)<D){adj[a][b]=adj[b][a]=1;}}
    build(); int cur=(m>MAXM)?0:sq(lim); if(cur<0)cur=0;
    for(int step=0;step<400;step++){iters++;
      int a=rnd()%n,b=rnd()%n,c=rnd()%n,d2=rnd()%n; if(a==b||c==d2)continue;
      int sv1=adj[a][b], sv2=adj[c][d2];
      adj[a][b]=adj[b][a]=!sv1; if(!(c==a&&d2==b)&&!(c==b&&d2==a)){adj[c][d2]=adj[d2][c]=!sv2;}
      int ok=1; for(int v=0;v<n;v++)if(deg(v)>D){ok=0;break;}
      int s=-1; if(ok){build(); if(m<=MAXM && m>=lim-2) s=sq(lim);}
      if(s>=cur){cur=s; if(s>gbest){gbest=s;fprintf(stderr,"n=%d m=%d sq=%d (limit %d)\n",n,m,s,lim);}
        if(s>lim){printf("COUNTEREXAMPLE n=%d D=%d sq=%d edges:",n,D,s);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j])printf(" %d-%d",i,j);printf("\n");fflush(stdout);return 0;}}
      else { adj[c][d2]=adj[d2][c]=sv2; adj[a][b]=adj[b][a]=sv1; }
    }
  }
  printf("D=%d n in [%d,%d] %ds: best sq=%d limit=%d iters=%ld\n",D,nmin,nmax,secs,gbest,lim,iters);
}
