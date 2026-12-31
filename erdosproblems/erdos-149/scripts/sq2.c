// Erdos 149 search v2: seeded C5-blowups + simulated annealing on (sq, conflict density).
// usage: sq2 D nmin nmax secs seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#define MAXN 26
#define MAXM 128
#define W 2
typedef struct { uint64_t w[W]; } BS;
static int n,D; static unsigned char adj[MAXN][MAXN];
static int m, eu[MAXM], ev[MAXM]; static BS H[MAXM]; static int conf;
static int best, col[MAXM]; static long long nodes, nodecap=3000000;
static inline void bset(BS*b,int i){b->w[i>>6]|=1ULL<<(i&63);}
static inline int bget(const BS*b,int i){return b->w[i>>6]>>(i&63)&1;}
static int deg(int v){int d=0;for(int j=0;j<n;j++)d+=adj[v][j];return d;}
static void build(){ m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){if(m<MAXM){eu[m]=i;ev[m]=j;} m++;}
  if(m>MAXM)return; memset(H,0,sizeof(BS)*m); conf=0;
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){int x=eu[a],y=ev[a],u=eu[b],v=ev[b];
    if(x==u||x==v||y==u||y==v||adj[x][u]||adj[x][v]||adj[y][u]||adj[y][v]){bset(&H[a],b);bset(&H[b],a);conf++;}}}
static void dsat(int colored,int k){
  if(++nodes>nodecap)return; if(k>=best)return; if(colored==m){best=k;return;}
  int bv=-1,bs=-1,bd=-1; uint64_t bsat0=0,bsat1=0;
  for(int a=0;a<m;a++)if(col[a]<0){uint64_t s0=0,s1=0;int dd=0;
      for(int b=0;b<m;b++)if(bget(&H[a],b)){dd++; if(col[b]>=0){int c=col[b]; if(c<64)s0|=1ULL<<c; else s1|=1ULL<<(c-64);}}
      int ss=__builtin_popcountll(s0)+__builtin_popcountll(s1); if(ss>bs||(ss==bs&&dd>bd)){bs=ss;bd=dd;bv=a;bsat0=s0;bsat1=s1;}}
  for(int c=0;c<k;c++){int used= c<64? (bsat0>>c&1):(bsat1>>(c-64)&1); if(!used){col[bv]=c;dsat(colored+1,k);col[bv]=-1;if(k>=best||nodes>nodecap)return;}}
  if(k+1<best){col[bv]=k;dsat(colored+1,k+1);col[bv]=-1;}
}
static int clique_lb(){ int bc=0; for(int s=0;s<m;s++){ BS cand=H[s]; int c=1; for(;;){int b=-1,bd=-1; for(int x=0;x<m;x++)if(bget(&cand,x)){int d=0;for(int i=0;i<W;i++)d+=__builtin_popcountll(H[x].w[i]&cand.w[i]); if(d>bd){bd=d;b=x;}} if(b<0)break; c++; for(int i=0;i<W;i++)cand.w[i]&=H[b].w[i];} if(c>bc)bc=c;} return bc;}
static int sqv(int *exact){ if(m==0){*exact=1;return 0;} for(int a=0;a<m;a++)col[a]=-1; best=m+1; nodes=0; dsat(0,0); *exact = nodes<=nodecap; return best; }
static unsigned long long rs; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)(rs>>11);}
static double urand(){return (rnd()%1000000)/1e6;}
static void seed_blowup(){ // random C5 blowup with part sizes, then trim degrees, plus extra vertices
  int a[5],tot; do{ tot=0; for(int i=0;i<5;i++){a[i]=1+rnd()%(D);tot+=a[i];} }while(tot>MAXN-2);
  int extra=rnd()%3; if(tot+extra>MAXN)extra=0; n=tot+extra; memset(adj,0,sizeof adj);
  int part[MAXN],k=0; for(int i=0;i<5;i++)for(int j=0;j<a[i];j++)part[k++]=i; for(;k<n;k++)part[k]=-1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(part[i]>=0&&part[j]>=0){int d=(part[i]-part[j]+5)%5; if(d==1||d==4)adj[i][j]=adj[j][i]=1;}
  for(int v=0;v<n;v++){ while(deg(v)>D){int u=rnd()%n; if(adj[v][u]){adj[v][u]=adj[u][v]=0;}} }
  for(int t=0;t<n*D;t++){int x=rnd()%n,y=rnd()%n; if(x!=y&&!adj[x][y]&&deg(x)<D&&deg(y)<D)adj[x][y]=adj[y][x]=1;}
}
int main(int argc,char**argv){
  D=atoi(argv[1]); int nmin=atoi(argv[2]),nmax=atoi(argv[3]),secs=atoi(argv[4]); rs=argc>5?strtoull(argv[5],0,10):88172645463325252ULL;
  int lim=5*D*D/4; time_t t0=time(0); int gbest=0; long evals=0;
  while(time(0)-t0<secs){
    do seed_blowup(); while(n<nmin||n>nmax);
    build(); if(m>MAXM)continue; int ex; int cs=sqv(&ex); int cc=conf; double T=2.0;
    unsigned char save[MAXN][MAXN];
    for(int step=0;step<3000;step++){ evals++;
      memcpy(save,adj,sizeof adj);
      int mv=rnd()%3, x=rnd()%n,y=rnd()%n,z=rnd()%n; if(x==y||x==z||y==z)continue;
      if(mv==0){ adj[x][y]=adj[y][x]=!adj[x][y]; }
      else if(mv==1){ if(!adj[x][y]||adj[x][z])continue; adj[x][y]=adj[y][x]=0; adj[x][z]=adj[z][x]=1; } // move edge end
      else { // add edge, removing one edge at each endpoint if needed
        if(adj[x][y])continue; adj[x][y]=adj[y][x]=1; for(int e=0;e<2;e++){int v=e?y:x; if(deg(v)>D){int u; do u=rnd()%n; while(!adj[v][u]||u==(e?x:y)); adj[v][u]=adj[u][v]=0;}}}
      int ok=1; for(int v=0;v<n;v++)if(deg(v)>D){ok=0;break;}
      if(!ok){memcpy(adj,save,sizeof adj);continue;}
      build(); if(m>MAXM||m<lim-3){memcpy(adj,save,sizeof adj);continue;}
      int s=sqv(&ex); int c=conf;
      double delta=(s-cs)*50.0+(c-cc)*0.2;
      if(delta>=0||urand()<exp(delta/T)){cs=s;cc=c;
        if(s>gbest){gbest=s;fprintf(stderr,"[%lds] n=%d m=%d sq=%d%s conf=%d (limit %d)\n",(long)(time(0)-t0),n,m,s,ex?"":"(ub)",c,lim);}
        if(s>lim&&ex){printf("CANDIDATE n=%d D=%d sq=%d edges:",n,D,s);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j])printf(" %d-%d",i,j);printf("\n");fflush(stdout);}
      } else memcpy(adj,save,sizeof adj);
      T*=0.999;
    }
  }
  printf("D=%d n=[%d,%d] %ds evals=%ld best sq=%d limit=%d\n",D,nmin,nmax,secs,evals,gbest,lim);
}
