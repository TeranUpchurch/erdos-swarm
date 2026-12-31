// Erdos 149: strong clique search. Maximise omega(L(G)^2) over graphs with max degree <= D.
// A strong clique of size > floor(5D^2/4) disproves sq(G) <= 5/4 D^2.
// usage: sc D nmin nmax secs seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#define MAXN 30
#define MAXM 192
#define W 3
typedef struct { uint64_t w[W]; } BS;
static int n,D; static unsigned char adj[MAXN][MAXN];
static int m, eu[MAXM], ev[MAXM]; static BS H[MAXM]; static int conf;
static inline void bset(BS*b,int i){b->w[i>>6]|=1ULL<<(i&63);}
static inline int pc(const BS*b){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(b->w[i]);return s;}
static inline int empty(const BS*b){for(int i=0;i<W;i++)if(b->w[i])return 0;return 1;}
static int deg(int v){int d=0;for(int j=0;j<n;j++)d+=adj[v][j];return d;}
static void build(){ m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){if(m<MAXM){eu[m]=i;ev[m]=j;} m++;}
  if(m>MAXM)return; memset(H,0,sizeof(BS)*m); conf=0;
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){int x=eu[a],y=ev[a],u=eu[b],v=ev[b];
    if(x==u||x==v||y==u||y==v||adj[x][u]||adj[x][v]||adj[y][u]||adj[y][v]){bset(&H[a],b);bset(&H[b],a);conf++;}}}
// exact max clique, greedy-colouring bound (Tomita-style, simplified)
static int bestc; static int cur[MAXM], bestset[MAXM]; static long long nodes;
static void expand(BS P,int size){
  if(++nodes>20000000)return;
  // colour P greedily to get bounds
  int order[MAXM],bound[MAXM],cnt=0; BS U=P; int color=0;
  while(!empty(&U)){ color++; BS Q=U; while(!empty(&Q)){ int v=-1; for(int i=0;i<W;i++)if(Q.w[i]){v=i*64+__builtin_ctzll(Q.w[i]);break;}
      Q.w[v>>6]&=~(1ULL<<(v&63)); U.w[v>>6]&=~(1ULL<<(v&63)); for(int i=0;i<W;i++)Q.w[i]&=~H[v].w[i]; order[cnt]=v; bound[cnt]=color; cnt++; } }
  for(int i=cnt-1;i>=0;i--){ if(size+bound[i]<=bestc)return; int v=order[i]; cur[size]=v;
    BS NP; for(int k=0;k<W;k++)NP.w[k]=P.w[k]&H[v].w[k];
    if(empty(&NP)){ if(size+1>bestc){bestc=size+1; memcpy(bestset,cur,sizeof(int)*(size+1));} }
    else expand(NP,size+1);
    P.w[v>>6]&=~(1ULL<<(v&63)); }
}
static int omega(){ bestc=0; nodes=0; BS P; memset(&P,0,sizeof P); for(int a=0;a<m;a++)bset(&P,a); if(m)expand(P,0); return bestc; }
static unsigned long long rs; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)(rs>>11);}
static double urand(){return (rnd()%1000000)/1e6;}
static void seed(int nmin,int nmax){
  for(;;){ int a[5],tot=0; for(int i=0;i<5;i++){a[i]=1+rnd()%D;tot+=a[i];}
    int extra=rnd()%4; n=tot+extra; if(n<nmin||n>nmax)continue; memset(adj,0,sizeof adj);
    int part[MAXN],k=0; for(int i=0;i<5;i++)for(int j=0;j<a[i];j++)part[k++]=i; for(;k<n;k++)part[k]=-1;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(part[i]>=0&&part[j]>=0){int d=(part[i]-part[j]+5)%5; if(d==1||d==4)adj[i][j]=adj[j][i]=1;}
    for(int v=0;v<n;v++)while(deg(v)>D){int u=rnd()%n; if(adj[v][u])adj[v][u]=adj[u][v]=0;}
    for(int t=0;t<n*D;t++){int x=rnd()%n,y=rnd()%n; if(x!=y&&!adj[x][y]&&deg(x)<D&&deg(y)<D)adj[x][y]=adj[y][x]=1;}
    return; } }
int main(int argc,char**argv){
  D=atoi(argv[1]); int nmin=atoi(argv[2]),nmax=atoi(argv[3]),secs=atoi(argv[4]); rs=argc>5?strtoull(argv[5],0,10)*2654435761ULL+1:1;
  int lim=5*D*D/4; time_t t0=time(0); int gbest=0; long evals=0; unsigned char save[MAXN][MAXN];
  while(time(0)-t0<secs){
    seed(nmin,nmax); build(); if(m>MAXM)continue; int cw=omega(), cc=conf; double T=1.5;
    for(int step=0;step<4000 && time(0)-t0<secs;step++){ evals++; memcpy(save,adj,sizeof adj);
      int mv=rnd()%3,x=rnd()%n,y=rnd()%n,z=rnd()%n; if(x==y||x==z||y==z)continue;
      if(mv==0) adj[x][y]=adj[y][x]=!adj[x][y];
      else if(mv==1){ if(!adj[x][y]||adj[x][z])continue; adj[x][y]=adj[y][x]=0; adj[x][z]=adj[z][x]=1; }
      else { if(adj[x][y])continue; adj[x][y]=adj[y][x]=1; for(int e=0;e<2;e++){int v=e?y:x,o=e?x:y; if(deg(v)>D){int u,g=0; do{u=rnd()%n;g++;}while((!adj[v][u]||u==o)&&g<200); if(g<200)adj[v][u]=adj[u][v]=0;}} }
      int ok=1; for(int v=0;v<n;v++)if(deg(v)>D){ok=0;break;} if(!ok){memcpy(adj,save,sizeof adj);continue;}
      build(); if(m>MAXM){memcpy(adj,save,sizeof adj);continue;}
      int w=omega(), c=conf; double delta=(w-cw)*30.0+(c-cc)*0.05;
      if(delta>=0||urand()<exp(delta/T)){ cw=w; cc=c;
        if(w>gbest){gbest=w; fprintf(stderr,"[%lds] n=%d m=%d omega=%d (limit %d)\n",(long)(time(0)-t0),n,m,w,lim);}
        if(w>lim){printf("STRONG-CLIQUE n=%d D=%d omega=%d edges:",n,D,w);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j])printf(" %d-%d",i,j);printf(" | clique:");for(int i=0;i<w;i++)printf(" %d-%d",eu[bestset[i]],ev[bestset[i]]);printf("\n");fflush(stdout);return 0;}
      } else memcpy(adj,save,sizeof adj);
      T*=0.9993; }
  }
  printf("D=%d n=[%d,%d] %ds evals=%ld best omega=%d limit=%d\n",D,nmin,nmax,secs,evals,gbest,lim);
}
