// Erdos 167 (Tuza): search graphs where tau(G) > 2 nu(G).
// nu = max edge-disjoint triangle packing (exact B&B), tau check = exists edge set of size <= 2nu hitting all triangles.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define MAXN 12
static int n, adj[MAXN][MAXN], eid[MAXN][MAXN], m;
static int nt, te[400][3]; // triangle -> 3 edge ids
static unsigned rs; static unsigned rnd(){rs^=rs<<13;rs^=rs>>17;rs^=rs<<5;return rs;}
static void build(){ m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){eid[i][j]=eid[j][i]=m++;}
  nt=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a][b])for(int c=b+1;c<n;c++)if(adj[a][c]&&adj[b][c]){te[nt][0]=eid[a][b];te[nt][1]=eid[a][c];te[nt][2]=eid[b][c];nt++;}}
static int bestnu; static uint64_t used;
static void pack(int t,int k){ if(k+(nt-t)<=bestnu)return; if(k>bestnu)bestnu=k; if(k+ (64-__builtin_popcountll(used))/3 <= bestnu) return;
  for(int i=t;i<nt;i++){uint64_t msk=(1ULL<<te[i][0])|(1ULL<<te[i][1])|(1ULL<<te[i][2]); if(used&msk)continue; used|=msk; pack(i+1,k+1); used&=~msk; }}
static uint64_t del;
static int hit(int budget){ // can we hit all triangles with <= budget more deletions
  int t; for(t=0;t<nt;t++){if(!(del>>te[t][0]&1)&&!(del>>te[t][1]&1)&&!(del>>te[t][2]&1))break;}
  if(t==nt)return 1; if(budget==0)return 0;
  // lower bound: greedy disjoint unhit triangles
  uint64_t u=del; int lb=0; for(int s=t;s<nt;s++){uint64_t mk=(1ULL<<te[s][0])|(1ULL<<te[s][1])|(1ULL<<te[s][2]); if(!(u&mk) ){lb++;u|=mk;}}
  if(lb>budget)return 0;
  for(int j=0;j<3;j++){del|=1ULL<<te[t][j]; if(hit(budget-1)){del&=~(1ULL<<te[t][j]);return 1;} del&=~(1ULL<<te[t][j]);}
  return 0;}
static int deficit(int*nu_out){ build(); if(m>64)return -99; bestnu=0;used=0;pack(0,0); *nu_out=bestnu; del=0; return hit(2*bestnu)?0:1; }
int main(int argc,char**argv){
  int nmin=atoi(argv[1]),nmax=atoi(argv[2]),secs=atoi(argv[3]); rs=argc>4?atoi(argv[4]):99;
  time_t t0=time(0); long it=0, tested=0;
  while(time(0)-t0<secs){
    n=nmin+rnd()%(nmax-nmin+1); memset(adj,0,sizeof adj); int p=30+rnd()%60;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((int)(rnd()%100)<p)adj[i][j]=adj[j][i]=1;
    for(int step=0;step<200;step++){ it++;
      int a=rnd()%n,b=rnd()%n; if(a==b)continue; adj[a][b]=adj[b][a]=!adj[a][b];
      int nu; int d=deficit(&nu); tested++;
      if(d==1){printf("COUNTEREXAMPLE n=%d nu=%d edges:",n,nu);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j])printf(" %d-%d",i,j);printf("\n");return 0;}
    }
  }
  printf("Tuza search n in [%d,%d] %ds: %ld graphs tested, no counterexample\n",nmin,nmax,secs,tested);
}
