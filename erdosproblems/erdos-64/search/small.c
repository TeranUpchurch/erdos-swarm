// Enumerate graphs on n<=10 vertices with: min degree >=3, some degree >3, C4-free,
// every edge has a degree-3 endpoint, every vertex has a degree-3 neighbour,
// 2n < 3*#deg3.  Report count and whether each has C8 / C6 / C5 / C3 / C7.
#include <stdio.h>
#include <string.h>
static int n, A[12][12], deg[12], found, c8missing;
static int vis[12], cyc[12];
static int dfs(int s,int u,int len,int L){ if(len==L-1) return A[u][s];
  for(int w=s+1;w<n;w++) if(A[u][w]&&!vis[w]){vis[w]=1; if(dfs(s,w,len+1,L)){vis[w]=0;return 1;} vis[w]=0;} return 0; }
static int hascyc(int L){ for(int s=0;s<n;s++){ memset(vis,0,sizeof vis); vis[s]=1; if(dfs(s,s,0,L)) return 1;} return 0; }
static int c4_ok_edge(int a,int b){ // adding a-b creates C4? need path a-x-y-b length 3
  for(int x=0;x<n;x++) if(A[a][x]&&x!=b) for(int y=0;y<n;y++) if(A[x][y]&&A[y][b]&&y!=a&&y!=x) return 0; return 1; }
static long long nodes;
static void check(void){
  int d3=0; for(int i=0;i<n;i++){ if(deg[i]<3) return; if(deg[i]==3) d3++; }
  int big=0; for(int i=0;i<n;i++) if(deg[i]>3) big=1; if(!big) return;
  if(!(2*n<3*d3)) return;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(A[a][b]&&deg[a]!=3&&deg[b]!=3) return;
  for(int a=0;a<n;a++){ int ok=0; for(int b=0;b<n;b++) if(A[a][b]&&deg[b]==3) ok=1; if(!ok) return; }
  found++;
  int c3=hascyc(3),c5=hascyc(5),c6=hascyc(6),c7=hascyc(7),c8=hascyc(8);
  if(!c8) c8missing++;
  printf("n=%d graph#%d C3=%d C5=%d C6=%d C7=%d C8=%d degs:",n,found,c3,c5,c6,c7,c8);
  for(int i=0;i<n;i++) printf("%d",deg[i]); printf(" edges:");
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(A[a][b]) printf("%d-%d ",a,b); printf("\n");
}
// edge-by-edge backtracking over pairs in lexicographic order, with vertex 0 the max-degree vertex (deg>=4)
static int P[64][2], np;
static void rec(int i){
  nodes++;
  if(i==np){ check(); return; }
  int a=P[i][0], b=P[i][1];
  // prune: vertex a's remaining pairs - can it still reach degree 3?
  // skip edge
  { int rem=0; for(int j=i+1;j<np;j++) if(P[j][0]==a||P[j][1]==a) rem++;
    int okskip = deg[a]+rem>=3;
    int remb=0; for(int j=i+1;j<np;j++) if(P[j][0]==b||P[j][1]==b) remb++;
    if(deg[b]+remb<3) okskip=0;
    if(okskip) rec(i+1); }
  if(c4_ok_edge(a,b)){ A[a][b]=A[b][a]=1; deg[a]++; deg[b]++; rec(i+1); A[a][b]=A[b][a]=0; deg[a]--; deg[b]--; }
}
int main(void){
  for(n=5;n<=10;n++){
    memset(A,0,sizeof A); memset(deg,0,sizeof deg); np=0; found=0; c8missing=0; nodes=0;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){P[np][0]=a;P[np][1]=b;np++;}
    rec(0);
    printf("n=%d: graphs(labelled)=%d withoutC8=%d nodes=%lld\n",n,found,c8missing,nodes); fflush(stdout);
  }
}
