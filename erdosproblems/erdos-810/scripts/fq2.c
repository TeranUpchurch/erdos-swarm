// Cayley graph on F_p^2, edge {x,x+s} coloured x + h(s), h(s) = s/2 + e(s), e quadratic (even).
// S = {s != 0 : Q0(s) in R}. Bad 4-cycles reduce to pairs (t,u) (see notes). We build the
// "value hypergraph" on F_p (labels Q0) and search R by annealing; then brute-verify all 4-cycles through 0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
int p,n; int q0[4096]; int ec[6]; int qa,qb,qc; // Q0 = qa x^2 + qb xy + qc y^2
static unsigned long long rs=88172645463325252ULL;
static inline unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
static inline int md(long x){x%=p;return x<0?x+p:x;}
int inv2;
static inline int X(int v){return v/p;} static inline int Y(int v){return v%p;}
static inline int V(int x,int y){return md(x)*p+md(y);}
int add(int a,int b){return V(X(a)+X(b),Y(a)+Y(b));} int neg(int a){return V(-X(a),-Y(a));}
int sc(long c,int a){return V(c*X(a),c*Y(a));}
int eF(int s){long x=X(s),y=Y(s); return V(ec[0]*x*x+ec[1]*x*y+ec[2]*y*y, ec[3]*x*x+ec[4]*x*y+ec[5]*y*y);}
int hF(int s){return add(sc(inv2,s),eF(s));}
// hyperedges: up to 4 labels each (sorted unique), stored as bitmask over labels? p<=64 -> use list
typedef struct{unsigned char k,l[4];} He; He *hes; long nhe;
int inR[64];
void addhe(int *L,int k){ // dedupe labels
  int u[4],m=0; for(int i=0;i<k;i++){int f=0;for(int j=0;j<m;j++) if(u[j]==L[i]) f=1; if(!f) u[m++]=L[i];}
  He h; h.k=m; for(int i=0;i<m;i++) h.l[i]=u[i]; hes[nhe++]=h;}
int hbad(He*h){for(int i=0;i<h->k;i++) if(!inR[h->l[i]]) return 0; return 1;}
int Hh[4096], inS[4096];
long verify(){ // brute: all 4-cycles through vertex 0, using translation equivariance
  int list[4096],ns=0; for(int s=0;s<n;s++) if(inS[s]) list[ns++]=s; long bad=0;
  for(int a=0;a<ns;a++){int s1=list[a];
   for(int b=0;b<ns;b++){int s2=list[b]; int v2=add(s1,s2); if(v2==0) continue;
    for(int c=0;c<ns;c++){int s3=list[c]; int v3=add(v2,s3); if(v3==0||v3==s1) continue; int s4=neg(v3); if(!inS[s4]) continue;
      int c1=Hh[s1], c2=add(s1,Hh[s2]), c3=add(v2,Hh[s3]), c4=add(v3,Hh[s4]);
      if(c1==c2||c1==c3||c1==c4||c2==c3||c2==c4||c3==c4) bad++; }}}
  return bad;}
int main(int argc,char**argv){
  p=atoi(argv[1]); int trials=atoi(argv[2]); rs^=atoi(argv[3])*2654435761ULL; n=p*p; inv2=(p+1)/2;
  hes=malloc(sizeof(He)*(size_t)n*n);
  double bestd=0;
  for(int tr=0;tr<trials;tr++){
    qa=rnd()%p; qb=rnd()%p; qc=rnd()%p; for(int i=0;i<6;i++) ec[i]=rnd()%p;
    if(tr==0 && argc>4){ sscanf(argv[4],"%d,%d,%d,%d,%d,%d,%d,%d,%d",&qa,&qb,&qc,&ec[0],&ec[1],&ec[2],&ec[3],&ec[4],&ec[5]); }
    for(int s=0;s<n;s++){long x=X(s),y=Y(s); q0[s]=md(qa*x*x+qb*x*y+qc*y*y);} 
    // need label class to be symmetric: Q0(-s)=Q0(s) automatically.
    nhe=0;
    for(int t=1;t<n;t++) for(int u=1;u<n;u++){ if(u==t) continue;
      int D=add(sc(inv2,add(t,neg(u))),0); // Delta
      int E=add(eF(t),neg(eF(u)));
      int Dk=add(neg(D),E); // k(t)-k(u)
      // opposite-type bad: -Dk in S? we use the derived form: w=-Dk, s2=t-u-w ... check via labels
      int w=neg(Dk); int s2=add(add(t,neg(u)),neg(w));
      if(w!=0 && s2!=0 && Dk!=u && Dk!=neg(t)){ int L[4]={q0[t],q0[u],q0[w],q0[s2]}; addhe(L,4);} 
      // adjacency-type: k(t)=k(u) with t != -u ... conservative 2-label edge
      if(Dk==0 && u!=neg(t)){int L[2]={q0[t],q0[u]}; addhe(L,2);} }
    // anneal R over labels 0..p-1 (label 0 includes isotropic vectors; allowed)
    int best=0,bestR[64]; memset(inR,0,sizeof inR);
    // count bad hyperedges incrementally per label
    long *cnt=calloc(p,sizeof(long)); (void)cnt;
    int cur=0; long curbad=0;
    for(int it=0;it<4000;it++){
      double T=1.0*pow(0.01,it/4000.0); int l=rnd()%p; inR[l]^=1;
      long nb=0; for(long i=0;i<nhe;i++) if(hbad(&hes[i])) {nb++; if(nb>50) break;}
      int nc=cur+(inR[l]?1:-1); double dE=-(nc-cur)+3.0*(nb-curbad);
      if(dE<=0||exp(-dE/T)>rnd()/4294967296.0){cur=nc;curbad=nb;} else inR[l]^=1;
      if(curbad==0&&cur>best){best=cur;memcpy(bestR,inR,sizeof inR);} }
    memcpy(inR,bestR,sizeof inR); int ns=0;
    for(int s=0;s<n;s++){inS[s]= s!=0 && inR[q0[s]]; ns+=inS[s]; Hh[s]=hF(s);} 
    double d=ns/(2.0*n);
    if(d>bestd){ long vb=verify(); bestd=d;
      printf("p=%d trial %d: Q0=(%d,%d,%d) e=(%d,%d,%d | %d,%d,%d) |R|=%d |S|=%d e/n^2=%.4f verify_bad=%ld\n",p,tr,qa,qb,qc,ec[0],ec[1],ec[2],ec[3],ec[4],ec[5],best,ns,d,vb); fflush(stdout);}
  }
}
