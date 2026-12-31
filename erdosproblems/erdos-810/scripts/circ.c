// Anneal circulant C4-rainbow colourings on Z_n: edge {x,x+s} coloured x+h(s), h(-s)=h(s)-s.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
int n, inS[2000], h[2000], *mem; int ns; int list[2000];
static inline int md(int x){x%=n; return x<0?x+n:x;}
static unsigned long long rs=88172645463325252ULL;
static inline unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
void rebuild(){ns=0;for(int s=1;s<n;s++) if(inS[s]) list[ns++]=s;}
int isbad(int s1,int s2,int s3){
  int s4=md(-(s1+s2+s3)); if(!s4||!inS[s4]) return 0;
  if(md(s1+s2)==0||md(s2+s3)==0) return 0;
  int c1=h[s1], c2=md(s1+h[s2]), c3=md(s1+s2+h[s3]), c4=md(s1+s2+s3+h[s4]);
  return (c1==c2)+(c1==c3)+(c1==c4)+(c2==c3)+(c2==c4)+(c3==c4);
}
// bad weight of tuples involving +-p (each tuple counted once)
long inv(int p){
  int q=md(-p); long tot=0;
  for(int i=0;i<ns;i++) for(int j=0;j<ns;j++){
    int a=list[i], b=list[j];
    int P[2]={p,q};
    for(int k=0;k<(p==q?1:2);k++){
      int x=P[k];
      // position1 = x
      tot+=isbad(x,a,b);
      // position2 = x, pos1 not in {p,q}
      if(a!=p&&a!=q) tot+=isbad(a,x,b);
      // position3 = x, pos1,pos2 not
      if(a!=p&&a!=q&&b!=p&&b!=q) tot+=isbad(a,b,x);
      // position4 = x: s3 = -(s1+s2+x)
      if(a!=p&&a!=q&&b!=p&&b!=q){int c=md(-(a+b+x)); if(c&&inS[c]&&c!=p&&c!=q) tot+=isbad(a,b,c);}
    }
  }
  return tot;
}
long total(){long t=0;for(int i=0;i<ns;i++)for(int j=0;j<ns;j++)for(int k=0;k<ns;k++)t+=isbad(list[i],list[j],list[k]);return t;}
void seth(int s,int v){h[s]=md(v); h[md(-s)]=md(v-s);}
int main(int argc,char**argv){
  n=atoi(argv[1]); long iters=atol(argv[2]); double lam=atof(argv[3]); rs^=(unsigned long long)atoi(argv[4])*2654435761ULL;
  int half=(n-1)/2; long bad=0; int pairs=0;
  for(int s=1;s<n;s++){inS[s]=0;} rebuild();
  int best=0; int bestS[2000],bestH[2000];
  double T=2.0;
  for(long it=0;it<iters;it++){
    T=2.0*pow(0.02/2.0,(double)it/iters);
    int p=1+rnd()%half; int q=md(-p);
    int oldin=inS[p], oldh=h[p];
    long before= oldin? inv(p):0;
    int mv=rnd()%3; int newin, nh;
    if(!oldin){newin=1; nh=rnd()%n;}
    else if(mv==0){newin=0; nh=oldh;}
    else {newin=1; nh=rnd()%n;}
    inS[p]=inS[q]=newin; seth(p,nh); rebuild();
    long after= newin? inv(p):0;
    long nb=bad-before+after; int np=pairs+(newin-oldin);
    double dE=-(np-pairs)+lam*(nb-bad);
    if(dE<=0 || exp(-dE/T)>(rnd()/4294967296.0)){bad=nb;pairs=np;}
    else {inS[p]=inS[q]=oldin; seth(p,oldh); rebuild();}
    if(bad==0 && pairs>best){best=pairs; for(int s=0;s<n;s++){bestS[s]=inS[s];bestH[s]=h[s];}}
  }
  for(int s=0;s<n;s++){inS[s]=bestS[s];h[s]=bestH[s];} rebuild();
  long chk=total();
  printf("n=%d best |S|=%d edges=%d density e/n^2=%.4f recheck_bad=%ld\nS:",n,2*best,n*best,(double)best/n,chk);
  for(int i=0;i<ns;i++) printf(" %d",list[i]); printf("\nh:"); for(int i=0;i<ns;i++) printf(" %d",h[list[i]]); printf("\n");
}
