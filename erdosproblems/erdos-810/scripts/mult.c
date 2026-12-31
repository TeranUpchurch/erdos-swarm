// Multiplicative family on F_p: S = union of cosets of index-m subgroup H, h(s) = lam[coset(s)]*s,
// lam[-C] = 1 - lam[C]. Anneal over (I, lam). Bad cycles counted with s1 = coset representatives.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int p,m,g,cos_[5000],neg[64],in[64]; long lam[64]; int h[5000]; int rep[64];
static unsigned long long rs=88172645463325252ULL;
static inline unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)rs;}
static inline int md(long x){x%=p; return x<0?x+p:x;}
long pw(long b,long e){long r=1;b%=p;while(e){if(e&1)r=r*b%p;b=b*b%p;e>>=1;}return r;}
int list[5000],ns;
void build(){ns=0; for(int s=1;s<p;s++){int c=cos_[s]; if(in[c]){list[ns++]=s; h[s]=md(lam[c]*s);} }}
long bad(){
  long t=0;
  for(int i=0;i<m;i++) if(in[i]){ int s1=rep[i];
    for(int a=0;a<ns;a++){int s2=list[a]; if(md(s1+s2)==0) continue;
      for(int b=0;b<ns;b++){int s3=list[b]; if(md(s2+s3)==0) continue;
        int s4=md(-(s1+s2+s3)); if(!s4||!in[cos_[s4]]) continue;
        int c1=h[s1],c2=md(s1+h[s2]),c3=md((long)s1+s2+h[s3]),c4=md((long)s1+s2+s3+h[s4]);
        t+=(c1==c2)+(c1==c3)+(c1==c4)+(c2==c3)+(c2==c4)+(c3==c4);}}}
  return t;
}
int main(int argc,char**argv){
  p=atoi(argv[1]); m=atoi(argv[2]); long iters=atol(argv[3]); rs^=atoi(argv[4])*2654435761ULL;
  // generator
  for(g=2;;g++){int ok=1; for(int q=2;q<p;q++) if((p-1)%q==0){int isp=1;for(int r=2;r*r<=q;r++) if(q%r==0){isp=0;break;} if(isp && pw(g,(p-1)/q)==1){ok=0;break;}} if(ok)break;}
  long x=1; for(int k=0;k<p-1;k++){cos_[x]=k%m; if(k<m) rep[k]=x; x=x*g%p;}
  for(int i=0;i<m;i++) neg[i]=cos_[p-rep[i]];
  for(int i=0;i<m;i++){in[i]=0; lam[i]=0;}
  // pairs: i<neg[i] or self-neg (impossible to satisfy lam=1-lam unless 2lam=1)
  long best=-1; int bestin[64]; long bestlam[64]; long curbad=0; int cnt=0;
  build();
  for(long it=0;it<iters;it++){
    double T=1.0*pow(0.02,(double)it/iters);
    int i=rnd()%m; int j=neg[i];
    int oin=in[i]; long ol=lam[i], olj=lam[j];
    if(!oin || rnd()%3){ in[i]=in[j]=1; long L=rnd()%p; if(i==j){ L=(p+1)/2; } lam[i]=L; lam[j]=md(1-L);} else {in[i]=in[j]=0;}
    build(); long nb=bad(); int nc=0; for(int k=0;k<m;k++) nc+=in[k];
    double dE=-(nc-cnt)+2.0*(nb>0?log(1+nb):0)-2.0*(curbad>0?log(1+curbad):0);
    if(dE<=0||exp(-dE/T)>rnd()/4294967296.0){curbad=nb;cnt=nc;}
    else{in[i]=in[j]=oin;lam[i]=ol;lam[j]=olj;}
    if(curbad==0&&cnt>best){best=cnt;for(int k=0;k<m;k++){bestin[k]=in[k];bestlam[k]=lam[k];}}
  }
  for(int k=0;k<m;k++){in[k]=bestin[k];lam[k]=bestlam[k];} build();
  printf("p=%d m=%d cosets=%ld/%d |S|=%d e/n^2=%.4f bad=%ld  lam:",p,m,best,m,ns,ns/(2.0*p),bad());
  for(int k=0;k<m;k++) if(in[k]) printf(" C%d:%ld",k,lam[k]); printf("\n");
}
