// For prime p, index m, coset set I (C0 and C_{m/2} etc via -H), scan all lam for S=H u -H (m with |H| odd).
#include <stdio.h>
#include <stdlib.h>
int p,m,g,cos_[20000],in[64],h[20000],list[20000],ns,rep[64];
static inline int md(long x){x%=p; return x<0?x+p:x;}
long pw(long b,long e){long r=1;b%=p;while(e){if(e&1)r=r*b%p;b=b*b%p;e>>=1;}return r;}
long bad(){long t=0; for(int i=0;i<m;i++) if(in[i]){int s1=rep[i];
 for(int a=0;a<ns;a++){int s2=list[a]; if(md(s1+s2)==0) continue;
  for(int b=0;b<ns;b++){int s3=list[b]; if(md(s2+s3)==0) continue; int s4=md(-(long)(s1+s2+s3)); if(!s4||!in[cos_[s4]]) continue;
   int c1=h[s1],c2=md(s1+h[s2]),c3=md((long)s1+s2+h[s3]),c4=md((long)s1+s2+s3+h[s4]);
   if(c1==c2||c1==c3||c1==c4||c2==c3||c2==c4||c3==c4) return 1;}}} return 0;}
int main(int argc,char**argv){p=atoi(argv[1]);m=atoi(argv[2]);
 for(g=2;;g++){int ok=1;for(int q=2;q<p;q++) if((p-1)%q==0){int isp=1;for(int r=2;r*r<=q;r++) if(q%r==0){isp=0;break;} if(isp&&pw(g,(p-1)/q)==1){ok=0;break;}} if(ok)break;}
 long x=1; for(int k=0;k<p-1;k++){cos_[x]=k%m; if(k<m) rep[k]=x; x=x*g%p;}
 int nH=cos_[p-1]; // coset of -1
 for(int i=0;i<m;i++) in[i]=0; in[0]=1; in[nH]=1;
 ns=0; for(int s=1;s<p;s++) if(in[cos_[s]]) list[ns++]=s;
 printf("p=%d m=%d (-1 in C%d) good lam:",p,m,nH); int cnt=0;
 for(long L=0;L<p;L++){ for(int a=0;a<ns;a++){int s=list[a]; h[s]= cos_[s]==0? md(L*s): md((1-L)*s);} if(!bad()){cnt++; printf(" %ld",L);} }
 printf("  [%d good]\n",cnt);}
