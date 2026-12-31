// Erdos 468: D_n = prefix sums of divisors >1 of n (n included).
// Part (a): newcount(n) for n<=A. Part (b): f(N) for N<=X using m<=M.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  uint32_t A=atol(argv[1]), X=atol(argv[2]), M=atol(argv[3]);
  uint32_t *spf=calloc(M+1,4);
  for(uint32_t i=2;i<=M;i++) if(!spf[i]) for(uint64_t j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
  uint64_t SB=(uint64_t)A*8; uint8_t *seen=calloc(SB/8+1,1);
  uint32_t *f=calloc(X+1,4);
  uint64_t div[20000]; uint32_t hist[64]={0}; uint64_t sumnew=0, zeros=0;
  uint32_t rec=0; uint64_t zp=0, zcomp=0;
  FILE*fz=fopen("zeros_small.txt","w");
  for(uint32_t m=2;m<=M;m++){
    int nd=1; div[0]=1; uint32_t t=m;
    while(t>1){uint32_t p=spf[t],e=0; while(t%p==0){t/=p;e++;}
      int cur=nd; uint64_t pk=1; for(uint32_t k=1;k<=e;k++){pk*=p; for(int i=0;i<cur;i++) div[nd++]=div[i]*pk;}}
    qsort(div,nd,8,cmp);
    uint64_t s=0; int nw=0;
    for(int i=1;i<nd;i++){ s+=div[i];
      if(m<=A){ if(s<SB && !(seen[s>>3]&(1<<(s&7)))){seen[s>>3]|=1<<(s&7);nw++;} }
      if(s<=X){ if(!f[s]) f[s]=m; } else if(m>A) break;
    }
    if(m<=A){ hist[nw<63?nw:63]++; sumnew+=nw; if(!nw){zeros++; if(nd==2)zp++; else zcomp++; if(m<2000) fprintf(fz,"%u ",m);}
      if(nw>rec){rec=nw; printf("record new=%d at n=%u\n",nw,m);}
      if((m&(m-1))==0 || m==A) printf("n=%u avg=%.4f zerofrac=%.4f (prime %llu comp %llu)\n",m,(double)sumnew/m,(double)zeros/m,(unsigned long long)zp,(unsigned long long)zcomp);
    }
  }
  fclose(fz);
  printf("hist:"); for(int i=0;i<30;i++) printf(" %d:%u",i,hist[i]); printf("\n");
  // f stats
  uint32_t ths[]={1000,10000,100000,1000000,10000000};
  double ds[]={0.1,0.25,0.5,1,2,5,10};
  for(int a=0;a<5;a++){ uint32_t T=ths[a]; if(T>X) break; uint64_t und=0, c[7]={0};
    for(uint32_t N=T/2;N<=T;N++){ if(!f[N]){und++; continue;} for(int k=0;k<7;k++) if(f[N]<=ds[k]*N) c[k]++; }
    printf("N in [%u,%u]: f>M:%llu",T/2,T,(unsigned long long)und);
    for(int k=0;k<7;k++) printf("  P(f<=%.2fN)=%.4f",ds[k],(double)c[k]/(T/2+1)); printf("\n"); }
  FILE*ff=fopen("f.bin","wb"); fwrite(f,4,X+1,ff); fclose(ff);
  return 0;
}
