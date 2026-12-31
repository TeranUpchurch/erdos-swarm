// Print maximal runs (start len) of >=3 consecutive Y-smooth integers in [lo,hi).
// Exact for hi <= 1e13 and Y >= 700 (ceil-weight surplus <= Omega(n) <= 43 < deficit 8*log2(Y+1)).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
int main(int argc,char**argv){
  uint64_t lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int Y=atoi(argv[3]);
  const uint64_t S=1ull<<22;
  int ps[2000],np=0; uint16_t w[2000];
  for(int i=2;i<=Y;i++){int ok=1;for(int j=2;j*j<=i;j++)if(i%j==0){ok=0;break;} if(ok){ps[np]=i;w[np]=(uint16_t)ceil(8.0*log2((double)i));np++;}}
  uint16_t *a=malloc(S*sizeof(uint16_t));
  uint64_t runStart=0, runLen=0, nruns=0;
  for(uint64_t L=lo; L<hi; L+=S){
    uint64_t R=L+S<hi?L+S:hi, len=R-L;
    memset(a,0,len*sizeof(uint16_t));
    for(int k=0;k<np;k++){
      uint64_t p=ps[k];
      for(uint64_t q=p; q<R; ){
        uint64_t st=(L+q-1)/q*q;
        for(uint64_t x=st;x<R;x+=q) a[x-L]+=w[k];
        if(q>R/p) break; q*=p;
      }
    }
    uint16_t thr=0;
    for(uint64_t i=0;i<len;i++){
      if((i&4095)==0) thr=(uint16_t)floor(8.0*log2((double)(L+i)));
      if(a[i]>=thr){ if(runLen==0) runStart=L+i; runLen++; }
      else { if(runLen>=3){printf("%llu %llu\n",(unsigned long long)runStart,(unsigned long long)runLen);nruns++;} runLen=0; }
    }
  }
  if(runLen>=3){printf("%llu %llu\n",(unsigned long long)runStart,(unsigned long long)runLen);nruns++;}
  fprintf(stderr,"done [%llu,%llu) Y=%d runs=%llu\n",(unsigned long long)lo,(unsigned long long)hi,Y,(unsigned long long)nruns);
  return 0;
}
