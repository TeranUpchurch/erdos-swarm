// Erdos 458 sweep: for every prime power m=q^e (e>=2) <= N, find prev prime p<m.
// Group powers by p (same prime gap). Counterexample iff prod of bases q >= p.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static uint64_t mulmod(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powmod(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){
  if(n<2)return 0; static const uint64_t sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  uint64_t d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){uint64_t x=powmod(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;
    for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}} if(!ok)return 0;}
  return 1;}
typedef struct{uint64_t p,q,m;}E;
static int cmp(const void*a,const void*b){const E*x=a,*y=b;return x->p<y->p?-1:x->p>y->p;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); uint64_t R=(uint64_t)sqrtl((long double)N)+2;
  char*c=calloc(R+1,1); for(uint64_t i=2;i<=R;i++) if(!c[i]) for(uint64_t j=i*i;j<=R;j+=i)c[j]=1;
  size_t cap=1<<20,n=0; E*a=malloc(cap*sizeof(E));
  for(uint64_t q=2;q<=R;q++) if(!c[q]){ u128 m=(u128)q*q; while(m<=N){
      if(n==cap){cap*=2;a=realloc(a,cap*sizeof(E));}
      uint64_t mm=(uint64_t)m,p=mm-1; while(!isprime(p))p--; a[n].p=p;a[n].q=q;a[n].m=mm;n++; m*=q;}}
  qsort(a,n,sizeof(E),cmp);
  double best=0; uint64_t bp=0; int multi=0;
  for(size_t i=0;i<n;){size_t j=i; long double prod=1; while(j<n&&a[j].p==a[i].p){prod*=a[j].q;j++;}
    // a prime base may appear twice (q^2 and q^3 in same gap) -> lcm only gains q once per power, ratio = prod over powers of q: each power q^e in gap multiplies lcm by q. correct as is.
    if(j-i>=2)multi++;
    double r=(double)(prod/(long double)a[i].p);
    if(r>best){best=r;bp=a[i].p;}
    if(prod>=(long double)a[i].p){printf("COUNTEREXAMPLE p=%llu:",(unsigned long long)a[i].p);for(size_t t=i;t<j;t++)printf(" %llu^(%llu)",(unsigned long long)a[t].q,(unsigned long long)a[t].m);printf("\n");}
    i=j;}
  printf("N=%llu powers=%zu gaps_with_>=2_powers=%d best ratio prod/p=%.6g at p=%llu\n",(unsigned long long)N,n,multi,best,(unsigned long long)bp);
}
