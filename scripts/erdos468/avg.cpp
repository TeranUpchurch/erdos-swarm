// Erdos 468(a): A(x) = sum_{m<=x} |D'_m| = |U_{m<=x} D_m|, zero fraction, records.
// Segmented factorisation; bitset over values (<= sigma(m)-1).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10); double SIGMAX=6.0; u64 NB=(u64)(SIGMAX*X)+64;
  vector<u64> bits(NB/64+1,0);
  u64 R=(u64)sqrtl((long double)X)+2; vector<char> isc(R+1,0); vector<u64> pr;
  for(u64 i=2;i<=R;i++) if(!isc[i]){pr.push_back(i); for(u64 j=i*i;j<=R;j+=i) isc[j]=1;}
  const u64 B=1<<20; vector<u64> rem(B); vector<array<u64,24>> fp(B); vector<array<uint8_t,24>> fe(B); vector<uint8_t> nf(B);
  u64 A=0, zeros=0, nextck=1000; int rec=0; vector<u64> dv; dv.reserve(1<<16);
  auto t0=chrono::steady_clock::now();
  for(u64 L=1; L<=X; L+=B){
    u64 H=min(X+1,L+B);
    for(u64 m=L;m<H;m++){rem[m-L]=m; nf[m-L]=0;}
    for(u64 p:pr){ if(p*p>=H) break; u64 s=((L+p-1)/p)*p;
      for(u64 m=s;m<H;m+=p){u64 i=m-L; uint8_t e=0; while(rem[i]%p==0){rem[i]/=p;e++;} fp[i][nf[i]]=p; fe[i][nf[i]]=e; nf[i]++;}}
    for(u64 m=max<u64>(L,2);m<H;m++){u64 i=m-L;
      if(rem[i]>1){fp[i][nf[i]]=rem[i]; fe[i][nf[i]]=1; nf[i]++;}
      dv.clear(); dv.push_back(1);
      for(int k=0;k<nf[i];k++){size_t c=dv.size(); u64 pk=1; for(int e=0;e<fe[i][k];e++){pk*=fp[i][k]; for(size_t j=0;j<c;j++) dv.push_back(dv[j]*pk);}}
      sort(dv.begin(),dv.end()); u64 s=0; int nw=0;
      for(size_t j=1;j<dv.size();j++){s+=dv[j]; if(s>=NB){printf("ERROR overflow m=%llu\n",(unsigned long long)m); return 1;} u64 w=s>>6, b=1ULL<<(s&63); if(!(bits[w]&b)){bits[w]|=b; nw++;}}
      A+=nw; if(!nw) zeros++;
      if(nw>rec){rec=nw; printf("RECORD n=%llu new=%d\n",(unsigned long long)m,nw); fflush(stdout);}
      if(m==nextck||m==X){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        printf("CK x=%llu A/x=%.6f zerofrac=%.6f rec=%d t=%.0fs\n",(unsigned long long)m,(double)A/m,(double)zeros/m,rec,el); fflush(stdout);
        nextck = m*2; }
    }
  }
}
