// weighted local search: find <=K sets covering all rows. universe = Fano + ports + mixed gadget
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
int main(int argc,char**argv){
  int nports=atoi(argv[1]), w=atoi(argv[2]), K=atoi(argv[3]); unsigned seed=atoi(argv[4]); double secs=atof(argv[5]);
  int n=7+w; vector<int>PA,PB; if(argc>6){for(char*p=strtok(argv[6],",");p;p=strtok(0,",")){int a,b;sscanf(p,"%d-%d",&a,&b);PA.push_back(a);PB.push_back(b);}} else for(int i=0;i<nports;i++){PA.push_back(2*i);PB.push_back(2*i+1);} nports=PA.size(); int L[7][3]={{0,1,3},{1,2,4},{2,3,5},{3,4,6},{0,4,5},{1,5,6},{0,2,6}};
  vector<u> rows,sets;
  for(u c=0;c<(1u<<n);c++){ if((c>>7)&1) continue;
    bool fr=0,fb=0,xr=0,xb=0; for(auto&l:L){u m=1u<<l[0]|1u<<l[1]|1u<<l[2]; if((c&m)==m)fr=1; if(!(c&m))fb=1;}
    for(int i=0;i<nports;i++){u m=1u<<(7+PA[i])|1u<<(7+PB[i]); if((c&m)==m)xr=1; if(!(c&m))xb=1;}
    if(!((fr&&xr)||(fb&&xb))) rows.push_back(c); }
  for(u s=0;s<(1u<<n);s++) if(__builtin_popcount(s)==5 && (s>>7)) sets.push_back(s);
  int R=rows.size(),S=sets.size();
  vector<vector<int>> SR(S),RS(R);
  for(int j=0;j<S;j++) for(int i=0;i<R;i++){u t=rows[i]&sets[j]; if(t==0||t==sets[j]){SR[j].push_back(i);RS[i].push_back(j);}}
  fprintf(stderr,"R=%d S=%d built\n",R,S);
  mt19937 rng(seed);
  vector<int> wt(R,1),cnt(R,0),xr_(R,0),unc,pos(R,-1); vector<long long> gain(S,0),loss(S,0),age(S,0); vector<char> in(S,0); vector<int> sol;
  for(int i=0;i<R;i++){pos[i]=unc.size();unc.push_back(i);for(int j:RS[i])gain[j]++;}
  auto add=[&](int s){in[s]=1;sol.push_back(s);
    for(int i:SR[s]){ if(cnt[i]==0){int p=pos[i],l=unc.back();unc[p]=l;pos[l]=p;unc.pop_back();pos[i]=-1; for(int j:RS[i])gain[j]-=wt[i]; loss[s]+=wt[i];}
      else if(cnt[i]==1) loss[xr_[i]]-=wt[i];
      cnt[i]++; xr_[i]^=s; }};
  auto rem=[&](int s){in[s]=0;sol.erase(find(sol.begin(),sol.end(),s));
    for(int i:SR[s]){cnt[i]--; xr_[i]^=s;
      if(cnt[i]==0){pos[i]=unc.size();unc.push_back(i);for(int j:RS[i])gain[j]+=wt[i]; loss[s]-=wt[i];}
      else if(cnt[i]==1) loss[xr_[i]]+=wt[i]; }};
  auto t0=chrono::steady_clock::now(); size_t best=R; long long it=0,last=-1;
  while(1){ it++;
    while((int)sol.size()<K && !unc.empty()){ int b=-1;double bv=-1; for(int j=0;j<S;j++) if(!in[j]&&gain[j]*(1+0.05*(rng()%1000)/1000.0)>bv){bv=gain[j]*(1+0.05*(rng()%1000)/1000.0);b=j;} add(b);age[b]=it; }
    if(unc.size()<best){best=unc.size(); fprintf(stderr,"it=%lld size=%zu uncovered=%zu t=%.0f\n",it,sol.size(),best,chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
    if(unc.empty()){ printf("SOLUTION %zu:",sol.size()); for(int s:sol){printf(" [");for(int v=0;v<n;v++)if(sets[s]>>v&1)printf("%d,",v);printf("]");} printf("\n"); return 0;}
    // remove min loss (not just added)
    int b=-1;double bv=1e300; for(int s:sol){ if(s==last)continue; double v=loss[s]; if(v<bv||(v==bv&&age[s]<age[b])){bv=v;b=s;} }
    rem(b);age[b]=it;
    int r=unc[rng()%unc.size()]; int a=-1; long long g=-1; for(int j:RS[r]) if(!in[j]&&j!=b&&(gain[j]>g||(gain[j]==g&&age[j]<age[a]))){g=gain[j];a=j;}
    add(a);age[a]=it;last=a;
    for(int i:unc){wt[i]++; for(int j:RS[i])gain[j]++;}
    if(it%100==0 && chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs) break;
  }
  printf("FAIL K=%d best_uncovered=%zu iters=%lld\n",K,best,it);
}
