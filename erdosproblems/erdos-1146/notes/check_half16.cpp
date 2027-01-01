// Exhaust order 16 with all binary steps. Desktop Codex, 2027-01-01.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;
constexpr int n=16, base=1|2|4|16|256, all=(1<<n)-1;
int f[n], best[1<<n], bad[1<<n];
long long tests, fails, lists;
long long nonbinary, nonbinary_tests;
long long joint, joint_tall;

bool feasible(int S,int b,int sum,int &cut,bool clique=false){
    int h[n], edges[n]={}, used[n][n]={};
    for(int i=0;i<n;i++){
        int assigned=clique ? 2*(3*f[i]-f[i^8]-f[i^4]-f[i^12]) : b*(f[i]-f[i^8]);
        h[i]=n*f[i]-sum-assigned;
        for(int j=0;j<n;j++)
            if((clique ? i%4!=j%4 : (i^8)!=j) && f[j]==f[i]+1 && (S>>((j-i+16)%16)&1))
                edges[i]|=1<<j;
    }
    for(;;){
        int pred[n], q[n], tail=0, sink=-1;
        cut=0;
        for(int i=0;i<n;i++) if(h[i]<0){
            pred[i]=-1; q[tail++]=i; cut|=1<<i;
        }
        if(!tail) return true;
        for(int head=0;head<tail && sink<0;head++){
            int x=q[head];
            for(int a=edges[x]&~cut;a;a&=a-1){
                int y=__builtin_ctz(a);
                pred[y]=x; q[tail++]=y; cut|=1<<y;
                if(h[y]>0){sink=y; break;}
            }
        }
        if(sink<0){
            int total=0;
            for(int i=0;i<n;i++) if(cut>>i&1) total+=h[i];
            assert(total<0);
            return false;
        }
        int t=h[sink], x=sink;
        while(pred[x]>=0){
            int p=pred[x];
            if(f[p]>f[x]) t=min(t,used[x][p]);
            x=p;
        }
        t=min(t,-h[x]); assert(t>0);
        h[x]+=t; h[sink]-=t;
        for(int y=sink;pred[y]>=0;y=pred[y]){
            int p=pred[y];
            if(f[p]<f[y]){used[p][y]+=t; edges[y]|=1<<p;}
            else if(!(used[y][p]-=t)) edges[p]&=~(1<<y);
        }
    }
}

void visit(int i,int pass,int sum,int sq,int S){
    if(i<n){
        int lo=0, hi=__builtin_popcount(i);
        for(int s:{1,2,4,8}){
            if(i>=s) hi=min(hi,f[i-s]+1);
            if(i+s>=n) lo=max(lo,f[i+s-n]-1);
        }
        for(f[i]=lo;f[i]<=hi;f[i]++){
            int mask=S;
            for(int j=0;j<i;j++){
                if(f[i]>f[j]+1) mask&=~(1<<(i-j));
                if(f[j]>f[i]+1) mask&=~(1<<(n+j-i));
            }
            assert((mask&base)==base);
            visit(i+1,pass,sum+f[i],sq+f[i]*f[i],mask);
        }
        return;
    }
    int val=n*sq-sum*sum;
    if(!pass){++lists; best[S]=max(best[S],val); return;}
    if(best[S]!=val) return;
    int b=0;
    for(int x=0;x<8;x++) b+=f[x]!=f[x+8];
    constexpr int extra=(1<<3)|(1<<6)|(1<<9)|(1<<12);
    if(3*b<=n && (S&extra)!=extra) return;
    for(int T=S;;T=(((T^base)-1)&S)|base){
        if(best[T]==val && (T&extra)==extra){
            int cut;
            ++joint;
            joint_tall+=*max_element(f,f+n)>1;
            if(!feasible(T,b,sum,cut,true)) std::abort();
        }
        if(best[T]==val && 3*b>n){
            int cut;
            ++tests;
            bool tall=*max_element(f,f+n)>1;
            nonbinary_tests+=tall;
            if(!feasible(T,b,sum,cut)){
                if(!fails || (tall && !nonbinary)) {
                    cout<<"first "<<T<<" "<<val<<" "<<cut<<" ";
                    for(int x:f)cout<<x;
                    cout<<endl;
                }
                ++fails; ++bad[T];
                nonbinary+=tall;
            }
        }
        if(T==base) break;
    }
}
int main(){
    visit(1,0,0,0,all);
    for(int i=0;i<n;i++) for(int S=0;S<=all;S++)
        if(!(S>>i&1)) best[S]=max(best[S],best[S|(1<<i)]);
    visit(1,1,0,0,all);
    int families=0, doubling=0, smooth=0;
    for(int S=base;S<=all;S++) if(bad[S]){
        ++families;
        bool closed=true;
        for(int s=1;s<8;s++) if((S>>s&1)&&!(S>>(2*s)&1)) closed=false;
        if(closed) ++doubling;
        if(S==(base|8|64|512|4096)) ++smooth;
    }
    cout<<"lists tests fails families doubling smooth"<<endl;
    cout<<lists<<" "<<tests<<" "<<fails<<" "<<families<<" "<<doubling<<" "<<smooth<<endl;
    cout<<"nonbinary tests and failures "<<nonbinary_tests<<" "<<nonbinary<<endl;
    assert(lists==57082 && tests==449721 && fails==10248);
    assert(families==48 && doubling==24 && !smooth);
    assert(nonbinary_tests==4281 && nonbinary==8);
    cout<<"smooth supersets joint tests "<<joint<<" tall "<<joint_tall<<endl;
    assert(joint==412195 && joint_tall==355);
}
