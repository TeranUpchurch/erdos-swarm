// Enumerate closed forbidden pairs, translating the smaller side to contain 0.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
using U=std::uint64_t;
struct Scan {
    int n,num=1,den=1;
    U allow[64]{},all,winner=0,partner=0,visits=0;
    explicit Scan(int k):n(k),all(~U(0)>>(64-k)){
        for(int i=0;i<n;i++){
            allow[i]=all^(U(1)<<i);
            for(int p=1;p<n;p*=2) for(int s=p;s<n;s*=3)
                allow[i]&=~(U(1)<<((i+s)%n));
        }
    }
    U close(U x) const {
        U z=0;
        for(int i=0;i<n;i++) if(!(x&~allow[i])) z|=U(1)<<i;
        return z;
    }
    void visit(U z,U x,int start){
        int a=std::popcount(z), b=std::popcount(x);
        if(a>b) return;
        ++visits;
        int d=std::min(b,n-b), e=n-a-b;
        if(e*den<num*d){num=e; den=d; winner=z; partner=x;}
        if(start==64) return;
        U rest=(all&~z)&(~U(0)<<start);
        while(rest){
            int i=std::countr_zero(rest);
            rest&=rest-1;
            U y=x&allow[i];
            if(std::popcount(y)<=a) continue;
            U t=close(y);
            if((t&~z)&((U(1)<<i)-1)) continue;
            visit(t,y,i+1);
        }
    }
    void run(){
        visit(close(allow[0]),allow[0],1);
        if(winner){
            U z=close(partner),x=all;
            for(int i=0;i<n;i++) if(z>>i&1) x&=allow[i];
            assert(z==winner && x==partner);
        }
        std::cout<<n<<" "<<num<<"/"<<den<<" "<<visits<<" "<<winner<<" "<<partner<<std::endl;
    }
};
int main(){for(int n:{8,16,32,64}) Scan(n).run();}
