"""Cut certificates on binary crossing histories, desktop Codex 2027-01-02."""
from check_chain_sort import chains, smooth, maxima
from collections import Counter


def history(f,L):
    n=len(f)
    bit=[n*x<sum(f) for x in f]
    p=list(range(n))
    for s in L:
        for C in chains(f,s):
            for i in range(1,len(C)):
                for j in range(i,0,-1):
                    x,y=C[j-1:j+1]
                    a,b=p[x],p[y]
                    if not bit[a] or bit[b]: break
                    yield a,b,s
                    p[x],p[y]=b,a


def check(f,L,stats):
    n=len(f)
    E=list(history(f,L))
    pos=list(range(n))
    S=set(L)|{0}
    labels=[set() for _ in f]
    for a,b,s in E:
        labels[a].add(s)
        labels[b].add(s)
    for a,b,s in E:
        assert all(2*t%n not in S for t in (labels[a]&labels[b])-{s})
    for k in range(len(E)+1):
        h=[f[x] for x in pos]
        for mode in range(2):
            inc=[0]*n
            out=[0]*n
            total=0
            for i,(a,b,s) in enumerate(E):
                if mode and i%3==1: continue
                if i<k: a,b=b,a
                assert h[a]<h[b]
                out[a]+=1
                inc[b]+=1
                total+=h[b]-h[a]
            assert 2*total>=sum(x*x+y*y for x,y in zip(inc,out))
            assert sum((x-y)*z for x,y,z in zip(inc,out,h))==total
            stats["subgraphs"]+=1
        if k<len(E):
            a,b,s=E[k]
            assert (pos[a]+s)%n==pos[b]
            pos[a],pos[b]=pos[b],pos[a]
        stats["cuts"]+=1


if __name__=="__main__":
    stats=Counter()
    for n in (4,8,16,32,64,128):
        S=smooth(n)-{n}
        L=sorted(S-{0},key=lambda t:(-(t&-t),t))
        f=[n]*n
        f[0]=0
        while True:
            z=[min(f[x],1+min(f[(x-s)%n] for s in S)) for x in range(n)]
            if f==z: break
            f=z
        for i in range(len(L)):
            T=L[i:]+L[:i]
            check(f,T,stats)
            if n<=16:
                for g in maxima(n,S)[1]:
                    check(g,T,stats)
                    check(g,T[::-1],stats)
    print(stats)
