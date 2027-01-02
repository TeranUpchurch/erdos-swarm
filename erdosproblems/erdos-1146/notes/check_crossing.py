"""Binary crossing identity, desktop Codex 2027-01-02."""
from check_chain_sort import chains, smooth, maxima
from collections import Counter


def check(f,L,stats,optimal=True):
    n = len(f)
    p = list(range(n))
    bit = [n*x<sum(f) for x in f]
    deg = [0]*n
    edges = {}
    for s in L:
        for C in chains(f,s):
            for i in range(1,len(C)):
                for j in range(i,0,-1):
                    x,y = C[j-1:j+1]
                    a,b = p[x],p[y]
                    if not bit[a] or bit[b]: break
                    assert (a,b) not in edges
                    assert f[b]-f[a]==deg[a]+deg[b]+1
                    edges[a,b] = deg[a]+deg[b]+1
                    deg[a]+=1
                    deg[b]+=1
                    p[x],p[y]=b,a
    end = [0]*n
    for x,a in enumerate(p):
        end[a]=f[x]
        assert abs(end[a]-f[a])==deg[a]
    for (a,b),d in edges.items():
        assert end[a]-end[b]==deg[a]+deg[b]-d
    assert 2*sum(edges.values())==sum(t*t for t in deg)
    if optimal:
        assert 2*n*len(edges)>=sum(abs(n*t-sum(f)) for t in f)
    stats["passes"]+=1
    stats["edges"]+=len(edges)


if __name__=='__main__':
    stats=Counter()
    for n in (4,8,16,32,64,128):
        S=smooth(n)-{n}
        L=sorted(S-{0})
        f=[n]*n
        f[0]=0
        while True:
            z=[min(f[(x-s)%n] for s in S|{0}) for x in range(n)]
            z=[min(a,b+1) for a,b in zip(f,z)]
            if f==z:break
            f=z
        for i in range(len(L)):
            T=L[i:]+L[:i]
            check(f,T,stats,False)
            if n<=16:
                for g in maxima(n,S)[1]:
                    check(g,T,stats)
                    check(g,T[::-1],stats)
    print(stats)
