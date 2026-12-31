"""Exact lexicographic transport, support closure and integer lift tests."""
from collections import Counter
from check_tight_flow import maxima,smooth

def transport(f,labels,H):
    n=len(f)
    G=range(n)
    B=4*n+1
    costs={s:B**j for j,s in enumerate(reversed(labels))}
    E={(x,(x+s)%n):s for x in G for s in labels if f[(x+s)%n]==1+f[x]}
    # Successive maximum cost augmentations in the residual graph.
    W=Counter()
    rem=H[:]
    while any(rem):
        paths={x:(0,[x]) for x in G if rem[x]<0}
        R=[(x,y,costs[s]) for (x,y),s in E.items()]
        R+=[(y,x,-costs[s]) for (x,y),s in E.items() if W[x,y]>0]
        for _ in G:
            changed=False
            for x,y,c in R:
                if x not in paths:continue
                z,p=paths[x]
                if y not in paths or z+c>paths[y][0]:
                    assert y not in p
                    paths[y]=(z+c,p+[y])
                    changed=True
            if not changed:break
        _,path=max(paths[x] for x in paths if rem[x]>0)
        edges=list(zip(path,path[1:]))
        r=min([-rem[path[0]],rem[path[-1]]]+[W[y,x] for x,y in edges if (x,y) not in E])
        for x,y in edges:
            if (x,y) in E:W[x,y]+=r
            else:W[y,x]-=r
        rem[path[0]]+=r
        rem[path[-1]]-=r
    assert all(sum(W[y,x]-W[x,y] for y in G)==H[x] for x in G)
    return E,W

def lift(f,labels,o,coordinates=False):
    n=len(f)
    G=range(n)
    H=[2*n*(n*t-sum(f))+n*int(x==o)-1 for x,t in enumerate(f)]
    E,W=transport(f,labels,H)
    S={e for e in E if W[e]}
    raw=len(S)
    while True:
        new=set()
        for x,y in S:
            for z,t in S:
                if y==z:
                    v=(t-y+x)%n
                    new.update([(x,v),(v,t)])
        assert new<=E.keys()
        if new<=S:break
        S.update(new)
    unit={s:tuple(int(t==s) for t in labels) for s in labels}
    P={o:(0,)*len(labels)}
    for _ in G:
        for x,y in S:
            v=unit[E[x,y]]
            if x in P:P.setdefault(y,tuple(i+j for i,j in zip(P[x],v)))
            if y in P:P.setdefault(x,tuple(i-j for i,j in zip(P[y],v)))
    assert len(set(P.values()))==n
    assert all(sum(P[x])==f[x]-f[o] and sum(i*s for i,s in zip(P[x],labels))%n==(x-o)%n for x in G)
    jumps=0
    for (x,y),s in E.items():
        diff=tuple(j-i for i,j in zip(P[x],P[y]))
        assert diff>=unit[s]
        if (x,y) in S:assert diff==unit[s]
        jumps+=diff>unit[s]
    for i,s in enumerate(labels):
        assert sum(P[x][i]*H[x] for x in G)==sum(W[e] for e in E if E[e]==s)
    if coordinates:return [P[x][0] for x in G]
    return Counter(cases=1,added=len(S)-raw,strict=jumps,used=len(S))

if __name__=='__main__':
    for n in (4,8,16):
        stats=Counter()
        for S in (smooth(n)-{n},{0}|{2**i for i in range(n.bit_length()-1)}):
            _,opt=maxima(n,S)
            labels=sorted(S-{0})
            for f in opt:
                for i in range(len(labels)):
                    for o in range(n):
                        stats.update(lift(f,labels[i:]+labels[:i],o))
        print(n,stats,flush=True)
