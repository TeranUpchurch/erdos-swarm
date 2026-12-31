"""Check the two elementary cuts bounding a component's label total."""
from collections import Counter
from check_tight_flow import maxima,smooth

def check(f,S):
    n=len(f)
    G=range(n)
    H=[n*t-sum(f) for t in f]
    B={s:{i for i in G if f[(i+s)%n]==f[i]+1} for s in S}
    edges={(i,(i+s)%n) for s in B for i in B[s]}
    stats=Counter()
    for s in S:
        left=B[s].copy()
        while left:
            C={left.pop()}
            while True:
                new={i for i in left if any((i,j) in edges or (j,i) in edges for j in C)}
                if not new:break
                left-=new
                C|=new
            T={(i+s)%n for i in C}
            assert all((j not in C or i in C) and (i not in T or j in T) for i,j in edges)
            c=len(C)
            assert abs(2*sum(H[i] for i in C)+n*c)<=c*c
            stats['components']+=1
            if (2*s)%n not in S:continue
            # Binary dual potentials that rise across the requested edges
            # need not optimize the LP, but C and T give two candidates.
            dual=min(-sum(H[i] for i in C),sum(H[i] for i in T))
            assert 2*dual<=n*c
            stats['equality']+=2*dual==n*c
    return stats

if __name__=='__main__':
    stats=Counter()
    for n in (4,8,16):
        for S in (set(smooth(n))-{n},{0}|{2**i for i in range(n.bit_length()-1)}):
            for f in maxima(n,S)[1]:
                stats.update(check(f,S))
    print(stats)
