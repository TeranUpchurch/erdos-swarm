"""Desktop Codex, 2027-01-02. Rank budget during unit-swap stages."""
from check_chain_sort import chains, sort, smooth, maxima
from itertools import permutations
from collections import Counter


def rank(L):
    basis = {}
    for i in L:
        while i:
            k = i.bit_length()
            if k not in basis:
                basis[k] = i
                break
            i ^= basis[k]
    return len(basis)


def check(f,L,stats):
    n = len(f)
    v = [-x for x in f]
    def active(w,x):
        return {t for t in L if f[(x+t)%n]==f[x]+1 and w[x]>w[(x+t)%n]}
    A = [active(v,x) for x in range(n)]
    for s in L:
        C = list(chains(f,s))
        z = sort(v,C)
        B = [active(z,x) for x in range(n)]
        cost = 0
        for line in C:
            for i,x in enumerate(line):
                if v[x]>z[x]:
                    y = line[i+1]
                    assert s in A[x] and B[y]<=A[x]-{s} and B[x]<=A[y]
                    cost += rank(B[y]|{s})-rank(B[y])
                    stats["swaps"] += 1
                if v[x]!=z[x]: continue
                if i and v[line[i-1]]==z[line[i-1]]==v[x]: continue
                j = i+1
                while j<len(line) and v[line[j]]==z[line[j]]==v[x]:
                    j += 1
                D = line[i:j]
                assert all(B[r]>=B[t] for r,t in zip(D,D[1:]))
                for t in L:
                    assert sum(t in B[r] for r in D)<=sum(t in A[r] for r in D)
                stats["blocks"] += 1
        assert sum(map(rank,B))+cost<=sum(map(rank,A))
        stats["charged"] += cost
        stats["stages"] += 1
        A,v = B,z


if __name__=='__main__':
    stats = Counter()
    for n in (4,8,16):
        S = smooth(n)-{n}
        L = sorted(t for t in S if 0<t<=n//2)
        M = sorted((t for t in S if n<2*t and 4*t<=3*n),reverse=True)
        for f in maxima(n,S)[1]:
            for P in permutations(L):
                check(f,list(P)+M,stats)
    print(stats)
