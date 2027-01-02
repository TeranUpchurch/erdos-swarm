"""One-pass integer sorting checks. Desktop Codex, 2027-01-02."""
from collections import Counter
from check_tight_flow import smooth, maxima


def chains(f,s):
    n = len(f)
    for x in range(n):
        if f[x] == f[(x-s)%n]+1:
            continue
        chain = [x]
        while f[(x+s)%n] == f[x]+1:
            x = (x+s)%n
            chain.append(x)
        yield chain


def sort(v,parts):
    w = v[:]
    for C in parts:
        for x,t in zip(C,sorted(v[j] for j in C)):
            w[x] = t
    return w


def test(f,L,stats):
    n = len(f)
    bound = [max(f[(x+d)%n]-f[x] for x in range(n)) for d in range(n)]
    choices = [[d for d in range(n) if f[(x+d)%n]-f[x]==bound[d]] for x in range(n)]
    v = [-t for t in f]
    cost = 0
    for i,s in enumerate(L):
        parts = list(chains(f,s))
        z = sort(v,parts)
        for c in ([0]*n,[d*7%5-2 for d in range(n)]):
            def lower(u):
                return [min(u[(x+d)%n]-c[d] for d in choices[x]) for x in range(n)]
            assert all(x>=y for x,y in zip(lower(z),sort(lower(v),parts)))
            stats['envelopes'] += 1
        for C in parts:
            for j,x in enumerate(C):
                cost += sum(max(v[y]-v[x],0) for y in C[:j])
        assert all(z[x]<=z[(x+d)%n] for x in range(n) for d in L[:i+1]
                   if f[(x+d)%n]==f[x]+1)
        assert all(z[x]-z[(x+d)%n]<=1 for x in range(n) for d in L
                   if f[(x+d)%n]==f[x]+1)
        v = z
    assert sorted(v)==sorted(-t for t in f)
    score = n*sum(x*x for x in f)-sum(f)**2
    assert score <= n*cost <= 2*score
    assert 2*cost == sum((x+y)**2 for x,y in zip(f,v))
    stats['schedules'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in (4,8,16):
        S = smooth(n)-{n}
        L = sorted(S-{0})
        for f in maxima(n,S)[1]:
            for i in range(len(L)):
                T = L[i:]+L[:i]
                test(f,T,stats)
                test(f,T[::-1],stats)
    print(stats)
