"""Exhaust height multisets and normalized leaders at order 32."""
from check_height_flux import smooth, Counter, joint


def leaders():
    n = 32
    S = smooth(n)-{n}
    G = set(range(n))
    assert G-{(x+y)%n for x in S for y in S} == {23}
    assert {(x+y+z)%n for x in S for y in S for z in S} == G
    # The only possible span-three pair is 0,23 after translation.
    forced = {(23-x)%n for x in S}
    assert not forced & S
    free = sorted(G-S-forced)
    best, winners = 256, set()  # upper bound for span at most one
    def score(f):
        nonlocal best
        val = n*sum(t*t for t in f)-sum(f)**2
        if val > best:
            winners.clear()
            best = val
        if val == best:
            winners.add(tuple(f))
    for bits in range(1 << len(free)):
        f = [1+int(i in forced) for i in range(n)]
        f[0],f[23] = 0,3
        for i,j in enumerate(free):
            f[j] += (bits >> i) & 1
        score(f)
    # Reflect and negate to put the smaller extreme set at zero height.
    # Translate a member of it to zero. Y retains all possible maxima.
    bad = [sum(1 << ((x+s)%n) for s in S) for x in range(n)]
    full = (1 << n)-1
    from itertools import combinations
    def visit(X,candidates,Y):
        a,b = X.bit_count(),Y.bit_count()
        if b < a:
            return
        target = min(b,a+n//2)
        val = n*(a+target)-(a-target)**2
        if val >= best:
            for top in combinations([i for i in G if Y >> i & 1],target):
                T = set(top)
                score([0 if X >> i & 1 else 1+int(i in T) for i in range(n)])
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            visit(X|bit,candidates,Y & ~bad[bit.bit_length()-1])
    visit(1,full-1,full ^ bad[0])
    assert best > 256
    return S,best,winners


def budgets(f):
    W = Counter()
    def visit(g):
        n = len(g)
        if n == 1:
            return
        d = n//2
        low = [min(x,y) for x,y in zip(g,g[d:])]
        high = [max(x,y) for x,y in zip(g,g[d:])]
        w = sum(high)-sum(low)
        for a,b in zip(low,high):
            assert b-a <= 1
            if b > a:
                W[d.bit_length()-1,a] += w*(len(f)//n)
        visit(low)
        visit(high)
    visit(f)
    return W


if __name__ == '__main__':
    S,score,fs = leaders()
    print(score,len(fs),Counter((f.count(0),max(f),f.count(max(f))) for f in fs))
    for f in sorted(fs):
        H = [32*a-sum(f) for a in f]
        W = budgets(f)
        assert sum(W.values()) == score
        if not joint(f,S,H,W):
            print('infeasible',f,W,flush=True)
            break
    else:
        print('joint certificates passed')
