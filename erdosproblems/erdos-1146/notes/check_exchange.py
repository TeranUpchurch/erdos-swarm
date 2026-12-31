"""Exact variance exchange tests. Desktop Codex 2026-12-31."""
from check_tight_flow import maxima, smooth


def cuts(f, g, S):
    n = len(f)
    G = range(n)
    dist = [0]+[n]*(n-1)
    for _ in G:
        dist = [min([dist[x]]+[1+dist[(x-s) % n] for s in S]) for x in G]
    P = [i for i in G if g[i] > f[i]]
    E = [(x,y) for x in P for y in P if g[y] > f[x]+dist[(y-x) % n]]
    for bits in range(1 << len(P)):
        C = {x for i,x in enumerate(P) if bits >> i & 1}
        B = ({x for x,y in E if y in C} | {y for x,y in E if x in C})-C
        m = sum(g[i]-f[i] for i in C)
        assert m*(sum(g)-sum(f)-m) <= sum(
            (g[i]-f[i])*(abs(n*f[i]-sum(f))+abs(n*g[i]-sum(g))+2*m)
            for i in B)
    return 1 << len(P)


def check(f, g, S):
    n = len(f)
    G = range(n)
    A = {i for i in G if g[i] > f[i]}
    E = [(i, (i+t) % n) for i in G for t in S
         if g[(i+t) % n] > f[i]+1]
    assert all(i in A and j in A for i, j in E)
    pieces = 0
    while A:
        C = {A.pop()}
        while True:
            D = {i for i,j in E if j in C} | {j for i,j in E if i in C}
            if not D-C:
                break
            C |= D
            A -= D
        pieces += 1
        m = sum(g[x]-f[x] for x in C)
        assert m >= sum(g)-sum(f)
        for p,q in [(f,g), (g,f)]:
            u = [q[i] if i in C else p[i] for i in G]
            assert all(u[(i+t) % n] <= u[i]+1 for i in G for t in S)
            assert n*sum(x*x for x in u)-sum(u)**2 <= n*sum(x*x for x in f)-sum(f)**2
    return pieces


if __name__ == '__main__':
    total = connected = tested = 0
    for n in (4, 8, 16):
        S = {0} | {x % n for x in smooth(n)}
        _, fs = maxima(n, S)
        for f in fs:
            for b in fs:
                for d in range(n):
                    for a in (0,1,2):
                        g = tuple(b[(x+d) % n]+a for x in range(n))
                        c = check(f,g,S)
                        if n <= 8:
                            tested += cuts(f,g,S)
                        total += 1
                        if f == b and d in S and a == 1:
                            assert c == 1
                            connected += 1
    print(total, 'pairs,', tested, 'cuts and', connected, 'connected comparisons passed')
