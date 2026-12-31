"""Integer height flux and residual checks. Desktop Codex 2026-12-31."""
from collections import Counter
from check_tight_flow import maxima, smooth
from check_flat_support import transport
from fractions import Fraction


def joint(f,S,H,budget):
    n = len(f)
    edges = [(x,(x+t)%n,((t & -t).bit_length()-1,f[x]))
             for x in range(n) for t in S if f[(x+t)%n] == f[x]+1]
    edges = [(x,y,key) for x,y,key in edges if key in budget]
    rows = [[int(y == j)-int(x == j) for x,y,_ in edges]+[h]
            for j,h in enumerate(H)]
    rows += [[int(key == k) for _,_,key in edges]+[w] for k,w in budget.items()]
    m, p = len(rows), len(edges)
    tab = [[Fraction(a*(1 if row[-1] >= 0 else -1)) for a in row[:-1]]+
           [Fraction(i == j) for j in range(m)]+[Fraction(abs(row[-1]))]
           for i,row in enumerate(rows)]
    basis = list(range(p,p+m))
    while True:
        col = next((j for j in range(p+m) if sum(r[j] for r,b in zip(tab,basis)
                    if b >= p) > int(j >= p)), None)
        if col is None:
            break
        i = min((i for i in range(m) if tab[i][col] > 0),
                key=lambda i: (tab[i][-1]/tab[i][col],basis[i]))
        v = [a/tab[i][col] for a in tab[i]]
        tab = [v if j == i else [a-r[col]*b for a,b in zip(r,v)]
               for j,r in enumerate(tab)]
        basis[i] = col
    if any(r[-1] for r,b in zip(tab,basis) if b >= p):
        return False
    sol = {b:r[-1] for r,b in zip(tab,basis)}
    assert min(sol.values()) >= 0
    assert all(sum(a*sol.get(i,0) for i,a in enumerate(r[:-1])) == r[-1] for r in rows)
    return True


def by_cost(f,labels,H,cost):
    # Start from any feasible flow, then cancel improving residual cycles.
    E,W = transport(f,labels,H)
    n = len(f)
    while True:
        arcs = [(x,y,cost(x,y,t)) for (x,y),t in E.items()]
        arcs += [(y,x,-v) for x,y,v in arcs if W[x,y]]
        d, pred = [0]*n, {}
        for _ in range(n):
            last = None
            for x,y,v in arcs:
                if d[y] < d[x]+v:
                    d[y] = d[x]+v
                    pred[y] = x
                    last = y
            if last is None:
                return E,W
        for _ in range(n):
            last = pred[last]
        cycle = []
        j = last
        while True:
            cycle.append((pred[j],j))
            j = pred[j]
            if j == last:
                break
        assert sum(cost(x,y,E[x,y]) if (x,y) in E else -cost(y,x,E[y,x])
                   for x,y in cycle) > 0
        amount = min(W[y,x] for x,y in cycle if (x,y) not in E)
        for x,y in cycle:
            if (x,y) in E:
                W[x,y] += amount
            else:
                W[y,x] -= amount


def check(f, S, stats):
    n = len(f)
    loads = Counter()
    budget = Counter()
    for i in range(n.bit_length()-1):
        s = min(t for t in S if t and t % (2 << i) == 1 << i)
        def visit(g):
            m = len(g)
            d = m//2
            if d == 1 << i:
                values = [(x,(x+d) % m) for x in range(m)
                          if g[(x+d) % m] == g[x]+1]
                return [(x,y,len(values)*(n//m)) for x,y in values]
            l = [min(g[x],g[x+d]) for x in range(d)]
            u = [max(g[x],g[x+d]) for x in range(d)]
            result = []
            taken = set()
            for child in (l,u):
                for x,y,w in visit(child):
                    options = [a for a in (x,x+d) if a not in taken and
                               g[a] == child[x] and g[(a+s) % m] == child[y]]
                    # The equal-source case with two demands has two choices.
                    assert options
                    a = options[0]
                    taken.add(a)
                    result.append((a,(a+s) % m,w))
            return result
        for x,y,w in visit(f):
            assert f[y] == f[x]+1 and w*2 <= n
            loads[x] -= w
            loads[y] += w
            budget[i,f[x]] += w
    errors = Counter()
    for x,h in enumerate(f):
        e = loads[x]-(n*h-sum(f))
        errors[h] += e
        stats['nonzero'] += int(e != 0)
    assert all(a == 0 for a in errors.values())
    H = [n*a-sum(f) for a in f]
    if f[0] == min(f):
        ok = joint(f,S,H,budget)
        stats['joint' if ok else 'infeasible'] += 1
        if not ok and stats['infeasible'] == 1:
            print(f,budget)
    # Is each prescribed class individually feasible?
    for (i,a), w in budget.items():
        labels = sorted(S-{0})
        for sign in (-1,1):
            def cost(x,y,t):
                return sign*int(f[x] == a and t % (2 << i) == 1 << i)
            E, W = by_cost(f,labels,H,cost)
            cap = sum(cost(x,y,t)*W[x,y] for (x,y),t in E.items())
            if cap < sign*w:
                if not stats['capacity']:
                    print('capacity',f,i,a,w,sign,cap)
                stats['capacity'] += 1
    for x,h in enumerate(f):
        for sign in (-1,1):
            levels = [j for j in range(n) if f[j] == h]
            v = [sign*(len(levels)*int(j == x)-int(j in levels)) for j in range(n)]
            cost = 0
            for (i,a), w in budget.items():
                cost += w*max(v[(j+t) % n]-v[j] for j in range(n) if f[j] == a
                              for t in S if t % (2 << i) == 1 << i and
                              f[(j+t) % n] == a+1)
            if cost < 0:
                if not stats['failed']:
                    print('witness',f,x,sign,cost,budget)
                stats['failed'] += 1
    stats['cases'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in (4,8,16):
        S = {0} | {x % n for x in smooth(n)}
        _, fs = maxima(n,S)
        for f in fs:
            for d in range(n):
                check(f[d:]+f[:d], S, stats)
    print(stats)
    assert stats['infeasible'] == 0
    example = (0,0,1,1,1,1,1,2)
    labels = set(range(6))
    assert example in maxima(8,labels)[1]
    other = Counter()
    check(example,labels,other)
    assert other['infeasible'] == 1 and other['failed'] and not other['capacity']
