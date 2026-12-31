"""Exact maximum for the forbidden pair-sum problem at small dyadic orders."""


def solve(k):
    L = 2**k
    stop = (k+1)*L
    gens = {L}
    for a in range(2*k+1):
        s = 2**a
        while L+s<=stop:
            gens.add(L+s)
            s *= 3
    semigroup = {0}
    for n in range(1,stop+1):
        if any(n-t in semigroup for t in gens):
            semigroup.add(n)
    assert all(n in semigroup for n in range(k*L,stop))
    dist = [min(n for n in semigroup if n%L==i) for i in range(L)]
    verts = [a for a in range(k*L//2) if 2*a+1 not in semigroup]
    allowed = {a:{b for b in verts if b!=a and a+b+1 not in semigroup} for a in verts}
    best = set(range(L//2))
    calls = 0

    def search(pool, chosen):
        nonlocal best,calls
        calls += 1
        if len(chosen)>len(best):
            best = chosen.copy()
        # Greedy proper coloring bounds the size of any remaining clique.
        remaining = pool.copy()
        color = 0
        order = []
        while remaining:
            color += 1
            part = remaining.copy()
            while part:
                v = min(part)
                order.append((v,color))
                remaining.remove(v)
                part.remove(v)
                part -= allowed[v]
        for v,bound in reversed(order):
            if len(chosen)+bound<=len(best):
                return
            pool.remove(v)
            search(pool & allowed[v],chosen|{v})

    search(set(verts),set())
    assert all(a+b+1 not in semigroup for a in best for b in best)
    assert all(a-t in best for a in best for t in gens if a>=t)
    counts = [sum(a%L==i for a in best) for i in range(L)]
    for i,u in enumerate(counts):
        for j,v in enumerate(counts):
            if u*v:
                assert i+j+1+L*(u+v-2)<dist[(i+j+1)%L]
    # Check the self-conjugate partition's hook lengths independently.
    arms = sorted(best,reverse=True)
    r = len(arms)
    rows = [a+i+1 for i,a in enumerate(arms)]
    rows += [sum(x>=j for x in rows) for j in range(r+1,rows[0]+1)]
    assert sum(rows)==sum(2*a+1 for a in best)
    assert all(rows[i]+rows[j]-i-j-1 not in gens
               for i in range(len(rows)) for j in range(rows[i]))
    print(L,len(verts),len(best),calls,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(1,11):
        solve(k)
