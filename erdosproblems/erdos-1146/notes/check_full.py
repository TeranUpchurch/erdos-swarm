"""Exact checks of full lifting with positive and changing restrictions."""
from collections import Counter
from itertools import product

from check_lift import assign
from check_projection import smooth


def add(n, U, V):
    return {(u+v) % n for u in U for v in V}


def full(n, X, S, families, stats, depth):
    Y = add(n, X, S)
    # Separate left and right vertices. The matcher computes steps modulo n.
    left = {v+n for v in Y}
    for cap in range((len(Y)+len(X)-1)//len(X),len(Y)+1):
        if assign(n, X, left, S, S, cap) is not None:
            break
    steps, P = [{0}], [X]
    for _ in range(depth):
        steps.append(add(n, steps[-1], S))
        P.append(add(n, P[-1], S))

    tables = []
    for T in families:
        assert T and T <= S and 0 not in T
        price, b, matching = assign(n, X, left, S, T, cap)
        a = {v:price[v+n] for v in Y}
        C = {v for v in Y if a[v] > 0}
        V = X & add(n,C,{(-s)%n for s in T})
        assert cap*len(V) <= len(C)
        stats['positive_receiver_price'] += int(any(b.values()))
        stats['proper_exception'] += int(0<len(C)<len(Y))
        layers = [{}]
        for j in range(1,depth+1):
            edges, loads = {}, Counter()
            for v in P[j]:
                H = steps[j-1]
                h = min((r for r in H if (v-r)%n in Y), key=lambda r:(a[(v-r)%n],r))
                dest = (matching[n+(v-h)%n]+h)%n
                assert dest in P[j-1]
                assert h == min((r for r in H if (dest-r)%n in X),key=lambda r:(b[(dest-r)%n],r))
                loads[dest] += 1
                assert loads[dest] <= cap
                if (v-dest)%n not in T:
                    assert all((v-r)%n in C for r in H if (v-r)%n in Y)
                    stats["excluded"] += 1
                edges[v] = dest
                stats["edges"] += 1
            layers.append(edges)
        tables.append((T,C,layers))

    for seq in product(range(len(tables)),repeat=depth):
        out = X
        exception = set()
        endpoints = {y:y for y in Y}
        for j,idx in enumerate(seq,1):
            T,C,layers = tables[idx]
            out = add(n,out,T)
            exception |= C
            if j > 1:
                endpoints = {v:endpoints[p] for v,p in layers[j].items()}
            missed = P[j]-out
            assert all(endpoints[v] in exception for v in missed)
            assert len(missed) <= len(exception)*cap**(j-1)
            stats['bounds'] += 1
            stats['nonempty_deficits'] += int(bool(missed))
    stats['groups_and_sets'] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = Counter()
    for bits in range(64):
        S = {0,1} | {i+2 for i in range(6) if bits >> i & 1}
        families = [S-{0},{s for s in S if s and s<=4}]
        for word in range(1,256,2):
            X = {i for i in range(8) if (word >> i) & 1}
            full(8,X,S,families,stats,3)
    for k in range(4,8):
        n = 1 << k
        S = smooth(k,k)
        families = [S-{0},{s for s in S if 0<s<=n//2},{s for s in S if s and s%6==0}]
        for X in [{0},set(range(0,n,4)),set(range(n//3)),set(range(n//2))]:
            full(n,X,S,families,stats,4)
    print(dict(stats))
