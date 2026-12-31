"""Weighted block completion and all boundary predecessors on exact small pairs."""
from fractions import Fraction as Q
from collections import Counter
from check_transport import pair
from check_prefix import layers,add


def check(n,S,X,mu,stats):
    L = layers(n,X,S)
    balls = [{0}]
    for _ in L:
        balls.append(add(n,balls[-1],S))
    c = (1+mu*(1-Q(len(X),n)))/(1+mu*Q(len(X),n))
    for m in range(1,len(L)-1):
        D = {v:{h for h in balls[m] if (v-h)%n in L[j-m]}
             for j in range(m,len(L)) for v in L[j]}
        for j in range(m+1,len(L)):
            targets = {v:{y for y in L[m] if (v-y)%n in balls[j-m]} for v in L[j]}
            for v in L[j]:
                assert D[v] == set().union(*(D[y] for y in targets[v]))
                if j==m+1:
                    assert {(v-h)%n for h in D[v]} == {
                        e for e in L[1] if (v-e)%n in balls[m]}
            for weights in (dict.fromkeys(balls[m],1),{h:2**h for h in balls[m]}):
                W = {v:sum(weights[h] for h in D[v]) for v in D}
                cost = sum(Q(W[v],max(W[y] for y in targets[v])) for v in L[j])
                assert cost <= c**(j-m)*len(L[m])
                stats["tests"] += 1
                stats["long"] += m>1
                stats["loss"] += cost>len(L[j])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for n in range(5,12):
        for mask in range(1 << (n-2)):
            S = {0,1} | {i+2 for i in range(n-2) if mask >> i & 1}
            result = pair(n,S)
            if result:
                mu,X = result
                check(n,S,X,mu,stats)
                Z = set(range(n)) - {(x+s)%n for x in X for s in S}
                check(n,S,{(-z)%n for z in Z},mu,stats)
    print(dict(stats))
