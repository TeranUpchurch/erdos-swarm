"""Exact tests of the weighted suffix estimate with optional exceptional sets."""
from collections import Counter
from fractions import Fraction as Q
from check_prefix import layers
from check_transport import pair


def check(n,S,X,mu,stats):
    L = layers(n,X,S)
    c = (1+mu*(1-Q(len(X),n)))/(1+mu*Q(len(X),n))
    E = L[1]
    reach = {e:{e} for e in E}
    incoming = {e:{s for s in S if (e-s)%n in X} for e in E}
    for j,level in enumerate(L[1:],1):
        if j>1:
            reach = {v:set().union(*(reach.get((v-s)%n,set()) for s in S)) for v in level}
        labels = {v:{s for s in S if (v-s)%n in L[j-1]} for v in level}
        for v in level:
            assert labels[v] == set().union(*(incoming[e] for e in reach[v]))
        for w in [dict.fromkeys(S,1),{s:2**s for s in S}]:
            eweight = {e:sum(w[s] for s in incoming[e]) for e in E}
            vweight = {v:sum(w[s] for s in labels[v]) for v in level}
            for mask in [None,0,1]:
                g = {e:1 if mask is None or e%2 == mask else 3 for e in E}
                cost = sum(min(Q(g[e]*vweight[v],eweight[e]) for e in reach[v]) for v in level)
                assert cost <= c**(j-1)*sum(g.values())
                stats["tests"] += 1
                if mask is None:
                    stats["loss"] += cost > len(level)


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
