"""Check reverse Hall, prefix capacities and cancellation on finite minimizing pairs."""
from collections import Counter
from fractions import Fraction as Q
from check_transport import pair
from check_prefix import layers


def check(n, S, X, mu, stats):
    L = layers(n, X, S)
    E = sorted(L[1])
    eps = Q(len(E), n)
    x = Q(len(X), n)
    z = 1-x-eps
    R, Rp = 1+mu*z, 1+mu*x
    rho = R/Rp
    c = (R+mu*eps)/Rp
    for bits in range(1, 1 << len(E)):
        U = {e for i,e in enumerate(E) if (bits >> i) & 1}
        V = X & {(e-s) % n for e in U for s in S}
        assert len(U)*Rp <= len(V)*(R+mu*Q(len(U),n))
        stats["cuts"] += 1
    a = Q(0)
    total = Q(0)
    for j in range(1,len(L)):
        ell = Q(len(L[j]),n)
        a += ell
        nxt = Q(len(L[j+1]),n) if j+1 < len(L) else Q(0)
        assert nxt <= c*ell
        total += c*ell-nxt
        assert total == c*a-(a+nxt-eps)
        assert total*Rp <= mu*a*(a+nxt)
        stats["layers"] += 1
    for steps in [sorted(S),sorted(S,reverse=True)]:
        def word(v, j):
            w = []
            for d in range(j,0,-1):
                s = next(s for s in steps if (v-s)%n in L[d-1])
                w.append(s)
                v = (v-s)%n
            return tuple(w)
        words = [[word(v,j) for v in level] for j,level in enumerate(L)]
        for j in range(1,len(L)-1):
            targets = Counter(words[j])
            sources = Counter(w[:-1] for w in words[j+1])
            for w,t in sources.items():
                assert Rp*t <= (R+mu*Q(t,n))*targets[w]
                stats["prefixes"] += 1
                stats["rare"] += t < len(E)
    stats["pairs"] += 1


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
    check(256,{0,1},set(range(127)),Q(256,127*128),stats)
    print(dict(stats))
