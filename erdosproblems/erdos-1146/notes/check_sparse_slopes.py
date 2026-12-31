"""Check multiplicity cuts with dependent labels and exact polynomial costs."""
from collections import Counter
from itertools import product
from math import prod

def test(x):
    polys = [(1,), (0, 1), (0, 0, 1), (1, 1), (1, 2)]
    vals = [sum(c*x**i for i,c in enumerate(row)) for row in polys]
    D = len(vals)
    def label(v):
        return prod(a**e for a,e in zip(vals,v))
    F = {v for v in product(range(1,4), repeat=D) if sum(abs(e-2) for e in v)<=3}
    enlarged = set()
    checks = 0
    for v in F:
        for i,p in enumerate(vals):
            w = list(v)
            w[i] -= 1
            coeff = [1]
            for factor,e in zip(polys,w):
                for _ in range(e):
                    out = [0]*(len(coeff)+len(factor)-1)
                    for a,b in product(range(len(coeff)),range(len(factor))):
                        out[a+b] += coeff[a]*factor[b]
                    coeff = out
            terms = [x**j*2**b for j,c in enumerate(coeff)
                     for b in range(c.bit_length()) if c>>b&1]
            assert sum(terms)*p == label(v)
            assert len(terms) <= (1+2*sum(w))*(1+2*sum(w))
            checks += 1
            for j in range(D):
                w[j] += 1
                enlarged.add(tuple(w))
                w[j] -= 1
    n = Counter(map(label,F))
    outer = Counter(map(label,enlarged))
    assert max(n.values())>1
    cuts = 0
    for j in range(1,max(n.values())+1):
        a = {m for m in n if n[m]>=j}
        b = {m for m in outer if outer[m]>=j}
        assert all(m%p==0 and m//p*q in b for m,p,q in product(a,vals,vals))
        cuts += len(b)*len(F)<=len(a)*len(enlarged)
    assert cuts
    return checks,len(n),max(n.values()),cuts

if __name__=='__main__':
    for x in (2,9,2**257):
        print(x.bit_length(),test(x))
