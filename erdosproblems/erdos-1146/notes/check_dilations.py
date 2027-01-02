"""Arithmetic and chain certificate tests. Desktop Codex, 2027-01-02."""
from math import gcd
from check_chain_sort import smooth, maxima, chains, sort


def lengths(u,v):
    for t in (3,9):
        a,b = (t-1)*v,t*(u-v)
        g = gcd(a,b)
        yield a//g,b//g,t


def verify():
    count = 0
    for i in range(2,101):
        v = 3**i
        u = 1 << v.bit_length()
        rows = list(lengths(u,v))
        assert gcd(*(a+b for a,b,t in rows)) == 1
        for a,b,t in rows:
            assert a*u*t+b*v == (a+b)*v*t
        for k in range(2,161):
            n = 1<<k
            for j in range(i,k):
                if 3**j >= n: break
                s = (3**j) << (k-(3**j).bit_length())
                if s*u <= n*v:
                    for a,b,t in rows:
                        assert a*(s*u//v)+b*(s//t) == (a+b)*s
                    count += 1
    return count


def small():
    count = 0
    for n in (4,8,16,32):
        S = smooth(n)-{n}
        L = sorted(s for s in S if 0<s<=n//2)+sorted(
            (s for s in S if s>n//2),reverse=True)
        for f in maxima(n,S)[1] if n<=16 else [tuple([0]*(n-1)+[1])]:
            v = [-x for x in f]
            for s in L:
                parts = list(chains(f,s))
                if n<2*s and 4*s<=3*n:
                    assert 2*s//3 in L[:L.index(s)]
                    assert 4*s//3%n in L[:L.index(s)]+[0]
                    for C in parts:
                        for j,x in enumerate(C):
                            assert all(v[y]<=v[x] for y in C[:max(0,j-1)])
                            count += 1
                v = sort(v,parts)
    return count


if __name__ == '__main__':
    print(verify(),small())
