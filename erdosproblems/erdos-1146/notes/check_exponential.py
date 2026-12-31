"""Exact autocorrelation martingale and product checks on small dyadic groups."""
from itertools import product
from random import Random
from check_vertex import dist_f


def main():
    rng = Random(1146)
    words = levels = tuples = 0
    for k in range(2,8):
        n = 1 << k
        for _ in range(8):
            f = dist_f(n,rng.sample(range(n),rng.randint(1,n//2)))
            R = max(f)
            F = [2*n*R+sum(f)-n*z for z in f]
            C = [sum(a*F[(y+i)%n] for i,a in enumerate(F)) for y in range(n)]
            assert sum(C) == sum(F)**2
            prev = [sum(C)]
            for i in range(1,k+1):
                m = 1 << i
                nxt = [m*sum(C[j::m]) for j in range(m)]
                step = [a-prev[j%(m//2)] for j,a in enumerate(nxt)]
                assert max(map(abs,step)) == step[0]
                assert all(a == -b for a,b in zip(step,step[m//2:]))
                q = 1 << (i-1)
                cost = sum((F[(y+q)%n]-a)**2 for y,a in enumerate(F))
                assert 4*step[0] <= n*cost
                levels += m
                prev = nxt
            if k <= 4:
                for r in (2,3):
                    lhs = 0
                    for shifts in product(range(n),repeat=r):
                        row = [1]*n
                        for s in shifts:
                            row = [a*F[(y+s)%n] for y,a in enumerate(row)]
                        lhs += sum(row)**2
                        tuples += 1
                    assert lhs == n*sum(a**r for a in C)
            words += 1
    print(words,"words,",levels,"conditional differences,",tuples,"products")


if __name__ == "__main__":
    main()
