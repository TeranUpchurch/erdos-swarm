"""Small exact arithmetic tests. No verification of the asymptotic estimates."""
from random import Random
from itertools import product


def test():
    rng = Random(1146)
    tests = restores = 0
    for n, g in [(3,4),(5,5),(7,7),(9,9)]:
        w = (5*n+2)*g
        k = 2*w+2
        M = 1 << k
        pos = [k-5*g*(n-i) for i in range(n)]
        selected = sum(1 << p for p in pos)
        mask = (1 << g)-1
        choices = [(d,a,b) for b in range(1,g+1) for a in range(g) for d in range(g+1)
                   if 3**a < 1 << b]
        F = [0]
        for i in range(k):
            s = 1 << i
            while s < M:
                if s < 1 << (k-w) or (s >> i) < 1 << g:
                    F.append(s)
                s *= 3

        def count(y):
            return (y & selected).bit_count()

        for bits in product(range(2), repeat=n):
            for _ in range(3):
                y = rng.randrange(M) & ~selected
                targets = []
                for p,on in zip(pos,bits):
                    if on:
                        targets.append(p)
                        y |= 1 << p
                    for lo in (p-g,p+g):
                        if not ((y >> lo) & mask):
                            y |= 1 << lo
                for j in range(1,n+1):
                    for rep in range(12):
                        total = sum(rng.choice(F) for _ in range(j))
                        assert count((y-total)%M) >= count(y)-j
                        tests += 1
                    if count(y) > n//2+j:
                        continue
                    rng.shuffle(targets)
                    total = 0
                    for step in range(j):
                        d,a,b = rng.choice(choices)
                        p = targets[step] if step < count(y)-n//2 else d
                        assert d <= p <= k-b
                        total += (1 << p)*3**a
                    assert count((y-total)%M) == min(count(y),n//2)
        # Test the carry implication under its exact integer hypothesis.
        for _ in range(1000):
            x = rng.randrange(M)
            h = M//2+selected+rng.randrange(1,1 << (pos[0]-g))
            if all(x%(1<<p)+h%(1<<p)<(1<<p) for p in pos):
                assert count((x+h)%M) == n-count(x)
                restores += 1
    print("upper checks",tests,"carry checks",restores)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    test()
