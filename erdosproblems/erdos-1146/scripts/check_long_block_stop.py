"""Exact adaptive block checks, desktop Codex, 2026-12-31."""
from fractions import Fraction as F
from functools import lru_cache
from random import Random
from check_power_unions import shift


def check(k, X, steps):
    n = 1 << k
    Y = X
    for s in steps:
        Y |= shift(X, s, n)
    E = Y ^ X

    @lru_cache(None)
    def data(i, r):
        mask = sum(1 << j for j in range(r, n, 1 << i))
        return tuple(F((m & mask).bit_count() << i, n) for m in (X, Y, E))

    @lru_cache(None)
    def solve(i, r):
        if i == k:
            return F(0), 0
        p, q, e = data(i, r)
        best = None
        for b in range(1, k-i+1):
            m = 1 << b
            children = [(i+b, r+(j << i)) for j in range(m)]
            P, Q, D = zip(*(data(*child) for child in children))
            h = F(1)
            for t in set(P):
                u = sum(z >= t for z in P)
                v = sum(z >= t for z in Q)
                if u < m:
                    h = min(h, F((v-u)*m, u*(m-u)))
            assert h > 0
            loss = p*(1-q)-sum(x*(1-y) for x, y in zip(P, Q))/m
            for H in (F(1, 8), F(1, 2), F(1)):
                R = sum((z for z in D if z >= H), F(0))/m
                assert loss <= 31*H*e/h**2+13*R/h
            cost = e/h**2+sum(solve(*child)[0] for child in children)/m
            if best is None or cost <= best[0]:
                best = cost, b
        return best

    cost, width = solve(0, 0)
    p, q, e = data(0, 0)
    assert (p*(1-q))**2 <= 19**2*e*cost
    return width < k


if __name__ == "__main__":
    rng = Random(1146)
    total = split = 0
    for k in (3, 4, 6, 8):
        n = 1 << k
        masks = list(range(1, (1 << n)-1)) if k == 3 else [
            rng.randrange(1, (1 << n)-1) for _ in range(24)]
        masks.extend(sum(1 << i for i in range(n) if i.bit_count() <= j)
                     for j in range(k))
        for steps in (tuple(1 << i for i in range(k)),
                      tuple(2**i*3**j for i in range(k) for j in range(k)
                            if 2**i*3**j < n)):
            for mask in masks:
                split += check(k, mask, steps)
                total += 1
    print(total, "cases passed,", split, "strict root splits")
