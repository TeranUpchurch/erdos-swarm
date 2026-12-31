"""Exact selected-shift checks. Desktop Codex, 2026-12-31."""
from fractions import Fraction as F

from check_power_unions import minimum, shift


def g(b, t):
    return (1+b)*t/(1+b*t)


def check(n, steps):
    mu, pairs = minimum(n, steps)
    count = losses = 0
    for l in (2, 4, 8):
        if l >= n:
            break
        a, _ = minimum(n//l, tuple(h//l for h in steps if h % l == 0))
        if not a:
            continue
        masks = [sum(1 << i for i in range(j, n, l)) for j in range(l)]

        def profile(w):
            return [F((w & m).bit_count()*l, n) for m in masks]

        for u, v in pairs:
            x, y = F(u.bit_count(), n), F(v.bit_count(), n)
            p = profile(u)
            slack = y-sum(g(a, t) for t in p)/l
            for order in (steps, steps[::-1]):
                union = u
                output = v
                pieces = []
                total = F(0)
                for step in order:
                    if step % l:
                        continue
                    add = shift(u, step, n)
                    extra = shift(v, step, n)
                    pieces.append((shift(add & ~union, n-step, n),
                                   shift(extra & ~output, n-step, n)))
                    output |= extra
                    total += y-sum(g(a, t) for t in profile(union & add))/l
                    union |= add
                assert total >= g(mu, F(union.bit_count(), n))-y
                for j in range(1, len(pieces)+1):
                    def layer(side):
                        return sum(1 << i for i in range(n)
                                   if sum(pair[side] >> i & 1 for pair in pieces) >= j)
                    for t, w, A, B in zip(p, profile(v), profile(layer(0)), profile(layer(1))):
                        assert B <= w-g(a, t-A)
            for h in range(n):
                r = profile(u & shift(u, h, n))
                d = [t-w for t, w in zip(p, r)]
                D = sum(d)/l
                assert sum(g(a, t) for t in r)/l <= 2*y-g(mu, x+D)
                count += 1
                if D == 0:
                    continue
                lhs = sum(z*(1-1/((1+a*t)*(1+a*w)))
                          for t, w, z in zip(p, r, d))/l
                bound = D*(1-(1+mu)/((1+a)*(1+mu*x)*(1+mu*(x+D))))+slack/(1+a)
                assert lhs <= bound
                for t in set(p)-{0}:
                    dense = sum(z for w, z in zip(p, d) if w >= t)/l
                    assert dense*a*t <= (1+a*t)*bound
                    losses += 1
    return count, losses


if __name__ == "__main__":
    cases = [check(8, tuple(h for h in range(1, 8) if mask >> h & 1))
             for mask in range(2, 256, 2)]
    cases.extend(check(16, s) for s in ((1, 2, 4, 8), (1, 2, 3, 4, 6, 8, 9, 12)))
    print(sum(c for c, _ in cases), "shifts and", sum(d for _, d in cases),
          "thresholds passed")
