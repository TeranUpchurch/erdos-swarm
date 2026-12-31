"""Support inequalities for sorted transport. Desktop Codex 2026-12-31."""
from itertools import product
from collections import Counter
from check_tight_flow import maxima, smooth


def check(f, S, d, v, stats):
    n = len(f)
    order = [sorted(range(x,n,d), key=lambda i: (f[i],v[i])) for x in range(d)]
    for x in range(d):
        for t in S:
            y = (x+t) % d
            for a,b in zip(order[x],order[y]):
                if f[b] != f[a]+1:
                    continue
                choices = [v[(i+t) % n]-v[i] for i in order[x]
                           if f[i] == f[a] and f[(i+t) % n] == f[b]]
                assert choices and max(choices) >= v[b]-v[a]
                stats['comparisons'] += 1
                stats['reroute'] += int((a+t) % n != b)
                stats['strict'] += int(max(choices) > v[b]-v[a])


if __name__ == '__main__':
    stats = Counter()
    for n in [4,8,16]:
        S = {0} | {x % n for x in smooth(n)}
        _, fs = maxima(n,S)
        for f in fs:
            vs = product(range(3),repeat=n) if n <= 8 else (
                tuple((i*i*j+i+3*j) % 17 for i in range(n)) for j in range(17))
            for v in vs:
                for d in (2,4,8):
                    if d < n:
                        check(f,S,d,v,stats)
    print(stats)
