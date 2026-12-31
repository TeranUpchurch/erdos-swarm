"""Test component swaps and doubled forks. Desktop Codex, 2026-12-31."""
from collections import Counter
from check_tight_flow import maxima, smooth


def check(f, S, stats):
    n = len(f)
    for s in sorted(S - {0}):
        if 2*s % n not in S:
            continue
        B = {x for x in range(n) if f[(x+s) % n] == f[x]+1}
        while B:
            C = {B.pop()}
            while True:
                T = {y for x in C for y in B for a in [-1, 1]
                     if f[y]-f[x] == a and a*(y-x) % n in S}
                if not T:
                    break
                B -= T
                C |= T
            H = {(x+s) % n for x in C}
            assert C.isdisjoint(H)
            g = [v+(i in C)-(i in H) for i, v in enumerate(f)]
            assert sorted(g) == sorted(f)
            bad = {(x, y) for x in range(n) for y in range(n)
                   if (y-x) % n in S and g[y] > g[x]+1}
            for z, y in bad:
                assert z in H and y in C and f[z] == f[y]
                x, t = (z-s) % n, (y-z) % n
                assert f[(x+2*s) % n] == f[(x+t) % n] == f[x]+1
                assert (2*s+t) % n not in S
            if bad:
                stats['blocked'] += 1
            else:
                stats['free'] += 1
                assert tuple(g) < f and min(H) < min(C)


if __name__ == '__main__':
    for n in (4, 8, 16):
        S = set(smooth(n)) | {0}
        S = {x % n for x in S}
        best, fs = maxima(n, S)
        stats = Counter()
        # Lexicographic maximality must hold among equal multisets.
        leaders = {}
        for f in fs:
            key = tuple(sorted(f))
            leaders[key] = max(leaders.get(key, ()),
                               max(f[j:]+f[:j] for j in range(n)))
        for f in leaders.values():
            check(f, S, stats)
        print(n, len(fs), len(leaders), stats)
