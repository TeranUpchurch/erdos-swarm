"""Exact modular and finite lift checks for saturation.md."""
from random import Random


def main():
    rng = Random(1146)
    freqs = blocks = identities = 0
    for depth in range(1,17):
        m = 1 << depth
        for unit in (1,3):
            lifts = []
            z = unit
            while z <= 8*m:
                lifts.append((z-unit)//8)
                z *= 9
            jmax = len(lifts)-1
            if not jmax:
                continue
            offsets = [y-x for x,y in zip(lifts,lifts[1:])]
            assert offsets == [unit*9**j for j in range(jmax)]
            for a in range(1,m):
                assert any(54*min(a*s%m,(-a*s)%m) >= m for s in offsets)
                freqs += 1
            for l in range(1,depth+1):
                n = 1 << l
                if n <= len(lifts):
                    assert len({t%n for t in lifts[:n]}) == n
                    blocks += 1
            if m > 1024:
                continue
            for _ in range(10):
                f = [rng.randrange(7) for i in range(m)]
                g = [1+min(f[(i-t)%m] for t in lifts) for i in range(m)]
                delta_m = m+sum(f)-sum(g)
                for p in (f,g):
                    for s in offsets:
                        assert sum(abs(p[(i+s)%m]-p[i]) for i in range(m)) <= 2*delta_m
                        identities += 1
                for l in range(1,len(lifts).bit_length()):
                    n = 1 << l
                    assert max(sum(g[a::n]) for a in range(n)) <= (
                        m//n+min(sum(f[a::n]) for a in range(n)))
    print(freqs,"frequencies,",blocks,"complete blocks,",identities,"shift inequalities")


if __name__ == "__main__":
    main()
