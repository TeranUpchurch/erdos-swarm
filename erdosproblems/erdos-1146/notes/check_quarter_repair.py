"""Local checks for quarter-repair.md. Desktop Codex, 2027-01-01."""
from itertools import product

S = {0, 1, 2, 3, 4, 6, 9, 12}
assert {(x+y)%16 for x in S for y in S} == set(range(16))
assert {x for x in range(1, 16) if (8+x)%16 not in S and (8-x)%16 not in S} == {3, 13}


def check_orbits():
    count = 0
    for f in product(range(2), repeat=4):
        for a in product(range(2), repeat=4):
            g = [x-y for x,y in zip(f,a)]
            if any(abs(g[i]-g[i-1]) > 1 for i in range(4)):
                continue
            charge = 0
            for i in (0,1):
                if f[i] == f[i+2] or abs(g[i]-g[i+2]) == 2:
                    charge += 2
                elif a[i] == a[i+2]:
                    charge += 1
            assert sum(g[i]>g[i-1] for i in range(4)) <= charge
            for op in (min, max):
                h = [op(g[i],g[i-1]) for i in range(4)]
                assert max(h)-min(h) <= 1
            count += 1
    return count


def check_bounds(n):
    count = hard = 0
    for b in range(n//2+1):
        for r in range(min(b,n//8)+1):
            for q in range(b-r+1):
                count += 1
                t = q+r
                v = n-b-t
                first = q*(n-q-2*r)-2*r*r
                second = t*(n-t)-(2*r+v)**2
                assert 4*first >= n*(q-r)
                if first < (n-b)*(q-r):
                    hard += 1
                    assert second >= (n-b)*(q-r)
    return count, hard


if __name__ == '__main__':
    print(check_orbits(), check_bounds(256))
