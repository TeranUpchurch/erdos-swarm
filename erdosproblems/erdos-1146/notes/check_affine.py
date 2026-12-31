"""Exact finite tests of the shortened window and multiplier comparisons."""
from itertools import combinations
from random import Random


def smooth(n):
    a = 1
    yield 0
    while a <= n:
        b = a
        while b <= n:
            yield b
            b *= 3
        a *= 2


def shift(mask, step, n):
    r = step % n
    return ((mask << r) | (mask >> (n-r))) & ((1 << n)-1)


def check(k, t, u):
    n = 1 << k
    l = n >> (3*t)
    small = list(smooth(l))
    d = [2**i * 3**j for i in range(t) for j in range(t)]
    a = int(t**.5)
    scales = [2**i * 3**j for i in range(a+1) for j in range(a+1)]
    big = set(smooth(n))
    enlarged = 0
    for s in big:
        enlarged |= shift(u,s,n)
    e = enlarged.bit_count()-u.bit_count()
    # Bits enumerate every possible common translation w.
    grid = [[shift(u,-m*y,n) for y in range(l)] for m in d]
    images = [0]*l
    for m,row in zip(d,grid):
        assert all(s*m in big for s in small)
        for y,val in enumerate(row):
            images[y] |= val
            for b in scales:
                wrap = val if b == 1 else row[b*y % l]
                assert (wrap ^ shift(u,-m*b*y,n)).bit_count() <= 6*t*e
    for y in range(l):
        gain = 0
        changed = 0
        affine = 0
        for s in small:
            gain |= images[(y-s)%l] & ~images[y]
        for b in scales:
            changed |= images[b*y % l] ^ images[y]
            for s in small:
                affine |= images[(b*y-s)%l] & ~images[y]
                for m in d:
                    z = (b*y-s) % l
                    c = (z+s-(b*y % l))//l
                    assert c in (0,1)
                    dest = m*b*y-m*l*(b*y//l-c)
                    assert dest == m*(z+s)
                    assert not (shift(u,-m*z,n) & ~shift(enlarged,-dest,n))
        assert gain.bit_count() <= 4*t*t*e
        assert changed.bit_count() <= 6*t**3*(a+1)**2*e+4*a*t*u.bit_count()
        assert affine.bit_count() <= 2*(a+1)**2*t*t*(1+6*t)*e+4*a*t*u.bit_count()
    for r,s in combinations(grid,2):
        count = sum((x&y).bit_count() for x,y in zip(r,s))
        assert abs(n*count-l*u.bit_count()**2) <= 12*t*e*n*l
    return n*l


if __name__ == "__main__":
    rng = Random(1146)
    trials = points = 0
    for t in (1,2,3):
        for extra in range(2,6):
            k = 3*t+extra
            n = 1 << k
            for u in [0,1,(1 << n)-1,(1 << (n//3))-1,rng.getrandbits(n),
                      sum(1 << j for j in range(0,n,8))]:
                points += check(k,t,u)
                trials += 1
    print(trials, "examples,", points, "translation and point pairs")
