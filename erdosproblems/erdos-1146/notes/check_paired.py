"""Exact phase, separation and nonzero large-drop checks."""
from collections import Counter


def check(k,D,stats):
    N,g = 2**k,max(4,D)
    n = k//(8*g)
    Q = 3**(2*n*g)
    numbers = [3**(j*g) for j in range(1,2*n+1)]
    numbers.sort(key=lambda q:(N%q)*(Q//q))
    freq = []
    error = 0
    for x,y in zip(numbers[::2],numbers[1::2]):
        a,b = sorted((x,y))
        r = N//a-N//b
        freq.append(r)
        error += abs(r*Q-N*(Q//a-Q//b))
    assert error <= Q
    freq.sort()
    assert freq[0] > 0 and 4*freq[-1]<N
    assert all(y>4*x for x,y in zip(freq,freq[1:]))
    shifts = set(range(min(2**D,512)))
    for a in range(D):
        s = 2**a
        while s<=N:
            shifts.add(s)
            s *= 3
    for s in shifts:
        assert sum(min(r*s%N,-r*s%N) for r in freq) <= 3*N
        stats["shifts"] += 1
    stats["pairs"] += n


def weight(a):
    result = 0
    while a:
        a,d = divmod(a,9)
        result += d
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for k in (64,96,128,192,256,384,512,768,1024):
        for d in (3,4,5,8,12,16,24):
            if 8*d<=k:
                check(k,d,stats)
    for depth in range(6,25):
        N = 9**depth
        for l in range(1,4):
            length = 9**l
            left = N-length//2
            g = [weight(i%N)-weight((i+1)%N) for i in range(left,left+length)]
            marked = sum(t for t in g if t>32*l)
            if marked:
                assert marked <= 2*(weight(left)-weight((left+length)%N))
                stats["marked_intervals"] += 1
    print(dict(stats))
