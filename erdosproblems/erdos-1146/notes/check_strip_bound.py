"""Exact coverage tests for the progression and terminal frequency split."""
from collections import Counter


def test(k,d,r,stats):
    N,L = 2**k,2**(d-1)
    ell = J = K = 0
    while 3**(ell+1)<=L:
        ell += 1
    while L*r*3**(J+1)<=N:
        J += 1
    while 3**(K+1)<=N:
        K += 1
    assert L*r<=N and J+ell<=K
    powers = sorted(set(range(0,J+1,ell))|{J})
    for i in powers:
        assert L*r*3**i<=N
    for a in range(1,N):
        if any(4*L*min(a*3**j%N,-a*3**j%N)>=N for j in powers):
            stats["window"] += 1
        else:
            assert any(7*min(a*3**j%N,-a*3**j%N)>=N for j in range(J+ell,K+1))
            stats["terminal"] += 1
    stats["cases"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for k in range(6,16):
        for d in range(3,k//2+1):
            for r in [1,2,3,k,2**(k-d)]:
                test(k,d,r,stats)
    print(dict(stats))
