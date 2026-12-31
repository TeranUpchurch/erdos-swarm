"""Detection, sampling and ternary leakage checks. Desktop Codex, 2026-12-31."""
from cmath import exp, pi


def ternary(j):
    P = 3**j
    n = j//4+1
    recovered = 0
    samples = range(1, P) if j <= 10 else {
        (m*P+(1 << (l-1))) >> l for l in range(1, n)
        for m in range(1, 1 << l, 2)}
    for a in samples:
        def hit(s):
            return P <= 12*(a*s % P) <= 11*P
        for l in range(n):
            s = 1 << l
            while s <= P and not hit(s):
                s *= 3
            if s <= P:
                continue
            m = (a*(1 << l)+P//2)//P
            assert 4*abs(a*(1 << l)-m*P) < P
            v = l
            while v and m % 2 == 0:
                m //= 2
                v -= 1
            assert v > 0
            assert all(hit((1 << (v-1))*3**i) for i in range(n))
            recovered += 1
            break
    return recovered


def leakage(k):
    N = 2**k
    P = 1
    while 3*P <= N//8:
        P *= 3
    limit = 1 << (k//4)
    small = 1
    while small*3 < limit:
        small *= 3

    def weight(t):
        return abs((1-exp(2j*pi*P*t))/(P*(1-exp(2j*pi*t))))**2

    for a in range(1, limit//2):
        alpha = a/(limit//2)
        mass = sum(weight(alpha-b/small) for b in range(small))
        assert mass <= limit**5/P**2
        if k <= 16:
            assert abs(sum(weight(alpha-b/P) for b in range(P))-1) < 1e-8


if __name__ == "__main__":
    count = sum(ternary(j) for j in range(4, 25))
    assert count
    print(count, "missed ternary rows recovered")
    for k in range(12, 33, 4):
        leakage(k)
    print("window leakage passed")
