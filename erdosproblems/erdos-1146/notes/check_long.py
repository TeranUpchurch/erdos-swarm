"""Check the quotient coverage and flatness used in long-dilates.md."""
from random import Random


def main():
    rng = Random(1146)
    lag_checks = flat = quotients = 0
    for p,q in ((2,3),(3,2)):
        for lag in range(1,3001):
            v = 1
            while pow(q,lag,p*v) == 1:
                v *= p
            assert v <= 9*lag
            lag_checks += 1
        for s in range(1,11):
            m = p**s
            orbit = {pow(q,j,m) for j in range(m)}
            small = {0,1} if p == 3 else set(range(min(m,8)))
            assert len({(x+a)%m for x in orbit for a in small} | {0}) == m
            quotients += 1
        for d in range(2,6):
            N = p**d
            for s in range(1,d+1):
                m = p**s
                steps = {0} | {p**i*pow(q,j,N)%N for i in range(d) for j in range(m)}
                for _ in range(6):
                    A = set(rng.sample(range(N),rng.randrange(1,N)))
                    B = A
                    for _ in range(4):
                        B = {(y+z)%N for y in B for z in steps}
                    counts = [0]*m
                    for y in A:
                        counts[y%m] += 1
                    assert max(counts)*m <= len(B)
                    assert sum(a*a for a in counts)*m <= len(A)*len(B)
                    flat += 1
    print(lag_checks,"lag bounds,",quotients,"quotients,",flat,"class comparisons")


if __name__ == "__main__":
    main()
