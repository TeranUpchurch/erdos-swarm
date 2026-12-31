"""Exact checks of the random-translate collision identity in dilates.md."""
from math import gcd
from random import Random


def main():
    rng = Random(1146)
    checks = 0
    for p,q,d in [(2,3,5),(2,3,7),(3,2,3),(3,2,4)]:
        m = p**d
        for _ in range(10):
            seed = set(rng.sample(range(m), rng.randrange(1,m)))
            for lag in range(1,21):
                a = pow(q,lag,m)
                g = gcd(m,a-1)
                counts = [0]*g
                for x in seed:
                    counts[x % g] += 1
                observed = sum((a*y-w) % m in seed for w in range(m)
                               for x in seed for y in [(x+w) % m])
                assert observed == g*sum(c*c for c in counts)
                v = lag
                while v % p == 0:
                    v //= p
                assert g*v <= p*p*lag
                checks += 1
    print(checks, "collision and divisibility checks passed")


if __name__ == "__main__":
    main()
