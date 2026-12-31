"""Integer checks for the directed distance draft, including nonsmooth sets."""
from itertools import product
from random import Random


def check(word, b):
    n = len(word)
    shifts = [1 << j for j in range(b + 1)]
    inc = [[word[(i + s) % n] - word[i] for i in range(n)] for s in shifts]
    assert all(max(d) <= 1 for d in inc)
    budget = max(sum(max(z, 0) for z in d) for d in inc)
    g = [max(0, -z) for z in inc[0]]
    long = marked = 0
    for l in range(1, b + 1):
        m = 1 << l
        select = [z if z > 4*l else 0 for z in g]
        assert sum(select)*m <= 2*budget
        total = sum(select[:m])
        for i in range(n):
            assert total <= 2*max(0, -inc[l][i])
            marked += total > 0
            long += 1
            total += select[(i + m) % n] - select[i]
    assert max(word)-min(word) <= 1 << b
    assert sum(z*z for z in inc[0]) <= 31*budget
    return long, marked


def truncation(n, b, rng):
    # Directed distance using powers up to 2^b, truncated at 2^b.
    src = rng.sample(range(n), rng.randrange(1, 5))
    def cost(j):
        return (j >> b) + (j % (1 << b)).bit_count()
    return [min(1 << b, min(cost((i-x) % n) for x in src)) for i in range(n)]


def fourier(k, b):
    n = 1 << k
    m = n >> b
    def near(z):
        return abs(z-round(z))
    tests = 0
    for j in range(1, n):
        rounded = round(j*m/n) % m
        for s in range(1, m+1):
            assert near(s*rounded/m) <= near(s*j/n) + near(m*j/n)
            tests += 1
        if not rounded:
            assert any(near((1 << i)*j/n) >= .25 for i in range(k-b, k))
    return tests


def main():
    rng = Random(1146)
    cases = long = marked = rounds = 0
    for n in (4, 6, 8):
        for w in product(range(4), repeat=n):
            if min(w) or any(w[(i+s) % n]-w[i] > 1
                             for i in range(n) for s in (1, 2, 4)):
                continue
            x, y = check(w, 2)
            long += x
            marked += y
            cases += 1
    for b in range(3, 9):
        for _ in range(20):
            w = truncation(1 << (2*b), b, rng)
            x, y = check(w, b)
            long += x
            marked += y
            cases += 1
    for k in range(2, 11):
        for b in range(1, k):
            rounds += fourier(k, b)
    print(cases, "words,", long, "intervals,", marked, "with large drops,", rounds, "rounding checks")


if __name__ == "__main__":
    main()
