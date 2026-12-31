"""Exact integer tests for the averaging and rounding in time.md."""


def dist(num, den):
    r = num % den
    return min(r, den-r)


def main():
    pairs = real = prime = 0
    for n in range(2, 25):
        m = n // 2
        powers = [3**j for j in range(n)]
        e = [(p-1).bit_length() for p in powers]
        assert 3*sum(8*z <= 7 << i for z, i in zip(powers, e)) >= n
        for a in range(m):
            for j in range(m+1):
                assert e[a]+e[j]-e[a+j] in (0, 1)
                pairs += 1
        for d in range(1, min(8, m+1)):
            for y in range(1, 1+(1 << d)):
                den = 1 << (e[-1]+d+m+2)
                row = [y*z*(den >> i) for z, i in zip(powers, e)]
                costs = [sum(dist(x >> l, den)**2 for x in row)
                         for l in range(d+m+2)]
                delta = max(costs[:d+1])
                assert n*(y*(den >> d))**2 <= 588*delta
                assert max(costs) <= 588*delta
                rounded = [(x+den//2)//den for x in row[:m]]
                assert 1 <= min(rounded) <= max(rounded) <= 1 << d
                for j in range(m+1):
                    for ell in range(m-e[j]+1):
                        error = sum(dist(t*powers[j]*(den >> (e[j]+ell)), den)**2
                                    for t in rounded)
                        assert error <= 2*(costs[0]+costs[ell]+costs[ell+1])
                        real += 1
            for p, q in [(2, 3), (3, 2)]:
                h = p**d
                for z in range(1, min(h, 41)):
                    for ell in range(d+1):
                        times = [dist(z*p**ell*q**i, h)**2 for i in range(n)]
                        for j in range(m+1):
                            assert sum(times[j:j+m]) <= sum(times)
                            prime += 1
    print(pairs, "ceiling pairs,", real, "real checks,", prime, "prime checks")


if __name__ == "__main__":
    main()
