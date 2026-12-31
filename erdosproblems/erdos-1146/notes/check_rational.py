"""Check the rational window inclusion with nonunit coefficients and wraps."""
from check_affine import shift,smooth
from random import Random


def main():
    rng = Random(1146)
    tests = nonunits = neg = 0
    for k,d,power in [(2,[2,4,8],5),(3,[6,12,18],6),(4,[12,24,36],8)]:
        p = 2**power
        for length in (4,8,16):
            n = length*p
            original = set(smooth(n))
            base = list(smooth(length))
            words = {0: ()}
            for _ in range(k):
                words = {v+s: word+(s,) for v,word in words.items() for s in base}
            seed = rng.getrandbits(n)
            for m in d:
                for a in range(1,k+1):
                    assert m % a == 0
                    for b in range(1,k+1):
                        assert m*b//a < p
                        for s,word in words.items():
                            pieces = [v << i for v in word for i in range(power)
                                      if (m//a) >> i & 1]
                            assert all(v in original for v in pieces)
                            assert len(pieces) <= k*power and sum(pieces) == s*(m//a)
                            mask = shift(seed,sum(pieces),n)
                            for x in range(length):
                                for y in range(length):
                                    j,rem = divmod(b*y-a*x-s,length)
                                    if rem:
                                        continue
                                    assert abs(j) <= 2*k
                                    dest = (m*b//a)*y-(m//a)*j*length
                                    assert shift(seed,-m*x,n) == shift(mask,-dest,n)
                                    tests += 1
                                    nonunits += int(a%2 == 0 or b%2 == 0)
                                    neg += int(j < 0)
    print(tests, "witnesses,", nonunits, "nonunit cases,", neg, "negative wraps")


if __name__ == "__main__":
    main()
