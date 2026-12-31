"""Small exact checks of the two-start argument using independent fair center bits."""
from collections import Counter
from fractions import Fraction


def check(n, q, m, seed):
    # The single-point probability is 1 - 2^(-|seed|), not necessarily 1/2.
    tests = [tuple((y*pow(q,j,n)) % n for j in range(m)) for y in range(n)]
    masks = [sum(1 << ((x-u)%n) for u in seed) for x in range(n)]
    r = Fraction(1,2**len(seed))
    ideal = {i:(1-r)**i.bit_count()*r**(m-i.bit_count()) for i in range(2**m)}
    err = agree = tv2 = cross = 0
    for centers in range(1<<n):
        words = [sum((1 << j) for j,x in enumerate(row) if masks[x]&centers)
                 for row in tests]
        law = Counter(words)
        agree += sum(Fraction(v,n)**2 for v in law.values())
        diffs = [Fraction(law[w],n)-v for w,v in ideal.items()]
        cross += sum(z*v for z,v in zip(diffs,ideal.values()))
        err += sum(z*z for z in diffs)
        tv2 += (sum(map(abs,diffs))/2)**2
    if len(seed) == 1:
        assert cross == 0
    assert agree-(1<<n)*sum(v*v for v in ideal.values()) == err + 2*cross
    assert 4*tv2 <= (1<<m)*err
    overlaps = 0
    for x in tests:
        for y in tests:
            row = x+y
            counts = Counter((pt-u)%n for pt in row for u in seed)
            pairs = sum(k*(k-1)//2 for k in counts.values())
            assert sum((k+1) for k in counts.values() if k>1) <= 3*pairs
            overlaps += pairs
    assert abs(err+2*cross)/(1<<n) <= Fraction(3*overlaps,2*n*n)
    return 1<<n


if __name__ == "__main__":
    t = sum(check(n,q,m,seed) for n,q in [(4,3),(8,3),(9,2)]
            for m in (1,2,3) for seed in [(0,),(1,2),(0,2,3)])
    print(t,"center configurations checked")
