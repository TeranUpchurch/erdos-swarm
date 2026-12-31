"""Check the splitting inequality on every conflicting partial family in dimension 3."""
from itertools import product
from math import comb

def shattered(words,n):
    result = set()
    for mask in range(1<<n):
        hits = {w & mask for w,star in words if not mask & star}
        if len(hits)==2**mask.bit_count():
            result.add(mask)
    return result

def visit(chosen,rest,n,stats):
    if len(chosen)>=2:
        stats[0] += 1
        full = shattered(chosen,n)
        M = len(chosen)
        high = 0
        for pos in range(n):
            bit = 1<<pos
            left = [w for w in chosen if not (w[0]|w[1])&bit]
            right = [w for w in chosen if w[0]&bit]
            high = max(high,len(left)*len(right))
            if left and right:
                stats[1] += 1
                a,b = shattered(left,n),shattered(right,n)
                assert len(full)>=len(a)+len(b)
                assert {mask|bit for mask in a&b}<=full
        assert high*n>=comb(M,2)
    for i,(x,star) in enumerate(rest):
        visit(chosen+[(x,star)],[(y,s) for y,s in rest[i+1:]
              if (x^y)&~(s|star)],n,stats)

if __name__=="__main__":
    n = 3
    words = [(x,s) for x,s in product(range(1<<n), repeat=2) if not x&s]
    stats = [0,0]
    visit([],words,n,stats)
    print(stats)
