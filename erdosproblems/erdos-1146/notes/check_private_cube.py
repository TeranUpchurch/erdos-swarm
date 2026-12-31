"""Exhaust lower and upper envelope updates on small cyclic groups."""
from itertools import product

def check(n, bound):
    shifts = (1,2,4)
    functions = boxes = 0
    for tail in product(range(bound+1),repeat=n-1):
        f = (0,)+tail
        if any(f[(x+s)%n]>f[x]+1 for x in range(n) for s in shifts):
            continue
        functions += 1
        for a,b in product((1,2),repeat=2):
            low = high = f
            for s in (a,-a,2*a,-2*a,b,-b,2*b,-2*b):
                lo = [min(v,low[(i+s)%n]) for i,v in enumerate(low)]
                hi = [max(v,high[(i+s)%n]) for i,v in enumerate(high)]
                assert sum(low)-sum(lo)<=n and sum(hi)-sum(high)<=n
                low,high = lo,hi
            q = {(a*i+b*j)%n for i,j in product(range(-3,4),repeat=2)}
            for i in range(n):
                row = [f[(i+z)%n] for z in q]
                assert (min(row),max(row))==(low[i],high[i])
            boxes += 1
    return functions,boxes

if __name__=="__main__":
    print(check(8,3))
