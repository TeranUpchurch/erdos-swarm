"""Exact multivariate substitution and independent-coordinate size checks."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod

def polynomial_case(xs):
    n = len(xs)
    zero = (0,)*n
    units = [tuple(int(i==j) for i in range(n)) for j in range(n)]
    forms = [[zero]]+[[units[i] for i in range(n) if mask>>i&1]
                     for mask in range(1,2**n)]
    def value(v):
        return prod(x**i for x,i in zip(xs,v))
    vals = [sum(map(value,row)) for row in forms]
    total = 0
    for indices in combinations_with_replacement(range(len(forms)),4):
        expanded = Counter({zero:1})
        for i in indices:
            row = Counter()
            for a in expanded:
                for b in forms[i]:
                    row[tuple(x+y for x,y in zip(a,b))] += expanded[a]
            expanded = row
        assert sum(expanded.values()) <= n**4 and len(expanded) <= 5**n
        assert sum(value(v)*a for v,a in expanded.items()) == prod(vals[i] for i in indices)
        total += 1
    return total

def check_lines():
    points = list(product((0,1),repeat=4))  # coset and three coordinates
    tested = 0
    for mask in range(1,1<<len(points)):
        M = [p for i,p in enumerate(points) if mask>>i&1]
        counts = [len({p[:i]+p[i+1:] for p in M}) for i in (1,2,3)]
        assert prod(counts)>=len(M)**2
        tested += 1
    return tested

if __name__=='__main__':
    print(sum(polynomial_case(xs) for xs in ((1,1,2),(1,8,27),(1,2**107,3**31,6))))
    print(check_lines())
