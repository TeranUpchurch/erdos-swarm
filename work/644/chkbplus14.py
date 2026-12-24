# Exact check of Theorem B+ (partial.md, round 14): masks satisfy (i), (ii) and every row load equals the formula, at many rational n.
from fractions import Fraction as Fr
def check(r, A, B, form, ns):
    rows = range(1, r)
    for S in B:
        for T in B: assert set(S) & set(T), (S, T)
    for S in A:
        for T in B: assert set(S) & set(T), (S, T)
    for n in ns:
        a = {S: f(n) for S, f in A.items()}; b = {S: f(n) for S, f in B.items()}
        assert all(v >= 0 for v in list(a.values())+list(b.values()))
        assert sum(a.values()) == n-1 and sum(b.values()) == 1
        loads = [sum(v for S, v in a.items() if j in S)+sum(v for S, v in b.items() if j in S) for j in rows]
        assert all(L == form(n) for L in loads), (r, n, loads)
    print('r =', r, 'OK at', len(ns), 'values of n')
ns = [Fr(5, 3)+Fr(i, 60) for i in range(0, 200)]
c = lambda v: (lambda n: v)
check(7, {(1, 2): lambda n: (n-1)/3, (3, 4): lambda n: (n-1)/3, (5, 6): lambda n: (n-1)/3},
      {(1, 3, 5): c(Fr(1, 4)), (2, 4, 5): c(Fr(1, 4)), (2, 3, 6): c(Fr(1, 4)), (1, 4, 6): c(Fr(1, 4))}, lambda n: (n-1)/3+Fr(1, 2), ns)
check(9, {(2, 4): lambda n: (n-1)/4, (1, 6): lambda n: (n-1)/4, (5, 7): lambda n: (n-1)/4, (3, 8): lambda n: (n-1)/4},
      {(1, 2, 3, 7): c(Fr(1, 4)), (3, 4, 6, 7): c(Fr(1, 4)), (1, 4, 5, 8): c(Fr(1, 4)), (2, 5, 6, 8): c(Fr(1, 4))}, lambda n: (n-1)/4+Fr(1, 2), ns)
x = lambda n: (n-1)/5
check(8, {(1, 2): x, (2, 6): x, (4, 5): lambda n: 3*x(n)/2, (3, 7): lambda n: 3*x(n)/2},
      {(2, 3, 4): lambda n: Fr(1, 4)-x(n)/4, (2, 5, 7): lambda n: Fr(1, 4)-x(n)/4, (1, 3, 5, 6): lambda n: Fr(1, 4)+x(n)/4, (1, 4, 6, 7): lambda n: Fr(1, 4)+x(n)/4},
      lambda n: Fr(1, 2)+3*(n-1)/10, [n for n in ns if n <= 6])
