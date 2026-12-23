"""Sanity checks for partial.md (not part of the proofs).
1. exact acyclic probability of K_{m,m} against (2m)!/2^{m^2}
2. M_r iterates contain K x L^m on levels {0,1}
3. Schrijver family: containment of k-subsets, completeness of the joins, chi(SG)
4. numerical inequalities used in Theorems A and B
"""
from itertools import combinations, product
from math import comb, log2, sqrt, ceil, factorial
from pysat.solvers import Cadical153


def acyclic(n, arcs):
    out = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
    alive = (1 << n) - 1
    ch = True
    while ch and alive:
        ch = False
        for u in range(n):
            if alive >> u & 1 and not out[u] & alive:
                alive ^= 1 << u
                ch = True
    return alive == 0


for m in (1, 2, 3):
    E = [(i, m + j) for i in range(m) for j in range(m)]
    cnt = sum(acyclic(2 * m, [e if b else e[::-1] for e, b in zip(E, bits)])
              for bits in product((0, 1), repeat=len(E)))
    print("K_mm acyclic orientations", m, cnt, "<=", factorial(2 * m))
    assert cnt <= factorial(2 * m)


def myc(V, E, r):
    """levels 0..r-1 plus apex; vertices are nested tuples"""
    W = [(v, i) for v in V for i in range(r)] + ["w%d" % len(V)]
    F = set()
    for u, v in E:
        F.add(frozenset(((u, 0), (v, 0))))
        for i in range(r - 1):
            F.add(frozenset(((u, i), (v, i + 1))))
            F.add(frozenset(((v, i), (u, i + 1))))
    for v in V:
        F.add(frozenset(((v, r - 1), W[-1])))
    return W, [tuple(e) for e in F]


def nest(y, bits):
    for b in bits:
        y = (y, b)
    return y


for rs in ((2, 2), (3, 2), (2, 3, 2)):
    V, E = ["a", "b", "c"], [("a", "b"), ("b", "c"), ("a", "c")]
    E0 = E
    for r in rs:
        V, E = myc(V, E, r)
    S = {frozenset(e) for e in E}
    for u, v in E0:
        for B in product((0, 1), repeat=len(rs)):
            for C in product((0, 1), repeat=len(rs)):
                adj = frozenset((nest(u, B), nest(v, C))) in S
                assert adj == (not any(x & y for x, y in zip(B, C)))
print("Mycielski containment ok")


def colourable(V, E, q):
    idx = {v: i for i, v in enumerate(V)}
    x = lambda v, c: idx[v] * q + c + 1
    with Cadical153() as s:
        for v in V:
            s.add_clause([x(v, c) for c in range(q)])
        for u, v in E:
            for c in range(q):
                s.add_clause([-x(u, c), -x(v, c)])
        return s.solve()


def SG(n, k):
    V = [S for S in combinations(range(n), k)
         if all((i + 1) % n not in S for i in S)]
    return V, [(S, T) for S, T in combinations(V, 2) if not set(S) & set(T)]


for n, k, c in ((8, 2, 1), (9, 2, 1), (9, 3, 1), (10, 3, 1), (10, 2, 2)):
    V, E = SG(n, k)
    H, EH = SG(n, k + c)
    VS, ES = set(V), {frozenset(e) for e in E}
    F = {x: list(combinations(x, k)) for x in H}
    assert all(set(f) <= VS and len(f) == comb(k + c, c) for f in F.values())
    assert all(frozenset((a, b)) in ES for x, y in EH for a in F[x] for b in F[y])
    chi = n - 2 * k - 2 * c + 2
    assert colourable(H, EH, chi) and not colourable(H, EH, chi - 1)
print("Schrijver containment and chi ok")

# Theorem A(ii): c=1, 2 <= t <= sqrt(k)/8
for k in list(range(256, 3000)) + [10 ** i for i in range(4, 12)]:
    for t in {2, int(sqrt(k) / 8)}:
        N, n = k + 1, 2 * k + t
        m = ceil(2 * log2(2 * N) + sqrt(2 * n) + 1)
        assert N > (t - 1) * (m - 1)
        assert m * m > 2 * m * log2(2 * N) + 2 * n
# Theorem B parameters
for l in range(1, 60):
    q, a = 2 ** l - 1, 2 * l + 4
    M = (q + 1) * a
    s = ceil(2 * (a + 1) + sqrt(2 * a * log2(M)) + 1)
    assert 2 ** a > q * (s - 1)
    assert s * s > 2 * s * (a + 1) + 2 * a * log2(M)
print("inequalities ok")
# Theorem A(i): how large must t be?
for eps in (.5, .25):
    def ok(t, k):
        c = int(eps * t / 2)
        if c < 2:
            return False
        N, n, q = comb(k + c, c), 2 * k + t, t - 2 * c + 1
        L = N.bit_length() + 1
        return N > q * (ceil(2 * L + sqrt(2 * n) + 1) - 1)
    bad = [t for t in range(8, 6000, 7) if not all(ok(t, k) for k in (2, 3, 5, 10, 30, 100, 1000))]
    print("eps", eps, "largest failing sampled t", max(bad))
