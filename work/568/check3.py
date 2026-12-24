"""Sanity checks for partial.md, Part II (finite checks only; the proofs do not use them).
(a) Lemma 7 with 'codegree exactly 2', and Lemma 10's choice of x, on random maximal K4*-free graphs.
(b) Claim in Theorem 13: least e such that sets Y_1..Y_L of scales in 1..M exist with
    sum(Y_i) <= e+i, max(Y_i & Y_j) >= min(i,j), max(Y_L) >= L.  Claimed: e = L-1 is least.
(c) Kleitman-Winston count (Lemma 11) on small random graphs.
"""
import itertools, math, random
from math import comb

random.seed(3)

def has(adj, n):
    for v in range(n):
        for w in adj[v]:
            if w > v:
                for a, b in itertools.combinations(adj[v] & adj[w], 2):
                    if (adj[a] & adj[b]) - {v, w}:
                        return True
    return False

for trial in range(40):
    n = random.choice([10, 16, 24, 32])
    adj = [set() for _ in range(n)]
    pr = list(itertools.combinations(range(n), 2)); random.shuffle(pr)
    if trial % 2:  # bias: start from a dense tripartite-like order
        pr.sort(key=lambda p: (p[0] % 2 == p[1] % 2))
    for u, v in pr:
        adj[u].add(v); adj[v].add(u)
        if has(adj, n):
            adj[u].discard(v); adj[v].discard(u)
    lhs = [sum(comb(len(adj[x] & adj[w]), 2) for w in adj[x]) for x in range(n)]
    s = [sum(1 for y in range(n) if y != x and len(adj[x] & adj[y]) == 2) for x in range(n)]
    assert sum(lhs) <= sum(s)
    assert any(l <= t for l, t in zip(lhs, s))
print("(a) ok")

def least(L, M):
    sets = [x for r in range(1, M + 1) for x in itertools.combinations(range(1, M + 1), r)]
    for e in range(0, 2 * L):
        cand = [[set(x) for x in sets if sum(x) <= e + i and max(x) >= i] for i in range(1, L + 1)]
        def rec(i, ch):
            if i > L:
                return True
            for x in cand[i - 1]:
                if all(any(z >= j + 1 for z in x & c) for j, c in enumerate(ch)):
                    if rec(i + 1, ch + [x]):
                        return True
            return False
        if rec(1, []):
            return e
for L in range(2, 7):
    M = math.ceil((3 * L - 2) / 2)
    r = least(L, max(M, L)); print("(b) L", L, "M", max(M, L), "least e", r); assert r == L - 1

for trial in range(30):
    n, k = 14, 4
    p = random.choice([.2, .35, .5])
    A = [[0] * n for _ in range(n)]
    for u, v in itertools.combinations(range(n), 2):
        A[u][v] = A[v][u] = int(random.random() < p)
    ind = sum(all(not A[u][v] for u, v in itertools.combinations(I, 2)) for I in itertools.combinations(range(n), k))
    nb = [sum(1 << y for y in range(n) if A[x][y]) for x in range(n)]
    best = [9.0] * (n + 2)   # best[r] = min over |U|>=r of Delta/|U|; each U visited once
    for U in range(1, 1 << n):
        r = bin(U).count("1")
        if r >= 3:
            best[r] = min(best[r], max(bin(nb[x] & U).count("1") for x in range(n) if U >> x & 1) / r)
    for r in range(n - 1, 0, -1):
        best[r] = min(best[r], best[r + 1])
    for u0 in range(3, n):
        beta = best[u0]
        if beta <= 0: continue
        q = math.ceil(math.log(n / u0) / beta) + 1
        assert ind <= sum(comb(n, i) * comb(u0, k - i) for i in range(0, min(q, k) + 1))
print("(c) ok")
