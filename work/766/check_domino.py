# Sanity checks for partial.md (not part of the proof, except nothing: the proof is by hand).
# 1. structural claims (a)-(d) of Lemma 4 on random domino-free graphs
# 2. every bipartite graph with 6 vertices and 8 edges contains K_{2,3}
import random, itertools


def domino_through(A, u, v):
    """is there a domino whose shared edge is uv"""
    B = list({frozenset((z, w)) for z in A[u] - {v} for w in (A[v] & A[z]) - {u}})
    return any(not (a & b) for a, b in itertools.combinations(B, 2))


def has_domino_with(A, a, b):
    if domino_through(A, a, b):
        return True
    for z in A[a] - {b}:
        for w in (A[b] & A[z]) - {a}:
            for p, q in ((a, z), (z, w), (w, b)):
                if domino_through(A, p, q):
                    return True
    return False


def add(A, a, b):
    if a == b or b in A[a]:
        return
    A[a].add(b)
    A[b].add(a)
    if has_domino_with(A, a, b):
        A[a].discard(b)
        A[b].discard(a)


def check(A):
    n = len(A)
    e = sum(map(len, A)) // 2

    def cod(u, w):
        return A[u] & A[w]

    H = [[c for c in range(n) if c != v and len(cod(v, c)) >= 4] for v in range(n)]
    out = []
    for v in range(n):
        S = set()
        t = 0
        for c in H[v]:
            S |= cod(v, c)
            t += len(cod(v, c))
        assert len(S) == t  # (a)
        out.append(S)
    bi = sum(v in out[u] for v in range(n) for u in out[v]) // 2
    assert 4 * bi <= e  # (b)
    exc = non = 0
    for u in range(n):
        for v in A[u]:
            W = [w for w in A[v] - {u} if 2 <= len(cod(u, w)) <= 3]
            if len(W) <= 6:
                exc += len(W)
                continue
            cs = [c for c in H[v] if c in A[u] and all(cod(u, w) == {v, c} for w in W if w != c)]
            assert cs  # (c)
            c = cs[0]
            non += len([w for w in W if w != c])
            exc += c in W
    P = sum(len(a) * (len(a) - 1) for a in A)
    assert non <= sum(len(s) ** 2 for s in out)
    assert P <= n * n + 2 * e + 2 * exc + non / 2  # (d)
    return e / n ** 1.5, sum(map(len, out)), bi, non


random.seed(1)
tot = [0, 0, 0, 0]
N = 0
for trial in range(150):
    n = random.randint(8, 60)
    A = [set() for _ in range(n)]
    mode = trial % 4
    if mode == 1:
        for _ in range(4 * n):
            x = 2 * random.randrange(n // 4)
            y = random.randrange(n // 2, n)
            add(A, x, y)
            add(A, x + 1, y)
    if mode == 2:
        for y in range(2, n // 2):
            add(A, 0, y)
            add(A, 1, y)
        add(A, 0, 1)
    if mode == 3:
        for _ in range(5 * n):
            x = 2 * random.randrange(n // 2)
            y = random.randrange(n)
            if y // 2 != x // 2:
                add(A, x, y)
                add(A, x + 1, y)
    E = list(itertools.combinations(range(n), 2))
    random.shuffle(E)
    for a, b in E:
        add(A, a, b)
    r = check(A)
    N += 1
    tot = [max(tot[0], r[0])] + [tot[i] + r[i] for i in (1, 2, 3)]

# twin blow-up of the point side of PG(2,q), q prime: many nonexceptional paths
for q in (7, 11):
    pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    m = len(pts)
    A = [set() for _ in range(3 * m)]
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if sum(x * y for x, y in zip(p, l)) % q == 0:
                for i2 in (i, i + m):
                    A[i2].add(2 * m + j)
                    A[2 * m + j].add(i2)
    assert not any(domino_through(A, u, v) for u in range(3 * m) for v in A[u])
    print("blow-up q", q, check(A))
print("graphs", N, "max e/n^1.5", round(tot[0], 3), "out", tot[1], "bidirected", tot[2], "nonexc", tot[3])

for a in (1, 2, 3):
    b = 6 - a
    P = list(itertools.product(range(a), range(b)))
    c = bad = 0
    for S in itertools.combinations(P, 8):
        c += 1
        r = [{y for x, y in S if x == i} for i in range(a)]
        s = [{x for x, y in S if y == j} for j in range(b)]
        if not any(len(p & t) >= 3 for R in (r, s) for p, t in itertools.combinations(R, 2)):
            bad += 1
    print("parts", a, b, "8-edge graphs", c, "without K_{2,3}:", bad)
