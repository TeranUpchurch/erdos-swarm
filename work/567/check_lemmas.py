"""Sanity checks for the local lemmas in partial.md (not part of the proof).
Builds random edge-maximal H_5-free graphs and tests, for every such graph:
 (L1) if x,y have two ADJACENT common neighbours u,w then N(x)&N(y)={u,w};
 (L3a) common neighbourhood of an edge induces max degree <=1;
 (L3b) an ordered pair (v,y) is a tip pair of at most one edge, and
       sum_v |T(v)| >= sum_{uw} c(c-2), T(v) = non-adjacent tips.
H_5-freeness is tested independently by brute force over the definition
C_5 + two disjoint chords.
"""
import itertools, random
C = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 3)]


def has_h5(adj, n):
    for p in itertools.permutations(range(n), 5):
        if all(p[b] in adj[p[a]] for a, b in C):
            return True
    return False


def bad_pair(adj, n):  # K_{2,3}+e form
    for x, y in itertools.combinations(range(n), 2):
        c = adj[x] & adj[y]
        if len(c) >= 3 and any(adj[u] & c for u in c):
            return True
    return False


random.seed(1)
# equivalence of the two descriptions on random graphs with 7 vertices
for _ in range(400):
    n = 7
    p = random.choice([.3, .4, .5, .6])
    adj = [set() for _ in range(n)]
    for a, b in itertools.combinations(range(n), 2):
        if random.random() < p:
            adj[a].add(b); adj[b].add(a)
    assert has_h5(adj, n) == bad_pair(adj, n)
print("K_{2,3}+e description agrees with C5 + 2 disjoint chords")

tot = 0
for trial in range(12):
    n = 30
    adj = [set() for _ in range(n)]
    E = list(itertools.combinations(range(n), 2)); random.shuffle(E)
    # start from books, to have many tips
    if trial % 2:
        for i in range(2, 9):
            for j in (0, 1):
                adj[i].add(j); adj[j].add(i)
        adj[0].add(1); adj[1].add(0)
    for a, b in E:
        if b in adj[a]:
            continue
        adj[a].add(b); adj[b].add(a)
        if bad_pair(adj, n):
            adj[a].discard(b); adj[b].discard(a)
    T = [set() for _ in range(n)]
    low = 0
    for u, w in itertools.combinations(range(n), 2):
        if w not in adj[u]:
            continue
        c = adj[u] & adj[w]
        assert all(len(adj[x] & c) <= 1 for x in c)
        low += len(c) * (len(c) - 2)
        for x in c:
            for y in c:
                if x != y:
                    assert adj[x] & adj[y] == {u, w}
                    if y not in adj[x]:
                        assert y not in T[x]
                        T[x].add(y)
    s = sum(map(len, T))
    assert s >= low
    tot += s
print("lemma checks passed; total ordered tip pairs seen:", tot)
