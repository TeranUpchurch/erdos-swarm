"""Sanity test of the rich/poor decomposition in partial.md (Theorem 1)."""
import random
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher as GM


def has(G, F):
    return GM(G, F).subgraph_is_monomorphic()


def fam(G, F, x):
    """u -> family of sets A such that G[A+u] has a copy of F with x -> u."""
    d = {u: set() for u in G}
    for m in GM(G, F).subgraph_monomorphisms_iter():
        u = next(k for k, v in m.items() if v == x)
        d[u].add(frozenset(k for k in m if k != u))
    return d


def test(F1, F2, n, p, seed):
    # both roots are vertex 0
    rnd = random.Random(seed)
    a, b = len(F1) - 1, len(F2) - 1
    F = nx.Graph(F1.edges())
    F.add_edges_from([(0 if u == 0 else u + 100, 0 if v == 0 else v + 100)
                      for u, v in F2.edges()])
    G = nx.empty_graph(n)
    E = [(i, j) for i in range(n) for j in range(i)]
    rnd.shuffle(E)
    for e in E[:int(p * len(E))]:
        G.add_edge(*e)
        if has(G, F):
            G.remove_edge(*e)
    fa = fam(G, F1, 0)
    rich, T = [], {}
    for u in G:
        L, U = [], set()
        for A in fa[u]:
            if not A & U:
                L.append(A)
                U |= A
        if len(L) >= b + 1:
            rich.append(u)
        else:
            T[u] = U
            assert len(U) <= a * b
    assert not has(G.subgraph(rich), F2)
    D = nx.Graph()
    D.add_nodes_from(T)
    D.add_edges_from((u, w) for u in T for w in T[u] if w in T)
    col = nx.greedy_color(D, 'smallest_last')
    assert max(col.values(), default=0) <= 2 * a * b
    for c in set(col.values()):
        assert not has(G.subgraph([u for u in col if col[u] == c]), F1)
    return len(rich), sum(1 for u in T if T[u]), G.number_of_edges()


K2 = nx.complete_graph(2)
K3 = nx.complete_graph(3)
C4 = nx.cycle_graph(4)
K4e = nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)])
print('(rich vertices, poor vertices with nonempty T, edges)')
for nm, F1, F2 in [('K2.K3', K2, K3), ('K3.K2', K3, K2), ('K3.K3', K3, K3),
                   ('K3.C4', K3, C4), ('C4.K3', C4, K3), ('K4e.K3', K4e, K3)]:
    print(nm, [test(F1, F2, 13, p, s) for p in (.4, 1) for s in range(5)])
