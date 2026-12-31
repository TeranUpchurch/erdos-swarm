"""Erdos 611 exploration: graphs on n vertices whose maximal cliques (size>=2 counted
as in the Lean def; we require ALL maximal cliques >= k, isolated vertices forbidden)
with largest clique transversal number tau.  Pure-python bitset search (annealing)."""
import random, sys, itertools

def max_cliques(adj, n):
    out = []
    def bk(R, P, X):
        if not P and not X:
            out.append(R); return
        u = max(range(n), key=lambda v: bin(P & adj[v]).count('1') if (P | X) >> v & 1 else -1)
        cand = P & ~adj[u]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            bk(R | (1 << v), P & adj[v], X & adj[v])
            P &= ~(1 << v); X |= 1 << v
    bk(0, (1 << n) - 1, 0)
    return out

def min_hitting(sets, n, ub):
    # branch and bound: pick an unhit set with fewest elements, branch on its elements
    best = [ub]
    def rec(chosen, cnt, remaining):
        if cnt >= best[0]: return
        if not remaining:
            best[0] = cnt; return
        s = min(remaining, key=lambda x: bin(x).count('1'))
        # lower bound: greedy disjoint packing
        lb, used = 0, 0
        for t in sorted(remaining, key=lambda x: bin(x).count('1')):
            if not (t & used): lb += 1; used |= t
        if cnt + lb >= best[0]: return
        m = s
        while m:
            v = (m & -m).bit_length() - 1; m &= m - 1
            rec(chosen | 1 << v, cnt + 1, [t for t in remaining if not t >> v & 1])
    rec(0, 0, sets)
    return best[0]

def score(adj, n, k):
    cl = max_cliques(adj, n)
    mn = min(bin(c).count('1') for c in cl)
    if mn < k: return None, mn
    return min_hitting(cl, n, n), mn

def anneal(n, k, iters, seed):
    rnd = random.Random(seed)
    adj = [((1 << n) - 1) & ~(1 << v) for v in range(n)]  # complete graph
    cur, _ = score(adj, n, k)
    best, bestadj = cur, list(adj)
    T = 1.0
    for it in range(iters):
        u, v = rnd.sample(range(n), 2)
        adj[u] ^= 1 << v; adj[v] ^= 1 << u
        s, _ = score(adj, n, k)
        if s is not None and (s >= cur or rnd.random() < 2.718 ** ((s - cur) / T)):
            cur = s
            if s > best: best, bestadj = s, list(adj)
        else:
            adj[u] ^= 1 << v; adj[v] ^= 1 << u
        T = max(0.05, T * 0.999)
    return best, bestadj

if __name__ == '__main__':
    n, k, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    res = max((anneal(n, k, iters, s) for s in range(int(sys.argv[4]) if len(sys.argv) > 4 else 3)), key=lambda r: r[0])
    b, adj = res
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]
    comp = [(u, v) for u in range(n) for v in range(u + 1, n) if not adj[u] >> v & 1]
    print(f"n={n} k={k} best tau={b}")
    print("complement edges:", comp)
