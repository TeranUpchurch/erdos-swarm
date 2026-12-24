"""Sanity checks for partial.md, Part II and III.
1. Lemma 7: in a K4*-free graph, sum over edges of C(codeg,2) <= C(N,2),
   and each pair {a,b} comes from at most one edge.
2. The combinatorial optimisation behind Theorem 12: layers x_i = i*delta, sets Y_i of scales with
   sum(Y_i) <= eta + x_i and Y_i, Y_j sharing an element >= min(x_i,x_j) (and max Y_L >= 1/2).
   Brute force the least eta on a grid; the proof says eta >= 1/2 - delta.
3. The recursion of Theorem 13: the longest feasible J for given rho.
"""
import itertools, random
from math import comb
from ortools.linear_solver import pywraplp

def has_k4star(adj, n):
    for v in range(n):
        for w in adj[v]:
            if w < v: continue
            for a, b in itertools.combinations(adj[v] & adj[w], 2):
                if (adj[a] & adj[b]) - {v, w}: return True
    return False

def brute_k4star(adj, n):
    # independent definition: 4 branch vertices, one pair joined through a 5th vertex
    for q in itertools.combinations(range(n), 4):
        for a, b in itertools.combinations(q, 2):
            rest = [p for p in itertools.combinations(q, 2) if set(p) != {a, b}]
            if all(y in adj[x] for x, y in rest):
                if any(s not in q and s in adj[a] and s in adj[b] for s in range(n)): return True
    return False

random.seed(1)
for trial in range(60):
    n = random.choice([8, 10, 12, 20, 30])
    adj = [set() for _ in range(n)]
    pairs = list(itertools.combinations(range(n), 2)); random.shuffle(pairs)
    for u, v in pairs:
        adj[u].add(v); adj[v].add(u)
        if has_k4star(adj, n):
            adj[u].discard(v); adj[v].discard(u)
    if n <= 12: assert not brute_k4star(adj, n)
    seen = {}
    tot = 0
    for v in range(n):
        for w in adj[v]:
            if w > v:
                for p in itertools.combinations(sorted(adj[v] & adj[w]), 2):
                    assert p not in seen; seen[p] = 1; tot += 1
    assert tot <= comb(n, 2)
print("Lemma 7 ok")

def min_eta(L):
    # scales are multiples of 1/(2L) up to 1/2; layer i needs sums <= eta + i (units of delta)
    scales = range(1, L + 1)
    subsets = [s for r in range(1, L + 1) for s in itertools.combinations(scales, r)]
    for eta in range(0, L + 1):
        cand = [[s for s in subsets if sum(s) <= eta + i and max(s) >= i] for i in range(1, L + 1)]
        def rec(i, chosen):
            if i > L: return True
            for s in cand[i - 1]:
                if all(any(y >= j + 1 for y in set(s) & set(t)) for j, t in enumerate(chosen)):
                    if rec(i + 1, chosen + [s]): return True
            return False
        if rec(1, []): return eta
for L in range(2, 8):
    print("L", L, "least eta (units of delta)", min_eta(L), "claimed >=", L - 1)

def feasible(rho, J):
    s = pywraplp.Solver.CreateSolver("GLOP")
    t = [s.NumVar(0, 1, "") for _ in range(J + 1)]
    s.Add(t[0] == 0.5)
    for j in range(J): s.Add(rho * sum(t[j:]) <= t[j + 1])
    return s.Solve() == pywraplp.Solver.OPTIMAL
for rho in (0.25, 0.27, 0.3, 0.4, 0.5, 1.0):
    print("rho", rho, "first infeasible J", next((J for J in range(1, 40) if not feasible(rho, J)), None))
