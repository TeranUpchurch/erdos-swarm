"""Check that an oriented graph (arc list 'u v' per line, or 'u -> v') is free(q): no transitive triangle, alpha < q."""
import sys, itertools, re
def load(path):
    arcs = set()
    for line in open(path):
        if line.lstrip().startswith('#'): continue
        nums = re.findall(r'\d+', line)
        if len(nums) >= 2: arcs.add((int(nums[0]), int(nums[1])))
    return arcs
def check(arcs, n, q):
    arcs = {a for a in arcs if max(a) < n}   # drop an 'n m' header line
    A = [[False]*n for _ in range(n)]
    for u, v in arcs: A[u][v] = True
    assert all(not (A[u][v] and A[v][u]) for u in range(n) for v in range(n)), 'not oriented'
    for u, v, w in itertools.permutations(range(n), 3):
        if A[u][v] and A[v][w] and A[u][w]: return 'TT3 %s' % ((u, v, w),)
    E = [[A[u][v] or A[v][u] for v in range(n)] for u in range(n)]
    for S in itertools.combinations(range(n), q):
        if not any(E[a][b] for a, b in itertools.combinations(S, 2)): return 'independent %s' % (S,)
    outd = [sum(A[u]) for u in range(n)]; ind = [sum(A[v][u] for v in range(n)) for u in range(n)]
    return 'free(%d), %d arcs, degrees %s' % (q, len(arcs), sorted(set(o + i for o, i in zip(outd, ind))))
if __name__ == '__main__':
    arcs = load(sys.argv[1]); n = int(sys.argv[2]); q = int(sys.argv[3])
    print(check(arcs, n, q))
