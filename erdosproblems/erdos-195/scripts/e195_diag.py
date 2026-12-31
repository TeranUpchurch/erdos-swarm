import random, sys
from e195_blocks8 import Lst, rand_3apfree
m = int(sys.argv[1]); rnd = random.Random(7)
base = [x for x in range(-m, m) if x not in (0, -1)]
stats = {'base_fail':0}; depth_hist = {}
for t in range(60):
    X1 = rand_3apfree(base, rnd)
    L = Lst()
    if not L.push_block([0] + X1 + [-1]): stats['base_fail'] += 1; continue
    best = [0, None]
    def dfs(used, pi):
        if len(pi) > best[0]: best[0] = len(pi); best[1] = list(pi)
        if len(pi) == m: return
        for a in range(m):
            if a in used: continue
            B = [m*x + a for x in X1]
            if L.push_block(B):
                used.add(a); pi.append(a); dfs(used, pi); pi.pop(); used.discard(a); L.pop_n(len(B))
    dfs(set(), [])
    depth_hist[best[0]] = depth_hist.get(best[0], 0) + 1
print("base [0,X1,-1] 4AP-fail:", stats['base_fail'], " max residues placed histogram:", depth_hist)
# also: which X1-free alternatives: try placing 0 and -1 differently
