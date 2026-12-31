"""Exact backtracking: is there a 3AP-free order of shell S respecting near-doubling precedences?"""
import sys, time
sys.setrecursionlimit(10000)
from e195_shells import constraints, check_4ap, base_order
def solve(S, pred, tlim):
    succ = {x: set() for x in S}
    for x in S:
        for p in pred[x]: succ[p].add(x)
    pos, placed = {}, []
    t0 = time.time(); nodes = [0]
    def can(x):
        for v in placed:
            u = 2*v - x
            if u in pos and pos[u] < pos[v]: return False
        return True
    def dead_end_check():
        # every unplaced element must still be appendable eventually: prune if some unplaced x
        # already has a placed 3AP u<v with 2v-u = x  (it can never be placed)
        return True
    def rec():
        nodes[0] += 1
        if len(placed) == len(S): return True
        if time.time() - t0 > tlim: return None
        avail = [x for x in S if x not in pos and pred[x] <= pos.keys() and can(x)]
        # prune: any unplaced element blocked forever?
        for x in S:
            if x not in pos and not can(x): return False
        avail.sort(key=lambda x: (-len(succ[x]), abs(x)))
        for x in avail:
            pos[x] = len(placed); placed.append(x)
            r = rec()
            if r: return True
            placed.pop(); del pos[x]
            if r is None: return None
        return False
    r = rec()
    return (list(placed) if r else r), nodes[0]
L, q, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
S, pred = constraints(L, q*L)
res, n = solve(S, pred, tl)
print(f"shell [{L},{q*L}) size {len(S)}: result {'FOUND' if res else res}, nodes {n}")
if res: print(res)
