"""Relaxed search: word starting with `start`, pruning only permanent violations
(3 terms of an AP in order with the 4th unused -> '3inP', or a full 4AP); accept when fully safe."""
import sys, time
from e195_ho import lt, safe
def perm_ok(P, pos, x):
    # appending x: x as 3rd term of a<b<x with d unused  -> permanent violation
    for b in P:
        a = 2*b - x
        if a in pos and pos[a] < pos[b] and (3*b - 2*a) not in pos: return False
    return True
def find(start, t, B, L, tlim):
    P = list(start); pos = {v:i for i,v in enumerate(P)}
    cands = sorted(range(-B, B+1), key=abs); t0 = time.time(); nodes=[0]
    def dfs(depth):
        if t in pos and safe(P, True)[0]: return True
        if depth == 0 or time.time()-t0 > tlim: return False
        for x in cands:
            if x in pos or not perm_ok(P, pos, x): continue
            nodes[0]+=1; pos[x]=len(P); P.append(x)
            if dfs(depth-1): return True
            P.pop(); del pos[x]
        return False
    for d in range(1, L+1):
        if dfs(d): return list(P), nodes[0]
        if time.time()-t0 > tlim: break
    return None, nodes[0]
B, L, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
for start in ([-1], [0,-1]):
    for t in (1, 2, -2):
        w, n = find(start, t, B, L, tl)
        print(start, "target", t, "->", w, "nodes", n, flush=True)
