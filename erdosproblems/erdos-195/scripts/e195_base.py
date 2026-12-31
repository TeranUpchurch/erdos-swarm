"""Is there a safe Z-word starting [-1] (all prefixes safe) that contains target t?  IDDFS."""
import sys, time
from e195_ho import lt
from e195_safe_dfs import Search
def find(start, t, B, L, tlim):
    s = Search(True, B, 10**12)
    for x in start: s.push(x)
    cands = sorted(range(-B, B+1), key=abs)
    t0 = time.time(); nodes = [0]
    def dfs(depth):
        if t in s.pos: return True
        if depth == 0 or time.time() - t0 > tlim: return False
        for x in cands:
            if x in s.pos: continue
            nodes[0] += 1
            if not s.violations(x):
                s.push(x)
                if dfs(depth - 1): return True
                s.pop()
        return False
    for d in range(1, L+1):
        if dfs(d): return list(s.P), nodes[0]
    return None, nodes[0]
for start in ([-1], [0, -1]):
    for t in (1, -2, 2):
        w, n = find(start, t, int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]))
        print(start, "target", t, "->", w, "nodes", n)
