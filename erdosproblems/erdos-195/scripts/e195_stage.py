import sys, time
from e195_twist import make_lt, safe, K
def extend(P0, lt, targets, B, L, tlim):
    P=list(P0); pos={v:i for i,v in enumerate(P)}; t0=time.time()
    cands = sorted(range(-B,B+1), key=abs)
    def perm_ok(x):
        for b in P:
            a = 2*b-x
            if a in pos and pos[a] < pos[b] and (3*b-2*a) not in pos: return False
        return True
    def dfs(depth):
        if all(t in pos for t in targets) and safe(P, lt): return True
        if depth == 0 or time.time()-t0 > tlim: return False
        for x in cands:
            if x in pos or not perm_ok(x): continue
            pos[x]=len(P); P.append(x)
            if dfs(depth-1): return True
            P.pop(); del pos[x]
        return False
    need = sum(1 for t in targets if t not in pos)
    for d in range(need, need+L+1):
        if dfs(d): return P
        if time.time()-t0 > tlim: return None
    return None
inv3 = pow(3, -1, 1 << K)
B, L, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
for name, s in (("s=0", 0), ("s=1/3", inv3), ("s=2/3", (2*inv3)%(1<<K))):
    lt = make_lt(s); P=[]
    order = [0]+[v for k in range(1,40) for v in (-k,k)]
    reached = None
    for t in order:
        if t in P: continue
        Q = extend(P, lt, [t], B, L, tl)
        if Q is None: reached = t; break
        P = Q
    print(f"{name}: stuck adding {reached}; word len {len(P)} covers up to", max(k for k in range(0,40) if all(v in P for v in range(-k,k+1))) if 0 in P else -1, "| word:", P[:30], flush=True)
