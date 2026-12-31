"""Twisted digit order <|_s on Z, s a 2-adic integer given mod 2^K.  m <|_s n iff at lowest differing
bit k, (m_k xor s_k) = 1.  Exact safety check + relaxed DFS for safe words covering [-N, N]."""
import sys, time
K = 64
def make_lt(s):
    def lt(m, n):
        x = m ^ n; low = x & -x
        return bool((m ^ s) & low)
    return lt
def safe(P, lt):
    pos = {v:i for i,v in enumerate(P)}
    for i,a in enumerate(P):
        for j in range(i+1, len(P)):
            b = P[j]; r = b-a; c, d = b+r, b+2*r
            ci, di = pos.get(c), pos.get(d)
            if ci is not None and ci > j and (di is None or di > ci): return False
            if ci is None and di is None and lt(c, d): return False
    return True
def search(lt, targets, B, L, tlim):
    P=[]; pos={}; t0=time.time()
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
    for d in range(len(targets), L+1):
        if dfs(d): return list(P)
        if time.time()-t0 > tlim: return 'timeout'
    return None
inv3 = pow(3, -1, 1 << K)          # 2-adic 1/3
for name, s in (("s=0 (Ho)", 0), ("s=1/3", inv3), ("s=2/3", (2*inv3) % (1<<K)), ("s=-1/3", (-inv3) % (1<<K))):
    lt = make_lt(s)
    for N in (1, 2):
        tg = list(range(-N, N+1))
        r = search(lt, tg, int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]))
        print(f"{name}: safe word containing [-{N},{N}] ->", r, flush=True)
