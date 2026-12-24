# Exact solver for the bipartite covering game (disjoint-start sub-game for r=12).
# Grid n x n of cells (rows = E1, cols = E2). Each round the player names P (rows), Q (cols), |P|+|Q| <= T.
# Adversary answers a rectangle P' x Q' with P' >= P, Q' >= Q, |P'|+|Q'| = n (edge of size n inside E1 u E2).
# The rectangle is removed from the uncovered set. Least number of rounds the player needs to cover everything.
# usage: python bip.py n T maxrounds
import sys, itertools
from functools import lru_cache
n,T,MAXR=map(int,sys.argv[1:4])
FULL=(1<<(n*n))-1
rowmask=[sum(1<<(r*n+c) for c in range(n)) for r in range(n)]
def rect(P,Q):
    m=0
    for r in P:
        for c in Q: m|=1<<(r*n+c)
    return m
perms=list(itertools.permutations(range(n)))
def canon(u):
    # canonical form under row and column permutations (exact, brute force over column perms)
    best=None
    rows=[[ (u>>(r*n+c))&1 for c in range(n)] for r in range(n)]
    for cp in perms:
        rr=sorted(tuple(row[c] for c in cp) for row in rows)
        key=tuple(rr)
        if best is None or key<best: best=key
    return best
subsets=[ [frozenset(s) for s in itertools.combinations(range(n),i)] for i in range(n+1)]
@lru_cache(maxsize=None)
def win(key,d):
    # key = canonical uncovered matrix; can the player clear it within d rounds?
    u=0
    for r in range(n):
        for c in range(n):
            if key[r][c]: u|=1<<(r*n+c)
    if u==0: return True
    if d==0: return False
    seen=set()
    for a in range(0,T+1):
        b=T-a
        if a>n or b>n: continue
        for P in subsets[a]:
            for Q in subsets[b]:
                # adversary: choose extension
                ok=True
                restR=[r for r in range(n) if r not in P]; restC=[c for c in range(n) if c not in Q]
                extra=n-a-b
                if extra<0: extra=0
                best_adv=False
                for xa in range(0,extra+1):
                    xb=extra-xa
                    if xa>len(restR) or xb>len(restC): continue
                    for PX in itertools.combinations(restR,xa):
                        for QX in itertools.combinations(restC,xb):
                            nu=u&~rect(list(P)+list(PX),list(Q)+list(QX))
                            if not win(canon(nu),d-1):
                                ok=False;break
                        if not ok:break
                    if not ok:break
                if ok: return True
    return False
for d in range(1,MAXR+1):
    r=win(canon(FULL),d)
    print('n',n,'T',T,'rounds',d,'win' if r else 'no',flush=True)
    if r: break
