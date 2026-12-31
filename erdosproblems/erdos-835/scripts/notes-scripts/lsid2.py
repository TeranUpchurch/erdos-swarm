import random, sys
sys.setrecursionlimit(10000)
exec(open('lsid.py').read().split('def randls')[0])
def randls(n):
    L=[[-1]*n for _ in range(n)]
    def fill(pos):
        if pos==n*n: return True
        i,j=divmod(pos,n)
        used=set(L[i][:j])|{L[r][j] for r in range(i)}
        cand=[s for s in range(n) if s not in used]; random.shuffle(cand)
        for s in cand:
            L[i][j]=s
            if fill(pos+1): return True
        L[i][j]=-1; return False
    fill(0); return L
for n in (4,6,8):
    seen={}
    for _ in range(400 if n<8 else 60):
        L=randls(n)
        R=1
        for i in range(n): R*=sgn(L[i])
        Cc=1
        for j in range(n): Cc*=sgn([L[i][j] for i in range(n)])
        S=1
        for s in range(n): S*=sgn([L[i].index(s) for i in range(n)])
        seen[(R,Cc,S)]=seen.get((R,Cc,S),0)+1
    print(n,seen)
