import random, itertools
def sgn(p):
    s=1; p=list(p); n=len(p)
    seen=[False]*n
    for i in range(n):
        if not seen[i]:
            j=i; l=0
            while not seen[j]: seen[j]=True; j=p[j]; l+=1
            if l%2==0: s=-s
    return s
def randlatin(n):
    # Jacobson-Matthews would be ideal; use isotopes of cyclic + random row/col/sym perms + random cycle switches
    L=[[(i+j)%n for j in range(n)] for i in range(n)]
    for _ in range(200):
        # random intercalate-free cycle switch on two rows
        r1,r2=random.sample(range(n),2); c=random.randrange(n)
        cols=[c]; 
        while True:
            v=L[r2][cols[-1]]; c2=L[r1].index(v)
            if c2==cols[0]: break
            cols.append(c2)
        for cc in cols: L[r1][cc],L[r2][cc]=L[r2][cc],L[r1][cc]
    pr=random.sample(range(n),n); pc=random.sample(range(n),n); ps=random.sample(range(n),n)
    return [[ps[L[pr[i]][pc[j]]] for j in range(n)] for i in range(n)]
for n in range(2,10):
    res=set()
    for _ in range(300):
        L=randlatin(n)
        er=1;ec=1;es=1
        for i in range(n): er*=sgn(L[i])
        for j in range(n): ec*=sgn([L[i][j] for i in range(n)])
        for s in range(n): es*=sgn([L[i].index(s) for i in range(n)])
        res.add((er*ec*es, er, ec, es))
    print(n, sorted(set(r[0] for r in res)), len(res))
