import random
def sgn(p):
    p=list(p); s=1
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s
def randls(n,steps=2000):
    # Jacobson-Matthews would be ideal; use random isotopes + row/col perms of cyclic + random swaps via intercalate search
    L=[[(i+j)%n for j in range(n)] for i in range(n)]
    for _ in range(steps):
        # random intercalate flip if found
        r1,r2=random.sample(range(n),2); c1,c2=random.sample(range(n),2)
        if L[r1][c1]==L[r2][c2] and L[r1][c2]==L[r2][c1]:
            L[r1][c1],L[r1][c2]=L[r1][c2],L[r1][c1]; L[r2][c1],L[r2][c2]=L[r2][c2],L[r2][c1]
    rp=random.sample(range(n),n); cp=random.sample(range(n),n); sp=random.sample(range(n),n)
    return [[sp[L[rp[i]][cp[j]]] for j in range(n)] for i in range(n)]
for n in (4,6,8,10):
    seen=set()
    for _ in range(3000):
        L=randls(n)
        R=1
        for i in range(n): R*=sgn(L[i])
        Cc=1
        for j in range(n): Cc*=sgn([L[i][j] for i in range(n)])
        S=1
        for s in range(n):
            p=[0]*n
            for i in range(n): p[i]=L[i].index(s)
            S*=sgn(p)
        seen.add((R,Cc,S,R*Cc*S))
    print(n,sorted(seen))
