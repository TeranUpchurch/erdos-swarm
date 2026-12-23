import sys, random
# Local search for S in PG(2,p) (p prime) with 1<=|S cap l|<=C for all lines.
def plane(p):
    pts=[]
    for x in range(p):
        for y in range(p): pts.append((x,y,1))
    for x in range(p): pts.append((x,1,0))
    pts.append((1,0,0))
    idx={P:i for i,P in enumerate(pts)}
    lines=pts  # dual coordinates
    inc=[[] for _ in pts]; linepts=[[] for _ in lines]
    for j,L in enumerate(lines):
        for i,P in enumerate(pts):
            if (L[0]*P[0]+L[1]*P[1]+L[2]*P[2])%p==0:
                inc[i].append(j); linepts[j].append(i)
    return pts,inc,linepts
def search(p,C,iters=2000000,seed=0):
    rnd=random.Random(seed)
    pts,inc,linepts=plane(p); N=len(pts)
    inS=[False]*N; cnt=[0]*N
    def cost(c): return (1 if c==0 else 0)+(c-C if c>C else 0)
    for i in range(N):
        if rnd.random()<1.5/p:
            inS[i]=True
            for j in inc[i]: cnt[j]+=1
    tot=sum(cost(c) for c in cnt)
    T=0.6
    for it in range(iters):
        if tot==0: return [i for i in range(N) if inS[i]]
        # pick violated line
        j=rnd.randrange(N)
        if cost(cnt[j])==0: continue
        i=rnd.choice(linepts[j])
        d=1 if not inS[i] else -1
        delta=sum(cost(cnt[k]+d)-cost(cnt[k]) for k in inc[i])
        if delta<=0 or rnd.random()<pow(2.718,-delta/T):
            inS[i]=not inS[i]
            for k in inc[i]: cnt[k]+=d
            tot+=delta
    return None
if __name__=="__main__":
    C=int(sys.argv[1])
    for p in map(int,sys.argv[2:]):
        r=search(p,C)
        print(p,C,"found size %d"%len(r) if r else "not found",flush=True)
