# Adaptive avoid-game inside a universe U.  python game.py U s b rows trials moves adversary seed
# Player names S (|S|=s); adversary answers a block B containing S, |B|=b.  Player wins if the blocks cover all pairs
# (pairs x=y included).  The first two blocks are disjoint (the hard opening when E_1 u E_2 = U).
# Player = simulated annealing on a static plan for the remaining rows, re-planned after every answer.
import sys, random, math
U,s,b,rows,trials,moves=map(int,sys.argv[1:7]); adv=sys.argv[7]; random.seed(int(sys.argv[8]))
rnd=random.random

def anneal(need,plan,mv,T0):
    L=len(plan); cov=[[0]*U for _ in range(U)]
    for p in plan:
        for x in p[:s]:
            for y in p[:s]: cov[x][y]+=1
    cost=sum(1 for x in range(U) for y in range(x,U) if need[x][y] and not cov[x][y])
    best=cost; bp=[p[:] for p in plan]
    for it in range(mv):
        if best==0: break
        T=T0*(1-it/mv)+0.15
        p=plan[int(rnd()*L)]; i=int(rnd()*s); j=s+int(rnd()*(U-s)); o=p[i]; n=p[j]; d=0
        no=need[o]; nn=need[n]; co=cov[o]; cn=cov[n]
        if no[o] and co[o]==1: d+=1
        if nn[n] and cn[n]==0: d-=1
        p[i]=-1
        for z in p[:s]:
            if z>=0:
                if co[z]==1 and no[z]: d+=1
                if cn[z]==0 and nn[z]: d-=1
        if d<=0 or rnd()<math.exp(-d/T):
            for z in p[:s]:
                if z>=0:
                    co[z]-=1; cov[z][o]-=1; cn[z]+=1; cov[z][n]+=1
            co[o]-=1; cn[n]+=1; p[i]=n; p[j]=o; cost+=d
            if cost<best: best=cost; bp=[q[:] for q in plan]
        else: p[i]=o
    return best,bp

def kill(need,B):
    for x in B:
        for y in B: need[x][y]=0

wins=0
for tr in range(trials):
    need=[[1]*U for _ in range(U)]; al=list(range(U)); trace=[0]*U
    kill(need,al[:b]); kill(need,al[b:2*b]); L=rows-2
    plan=[random.sample(al,U) for _ in range(L)]; log=[]; T0=2.0; won=False
    while plan:
        c,bp=anneal(need,plan,moves,T0); log.append(c)
        if c==0: won=True; break
        bi=max(range(len(bp)),key=lambda l:sum(need[x][y] for x in bp[l][:s] for y in bp[l][:s]))
        S=bp[bi][:s]; out=bp[bi][s:]; random.shuffle(out)
        if adv=='dump': out.sort(key=lambda x:sum(need[x]))
        elif adv=='mix': out.sort(key=lambda x:-trace[x])
        elif adv=='greedy':
            cur=S[:]; rest=out[:]; e=[]
            while len(e)<b-s:
                z=min(rest,key=lambda x:sum(need[x][y] for y in cur)+need[x][x]+rnd()*.5)
                cur.append(z); e.append(z); rest.remove(z)
            out=e
        ex=out[:b-s]
        for x in ex: trace[x]+=1
        kill(need,S+ex); bp.pop(bi); plan=bp; T0=1.0
    wins+=won
    print('WIN ' if won else 'lose',*log,flush=True)
print(sys.argv[1:],'wins',wins,'/',trials)
