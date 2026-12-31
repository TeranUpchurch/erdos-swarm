from common import *
import random, warnings; warnings.filterwarnings('ignore')
out=open('results_tri2.txt','a')
def log(s): print(s,flush=True); out.write(s+'\n'); out.flush()
W=12
C=np.arange(0,2**W,2,dtype=np.int64)
S=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(W),5)],dtype=np.int64)
X=C[:,None]&S[None,:]; MONO=((X==0)|(X==S[None,:])); cnt=MONO.sum(1).astype(float)
inv=1/cnt
M={}
def masks(t):
    if t not in M:
        m=sum(1<<i for i in t); M[t]=((C&m)==m,(C&m)==0)
    return M[t]
def badvec(F):
    rr=np.zeros(len(C),bool); bb=rr.copy()
    for t in F:
        a,b=masks(t); rr|=a; bb|=b
    return ~(rr&bb)
def proxy(F): return inv[badvec(F)].sum()
def key(F):
    G=nx.Graph()
    for i,t in enumerate(F):
        G.add_node(('e',i),t='e')
        for v in t: G.add_node(v,t='v'); G.add_edge(('e',i),v)
    return G
def add(bk,F):
    G=key(F); h=nx.weisfeiler_lehman_graph_hash(G,node_attr='t',iterations=4)
    L=bk.setdefault(h,[])
    nm=lambda a,b:a['t']==b['t']
    if any(nx.is_isomorphic(G,H,node_match=nm) for H in L): return False
    L.append(G); return True
def extend(F):
    used=sorted(set().union(*F)); n=len(used)
    for r in range(0,4):
        new=tuple(range(n,n+3-r))
        if n+3-r>W: continue
        for old in itertools.combinations(range(n),r):
            t=tuple(sorted(old+new))
            if t not in F: yield F+[t]
from sym import lp_instance
def lpval(F): return lp_instance('k3',F,W,0)[0]
def _old(F):
    A=MONO[badvec(F)]
    if not A.any(1).all(): return 1e9
    return solve(A,False,300)[1]
STS9=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(1,5,6),(2,3,7),(0,5,7),(1,3,8),(2,4,6)]
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
def structured(k):
    fam=[]
    if 3*k<=W: fam.append([(3*i,3*i+1,3*i+2) for i in range(k)])
    if 2*k+1<=W: fam.append([(0,2*i+1,2*i+2) for i in range(k)])
    if k+2<=W: fam.append([(0,1,i+2) for i in range(k)])
    random.seed(k)
    for base in (FANO,STS9):
        if k<=len(base):
            combos=list(itertools.combinations(base,k))
            for c in random.sample(combos,min(40,len(combos))): fam.append(list(c))
    for _ in range(300):
        n=random.randint(6,12); F=set()
        while len(F)<k: F.add(tuple(sorted(random.sample(range(n),3))))
        fam.append(sorted(F))
    return fam
beam=[[(0,1,2)]]
for k in range(2,9):
    budget=50-3*k; t0=time.time()
    bk={}; cands=[]
    exhaustive=k<=4
    for F in beam:
        for H in extend(F):
            cands.append((proxy(H),H))
    for H in structured(k): cands.append((proxy(H),H))
    cands.sort(key=lambda r:r[0])
    lim=10**9 if exhaustive else 250
    reps=[]
    for p,H in cands:
        if add(bk,H):
            reps.append((p,H))
            if len(reps)>=lim: break
    res=sorted(((lpval(H),H) for p,H in reps),key=lambda r:r[0])
    log(f"[K3core] k={k} {'exhaustive' if exhaustive else 'beam'} families LP'd={len(res)} budget g<={budget} {time.time()-t0:.0f}s; best: "+"; ".join(f"LP={v:.3f} total>={3*k+math.ceil(v-1e-6)} {H}" for v,H in res[:3]))
    beam=[H for v,H in res] if k<4 else [H for v,H in res[:60 if k==4 else 40]]
    hits=[r for r in res if math.ceil(r[0]-1e-6)<=budget]
    log(f"  k={k} families with ceil(LP)<=budget: {len(hits)}")
    todo=hits[:15] if hits else res[:1]
    best=None
    for v,H in todo:
        A=MONO[badvec(H)]; t=time.time()
        st,val,bd,sol=solve(A,True,120)
        log(f"  k={k} F={H} LP={v:.3f} MIP={val} bound={bd:.3f} {st} {time.time()-t:.0f}s")
        if val is not None:
            best=val if best is None else min(best,val)
            if val<=budget+1e-6: log(f"  *** HIT total={3*k+round(val)} F={H} Gamma={[[j for j in range(W) if S[s]>>j&1] for s in sol]}")
    log(f"  k={k} best MIP g={best} total={None if best is None else 3*k+round(best)}; min ceil(LP) total={3*k+math.ceil(res[0][0]-1e-6)}")
