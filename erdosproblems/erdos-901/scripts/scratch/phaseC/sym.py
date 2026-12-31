import numpy as np, itertools, math, time, highspy, networkx as nx, random, warnings
warnings.filterwarnings('ignore')
from common import graphs
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
K3=[(0,1),(1,2),(0,2)]
def autos(n,edges,limit=20000,keep=60):
    """generators of Aut of hypergraph on n vertices (isolated vertices permuted freely)"""
    used=sorted(set().union(*edges)); iso=[v for v in range(n) if v not in used]
    B=nx.Graph()
    for v in used: B.add_node(v,t=0)
    for i,e in enumerate(edges):
        B.add_node(('e',i),t=1)
        for v in e: B.add_edge(('e',i),v)
    GM=nx.algorithms.isomorphism.GraphMatcher(B,B,node_match=lambda a,b:a['t']==b['t'])
    rng=random.Random(0); gens=[]
    for c,m in enumerate(GM.isomorphisms_iter()):
        if c>=limit: break
        p=list(range(n))
        for v in used: p[v]=m[v]
        if c<keep: gens.append(p)
        else:
            j=rng.randrange(c+1)
            if j<keep: gens[j]=p
    for a,b in zip(iso,iso[1:]):
        p=list(range(n)); p[a],p[b]=b,a; gens.append(p)
    return gens
def fano_gens():
    L={frozenset(l) for l in FANO}
    A=[p for p in itertools.permutations(range(7)) if all(frozenset(p[v] for v in l) in L for l in FANO)]
    assert len(A)==168
    return [list(p) for p in random.Random(1).sample(A,6)]
FG=fano_gens(); KG=[[1,0,2],[1,2,0]]
def permute(M,p):
    r=np.zeros_like(M)
    for i,j in enumerate(p): r|=((M>>i)&1)<<j
    return r
def orbits(codes,n,gens,complement):
    """codes: sorted int array closed under gens (and complement); returns orbit label per element"""
    imgs=[np.searchsorted(codes,permute(codes,p)) for p in gens]
    if complement: imgs.append(np.searchsorted(codes,codes^((1<<n)-1)))
    lab=np.arange(len(codes))
    while True:
        old=lab.copy()
        for im in imgs:
            assert True
            np.minimum(lab,lab[im],out=lab)
            np.minimum.at(lab,im,lab.copy())
        lab=lab[lab]
        if np.array_equal(old,lab): break
    _,inv,cnt=np.unique(lab,return_inverse=True,return_counts=True)
    return inv,cnt
def monov(v,sets):
    r=np.zeros(len(v),bool); b=r.copy()
    for s in sets:
        m=sum(1<<i for i in s); r|=(v&m)==m; b|=(v&m)==0
    return r,b
def lp_solve(U,S,gens,n,return_sol=False):
    """exact LP of covering U by sets S, symmetrised"""
    rl,_=orbits(U,n,gens,True)
    Ss=np.sort(S); sl,scnt=orbits(Ss,n,gens,False)
    reps=U[np.unique(rl,return_index=True)[1]]
    A=np.zeros((len(reps),len(scnt)))
    for i,c in enumerate(reps):
        t=c&Ss; A[i]=np.bincount(sl,weights=((t==0)|(t==Ss)).astype(float),minlength=len(scnt))
    if not (A.sum(1)>0).all(): return 1e9
    # variable z_o = common weight of each set in orbit o
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('time_limit',300.0)
    lp=highspy.HighsLp(); m,k=A.shape; lp.num_col_=k; lp.num_row_=m
    lp.col_cost_=scnt.astype(float); lp.col_lower_=np.zeros(k); lp.col_upper_=np.ones(k)
    lp.row_lower_=np.ones(m); lp.row_upper_=np.full(m,highspy.kHighsInf)
    cols,rows=np.nonzero(A.T)
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=np.concatenate([[0],np.cumsum((A>0).sum(0))]).astype(np.int32)
    lp.a_matrix_.index_=rows.astype(np.int32); lp.a_matrix_.value_=A.T[np.nonzero(A.T)]
    h.passModel(lp); h.run()
    assert h.modelStatusToString(h.getModelStatus())=='Optimal'
    return h.getInfo().objective_function_value
def allsets(nc,w,maxcore):
    return np.array([sum(1<<i for i in c+d) for t in range(maxcore+1) for c in itertools.combinations(range(nc),t)
                     for d in itertools.combinations(range(nc,nc+w),5-t)],dtype=np.int64)
def lp_instance(corename,ports,w,maxcore):
    core,nc,cg={'fano':(FANO,7,FG),'k3':(K3,3,KG)}[corename]
    if maxcore==0:
        x=np.arange(2**w,dtype=np.int64); xr,xb=monov(x,ports)
        U=x[~(xr&xb)]; S=allsets(0,w,0); return lp_solve(U,S,autos(w,ports),w),len(U)
    f=np.arange(2**nc,dtype=np.int64); x=np.arange(2**w,dtype=np.int64)
    fr,fb=monov(f,core); xr,xb=monov(x,ports)
    alive=~((fr[:,None]&xr[None,:])|(fb[:,None]&xb[None,:]))
    a,b=np.nonzero(alive); U=np.sort(a|(b<<nc))
    n=nc+w
    gens=[p+list(range(nc,n)) for p in cg]+[list(range(nc))+[nc+j for j in p] for p in autos(w,ports)]
    return lp_solve(U,allsets(nc,w,maxcore),gens,n),len(U)
