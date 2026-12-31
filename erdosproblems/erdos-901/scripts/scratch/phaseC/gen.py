from common import *
import warnings; warnings.filterwarnings('ignore')
out=open('results_gen.txt','a')
def log(s): print(s,flush=True); out.write(s+'\n'); out.flush()
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
CORE_K3=[(0,1),(1,2),(0,2)]
def universe(core,nc,ports,w):
    f=np.arange(2**nc,dtype=np.int64); x=np.arange(2**w,dtype=np.int64)
    def mono(v,sets):
        r=np.zeros(len(v),bool); b=r.copy()
        for s in sets:
            m=sum(1<<i for i in s); r|=(v&m)==m; b|=(v&m)==0
        return r,b
    fr,fb=mono(f,core); xr,xb=mono(x,ports)
    alive=~((fr[:,None]&xr[None,:])|(fb[:,None]&xb[None,:]))
    a,b=np.nonzero(alive); U=a|(b<<nc)
    return U[(U>>nc)&1==0]
def sets(nc,w,maxcore):
    S=[]
    for t in range(0,maxcore+1):
        for c in itertools.combinations(range(nc),t):
            for d in itertools.combinations(range(nc,nc+w),5-t):
                S.append(sum(1<<i for i in c+d))
    return np.array(S,dtype=np.int64)
def cover(U,S):
    X=U[:,None]&S[None,:]; return (X==0)|(X==S[None,:])
def rowgen(U,S,budget,integer=False,tl=60):
    rng=np.random.default_rng(1)
    idx=rng.choice(len(U),min(1500,len(U)),replace=False)
    val=0
    for it in range(200):
        A=cover(U[idx],S)
        if not A.any(1).all(): return 1e9,True
        h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('time_limit',300.0)
        # dual packing LP
        m,n=A.shape
        lp=highspy.HighsLp(); lp.num_col_=m; lp.num_row_=n
        lp.col_cost_=-np.ones(m); lp.col_lower_=np.zeros(m); lp.col_upper_=np.ones(m)
        lp.row_lower_=np.zeros(n); lp.row_upper_=np.ones(n)
        rows,cols=np.nonzero(A)
        lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_=np.concatenate([[0],np.cumsum(A.sum(1))]).astype(np.int32)
        lp.a_matrix_.index_=cols.astype(np.int32); lp.a_matrix_.value_=np.ones(len(cols))
        h.passModel(lp); h.run()
        if h.modelStatusToString(h.getModelStatus())!='Optimal': return val,False
        y=np.array(h.getSolution().col_value); val=y.sum()
        if val>budget+1e-6: return val,False
        x=np.abs(np.array(h.getSolution().row_dual))
        sup=np.nonzero(x>1e-9)[0]
        cov=np.zeros(len(U))
        for j in sup:
            t=U&S[j]; cov+=x[j]*((t==0)|(t==S[j]))
        viol=np.nonzero(cov<1-1e-6)[0]
        if len(viol)==0: return val,True
        add=viol[np.argsort(cov[viol]+rng.random(len(viol))*0.3)][:800]
        idx=np.union1d(idx,add)
    return val,False
