import numpy as np, itertools, math, time, highspy, networkx as nx
def graphs(kmax):
    levels={1:[nx.Graph([(0,1)])]}
    for k in range(2,kmax+1):
        buckets={}; out=[]
        for G in levels[k-1]:
            n=G.number_of_nodes()
            cand=[(a,b) for a,b in itertools.combinations(range(n),2) if not G.has_edge(a,b)]
            cand+=[(a,n) for a in range(n)]+[(n,n+1)]
            for e in cand:
                H=G.copy(); H.add_edge(*e)
                key=(H.number_of_nodes(),tuple(sorted(d for _,d in H.degree())),nx.weisfeiler_lehman_graph_hash(H,iterations=4))
                L=buckets.setdefault(key,[])
                if not any(nx.is_isomorphic(H,J) for J in L): L.append(H); out.append(H)
        levels[k]=out
    return levels
def setup(ports,w):
    C=np.arange(0,2**w,2,dtype=np.int64)  # vertex 0 colour 0
    rr=np.zeros(len(C),bool); bb=np.zeros(len(C),bool)
    for p in ports:
        m=sum(1<<i for i in p); rr|=(C&m)==m; bb|=(C&m)==0
    bad=C[~(rr&bb)]
    S=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(w),5)],dtype=np.int64)
    X=bad[:,None]&S[None,:]
    return bad,S,((X==0)|(X==S[None,:]))
def solve(A,integer,tl=120,obj_target=None):
    m,n=A.shape
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('time_limit',float(tl))
    lp=highspy.HighsLp(); lp.num_col_=n; lp.num_row_=m
    lp.col_cost_=np.ones(n); lp.col_lower_=np.zeros(n); lp.col_upper_=np.ones(n)
    lp.row_lower_=np.ones(m); lp.row_upper_=np.full(m,highspy.kHighsInf)
    cols,rows=np.nonzero(A.T)
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=np.concatenate([[0],np.cumsum(A.sum(0))]).astype(np.int32)
    lp.a_matrix_.index_=rows.astype(np.int32); lp.a_matrix_.value_=np.ones(len(rows))
    if integer: lp.integrality_=[highspy.HighsVarType.kInteger]*n
    h.passModel(lp); h.run()
    st=h.modelStatusToString(h.getModelStatus()); info=h.getInfo()
    sol=None; val=None; bound=None
    if info.primal_solution_status==2:
        val=info.objective_function_value; x=np.array(h.getSolution().col_value); sol=np.nonzero(x>0.5)[0]
    if integer: bound=info.mip_dual_bound
    return st,val,bound,sol
