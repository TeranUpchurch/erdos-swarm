import sys, itertools, time, numpy as np, highspy
v=int(sys.argv[1]); tl=float(sys.argv[2]); ub=int(sys.argv[3]) if len(sys.argv)>3 else 999
S=[sum(1<<i for i in c) for c in itertools.combinations(range(v),5)]
C=np.arange(1<<(v-1),dtype=np.int64)          # vertex v-1 blue
rows=[];cols=[]
for j,s in enumerate(S):
    x=C & s
    idx=np.nonzero((x==s)|(x==0))[0]
    rows.append(idx); cols.append(np.full(len(idx),j))
rows=np.concatenate(rows); cols=np.concatenate(cols)
h=highspy.Highs(); h.setOptionValue('time_limit',tl); h.setOptionValue('threads',4)
nS=len(S); nC=len(C)
for j in range(nS): h.addVar(0,1); h.changeColCost(j,1.0)
h.changeColsIntegrality(nS,np.arange(nS,dtype=np.int32),np.array([highspy.HighsVarType.kInteger]*nS))
order=np.argsort(rows,kind='stable'); r=rows[order]; c=cols[order]
starts=np.searchsorted(r,np.arange(nC))
ends=np.append(starts[1:],len(r))
for i in range(nC):
    seg=c[starts[i]:ends[i]].astype(np.int32)
    h.addRow(1.0,highspy.kHighsInf,len(seg),seg,np.ones(len(seg)))
t=time.time(); h.run()
info=h.getInfo()
print(f"v={v} sets={nS} colourings={nC} status={h.getModelStatus()} obj={info.objective_function_value} bound={info.mip_dual_bound} gap={info.mip_gap} time={time.time()-t:.0f}s")
