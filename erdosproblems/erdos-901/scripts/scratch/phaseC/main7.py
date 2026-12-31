from common import *
import json, sys, warnings; warnings.filterwarnings('ignore')
L=graphs(7)
out=open('results.txt','a')
def log(s): print(s,flush=True); out.write(s+'\n'); out.flush()
for k in range(7,8):
    budget=50-7*k; rows=[]
    for i,G in enumerate(L[k]):
        p=G.number_of_nodes(); G=nx.convert_node_labels_to_integers(G); w=max(12,p); E=[tuple(sorted(e)) for e in G.edges()]
        bad,S,A=setup(E,w)
        if not A.any(1).all(): rows.append((10**9,i,E,w)); continue
        _,v,_,_=solve(A,False)
        rows.append((v,i,E,w))
    rows.sort(key=lambda r:r[0])
    log(f"[K7core] k={k} graphs={len(rows)} budget g<={budget}; best LPs: "+"; ".join(f"LP={r[0]:.3f} w={r[3]} E={r[2]}" for r in rows[:3]))
    cands=[r for r in rows if math.ceil(r[0]-1e-6)<=budget]
    log(f"  k={k} graphs with ceil(LP)<=budget: {len(cands)}")
    todo=cands if cands else rows[:2]
    best=None
    for v,i,E,w in todo:
        if best is not None and math.ceil(v-1e-6)>=best and math.ceil(v-1e-6)>budget: continue
        bad,S,A=setup(E,w); t=time.time()
        st,val,bd,sol=solve(A,True,120)
        log(f"  k={k} E={E} w={w} LP={v:.3f} MIP={val} bound={bd:.3f} {st} {time.time()-t:.0f}s")
        if val is not None:
            if best is None or val<best: best=round(val)
            if val<=budget+1e-6: log(f"  *** HIT total={7*k+round(val)} E={E} w={w} Gamma={[[j for j in range(w) if S[s]>>j&1] for s in sol]}")
    log(f"  k={k} best MIP g={best} total={None if best is None else 7*k+best}; min ceil(LP) total={7*k+math.ceil(rows[0][0]-1e-6)}")
