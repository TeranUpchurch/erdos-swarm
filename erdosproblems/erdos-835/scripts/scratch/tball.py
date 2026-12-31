"""T-centred local test of L1.  T={0..k-2}, b_T=2k-1 (T+b_T in C), V_T={k-1..2k-2}.
F_T (1-factorization of K_k on V_T, colours T): edge {v,w} colour a  <=>  T-a+v+w in C.
L1 <=> every F_T is parity-uniform (PU: all two-vertex permutations odd).
Ball: all k-sets K with |K & T| >= k-1-r. Fix F_T to a random 1-factorization; report PU and SAT.
usage: tball.py k r seed [timeout_unused] [out.cnf]"""
import sys, itertools, random, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
sys.path.insert(0,'.')
from onef import rand1f, analyse
k=int(sys.argv[1]); r=int(sys.argv[2]); seed=int(sys.argv[3]); n=2*k
T=frozenset(range(k-1)); Tc=list(range(k-1,n)); b=n-1; V=list(range(k-1,n-1)); full=frozenset(range(n))
col0=rand1f(k,seed) if seed>=0 else {}
par=analyse(k,col0) if col0 else {}; pu=all(v==-1 for v in par.values()) if col0 else None
verts=[]
for j in range(0,r+1):
    for R in itertools.combinations(sorted(T),j):
        for A in itertools.combinations(Tc,j+1): verts.append((T-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v: pool.id(idx[v]); S=Cadical153(); clauses=[]
def add(c): clauses.append(c); S.add_clause(c)
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
for kind,st in cl:
    mem=[st|{z} for z in full-st]; full_in=all(m in idx for m in mem); lits=[X(m) for m in mem if m in idx]
    enc=CardEnc.equals if full_in else CardEnc.atmost
    if len(lits)>1 or full_in:
        for c2 in enc(lits,1,vpool=pool,encoding=EncType.seqcounter if len(lits)>6 else EncType.pairwise).clauses: add(c2)
add([X(T|{b})])
for (u,w),c in col0.items(): add([X((T-{c})|{V[u],V[w]})])
if len(sys.argv)>5:
    with open(sys.argv[5],'w') as f:
        f.write(f"p cnf {pool.top} {len(clauses)}\n")
        for c in clauses: f.write(' '.join(map(str,c))+' 0\n')
if seed<0:
    import random as _r; rr=_r.Random(-seed); S.set_phases([ (v if rr.random()<0.3 else -v) for v in range(1,pool.top+1)])
t=time.time(); res=S.solve()
if res and seed<0:
    m=set(l for l in S.get_model() if l>0); colF={}
    for a in T:
        for u,w in itertools.combinations(range(k),2):
            if X((T-{a})|{V[u],V[w]}) in m: colF[(u,w)]=a
    assert len(colF)==k*(k-1)//2, len(colF)
    par=analyse(k,colF); pu=all(v==-1 for v in par.values())
print(f"tball k={k} r={r} seed={seed} PU={pu} nodd={sum(1 for v in par.values() if v==-1)}/{k*(k-1)} verts={len(verts)} vars={pool.top} cls={len(clauses)}:",'SAT' if res else 'UNSAT',f"{time.time()-t:.1f}s",flush=True)
