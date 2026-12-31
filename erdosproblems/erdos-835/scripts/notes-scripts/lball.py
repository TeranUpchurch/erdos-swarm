"""Local ball inside a large set of SQS(v): 4-sets Q with |Q ∩ {0,1,2,3}| >= 4-r; triple stars fully inside = rainbow,
partial = at-most-one per colour. p=v-3 colours; {0,1,2}-star fixed. usage: lball.py v r timeout_s"""
import sys, itertools, time, subprocess
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
v=int(sys.argv[1]); r=int(sys.argv[2]); p=v-3; Q0={0,1,2,3}
V=[Q for Q in itertools.combinations(range(v),4) if len(Q0&set(Q))>=4-r]; idx={Q:i for i,Q in enumerate(V)}
pool=IDPool(); X=lambda Q,c: pool.id((idx[Q],c)); S=Cadical153()
def amo(l):
    for cl in CardEnc.atmost(l,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
for Q in V:
    l=[X(Q,c) for c in range(p)]; S.add_clause(l); amo(l)
nf=0
for T in itertools.combinations(range(v),3):
    sup=[tuple(sorted(T+(z,))) for z in range(v) if z not in T]; inb=[Q for Q in sup if Q in idx]
    if len(inb)<2: continue
    full=len(inb)==p; nf+=full
    for c in range(p):
        l=[X(Q,c) for Q in inb]
        if full: S.add_clause(l)
        amo(l)
for c,z in enumerate(range(3,v)): S.add_clause([X((0,1,2,z),c)])
t=time.time(); res=S.solve()
print(f"LSQS({v}) ball r={r}: sets={len(V)} full stars={nf}:", 'SAT' if res else 'UNSAT', f"{time.time()-t:.1f}s", flush=True)
