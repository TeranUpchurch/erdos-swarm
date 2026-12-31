"""Large set of SQS(v) restricted to 4-sets meeting P0={0..m-1} (m points): m large sets of STS(v-1) glued.
m=4 equals the radius-3 ball. usage: lglue.py v m"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
v=int(sys.argv[1]); m=int(sys.argv[2]); p=v-3; P0=set(range(m))
V=[Q for Q in itertools.combinations(range(v),4) if P0&set(Q)]; idx={Q:i for i,Q in enumerate(V)}
pool=IDPool(); X=lambda Q,c: pool.id((idx[Q],c)); S=Cadical153()
def amo(l):
    for cl in CardEnc.atmost(l,1,vpool=pool,encoding=EncType.seqcounter if len(l)>6 else EncType.pairwise).clauses: S.add_clause(cl)
for Q in V:
    l=[X(Q,c) for c in range(p)]; S.add_clause(l); amo(l)
for T in itertools.combinations(range(v),3):
    inb=[Q for Q in (tuple(sorted(T+(z,))) for z in range(v) if z not in T) if Q in idx]
    if len(inb)<2: continue
    full=len(inb)==p
    for c in range(p):
        l=[X(Q,c) for Q in inb]
        if full: S.add_clause(l)
        amo(l)
for c,z in enumerate(range(3,v)): S.add_clause([X(tuple(sorted((0,1,2,z))),c)] if m>=1 else [])
t=time.time(); r=S.solve()
print(f"LSQS({v}) glued over {m} points: sets={len(V)}:",'SAT' if r else 'UNSAT',f"{time.time()-t:.1f}s",flush=True)
