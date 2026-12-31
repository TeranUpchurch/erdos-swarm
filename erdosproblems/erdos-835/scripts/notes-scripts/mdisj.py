"""Do m pairwise disjoint S(t,t+1,v) exist? Colour (t+1)-sets with m design colours + 'none'; each t-set star has exactly one of each design colour.
usage: mdisj.py v t m timeout"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
v,t,m=map(int,sys.argv[1:4]); b=t+1
V=list(itertools.combinations(range(v),b)); idx={s:i for i,s in enumerate(V)}
pool=IDPool(); X=lambda s,c: pool.id((idx[s],c)); S=Cadical153()
def amo(l):
    for cl in CardEnc.atmost(l,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
for s in V: amo([X(s,c) for c in range(m)])
for T in itertools.combinations(range(v),t):
    sup=[tuple(sorted(T+(z,))) for z in range(v) if z not in T]
    for c in range(m):
        l=[X(s,c) for s in sup]; S.add_clause(l); amo(l)
T0=tuple(range(t))
for c in range(m): S.add_clause([X(T0+(t+c,),c)])
tm=threading.Timer(float(sys.argv[4]),S.interrupt); tm.start(); t0=time.time()
r=S.solve_limited(expect_interrupt=True); tm.cancel()
print(f"{m} disjoint S({t},{b},{v}):",{True:'EXIST',False:'NONE',None:'TIMEOUT'}[r],f"{time.time()-t0:.1f}s",flush=True)
