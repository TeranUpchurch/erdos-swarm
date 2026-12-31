"""Derived large-set test. Colour all b-subsets of [v] with p=v-b+1 colours so every (b-1)-set's p supersets are rainbow
(= large set of S(b-1,b,v)); optionally (b+1)-sets' subsets distinct (automatic for Steiner). Optional complement-free.
usage: derived.py v b timeout_s"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
v=int(sys.argv[1]); b=int(sys.argv[2]); tmo=float(sys.argv[3]); p=v-b+1
V=list(itertools.combinations(range(v),b)); idx={s:i for i,s in enumerate(V)}
pool=IDPool(); X=lambda s,c: pool.id((idx[s],c)); S=Cadical153()
def exactly_one(lits):
    S.add_clause(lits)
    for cl in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
for s in V: exactly_one([X(s,c) for c in range(p)])
for T in itertools.combinations(range(v),b-1):
    sup=[tuple(sorted(T+(z,))) for z in range(v) if z not in T]
    for c in range(p): exactly_one([X(s,c) for s in sup])
# symmetry: supersets of {0..b-2} get colours 0..p-1 in order
T0=tuple(range(b-1))
for c,z in enumerate(range(b-1,v)): S.add_clause([X(T0+(z,),c)])
print(f"v={v} b={b} p={p} verts={len(V)}",flush=True)
tm=threading.Timer(tmo,S.interrupt); tm.start(); t=time.time()
r=S.solve_limited(expect_interrupt=True); tm.cancel()
print(f"large set of S({b-1},{b},{v}):",{True:'EXISTS (SAT)',False:'NONE (UNSAT)',None:'TIMEOUT'}[r],f"{time.time()-t:.1f}s",flush=True)
