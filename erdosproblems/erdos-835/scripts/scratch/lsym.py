"""Search for a large set of SQS(p+3) invariant under Z_p: points F_p ∪ {p,p+1,p+2} (fixed), colour(Q+g)=colour(Q)+g.
usage: lsym.py p timeout_s"""
import sys, itertools, time, subprocess
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
p=int(sys.argv[1]); v=p+3
def sh(Q,g): return tuple(sorted((x+g)%p if x<p else x for x in Q))
reps={}; orbit_of={}
for Q in itertools.combinations(range(v),4):
    if Q in orbit_of: continue
    r=len(reps); reps[r]=Q
    for g in range(p): orbit_of[sh(Q,g)]=(r,g)   # Q = rep + g
pool=IDPool(); Y=lambda r,s: pool.id((r,s%p))
def X(Q,c): r,g=orbit_of[Q]; return Y(r,c-g)
S=Cadical153()
for r in reps:
    lits=[Y(r,s) for s in range(p)]; S.add_clause(lits)
    for cl in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
seen=set()
for T in itertools.combinations(range(v),3):
    key=min(sh(T,g) for g in range(p))
    if key in seen: continue
    seen.add(key)
    sup=[tuple(sorted(T+(z,))) for z in range(v) if z not in T]
    for c in range(p):
        lits=[X(Q,c) for Q in sup]; S.add_clause(lits)
        for cl in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
S.add_clause([Y(0,0)])
t=time.time(); r=S.solve()
print(f"Z_{p}-invariant LSQS({v}): orbits={len(reps)} triple-orbits={len(seen)}:", 'EXISTS' if r else 'NONE', f"{time.time()-t:.1f}s", flush=True)
if r:
    m=set(l for l in S.get_model() if l>0)
    col={Q:next(c for c in range(p) if X(Q,c) in m) for Q in orbit_of}
    import json; json.dump({','.join(map(str,Q)):c for Q,c in col.items()},open(f'lsqs{v}_Z{p}.json','w'))
    # independent check
    ok=all(len({col[tuple(sorted(T+(z,)))] for z in range(v) if z not in T})==p for T in itertools.combinations(range(v),3))
    print("  verified every triple star rainbow:",ok)
