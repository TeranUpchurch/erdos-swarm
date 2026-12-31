"""Cyclic large set of SQS(v): points Z_p + {A,B,C} (p=v-3), g: x->x+1 fixing A,B,C.
Find one SQS(v) S meeting every g-orbit of 4-sets exactly once; then S, gS, ..., g^{p-1}S is an LSQS(v).
Optional multiplier symmetry: S invariant under x->m x (m in Z_p^*), variant 'mM'. usage: cyclsq.py v [mult] [timeout]"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
v=int(sys.argv[1]); p=v-3; mult=int(sys.argv[2]) if len(sys.argv)>2 else 1
fix=sys.argv[3] if len(sys.argv)>3 else ''  # 'swap': invariant under A<->B ; 'rot': under A->B->C->A
pts=list(range(v))  # 0..p-1 = Z_p, p,p+1,p+2 = fixed
g=lambda x: (x+1)%p if x<p else x
mm=lambda x: (x*mult)%p if x<p else x
Q4=list(itertools.combinations(pts,4)); pool=IDPool(); y=lambda Q: pool.id(Q); S=Cadical153(); ncl=0
def add(c):
    global ncl; S.add_clause(c); ncl+=1
def eo(l):
    for c in CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter if len(l)>6 else EncType.pairwise).clauses: add(c)
seen=set()
for Q in Q4:
    if Q in seen: continue
    orb=[]; R=Q
    for _ in range(p):
        orb.append(R); seen.add(R); R=tuple(sorted(map(g,R)))
    assert len(set(orb))==p
    eo([y(R) for R in orb])
for T in itertools.combinations(pts,3):
    eo([y(tuple(sorted(T+(z,)))) for z in pts if z not in T])
if mult!=1:
    for Q in Q4: add([-y(Q),y(tuple(sorted(map(mm,Q))))])
if fix:
    A0,B0,C0=p,p+1,p+2
    h={A0:B0,B0:A0,C0:C0} if fix=='swap' else {A0:B0,B0:C0,C0:A0}
    hh=lambda x: h.get(x,x)
    for Q in Q4: add([-y(Q),y(tuple(sorted(map(hh,Q))))])
t=time.time(); r=S.solve()
print(f"cyclic LSQS({v}) mult={mult} fix={fix} vars={pool.top} clauses={ncl}:", 'FOUND' if r else 'NONE', f"{time.time()-t:.1f}s",flush=True)
if r:
    m=set(l for l in S.get_model() if l>0); blocks=[Q for Q in Q4 if y(Q) in m]
    # verify: S is SQS and translates partition
    from collections import Counter
    ok=all(c==1 for c in Counter(T for Q in blocks for T in itertools.combinations(Q,3)).values()) and len(blocks)==len(Q4)//p
    allb=Counter()
    for i in range(p):
        for Q in blocks:
            R=Q
            for _ in range(i): R=tuple(sorted(map(g,R)))
            allb[R]+=1
    ok2=len(allb)==len(Q4) and set(allb.values())=={1}
    print('  verified SQS:',ok,' translates partition all 4-sets:',ok2)
    open(f'cyclsq{v}_m{mult}.txt','w').write(repr(blocks))
