"""Minimal UNSAT core over clique constraints for the radius-r ball (k, r). usage: core.py k r sb(0/1)"""
import sys, itertools, time, json
from pysat.solvers import Cadical153
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); sb=int(sys.argv[3])
p=k+1; n=2*k; B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j):
            verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}
pool=IDPool(); X=lambda v,c: pool.id(('x',idx[v],c))
hard=[]
for v in verts:
    hard.append([X(v,c) for c in range(p)])
    for c1 in range(p):
        for c2 in range(c1+1,p): hard.append([-X(v,c1),-X(v,c2)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
cl=sorted(cl,key=lambda t:(t[0],sorted(t[1])))
groups={}
for gi,(kind,s) in enumerate(cl):
    mem=[s|{z} for z in full-s] if kind=='T' else [s-{z} for z in s]
    inb=[m for m in mem if m in idx]
    if len(inb)<2: continue
    sel=pool.id(('g',gi)); cls=[]
    for c in range(p):
        lits=[X(m,c) for m in inb]
        for a in range(len(lits)):
            for b in range(a+1,len(lits)): cls.append([-sel,-lits[a],-lits[b]])
        if len(inb)==p: cls.append([-sel]+lits)
    groups[sel]=(kind,s,len(inb)==p,cls)
hard.append([X(B,0)])
if sb:
    for j,y in enumerate(Bc): hard.append([X((B-{0})|{y},j+1)])
    for i in range(k): hard.append([X((B-{i})|{k},i+1)])
print(f"verts={len(verts)} groups={len(groups)}",flush=True)
def unsat(sels):
    S=Cadical153(bootstrap_with=hard)
    for s in sels:
        for c in groups[s][3]: S.add_clause(c)
    return S
S=Cadical153(bootstrap_with=hard)
for s,g in groups.items():
    for c in g[3]: S.add_clause(c)
t=time.time(); cur=list(groups)
for it in range(6):
    ok=S.solve(assumptions=cur)
    if ok: print("SAT!"); sys.exit()
    core=S.get_core(); print(f"iter {it}: core {len(core)} ({time.time()-t:.0f}s)",flush=True)
    if len(core)==len(cur): break
    cur=list(core)
# deletion-based minimisation
i=0
while i<len(cur):
    trial=cur[:i]+cur[i+1:]
    if not S.solve(assumptions=trial):
        core=set(S.get_core()); cur=[c for c in trial if c in core]
    else: i+=1
print(f"minimal core {len(cur)} ({time.time()-t:.0f}s)",flush=True)
out=[]
for s in cur:
    kind,st,isfull,_=groups[s]
    d=len(st-B) if kind=='T' else len(st-B)
    out.append({'kind':kind,'set':sorted(st),'full':isfull,'out':sorted(st-B),'missing':sorted(B-st)})
json.dump(out,open(f'core_k{k}_r{r}_sb{sb}.json','w'))
from collections import Counter
print(Counter((o['kind'],len(o['out']),len(o['missing']),o['full']) for o in out))
