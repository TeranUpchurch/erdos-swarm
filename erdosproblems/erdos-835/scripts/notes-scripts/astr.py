"""A-structure SAT (the colouring restricted to k-sets meeting a fixed (k-1)-set T in >= k-2 points).
X=[k+1], colours [k-1], x(u,{v,w},c). Lines: fixed (u,v): w->c bijective; fixed {v,w}: u->c bijective; one colour per cell.
Symmetry breaking: A(0;{1,w}) = w-2 (colour relabel).  usage: astr.py k out.cnf [solve]"""
import sys, itertools, time
k=int(sys.argv[1]); X=list(range(k+1)); C=list(range(k-1))
vid={}; cls=[]
def var(*a):
    if a not in vid: vid[a]=len(vid)+1
    return vid[a]
def exactly_one(lits):
    cls.append(list(lits))
    if len(lits)<=6:
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): cls.append([-lits[i],-lits[j]])
    else:  # sequential counter at-most-one
        s=[var('aux',len(cls),i) for i in range(len(lits)-1)]
        cls.append([-lits[0],s[0]])
        for i in range(1,len(lits)-1):
            cls.append([-lits[i],s[i]]); cls.append([-s[i-1],s[i]]); cls.append([-lits[i],-s[i-1]])
        cls.append([-lits[-1],-s[-1]])
E=lambda v,w: (min(v,w),max(v,w))
x=lambda u,v,w,c: var('x',u,E(v,w),c)
for u in X:
    for v,w in itertools.combinations([y for y in X if y!=u],2): exactly_one([x(u,v,w,c) for c in C])
for u in X:
    for v in X:
        if v==u: continue
        for c in C: exactly_one([x(u,v,w,c) for w in X if w not in (u,v)])
for v,w in itertools.combinations(X,2):
    for c in C: exactly_one([x(u,v,w,c) for u in X if u not in (v,w)])
for w in range(2,k+1): cls.append([x(0,1,w,w-2)])
with open(sys.argv[2],'w') as f:
    f.write(f"p cnf {len(vid)} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
print('k',k,'vars',len(vid),'clauses',len(cls),flush=True)
if len(sys.argv)>3:
    from pysat.solvers import Cadical153
    S=Cadical153(bootstrap_with=cls); t=time.time(); r=S.solve(); print('k',k,'A-structure', 'EXISTS' if r else 'NONE', f'{time.time()-t:.1f}s',flush=True)
