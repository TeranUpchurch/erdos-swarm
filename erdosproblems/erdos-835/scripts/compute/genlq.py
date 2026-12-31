"""Large set of p-2 pairwise disjoint idempotent symmetric Latin squares of order p=k+1.
x(u,{v,w},c): square c has entry u at cell {v,w}.  Lines: (u,v) fixed -> w bijective onto colours;
{v,w} fixed -> u bijective onto colours; one colour per (u,{v,w}).
variants: base (colour relabel: A(0;{1,w})=w-2), cyc (also invariant under x->x+1 mod p, colours fixed),
          cycm (cyc + colour c invariant under x->g x up to colour permutation is NOT imposed; just cyc w/o row fix)
usage: genlq.py lq k variant out.cnf"""
import sys, itertools
k=int(sys.argv[2]); var_=sys.argv[3]; out=sys.argv[4]; p=k+1; X=list(range(p)); C=list(range(k-1))
vid={}; cls=[]
def var(*a):
    if a not in vid: vid[a]=len(vid)+1
    return vid[a]
def exactly_one(lits):
    cls.append(list(lits))
    if len(lits)<=6:
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): cls.append([-lits[i],-lits[j]])
    else:
        s=[var('aux',len(cls),i) for i in range(len(lits)-1)]
        cls.append([-lits[0],s[0]])
        for i in range(1,len(lits)-1):
            cls.append([-lits[i],s[i]]); cls.append([-s[i-1],s[i]]); cls.append([-lits[i],-s[i-1]])
        cls.append([-lits[-1],-s[-1]])
E=lambda v,w: (min(v,w),max(v,w))
if var_.startswith('cyc'):
    # canonical rep: shift so that u=0
    x=lambda u,v,w,c: var('x',E((v-u)%p,(w-u)%p),c)
else:
    x=lambda u,v,w,c: var('x',u,E(v,w),c)
for u in X:
    for v,w in itertools.combinations([y for y in X if y!=u],2): exactly_one([x(u,v,w,c) for c in C])
for u in X:
    for v in X:
        if v==u: continue
        for c in C: exactly_one([x(u,v,w,c) for w in X if w not in (u,v)])
for v,w in itertools.combinations(X,2):
    for c in C: exactly_one([x(u,v,w,c) for u in X if u not in (v,w)])
if var_ in ('base','cyc'):
    for w in range(2,k+1): cls.append([x(0,1,w,w-2)])
with open(out,'w') as f:
    f.write(f"p cnf {len(vid)} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
print('lq k',k,var_,'vars',len(vid),'clauses',len(cls))
