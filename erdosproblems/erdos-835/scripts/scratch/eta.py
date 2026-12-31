"""o_B(C) = sgn of phi_C^B relative to order-preserving B->B^c. Test o_B(C) = eps(C)*eta(B) with candidate eta.
usage: eta.py k ncopies"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); N=int(sys.argv[2]); n=2*k
V=list(itertools.combinations(range(n),k)); pool=IDPool(); S=Cadical153()
for T in itertools.combinations(range(n),k-1):
    l=[pool.id(tuple(sorted(T+(z,)))) for z in range(n) if z not in T]
    for cl in CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
assert S.solve(); m=set(S.get_model()); C0=[frozenset(s) for s in V if pool.id(s) in m]
def sgnlist(a):  # sign of permutation given as list of images (a permutation of range(len))
    s=1; seen=[0]*len(a)
    for i in range(len(a)):
        if not seen[i]:
            j=i; L=0
            while not seen[j]: seen[j]=1; j=a[j]; L+=1
            if L%2==0: s=-s
    return s
def o(D,B):
    Bs=sorted(B); Bc=sorted(set(range(n))-B); pos={y:i for i,y in enumerate(Bc)}
    img=[]
    for x in Bs:
        for y in Bc:
            if (B-{x})|{y} in D: img.append(pos[y]); break
    return sgnlist(img)
cands={'1':lambda B:1,'sumB':lambda B:(-1)**sum(B)}
random.seed(3); bad={c:0 for c in cands}; tot=0
for it in range(N):
    p=list(range(n)); random.shuffle(p); D=frozenset(frozenset(p[x] for x in b) for b in C0)
    vals=[(B,o(D,B)) for B in map(frozenset,random.sample(V,300)) if B not in D]
    for c,f in cands.items():
        prod=set(v*f(B) for B,v in vals)
        if len(prod)>1: bad[c]+=1
    tot+=1
print('k',k,'designs',tot,'designs where o_B*eta(B) is NOT constant:',bad)
