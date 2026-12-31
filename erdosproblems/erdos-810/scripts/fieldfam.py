"""F_{p^2} = F_p[i]/(i^2-r), r a non-residue. Colour of {x,x+s}: x + s/2 + c*s^2 (field ops). S = union of cosets of
the index-m subgroup of F_{p^2}^*. Label = coset index. Build the pair hypergraph (as fq2.c), pick best R by brute force over
symmetric subsets (m small), verify through vertex 0."""
import sys, itertools, random
p=int(sys.argv[1]); m=int(sys.argv[2])
r=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
def mul(a,b): return ((a[0]*b[0]+r*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def add(a,b): return ((a[0]+b[0])%p,(a[1]+b[1])%p)
def neg(a): return ((-a[0])%p,(-a[1])%p)
def sc(k,a): return ((k*a[0])%p,(k*a[1])%p)
els=[(x,y) for x in range(p) for y in range(p)]; Z=(0,0)
N=p*p-1
def order(g):
    x=g; k=1
    while x!=(1,0): x=mul(x,g); k+=1
    return k
gen=next(g for g in els if g!=Z and order(g)==N)
lab={}; x=(1,0)
for k in range(N): lab[x]=k%m; x=mul(x,gen)
inv2=(p+1)//2
best=(0,None)
for c in random.sample([e for e in els if e!=Z], min(len(els)-1, int(sys.argv[3]))):
    e=lambda s: mul(c,mul(s,s))
    edges=set()
    for t in els:
        if t==Z: continue
        for u in els:
            if u==Z or u==t: continue
            D=sc(inv2,add(t,neg(u))); E=add(e(t),neg(e(u))); Dk=add(neg(D),E)
            w=neg(Dk); s2=add(add(t,neg(u)),neg(w))
            if w!=Z and s2!=Z and Dk!=u and Dk!=neg(t): edges.add(frozenset((lab[t],lab[u],lab[w],lab[s2])))
            if Dk==Z and u!=neg(t): edges.add(frozenset((lab[t],lab[u])))
    negl=[lab[neg(gen_pow)] for gen_pow in [None]] if False else None
    # symmetric R: -1 has label lab[(p-1,0)] = shift d; R must be closed under +d mod m
    d=lab[(p-1,0)]
    orbits=sorted({frozenset({i,(i+d)%m}) for i in range(m)},key=min)
    for k in range(len(orbits),0,-1):
        found=None
        for comb in itertools.combinations(orbits,k):
            R=set().union(*comb)
            if not any(ed<=R for ed in edges): found=R; break
        if found:
            if len(found)>best[0]: best=(len(found),(c,sorted(found)))
            break
k,info=best
print(f"p={p} m={m}: best |R|={k}/{m}  density e/n^2 ~ {k/(2*m):.4f}  c,R={info}  (#label-hyperedges sample last c: {len(edges)})")
