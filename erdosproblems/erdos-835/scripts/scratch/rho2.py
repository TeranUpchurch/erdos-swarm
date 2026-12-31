"""k=6: examine rho orbit structure. For each rho 4-cycle (x, r x, r^2 x, r^3 x), look at the
sets / points involved and test candidate invariants: e.g. is rho^2 an involution given by a
block/matching at a fixed (k-2)- or (k-3)-set?"""
import itertools, collections
exec(open('rho.py').read().split('for q,k in')[0])
q,k=11,6; n=2*k
sq=sorted({(i*i)%q for i in range(1,q)}); C=psl_orbit(q,[INF]+sq); Cs=set(C)
def third(R,a,b):
    for c in range(n):
        if c in R or c in (a,b): continue
        if frozenset(R|{a,b,c}) in Cs: return c
stats=collections.Counter(); ex=0
for B in map(frozenset,itertools.combinations(range(n),k)):
    if B in Cs: continue
    f=phi(Cs,B,n); finv={v:u for u,v in f.items()}
    for x0 in B:
        for y0 in [y for y in range(n) if y not in B]:
            Bp=frozenset(B-{x0}|{y0})
            if Bp in Cs: continue
            fp=phi(Cs,Bp,n); x1=finv[y0]; dom=[x for x in B if x not in (x0,x1)]
            r={x:finv[fp[x]] for x in dom}
            # rho^2 pairs {x, r^2 x}: is the pair {x,r2x} related to a block containing B-{x0,x1,...}?
            r2={x:r[r[x]] for x in dom}
            pairs={frozenset((x,r2[x])) for x in dom}
            # candidate: the matching on dom given by m_S for S = B-{x0,x1} restricted? S is (k-2)-set, m_S matching on S^c which contains x0,x1 and B^c
            S=B-{x0,x1}
            # Test: diagonals of 4-cycle vs pairs {x,x'} such that B - {x,x'} + {?,?} ...
            # record which of the 3 perfect matchings of dom (4 points) equals the rho^2 pairing, vs the two 'edge' matchings
            d=sorted(dom); allm=[frozenset([frozenset((d[0],d[i])),frozenset([e for e in d[1:] if e!=d[i]])]) for i in (1,2,3)]
            m2=frozenset(pairs)
            # candidate matching from blocks: pairs {u,v} in dom with B-{u,v}+{phi(x0)?}...
            cand={}
            for name,(a,b) in {'x0x1':(x0,x1)}.items():
                pass
            # candidate A: for u in dom, partner v with  B - {u,v} + {y0, phi(x0)}? check membership
            for nm,(p1,p2) in {'y0,fx0':(y0,f[x0]),'x0,y0':(x0,y0)}.items():
                M=set()
                for u,v in itertools.combinations(dom,2):
                    if frozenset(B-{u,v}|{p1,p2}) in Cs: M.add(frozenset((u,v)))
                stats[(nm,'eq_r2' if M==set(m2) else ('size%d'%len(M)))]+=1
            # candidate B: pairs {u,v} with u,v ∈ dom such that phi(u),phi(v) and y0 ... 
            M=set()
            for u,v in itertools.combinations(dom,2):
                if frozenset(B-{u,v,x0}|{f[u],f[v],y0}) in Cs: M.add(frozenset((u,v)))
            stats[('Bminus_uvx0_plus_fu_fv_y0', 'eq_r2' if M==set(m2) else 'size%d'%len(M))]+=1
print(dict(stats))
