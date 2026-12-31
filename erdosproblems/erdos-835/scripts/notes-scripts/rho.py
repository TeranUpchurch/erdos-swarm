"""Build S(3,4,8) and S(5,6,12) as PSL(2,q) orbits, compute rho for adjacent non-blocks,
and test whether rho = m_b o m_a inside a single derived STS slice."""
import itertools, collections, sys
from fractions import Fraction
INF='inf'
def psl_orbit(q, base):
    pts=[INF]+list(range(q))
    def ap(a,b,c,d,x):
        if x==INF: return INF if c==0 else (a*pow(c,-1,q))%q
        den=(c*x+d)%q
        if den==0: return INF
        return ((a*x+b)*pow(den,-1,q))%q
    sq={(i*i)%q for i in range(1,q)}
    gens=[]
    for a,b,c,d in itertools.product(range(q),repeat=4):
        if (a*d-b*c)%q==1: gens.append((a,b,c,d))
    orb=set()
    for g in gens: orb.add(frozenset(ap(*g,x) for x in base))
    idx={p:i for i,p in enumerate(pts)}
    return [frozenset(idx[x] for x in B) for B in orb]
def check(C,k):
    n=2*k; cnt=collections.Counter()
    for B in C:
        for T in itertools.combinations(sorted(B),k-1): cnt[T]+=1
    ok=all(cnt[T]==1 for T in itertools.combinations(range(n),k-1))
    return ok
def phi(Cs,B,n):
    Bc=[y for y in range(n) if y not in B]; f={}
    for x in B:
        for y in Bc:
            if frozenset(B-{x}|{y}) in Cs: f[x]=y
    return f
def cyc(p):
    seen=set(); t=[]
    for s in p:
        if s in seen: continue
        L=0; x=s
        while x not in seen: seen.add(x); x=p[x]; L+=1
        t.append(L)
    return tuple(sorted(t,reverse=True))
for q,k in ((7,4),(11,6)):
    sq=sorted({(i*i)%q for i in range(1,q)})
    C=psl_orbit(q,[INF]+sq); n=2*k
    print('k',k,'blocks',len(C),'S(k-1,k,2k)?',check(C,k))
    Cs=set(C); types=collections.Counter(); slicehit=collections.Counter(); tot=0
    for B in map(frozenset,itertools.combinations(range(n),k)):
        if B in Cs: continue
        f=phi(Cs,B,n); finv={v:u for u,v in f.items()}
        for x0 in B:
            for y0 in range(n):
                if y0 in B: continue
                Bp=frozenset(B-{x0}|{y0})
                if Bp in Cs: continue
                fp=phi(Cs,Bp,n); x1=finv[y0]
                dom=[x for x in B if x not in (x0,x1)]
                r={x:finv[fp[x]] for x in dom}
                types[cyc(r)]+=1; tot+=1
                # test: is r(x)=z equal to m_{y0}(m_{x0}(x)) in the STS slice at R = B - {x0, x, ?}
                # generic test: for each 3-subset U of B containing x0, slice R=B-U; STS triples on R^c
                for U in itertools.combinations(sorted(B-{x0}),2):
                    R=B-{x0}-set(U)
                    def third(a,b):
                        for c in range(n):
                            if c in R or c in (a,b): continue
                            if frozenset(R|{a,b,c}) in Cs: return c
                    good=True
                    for x in U:
                        if x==x1: continue
                        c=third(x0,x); z=third(y0,c)
                        if z!=r[x]: good=False
                    slicehit[good]+=1
        if tot>3000: break
    print(' rho types',dict(types)); print(' slice m_y0 m_x0 matches',dict(slicehit))
