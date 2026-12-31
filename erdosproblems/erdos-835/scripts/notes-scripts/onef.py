"""1-factorizations of K_n: parity of sigma_{pq}(u)=v iff col(pu)=col(qv). Test whether
sgn sigma_{pq} = -s(p)s(q) form (all-odd property) and how often all sigma are odd."""
import random, itertools, collections, sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
def sgn(p):
    p=dict(p); s=1; seen=set()
    for a in list(p):
        if a in seen: continue
        L=0; x=a
        while x not in seen: seen.add(x); x=p[x]; L+=1
        s*= (-1)**(L-1)
    return s
def rand1f(n,seed):
    # random 1-factorization via SAT with random phases
    pool=IDPool(); E=list(itertools.combinations(range(n),2)); S=Cadical153()
    X=lambda e,c: pool.id((e,c))
    for e in E:
        for cl in CardEnc.equals([X(e,c) for c in range(n-1)],1,vpool=pool,encoding=EncType.pairwise).clauses: S.add_clause(cl)
    for v in range(n):
        for c in range(n-1):
            lits=[X(e,c) for e in E if v in e]
            for cl in CardEnc.equals(lits,1,vpool=pool,encoding=EncType.pairwise).clauses: S.add_clause(cl)
    rnd=random.Random(seed); 
    # fix colour of edges at vertex 0 to break symmetry, random phases elsewhere
    for c in range(n-1): S.add_clause([X((0,c+1),c)])
    S.set_phases([ (pool.id((e,c)) if rnd.random()<0.5 else -pool.id((e,c))) for e in E for c in range(n-1)])
    # random extra unit to diversify
    for _ in range(rnd.randint(0,3)):
        e=rnd.choice(E[n-1:]); c=rnd.randrange(n-1)
        if not S.solve(assumptions=[X(e,c)]): continue
        S.add_clause([X(e,c)])
    assert S.solve(); m=set(l for l in S.get_model() if l>0)
    col={}
    for e in E:
        for c in range(n-1):
            if X(e,c) in m: col[e]=c
    return col
def analyse(n,col):
    part={}
    for (u,v),c in col.items(): part[(u,c)]=v; part[(v,c)]=u
    colpq=lambda p,q: col[(min(p,q),max(p,q))]
    par={}
    for p,q in itertools.permutations(range(n),2):
        sig={part[(p,c)]:part[(q,c)] for c in range(n-1) if c!=colpq(p,q)}
        par[(p,q)]=sgn(sig)
    return par
if __name__=='__main__':
  n=int(sys.argv[1]); N=int(sys.argv[2])
  stat=collections.Counter(); fact=collections.Counter()
  for sd in range(N):
      col=rand1f(n,sd); par=analyse(n,col)
      nodd=sum(1 for v in par.values() if v==-1); stat[nodd]+=1
      # test factorisation sgn sigma_pq = -g(p)g(q): fix g(0)=1, g(q)=-par(0,q)
      g={0:1}; 
      for q in range(1,n): g[q]=-par[(0,q)]
      fact[all(par[(p,q)]==-g[p]*g[q] for p,q in par)]+=1
  print('n',n,'#odd sigma_pq (out of',n*(n-1),') histogram',sorted(stat.items()),' factorises as -g(p)g(q):',dict(fact))
  