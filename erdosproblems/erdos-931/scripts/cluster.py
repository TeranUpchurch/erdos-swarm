# Exact check of candidate clusters from smooth-run files.
# Counterexample needs blocks A=(n1+1..n1+k1), B=(n2+1..n2+k2), 3<=k2<=k1, n2>=n1+k1, equal prime sets,
# no prime in [n1,n2]. Lemma: every term of A,B is g-smooth (g = containing gap length < Y), so A and B lie in runs.
import sys
from sympy import isprime, primefactors
Y=700
runs=[]
for f in sys.argv[1:]:
    for l in open(f):
        s,L=map(int,l.split()); runs.append((s,L))
runs.sort()
def pset(a,k):
    s=set()
    for i in range(1,k+1): s.update(primefactors(a+i))
    return s
cands=0; hits=[]
for idx,(s,L) in enumerate(runs):
    # B may be inside the same run (after A) or in a later run within Y
    group=[(s,L)]
    j=idx+1
    while j<len(runs) and runs[j][0]-(s+L)<Y: group.append(runs[j]); j+=1
    if L<6 and len(group)==1: continue
    cands+=1
    # A inside run (s,L): terms n1+1..n1+k1 within [s, s+L-1]
    for n1 in range(s-1, s+L-3):
        for k1 in range(3, s+L-n1):
            if n1+k1>s+L-1: break
            SA=None
            for (t,M) in group:
                for n2 in range(max(n1+k1, t-1), t+M-3):
                    for k2 in range(3, min(k1, t+M-1-n2)+1):
                        if SA is None: SA=pset(n1,k1)
                        if pset(n2,k2)==SA:
                            if not any(isprime(x) for x in range(n1, n2+1)):
                                hits.append((n1,k1,n2,k2)); print('COUNTEREXAMPLE',n1,k1,n2,k2,flush=True)
print('clusters',cands,'counterexamples',len(hits))
