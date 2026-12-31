"""Controls for gencyc encoding: drop orbit constraints -> SQS(14) alone must be SAT; drop the SQS constraints -> SAT;
check a solution of 'SQS + unit' and of 'orbits + unit'."""
import sys, itertools
from pysat.solvers import Cadical153
v=int(sys.argv[1]); p=v-3; pts=list(range(v)); g=lambda x:(x+1)%p if x<p else x
Q4=list(itertools.combinations(pts,4)); idx={Q:i+1 for i,Q in enumerate(Q4)}
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def build(orb,sqs):
    pool=IDPool(start_from=len(Q4)+1); cl=[]
    def eo(l): cl.extend(CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    if orb:
        seen=set()
        for Q in Q4:
            if Q in seen: continue
            o=[];R=Q
            for _ in range(p): o.append(R); seen.add(R); R=tuple(sorted(map(g,R)))
            eo([idx[R] for R in o])
    if sqs:
        for T in itertools.combinations(pts,3): eo([idx[tuple(sorted(T+(z,)))] for z in pts if z not in T])
    cl.append([idx[(0,p,p+1,p+2)]]); return cl
for o,s in ((False,True),(True,False)):
    S=Cadical153(bootstrap_with=build(o,s)); print('orbits' if o else '', 'sqs' if s else '', 'with unit:', 'SAT' if S.solve() else 'UNSAT')
