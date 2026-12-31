import sys,time
from pysat.formula import CNF; from pysat.solvers import Cadical153
S=Cadical153(bootstrap_with=CNF(from_file=sys.argv[1]).clauses); t=time.time(); r=S.solve()
print(' ',sys.argv[2], 'SAT' if r else 'UNSAT', round(time.time()-t,1),'s',flush=True)
