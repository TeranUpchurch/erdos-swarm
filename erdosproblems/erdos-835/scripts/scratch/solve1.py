import sys, time
from pysat.solvers import Cadical153
from pysat.formula import CNF
s=Cadical153(bootstrap_with=CNF(from_file=sys.argv[1]).clauses); t=time.time()
print(sys.argv[1], 'SAT' if s.solve() else 'UNSAT', f"{time.time()-t:.0f}s", flush=True)
