"""Find cyclic LSTS(19) solutions T (cube Y) and try to extend each to a cyclic LSQS(20) with A-derived = T.
usage: ext.py Y nsol seconds_per_ext"""
import sys, itertools, time, subprocess
from pysat.formula import CNF
from pysat.solvers import Solver
Y, nsol, T = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
G = 'C:/Users/teran/<separate-compute-repo>/scripts/genpar.py'; P = sys.executable
subprocess.run([P, G, 'cl', '19', str(Y), 'clY.cnf'], check=True, capture_output=True)
subprocess.run([P, G, 'cyc', '20', 'x', 'c20.cnf'], check=True, capture_output=True)
T3 = list(itertools.combinations(range(19), 3)); Q4 = {Q: i + 1 for i, Q in enumerate(itertools.combinations(range(20), 4))}
rel = lambda x: x if x < 17 else x + 1          # cl B=17,C=18 -> cyc B=18,C=19 ; A=17
cl = Solver(name='cadical153', bootstrap_with=CNF(from_file='clY.cnf').clauses)
big = CNF(from_file='c20.cnf').clauses
found = 0
while found < nsol and cl.solve():
    m = cl.get_model(); tr = [T3[v - 1] for v in m if 0 < v <= len(T3)]
    cl.add_clause([-(T3.index(t) + 1) for t in tr])
    units = [Q4[tuple(sorted([17] + [rel(x) for x in t]))] for t in tr]
    s = Solver(name='cadical153', bootstrap_with=big)
    t0 = time.time()
    import threading
    tm = threading.Timer(T, lambda: s.interrupt()); tm.start()
    r = s.solve_limited(assumptions=units, expect_interrupt=True); tm.cancel()
    found += 1
    print(f'LSTS #{found}: extension {"SAT" if r else ("UNSAT" if r is False else "UNKNOWN")} {time.time()-t0:.1f}s', flush=True)
    s.delete()
