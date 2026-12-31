import sys, subprocess, time, threading
from pysat.solvers import Cadical153
from pysat.formula import CNF
v=int(sys.argv[1]); tmo=float(sys.argv[2]); cubes=range(int(sys.argv[3]),int(sys.argv[4]))
P=sys.executable; G='C:/Users/teran/<separate-compute-repo>/scripts/genls.py'
for c in cubes:
    f=f'ls{v}_{c}.cnf'; info=subprocess.run([P,G,str(v),str(c),f],capture_output=True,text=True).stdout.strip()
    s=Cadical153(bootstrap_with=CNF(from_file=f).clauses); tm=threading.Timer(tmo,s.interrupt); tm.start(); t=time.time()
    r=s.solve_limited(expect_interrupt=True); tm.cancel()
    print(info.split(' vars')[0], {True:'SAT',False:'UNSAT',None:'TIMEOUT'}[r], f"{time.time()-t:.1f}s", flush=True)
    if r: print("MODEL FOUND -> large set exists"); break
