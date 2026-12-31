"""Cyclic large set of STS(w): points Z_p + 2 fixed (p = w-2); one STS T meeting every translation orbit of triples once.
Necessary for a cyclic LSQS(w+1) (Z_p + 3 fixed): derive at a fixed point.  usage: clsts.py w"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
w = int(sys.argv[1]); p = w - 2; pts = range(w)
g = lambda x: (x + 1) % p if x < p else x
T3 = list(itertools.combinations(pts, 3)); idx = {t: i + 1 for i, t in enumerate(T3)}; top = [len(T3)]; cls = []
def eo(lits):
    e = CardEnc.equals(lits=lits, bound=1, top_id=top[0], encoding=EncType.seqcounter)
    top[0] = max(top[0], e.nv); cls.extend(e.clauses)
seen = set(); norb = 0
for t in T3:
    if t in seen: continue
    orb = []; r = t
    while r not in orb: orb.append(r); seen.add(r); r = tuple(sorted(map(g, r)))
    eo([idx[x] for x in orb]); norb += 1
for a, b in itertools.combinations(pts, 2): eo([idx[tuple(sorted((a, b, z)))] for z in pts if z not in (a, b)])
cls.append([idx[(0, p, p + 1)]])
s = Solver(name='cadical153', bootstrap_with=cls); t0 = time.time(); r = s.solve()
print(f'cyclic LSTS({w}) Z_{p}+2: orbits={norb}', 'SAT' if r else 'UNSAT', f'{time.time()-t0:.1f}s')
if r:
    m = set(x for x in s.get_model() if 0 < x <= len(T3)); print(sorted(T3[i - 1] for i in m)[:12], '...')
