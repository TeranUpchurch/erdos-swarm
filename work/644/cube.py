# General state: atoms = Venn cells of the m edges seen so far (cell = bitmask of edges containing the point; cell 0 = outside).
# Bad pairs: cells a,b with a|b = full (loop on the full cell). s = r-m rows left. Pattern library per m.
import glob, pickle, os
from lib import Lib
def cube_edges(m):
    f = (1 << m)-1
    return [(a, b) for a in range(f+1) for b in range(a, f+1) if a | b == f]
def cube_lib(m, r=9, tag='0'):
    L = Lib(1 << m, cube_edges(m), r-m, None); L.newD = []; L.path = 'cube_%d_%d_%s.pkl' % (r, m, tag)
    for g in glob.glob('cube_%d_%d_*.pkl' % (r, m)):
        try:
            for p in pickle.load(open(g, 'rb')):
                if p not in L.key: L.key.add(p); L.pats.append(p)
        except Exception: pass
    if L.pats: L.reset()
    return L
def refine(cells, F, bit):
    """cells: list of masses by mask; F: mass of the new edge in each cell"""
    n = len(cells); return [cells[i]-F[i] for i in range(n)]+list(F)
