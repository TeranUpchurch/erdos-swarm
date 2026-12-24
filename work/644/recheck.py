# Recheck suspicious confined sub-masses with longer search from fresh random starts. usage: python recheck.py seed tl key...
import sys, json, glob, random, time
from lib import Lib, E6
import pickle
seed, tl = int(sys.argv[1]), float(sys.argv[2]); res = {}
for g in glob.glob('lost_*.json'): res.update(json.load(open(g)))
L = Lib(6, E6, 6, 'rc6_%d.pkl' % seed); L.newD = []
for g in glob.glob('l*6_*.pkl')+glob.glob('rc6_*.pkl'):
    for p in pickle.load(open(g, 'rb')):
        if p not in L.key: L.key.add(p); L.pats.append(p)
L.reset(); L.rng = random.Random(seed)
for k in sys.argv[3:]:
    m = res[k][1]; v, i, sol = L.query([x/12 for x in m], 2/3, tl)
    print(k, [round(x, 2) for x in m], round(v, 5), [(['P1','P2','P3','Q1','Q2','Q3'][a], ''.join(str(j) for j in range(6) if S >> j & 1), round(12*x, 3)) for a, S, x in sol], flush=True)
L.save()
