# Landscape of static values L(p,q,r) (upper bounds) over the balanced-request region. usage: python map2.py t tl
import sys, time, glob, pickle
from lib import Lib, E6
t, tl = float(sys.argv[1]), float(sys.argv[2])
L = Lib(6, E6, 6, 'lm2.pkl'); L.newD = []
for g in glob.glob('lib6_*.pkl')+glob.glob('lm6_*.pkl')+glob.glob('rc6_*.pkl'):
    for p in pickle.load(open(g, 'rb')):
        if p not in L.key: L.key.add(p); L.pats.append(p)
L.reset()
def mass(p):
    m = list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]
    for i in range(3):
        if p[i] < 1e-9: m[3+i] = 0
    return m
b = 1-2*t/3; T0 = time.time()
for i in range(5):
    p = t/2+(b-t/2)*i/4; h = 1-t/2-p/2
    print('p %.4f h %.4f  (columns r = 0, .01, .05, .1, .15, .2, .25, .3, h; only r<=q)' % (p, h), flush=True)
    for q in [0.1, 0.2, 0.25, 0.3, t/2, h]:
        if q > h+1e-9: continue
        row = []
        for r in [0, .01, .05, .1, .15, .2, .25, .3, h]:
            if r > q+1e-9: continue
            row.append('%.4f' % L.query(mass((p, q, r)), t, tl)[0])
        print('   q %.3f ' % q, ' '.join(row), flush=True)
L.save(); print('time', time.time()-T0)
