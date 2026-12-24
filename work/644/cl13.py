import pickle, sys
from fractions import Fraction as Fr
CL = pickle.load(open('clib_%s.pkl' % sys.argv[1], 'rb'))
for c in CL: print(c['name'], [[round(float(min(v[i] for v in c['V'])), 4), round(float(max(v[i] for v in c['V'])), 4)] for i in range(3)])
