# Round 10: build the whole certificate for f(k,9) <= tau0 k + O(1) with light threshold dl.  usage: python final10.py tnum tden dlnum dlden [only ...]
# writes cert10f_<name>_<tag>.pkl  (checked by verify10.py)
import sys, pickle, time
from fractions import Fraction as Fr
import r10, r10b, r10c
from eng8 import solve
t = Fr(int(sys.argv[1]), int(sys.argv[2])); dl = Fr(int(sys.argv[3]), int(sys.argv[4])); only = sys.argv[5:]
tag = '%d_%d_%d_%d' % (t.numerator, t.denominator, dl.numerator, dl.denominator); lam = (2-t)/3
F = Fr
JOBS = [  # (file name, kind, part, options)
    ('P_light', 'prof', 'light', {}), ('P_B', 'prof', 'B', {}), ('P_LL', 'prof', 'LL', {}), ('P_LH', 'prof', 'LH', {}), ('P_HH', 'prof', 'HH', {}),
    ('R_M1', 'rep', 'M1', {}), ('R_M1L', 'rep', 'M1L', {}), ('R_N1', 'rep', 'N1', {}), ('R_N1L', 'rep', 'N1L', {}),
    ('R_N2L', 'rep', 'N2L', {}), ('R_N2LL', 'rep', 'N2LL', {}), ('R_M2', 'rep', 'M2', {}),
    ('X_N2b', 'multi', 'N2', {'PL': '87/200', 'PH': '12/25', 'QL': '3/10', 'BN': '3/50'}),
    ('X_N2c', 'multi', 'N2', {'PL': '47/100', 'PH': '12/25', 'QL': '1/5', 'BN': '1/50'}),
    ('X_N2d', 'multi', 'N2', {'PL': '12/25', 'QL': '1/5', 'BN': '1/25'})]
for i, (a, b, c, d) in enumerate(r10.DBOX):
    for ty in 'cd': JOBS.append(('X_D%d%s' % (i, ty), 'multi', 'D', {'PL': str(a), 'PH': str(b), 'QL': str(c), 'RL': str(d), 'TY': ty}))
ok = True
for fn, kind, part, opt in JOBS:
    if only and fn not in only: continue
    r10c.OPT.clear(); r10c.OPT.update(opt); T0 = time.time()
    if kind == 'prof': leaves, left = r10c.run2('P_'+part, t, dl, 120, 0.0005, 4)
    elif kind == 'multi': leaves, left = r10c.run2(part, t, dl, 120, 0.002, 8)
    else: leaves, left = r10.run(t, dl, part, 120, 0.002, 1, Fr(3, 50), write=False)
    out = {'name': fn, 'part': part, 'kind': kind, 't': t, 'dl': dl, 'opt': dict(opt), 'leaves': [(Q.path, x) for Q, x in leaves], 'left': [Q.path for Q in left]}
    pickle.dump(out, open('cert10f_%s_%s.pkl' % (fn, tag), 'wb'))
    print('##', fn, 'leaves', len(leaves), 'LEFT', len(left), round(time.time()-T0, 1), 's', flush=True); ok = ok and not left
print('ALL BUILT' if ok else 'SOME LEFT')
