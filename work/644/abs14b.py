# Two anchors + absorption with BIG P3-masks: every P3-mask has >= msz rows and contains the absorbing rows 'need' (row numbers 2..8);
# absorbed outside mass sig may use only masks inside the absorbing rows.  Then harmful outside points must lie in msz - |need|
# early replies (a (msz-|need|)-wise common core).   python abs14b.py N tl s sig msz needrows(e.g. 25)
import sys
import conf14
N = int(sys.argv[1]); tl = float(sys.argv[2]); s = float(sys.argv[3]); sig = float(sys.argv[4]); msz = int(sys.argv[5])
nd = 0
for ch in sys.argv[6]: nd |= 1 << (int(ch)-2)
atoms = [(0, s), (2, 1-s), (1, 1-s), (3, sig)]
L, plan = conf14.completion(atoms, 2, N, tl, cap={3: nd}, minsz={0: msz}, need={0: nd})
print('s', s, 'sig', sig, 'msz', msz, 'need', sys.argv[6], 'value', L)
if plan:
    nm = {0: 'P3', 1: 'E1\\E2', 2: 'E2\\E1', 3: 'abs'}
    for a in plan: print('   ', nm[a], [(''.join(str(j+2) for j in range(7) if S >> j & 1), m) for S, m in plan[a]])
