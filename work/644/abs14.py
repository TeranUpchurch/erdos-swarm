# Two anchors + absorption: for intersection s, find the largest absorbable outside mass sig with static plan value <= t.
# Also forces every P3-mask to contain row 'hub' (index 2..8) if HUB is given, so a single last row absorbs.
# python abs14.py N tl t s1,s2,.. sig1,sig2,.. [hub]
import sys
from ortools.sat.python import cp_model
import conf14
N = int(sys.argv[1]); tl = float(sys.argv[2]); t = float(sys.argv[3])
ss = [float(x) for x in sys.argv[4].split(',')]; sg = [float(x) for x in sys.argv[5].split(',')]
for s in ss:
    for sig in sg:
        atoms = [(0, s), (2, 1-s), (1, 1-s), (3, sig)]
        L, plan = conf14.completion(atoms, 2, N, tl)
        p3 = [''.join(str(j+2) for j in range(7) if S >> j & 1) for S, m in plan.get(0, [])] if plan else None
        rs = [''.join(str(j+2) for j in range(7) if S >> j & 1) for S, m in plan.get(3, [])] if plan and 3 in plan else None
        com = None
        if plan and 0 in plan:
            c = 127
            for S, m in plan[0]: c &= S
            com = ''.join(str(j+2) for j in range(7) if c >> j & 1)
        print('s', s, 'sig', sig, 'value', L, 'ok' if L is not None and L <= t else 'NO', 'P3 masks', p3, 'common rows', com, 'rest masks', rs, flush=True)
