# Round 11: put the stage-1 / stage-2 results of cells11.py together as one tree per profile piece: cert11_P_<piece>_<t>.pkl
# usage: python assemble11.py t dm piece ...     (dm = the stage-1 diameter used by cells11.py)
import sys, glob
from cells11 import *
t = Fr(sys.argv[1]); dm = float(sys.argv[2])
for piece in sys.argv[3:]:
    tag = '%s_%s' % (piece, str(t).replace('/', '_')); res = {}
    for f in glob.glob('cells11_%s_*.pkl' % tag): res.update(pickle.load(open(f, 'rb')))
    st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); L = lins3(t, piece); stack = [root3(t, piece)]; leaves = []; miss = []; k = [0, 0, 0]
    while stack:
        P = stack.pop()
        if P.path in res:
            r = res[P.path]
            if r[0] == 'reply': leaves.append((P.path, ('reply', r[2], r[3]))); k[2] += len(r[3])
            else: leaves.append((P.path, r[1]))
            continue
        r = simple(P, st, L)
        if r is not None: leaves.append((P.path, r)); continue
        if (P.F.max(0)-P.F.min(0)).max() <= 0.006: miss.append(P)
        else: stack += bis(P)
    print(piece, 'leaves', len(leaves), 'reply cells', sum(x[1][0] == 'reply' for x in leaves), 'reply leaves', k[2], 'MISSING', len(miss), [[round(float(x), 3) for x in cent(P)] for P in miss[:10]])
    if not miss: pickle.dump({'t': t, 'piece': piece, 'leaves': leaves}, open('cert11_P_%s.pkl' % tag, 'wb'))
