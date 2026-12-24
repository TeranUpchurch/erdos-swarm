# Round 12: assemble piece B: stage 1 leaves + gc12_B_* cells -> cert12_P_B_<t>.pkl       usage: python asm12.py t dm
from gc12 import *
t = Fr(sys.argv[1]); dm = float(sys.argv[2]); tag = 'B_%s' % str(t).replace('/', '_'); res = loadres(tag); pre = {k[:i] for k in res for i in range(len(k))}
known = pre | set(res); st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); L = lins3(t, 'B'); stack = [root3(t, 'B')]; leaves = []; miss = []
while stack:
    P = stack.pop()
    if P.path in res:
        r = res[P.path]; leaves.append((P.path, ('gap', r[2], r[3]) if r[0] == 'gap' else r[1])); continue
    r = simple(P, st, L)
    if r is not None: leaves.append((P.path, r)); continue
    if (P.F.max(0)-P.F.min(0)).max() <= dm and P.path not in pre: miss.append(P)
    else: stack += kids(P, t, known) if (P.F.max(0)-P.F.min(0)).max() <= dm else bis(P)
from collections import Counter
print('leaves', len(leaves), 'gap cells', sum(x[1][0] == 'gap' for x in leaves), Counter(v[1] for v in res.values() if v[0] == 'gap').most_common(20), 'MISSING', len(miss), [[round(float(x), 3) for x in cent(P)] for P in miss[:12]])
if not miss: pickle.dump({'t': t, 'piece': 'B', 'leaves': leaves}, open('cert12_P_%s.pkl' % tag, 'wb')); print('written')
