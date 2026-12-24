# Round 13: g12.py with the SUM RULE: the extremal triple is, among all (minimal pair E1,E2; E3 missing P3 with both traces distant), one with least
# q+r.  So a reply G that misses P3 with T1, T2 both distant has T1+T2 >= q+r.  (RULE[0] = 'max' restores the old rule.)
# New requests R<h><f>_mu_nu : all of P3; 1-2p points of E_h \ P3 (share mu on Q_h, rest on P); t+p-1 points of E_o \ P3 (share nu on Q_o);
# f = 1: one more point of E_h, so that E_h is distant; f = 0: nothing forced.
# usage (points): python g13.py [RQ=a,b] [ALL=1] [PT=secs] [V=1] [RULE=max] [TT=total] t secs tl p,q,r ...
import g12
from g12 import *
RULE = ['sum']
LIGHT['C'] = (0,)      # piece C: any triple with empty common part and pairs |E1E2| = p' >= p0 close, |E1E3| = q close, |E2E3| = r distant.  Only when
#                          p' = p0 exactly is the coordinate p the gap value; see gapC below.
def casesC(S):
    """piece C: only the gap rule and the light rule for the distant pair (no extremality)"""
    out = []; T, p, d, dl = S['T'], S['p'], S['d'], S['dl']
    for lab in itertools.product('cd', repeat=3):
        if any(lab[i] == 'c' for i in S['F']): continue
        if 0 in S['full'] and lab[1] == lab[2] == 'd': continue
        cs = []
        for i in range(3): cs += [sub(T[i], p)] if lab[i] == 'c' else [sub(d, T[i]), sub(dl, T[i])]
        if SUMC[0] is not None and 2 in S['full'] and lab[0] == lab[1] == 'd':      # sum rule, main profile has q+r >= 2d(p)-eps
            cs = cs+[sub(add(T[0], T[1]), sub(add(d, d), tuple(SUMC[0]*c for c in S['one'])))]
        out.append((''.join(lab), cs))
    return out
SUMC = [None]
def cases(S):
    if PIECE[0] == 'C': return casesC(S)
    if RULE[0] == 'max' or PIECE[0] not in ('B', 'LL'): return OLDC(S)
    out = []; T, p, d, dl = S['T'], S['p'], S['d'], S['dl']; s = add(S['m'][0], S['m'][1])
    for lab in itertools.product('cd', repeat=3):
        if any(lab[i] == 'c' for i in S['F']): continue
        if any(all(lab[j] == 'd' for j in OTH[i]) for i in S['full'] if i in (0, 1)): continue
        cs = []
        for i in range(3): cs += [sub(T[i], p)] if lab[i] == 'c' else [sub(d, T[i]), sub(dl, T[i])]
        if 2 in S['full'] and lab[0] == lab[1] == 'd': cs = cs+[sub(add(T[0], T[1]), s)]
        out.append((''.join(lab), cs))
    return out
OLDC = g12.cases; g12.cases = cases
CLIB = []; FAKE = [0]
def loadC(t):
    fn = 'clib_%s.pkl' % str(t).replace('/', '_'); CLIB[:] = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else []; return fn
OLDB = g12.boards
def boards(S, t, libs):
    B, lins = OLDB(S, t, libs)
    if 2 in S['full'] and PIECE[0] == 'B':          # derived triple (E1,E2,G): contains the minimal pair, x = p0
        x = S['m'][2]; y, z = S['T'][0], S['T'][1]; n = S['n']
        if FAKE[0]:
            zl = S['one'] if False else tuple(Fr(FAKE[1])*c for c in S['one']); yh = tuple(Fr(FAKE[2])*c for c in S['one'])
            lins += [('FAKEa@3', [sub(y, x), sub(S['d'], z), sub(z, zl), sub(add(x, yh), y)]), ('FAKEb@3', [sub(z, x), sub(S['d'], y), sub(y, zl), sub(add(x, yh), z)])]
        for j, c in enumerate(CLIB):
            for tag, (yy, zz) in (('a', (y, z)), ('b', (z, y))):
                lins.append(('C%d%s@3' % (j, tag), [tuple(f[0]*(1 if i == 0 else 0)+f[1]*x[i]+f[2]*yy[i]+f[3]*zz[i] for i in range(n+1)) for f in c['C']]))
    return B, lins
g12.boards = boards
def req7(t):
    R = req6(t); one = FF(1, 0, 0, 0); x = lin((1, one), (-2, M6[2])); y = lin((t-1, one), (1, M6[2]))
    for h in (0, 1):
        o = 1-h
        for mu in (0, Fr(1, 2), 1):
            for nu in (0, Fr(1, 2), 1):
                A = [Z4]*6; A[2] = M6[2]; A[o] = lin((1-mu, x)); A[3+h] = lin((mu, x)); A[h] = lin((1-nu, y)); A[3+o] = lin((nu, y))
                for f in (0, 1): R['R%d%d_%s_%s' % (h+1, f, mu, nu)] = (tuple(A), (h,) if f else ())
    rem = lin((t, one), (-1, M6[2]), (-1, M6[0]))          # X: all of P3 and P1, the rest split a:P2, b:Q2, c:Q1, rest Q3
    H = [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)]
    for a_ in H:
        for b_ in H:
            for c_ in (Fr(0), Fr(1, 4), Fr(1, 2)):
                if a_+b_+c_ > 1: continue
                A = [Z4]*6; A[2] = M6[2]; A[0] = M6[0]; A[1] = lin((a_, rem)); A[4] = lin((b_, rem)); A[3] = lin((c_, rem)); A[5] = lin((1-a_-b_-c_, rem))
                R['X_%s_%s_%s' % (a_, b_, c_)] = (tuple(A), ())
    return R
if __name__ == '__main__':
    a = sys.argv; O = dict(x.split('=') for x in a if '=' in x); a = [x for x in a if '=' not in x]; t = Fr(a[1]); secs = float(a[2]); tl = float(a[3]); libs = gl(); PIECE[0] = O.get('PC', 'B'); R = req7(t); T0 = time.time(); RULE[0] = O.get('RULE', 'sum'); loadC(t); print('clib', len(CLIB)); FAKE[:] = [int(O.get('FAKE', 0)), O.get('FZ', '0'), O.get('FY', '1')]; SUMC[0] = Fr(O['SC']) if 'SC' in O else None
    ks = O['RQ'].split(',') if 'RQ' in O else ['T', 'D21_0_0', 'T2', 'TE', 'F3_1/2', 'F3_2/3', 'F3_3/4']+[k for k in R if k[0] == 'R' and '1/2' not in k]+['D21_0_1/2', 'E', 'T1']
    for z in a[4:]:
        prof = tuple(Fr(x) for x in z.split(','))
        for k in ks:
            if time.time()-T0 > float(O.get('TT', 280)): print('STOP'); break
            if not fits(R[k], [prof]): print('  ', k, 'no fit'); continue
            inf = []; T2 = time.time(); o = gtry(t, R[k], libs, secs, tl, prof=prof, info=inf)
            print(z, k, 'WIN '+str({c: len(v) if v else 0 for c, v in o.items()}) if o is not None else 'lost '+str(inf[0][:4])+(str(inf[0][4]) if 'V' in O else ' val '+str([x[1] for x in inf[0][4]])), round(time.time()-T2, 1), flush=True)
            if o is not None and 'ALL' not in O: break
    pickle.dump(libs[0], open('g12lib_%d.pkl' % os.getpid(), 'wb'))
