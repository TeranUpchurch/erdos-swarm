# Round 11: grid map of the profile pieces with all tools: lin tests (K+, M1, N1), static library, then one-reply requests (win11.decide).
# usage: python pmap11.py t dl step cp secs part nparts pieces(comma) [names(comma)]     HEURISTIC sampling
import sys, io, contextlib
import map11, r10, stat8
from umap11 import *
import win11
def allnamed(t, prof):
    N = namedU(t, prof); M = named11(t, prof); out = {k: N[k] for k in ('T', 'TE', 'E', 'PR') if k in N}
    out.update({k: M[k] for k in M if k in NAMES}); return out
NAMES = ['D', 'bal13_3', 'bal23_3', 'bal13_2', 'bal13_4', 'bal23_2', 'bal23_4', 'bal12_3', 'M', 'N', 'mix13_3', 'mix23_3']
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); dl = Fr(a[2]); st = Fr(a[3]); cp = float(a[4]); secs = float(a[5]); pt, np_ = int(a[6]), int(a[7])
    if len(a) > 9: NAMES[:] = a[9].split(',')
    e = Ev11(t, dl); win11.named11 = allnamed; rng = random.Random(1)
    for name in a[8].split(','):
        P = from_ineqs(*r10.pieces(t, dl)[name]); L = [x for x in r10.tests(t, name, Fr(3, 50)) if x.name[:2] in ('K1', 'K2', 'M1', 'N1')]
        mn = [min(v[i] for v in P.V) for i in range(3)]; mx = [max(v[i] for v in P.V) for i in range(3)]; ax = []
        for i in range(3): n = max(1, round((mx[i]-mn[i])/st)); ax.append([mn[i]+(mx[i]-mn[i])*j/n for j in range(n+1)])
        pts = [z for z in itertools.product(*ax) if all(ev(c, z) >= 0 for c in P.C)]; todo = []; n0 = 0
        for z in pts:
            if any(x.fail(z) is None for x in L) or e.S.query([float(x) for x in [z[2], z[1], z[0], 1-z[0]-z[1], 1-z[0]-z[2], 1-z[1]-z[2]]], e.t, 0, search=False)[0] <= e.t+1e-6: n0 += 1
            else: todo.append(tuple(Fr(x).limit_denominator(5000) for x in z))
        todo = todo[pt::np_]; print(name, 'points', len(pts), 'lin/static', n0, 'mine', len(todo), flush=True)
        for z in todo:
            with contextlib.redirect_stdout(io.StringIO()): o = win11.decide(e, z, ['all'], secs, cp, rng, casef=casesU if name == 'light' else cases10)
            w = o[-1][0] if o and o[-1][1] == 'WIN' else 'LOST'; print([round(float(x), 3) for x in z], w, '' if w != 'LOST' else o, flush=True)
