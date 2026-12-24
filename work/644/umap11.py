# Round 11: map of the UNCONDITIONAL region U_t: triples with empty common part, sizes p>=q>=r, won with no structural hypothesis by
# K1+/K2+, static six rows, or ONE reply (only |G| = k is used; derived triples allowed).   HEURISTIC sampling of the replies.
# usage: python umap11.py t step cp secs part nparts [pmin pmax]        results: umap11_<t>_<part>.pkl
import sys, math
from win11 import *
def casesU(t, dl, prof, req):
    P = sizes(*prof); hi = [max(Fr(0), P[i]-req[i]) for i in range(6)]
    Q = from_ineqs([Fr(0)]*6, hi, [tuple([Fr(1)]+[Fr(-1)]*6)]); return [('u', Q)] if Q is not None else []
def fill(target, P, t):      # scale a target vector on the doubles into 0<=a<=P with total t (water-filling)
    a = [min(max(Fr(0), x), P[i]) for i, x in enumerate(target)]
    for _ in range(8):
        d = t-sum(a)
        if abs(d) < Fr(1, 10**9): break
        fr = [i for i in range(3) if (a[i] < P[i] if d > 0 else a[i] > 0)]
        if not fr: break
        a = [min(max(Fr(0), a[i]+(d/len(fr) if i in fr else 0)), P[i]) for i in range(3)]
    return tuple(a+[Fr(0)]*3) if abs(t-sum(a)) < Fr(1, 10**6) else None
def namedU(t, prof):
    P = sizes(*prof); S = sum(P[:3]); out = {}
    T = fill([t/3]*3, P, t); E = fill([P[i]-(S-t)/3 for i in range(3)], P, t)
    if T: out['T'] = T
    if E: out['E'] = E; out['TE'] = tuple((a+b)/2 for a, b in zip(T, E)); out['E2'] = fill([P[i]+(P[i]-S/3)/2-(S-t)/3 for i in range(3)], P, t); out['PR'] = fill([P[i]*t/S for i in range(3)], P, t)
    out.update({k: v for k, v in named11(t, prof).items() if k in ('D', 'bal13_3', 'bal23_3', 'bal12_3', 'M', 'N', 'Z')}); return {k: v for k, v in out.items() if v}
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); st = Fr(a[2]); cp = float(a[3]); secs = float(a[4]); pt, np_ = int(a[5]), int(a[6]); lo = Fr(a[7]) if len(a) > 7 else Fr(1, 5); hi = Fr(a[8]) if len(a) > 8 else Fr(3, 5)
    e = Ev11(t, Fr(1, 2)); g = globals(); import win11; win11.named11 = namedU; rng = random.Random(1); res = {}
    n = int((hi-lo)/st); pts = [(lo+st*i, st*j, st*k) for i in range(n+1) for j in range(1, 60) for k in range(0, j+1) if st*j <= lo+st*i and lo+st*i+st*j <= 1]
    pts = [z for z in pts if sum(z) >= t-Fr(1, 1000)]; todo = []
    for z in pts:
        v = e.triple([float(x) for x in z]); v = v if v < 1 else v
        if v > float(t)-0.029: v = e.S.query([float(x) for x in [z[2], z[1], z[0], 1-z[0]-z[1], 1-z[0]-z[2], 1-z[1]-z[2]]], e.t, 0, search=False)[0]
        if v <= e.t+1e-6: res[z] = 'S/K'
        else: todo.append(z)
    todo = todo[pt::np_]; print('points', len(pts), 'static/K', len(res), 'mine', len(todo), flush=True)
    import io, contextlib
    for z in todo:
        with contextlib.redirect_stdout(io.StringIO()): o = win11.decide(e, z, ['all'], secs, cp, rng, casef=casesU)
        res[z] = o; w = o[-1][0] if o and o[-1][1] == 'WIN' else 'LOST'; print([round(float(x), 3) for x in z], w, '' if w != 'LOST' else o, flush=True)
    pickle.dump(res, open('umap11_%s_%d.pkl' % (str(t).replace('/', '_'), pt), 'wb'))
