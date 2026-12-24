# Round 11: descending request search: the current best request must beat level c at all sampled replies; c is lowered to t.
# usage: python srch11.py t dl secs cp c0 step seed p,q,r ...
import sys
import win11
from win11 import *
def val3(e, m, trs, cut, cp):
    v = min([e.triple(a) for a in trs]+[9])
    if v <= cut: return v
    v = min(v, e.M.query(m, cut, 0, search=False)[0])
    if v <= cut: return v
    w, pat = cpd(m, E12, range(6), 12, 5, cp, cut, floor=0.006); e.ncp += 1
    if w is None: return max(v, cut+1e-3)
    fam = tup([list(p) if p else [31] for p in pat])
    if fam not in e.M.key: e.M.store(list(fam), np.ones(5)/5, None, 0); e.new.append(fam)
    return min(v, w, e.M.query(m, cut, 0, search=False)[0])
Ev11.val = val3
def descend(e, prof, secs, cp, c0, step, rng, casef=cases10, names=None):
    T0 = time.time(); N = named11(e.T, prof); P = sizes(*prof); c = c0; t = e.t; best = None; q = [(n, N[n]) for n in (names or list(N)) if n in N]; k = 0; near = []
    kill = []     # recent killing states (profile fixed): (case label irrelevant) reply vectors
    while time.time()-T0 < secs:
        if q: nm, req = q.pop(0)
        else:
            base = best[1] if best and rng.random() < .7 else rng.choice(near)[1] if near else rng.choice(list(N.values()))
            req = list(base); nm = 'mut'
            for _ in range(rng.choice([1, 1, 2])):
                i, j = rng.sample(range(6), 2); x = min(req[i], P[j]-req[j], Fr(rng.choice([1, 2, 3, 5, 8, 12]), 100)); req[i] -= x; req[j] += x
            req = tuple(req)
        k += 1; w, info, n = score(e, prof, req, max(c, t)+3e-4, cp, rng, casef=casef)
        if w <= max(c, t)+3e-4:
            best = (nm, req, max(c, t))
            if c <= t: break
            c = max(t, min(c, w)-step); q.insert(0, (nm, req)); continue
        near.append((n, req)); near.sort(key=lambda x: -x[0]); near = near[:6]
    e.save(); print([round(float(x), 4) for x in prof], 'req', k, 'cpsat', e.ncp, round(time.time()-T0), 's', 'WIN' if best and best[2] <= t else 'no', best and (best[0], [round(float(x), 4) for x in best[1]], round(best[2], 4)), flush=True); return best
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); e = Ev11(t, Fr(a[2])); print('t', float(t), 'libs', len(e.M.pats), len(e.S.pats), flush=True); rng = random.Random(int(a[7]))
    for z in a[8:]: descend(e, tuple(F(x) for x in z.split(',')), float(a[3]), float(a[4]), float(a[5]), float(a[6]), rng)
