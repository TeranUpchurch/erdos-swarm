# Round 11: list the failing reply states of given requests at a profile, with traces, derived triples and a true (longer CP-SAT) value.
# usage: python fails11.py t dl cp nfail names p,q,r
import sys
from srch11 import *
def failing(e, prof, req, cut, cp, rng, nf, casef=cases10, rnd=12):
    P = sizes(*prof); M12 = mass12(P); av = [(i, j, l) for i, j, l in INT if req[l] >= P[l]]; pts = []; out = []; tot = 0
    for lab, Q in casef(e.T, e.dl, prof, req):
        mx = [v for v in Q.V if not any(x != v and all(a <= b for a, b in zip(v, x)) for x in Q.V)]; pts += [(lab, v) for v in mx]
        for _ in range(rnd):
            vs = rng.sample(mx, min(len(mx), rng.choice([2, 2, 3, 4]))); c = [rng.randint(1, 6) for _ in vs]; S = sum(c); pts.append((lab, tuple(sum(a*v[i] for a, v in zip(c, vs))/S for i in range(6))))
    rng.shuffle(pts)
    for lab, v in pts:
        tot += 1; m = [max(0., float(ev(c, v))) for c in M12]; T = [0]+[float(ev(tr(j), v)) for j in (1, 2, 3)]; D = [(float(P[l]), T[i], T[j]) for i, j, l in av]
        x = e.val(m, D, cut, cp)
        if x > cut:
            w, pat, lb = farm.cps(m, E12, list(range(6, 12)), 5, cp*2, N=400)
            out.append((lab, [round(float(a), 3) for a in v], 'T', [round(a, 3) for a in T[1:]], 'der', [tuple(round(a, 3) for a in d) for d in D], 'main %.4f lb %.4f' % (w, lb)))
            if len(out) >= nf: break
    return out, tot, len(pts)
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); e = Ev11(t, Fr(a[2])); prof = tuple(F(x) for x in a[6].split(',')); N = named11(t, prof); rng = random.Random(2)
    for nm in a[5].split(','):
        o, n, N_ = failing(e, prof, N[nm], e.t+5e-4, float(a[3]), rng, int(a[4])); print(nm, [round(float(x), 3) for x in N[nm]], 'tested', n, 'of', N_, 'fails', len(o))
        for x in o: print('   ', *x, flush=True)
    e.save()
