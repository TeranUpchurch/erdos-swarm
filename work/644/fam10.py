# Round 10: two-parameter "threshold" requests at a fixed profile (generalises M1/N1/N2).
# avoid all of a distant double A = Ei cap Ej; hub Ei: avoid 1-a-p points of Ei\A (u of its other double, rest private) so |G cap Ei| < p -> distant;
# other Ej: avoid t+p-1 points of Ej\A (v of its other double, rest private).  usage: fam10.py t dl secs p,q,r ...
import sys, time, random
from gen10 import *
VAR = {'P2:E1': (1, 2, 3, 0, 5), 'P2:E3': (1, 0, 5, 2, 3), 'P1:E2': (0, 2, 4, 1, 5), 'P1:E3': (0, 1, 5, 2, 4)}  # A, hub double, hub private, other double, other private
def fam(t, prof, steps=5):
    p = prof[0]; P = sizes(*prof); out = []
    for nm, (A, hd, hp, od, op) in VAR.items():
        U = 1-P[A]-p; S = t+p-1
        if U < 0 or S < 0: continue
        ulo, uhi = max(Fr(0), U-P[hp]), min(U, P[hd]); vlo, vhi = max(Fr(0), S-P[op]), min(S, P[od])
        if ulo > uhi or vlo > vhi: continue
        for i in range(steps):
            for j in range(steps):
                u = ulo+(uhi-ulo)*i/(steps-1); v = vlo+(vhi-vlo)*j/(steps-1)
                R = [Fr(0)]*6; R[A] = P[A]; R[hd] += u; R[hp] += U-u; R[od] += v; R[op] += S-v
                out.append((nm, i, j, tuple(R)))
    return list({o[3]: o for o in out}.values())
if __name__ == '__main__':
    t = F(sys.argv[1]); dl = F(sys.argv[2]); secs = float(sys.argv[3])
    for a in sys.argv[4:]:
        prof = tuple(F(x) for x in a.split(',')); rng = random.Random(3); E = Ev(prof, t); T0 = time.time(); L = fam(t, prof); rng.shuffle(L); res = []; k = 0
        print('t', float(t), 'profile', a, len(L), 'requests', flush=True)
        for nm, i, j, req in L:
            if time.time()-T0 > secs: break
            k += 1; w, info, n = test(E, t, dl, prof, req, 0.3, 12, rng); res.append((w, n, nm, i, j, req, info))
        res.sort(key=lambda x: (x[0] > float(t)+1e-4, -x[1])); print('  tried', k, 'wins', sum(x[0] <= float(t)+1e-4 for x in res))
        for x in res[:5]: print('   %.4f n=%d %s %d%d' % x[:5], [round(float(y), 3) for y in x[5]], x[6], flush=True)
