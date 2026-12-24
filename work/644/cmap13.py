# Round 13: map of C triples (p0, y close, z distant) won by static/K or one gap-rule reply.   python cmap13.py t secs maxtime reqs part nparts p,p.. y-offsets z,z..
from g13 import *
from u12 import static
a = sys.argv; t = Fr(a[1]); secs = float(a[2]); mt = float(a[3]); ks = a[4].split(','); pt, np_ = int(a[5]), int(a[6])
PS = [Fr(x) for x in a[7].split(',')]; YO = [Fr(x) for x in a[8].split(',')]; ZS = [Fr(x) for x in a[9].split(',')]
PIECE[0] = 'C'; libs = gl(); R = req7(t); st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); K = map11.Kforms(t); T0 = time.time()
pts = [(p, p+y, z) for p in PS for y in YO for z in ZS if z <= min(2-t-2*p, DL) and 2*p+y <= 1 + 0 and p+p+y <= 1+p][pt::np_]
res = {}
for z in pts:
    if time.time()-T0 > mt: res[z] = '?'; continue
    w = static(st, z, t, 1, K)
    if w is None:
        for k in ks:
            if fits(R[k], [z]) and gtry(t, R[k], libs, secs, 2, prof=z) is not None: w = k; break
    res[z] = w or 'LOST'
for p in PS:
    print('p', float(p), ' z:', ' '.join('%6.3f' % float(z) for z in ZS))
    for y in YO: print('  y=p+%.3f' % float(y), ' '.join('%6s' % res.get((p, p+y, z), '')[:6] for z in ZS))
print(round(time.time()-T0), 's'); pickle.dump(libs[0], open('g12lib_c13_%d.pkl' % pt, 'wb'))
