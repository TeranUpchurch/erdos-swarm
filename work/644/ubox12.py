# Round 12: certify an unconditional box (sizes x,y,z of a triple with empty common part) with one request and add it to ulib_<t>.pkl.
# usage: python ubox12.py t secs tl req x0,x1,y0,y1,z0,z1 [req box ...]       (dry run with DRY=1).  A box may use earlier boxes for derived triples.
from g12 import *
if __name__ == '__main__':
    a = sys.argv; O = dict(x.split('=') for x in a if '=' in x); a = [x for x in a if '=' not in x]; t = Fr(a[1]); secs = float(a[2]); tl = float(a[3]); PIECE[0] = 'U'; libs = gl(); R = req6(t)
    for k, s in zip(a[4::2], a[5::2]):
        fn = loadU(t); b = [Fr(x) for x in s.split(',')]; T0 = time.time(); box = []
        for i in range(3): e = [-b[2*i], 0, 0, 0]; e[i+1] = 1; box.append(FF(*e)); e = [b[2*i+1], 0, 0, 0]; e[i+1] = -1; box.append(FF(*e))
        P = fromineqs([b[0], b[2], b[4]], [b[1], b[3], b[5]], [FF(1, -1, -1, 0)])
        for q in k.split('|'):
            if not fits(R[q], P.V): print(q, s, 'does not fit'); continue
            inf = []; o = gtry(t, R[q], libs, secs, tl, cell=P, info=inf); print(q, s, 'WON leaves %d' % len(o['']) if o else ('LOST', inf), round(time.time()-T0), 's', flush=True)
            if o: break
        if o and 'DRY' not in O:
            loadU(t); ULIB.append({'box': box, 'req': R[q], 'name': q, 'tree': o['']}); pickle.dump(ULIB, open(fn, 'wb')); print('   added as U%d' % (len(ULIB)-1))
    pickle.dump(libs[0], open('g12lib_u%d.pkl' % (os.getpid() % 2), 'wb'))
