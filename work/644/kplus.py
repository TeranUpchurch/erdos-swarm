# Round 11: numeric check of Lemmas K1+ and K2+ (partial.md Theorem K+): explicit rows and loads, on random and extreme states.
# usage: python kplus.py N      (fractional sizes, k = 1; rows are built exactly as in the proof; prints the largest violation)
import sys, random
from fractions import Fraction as Fr
def K1(t, x, s, g1, g23):
    if g1 > 2*t-x:
        A = min(x, t-g1/2); B = x-A; m = s+g23; assert A >= 0
        return [A+g1/2]*2+[B+m, (3*B+g1+m)/3], 0        # rows; three B-rows: the one with m alone, and the average (Z_j levels them)
    if g1 >= 1-t+s: return [(x+g1)/2, s+g23], 0
    if g1 >= 1-2*t+2*s:
        c = max(Fr(0), (g1-x/2)/2); return [x+c, x/2+g1-c, s+g23/2], 0
    return [x+g1/2, s+g23/3], 0
def K2(t, x, s, w, g1, g23):
    f = 1-s-g1; y = x-w
    if g1 > 2*t-x-w:
        A = min(y, t-w-g1/2); B = y-A; m = s+g23; assert A >= 0, 'A'
        rows = [w+A+g1/2]*2; three = 3*w+3*B+g1+m
        return rows+[w+B+m, three/3], sum(rows)+three+f-5*t
    if g1 >= 1-t+s:
        r = [w+y/2+g1/2]*4+[w+s+g23]; return r, sum(r)+f-5*t
    if g1 >= 1-2*t+2*s+w:
        c = max(Fr(0), (g1-y/2)/2); r = [x+c]+[w+y/2+g1-c]*2+[w+s+g23/2]*2; return r, sum(r)+f-5*t
    r = [x+g1]+[w+s+g23/4]*4; return r, sum(r)+f-5*t
def main(N):
    rng = random.Random(1); D = 200; n = [0, 0]; worst = [Fr(-9), Fr(-9)]
    R = lambda a, b: a if b <= a else (a+(b-a)*Fr(rng.choice([0, 0, 1, 1, rng.random()])).limit_denominator(D))
    while min(n) < N:
        t = rng.choice([Fr(2, 3), Fr(67, 100), Fr(68, 100), Fr(69, 100), Fr(7, 10), Fr(3, 4)])
        s = R(Fr(0), t-Fr(1, 3))
        hi = min(t-s, (15*t-5-2*s)/9, (6*t-2-2*s)/3)
        if hi >= 0:
            x = R(Fr(0), hi); g1 = R(Fr(0), min(1-t+x, Fr(1))); g23 = R(Fr(0), 1-g1); r, f = K1(t, x, s, g1, g23); worst[0] = max(worst[0], max(r)-t); n[0] += 1
        s = R(Fr(0), t); lo = max(Fr(0), t-s); hi = min((16*t-5-3*s)/10, (7*t-2-3*s)/4, (4*t-1-3*s)/2)
        if hi >= lo:
            x = R(lo, hi); w = R(Fr(0), x+s-t); g1 = R(Fr(0), min(1-s, 1-w)); g23 = R(Fr(0), 1-w-g1); r, f = K2(t, x, s, w, g1, g23)
            worst[1] = max(worst[1], max(r)-t, f/5); n[1] += 1
    print('states', n, 'largest load - t: K1+ %s  K2+ %s' % tuple(float(x) for x in worst)); assert max(worst) <= 0; print('OK')
main(int(sys.argv[1]))
