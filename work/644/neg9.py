# Round 9 negative controls for verify9.py: each tampered certificate must be REJECTED.  usage: python neg9.py 141 200
import sys, pickle, copy
import verify9 as V
tag = V.tag
def expect_fail(label, part, D):
    try:
        V.check(part, D); print(label, 'ACCEPTED  <-- BAD')
    except (AssertionError, StopIteration) as e:
        print(label, 'rejected:', str(e)[:70])
load = lambda part: pickle.load(open('cert9_%s_%s.pkl' % (part, tag), 'rb'))
D = load('prof_B'); D['leaves'] = D['leaves'][1:]; expect_fail('leaf removed', 'prof_B', D)
D = load('N1'); i = next(i for i, (p, x) in enumerate(D['leaves']) if not isinstance(x, str))
pat = [list(m) for m in D['leaves'][i][1]]; pat[0] = [1]; pat[4] = [2]          # W and A on disjoint single rows
D['leaves'][i] = (D['leaves'][i][0], tuple(tuple(m) for m in pat)); expect_fail('pattern tampered', 'N1', D)
D = load('prof_LL'); D['leaves'][0] = (D['leaves'][0][0], 'N2'); expect_fail('test N2 used in LL', 'prof_LL', D)
D = load('prof_HH'); D['leaves'][0] = (D['leaves'][0][0], 'M1'); expect_fail('M1 where it does not hold', 'prof_HH', D)
D = load('M1'); D['t'] = D['t']; i = next(i for i, (p, x) in enumerate(D['leaves']) if not isinstance(x, str))
pat = [list(m) for m in D['leaves'][i][1]]; pat[2] = [31]                       # G_B in all rows: loads too big?
D['leaves'][i] = (D['leaves'][i][0], tuple(tuple(m) for m in pat)); expect_fail('G2 in all five rows', 'M1', D)
