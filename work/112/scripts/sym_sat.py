"""Search for a free(6) oriented graph on N vertices (no transitive triangle, no independent 6-set)
invariant under a permutation sigma with a given cycle type.
Usage: python sym_sat.py "N=30,cyc=5^6[,reg10][,deg=9-10][,q=6][,out=file]"
  cyc: product of c^m factors, e.g. 3^10, 5^6, 29^1*1^1, 7^4*1^2 (cycles of length c, m of them).
  reg10: every vertex has out- and in-degree exactly 5 (q=6).
  deg=a-b: every vertex has total degree in [a, b].
"""
import itertools, sys
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

arg = sys.argv[1]
opts = dict((o.split('=') + [''])[:2] for o in arg.split(',') if o)
N = int(opts.get('N', '30')); q = int(opts.get('q', '6'))
sigma = []; cur = 0
for fac in opts['cyc'].split('*'):
    c, m = map(int, fac.split('^'))
    for _ in range(m):
        cyc = list(range(cur, cur + c)); cur += c
        for i, v in enumerate(cyc): sigma.append((v, cyc[(i + 1) % c]))
assert cur == N, 'cycle type does not sum to N'
sg = dict(sigma)
def orbit(t):
    seen = []; x = t
    while True:
        seen.append(x); x = tuple(sg[v] for v in x)
        if x == t: return seen

pool = IDPool(); cl = []
rep = {}
def a(u, w):
    """arc u -> w, one variable per orbit of ordered pairs."""
    key = (u, w)
    if key not in rep:
        orb = orbit(key); r = min(orb)
        for o in orb: rep[o] = r
    return pool.id(('a',) + rep[key])
# oriented: not both directions
done = set()
for u, w in itertools.combinations(range(N), 2):
    c_ = tuple(sorted((a(u, w), a(w, u))))
    if c_[0] == c_[1]: cl.append([-c_[0]]); continue      # sigma swaps u, w: no arc
    if c_ not in done: done.add(c_); cl.append([-c_[0], -c_[1]])
E = {}
def e(u, w):
    if u > w: u, w = w, u
    if (u, w) not in E:
        x, y = a(u, w), a(w, u)
        key = ('e',) + tuple(sorted((x, y)))
        z = pool.id(key)
        if key not in done:
            done.add(key); cl.extend([[-z, x, y], [z, -x], [z, -y]])
        E[(u, w)] = z
    return E[(u, w)]
# no transitive triangle u -> v -> w, u -> w
seenc = set()
for u, v, w in itertools.permutations(range(N), 3):
    c_ = tuple(sorted({-a(u, v), -a(v, w), -a(u, w)}))
    if c_ not in seenc: seenc.add(c_); cl.append(list(c_))
# no independent q-set
for S in itertools.combinations(range(N), q):
    c_ = tuple(sorted({e(x, y) for x, y in itertools.combinations(S, 2)}))
    if c_ not in seenc: seenc.add(c_); cl.append(list(c_))
# degrees (one vertex per orbit suffices)
vreps = sorted({min(orbit((v,)))[0] for v in range(N)})
def card(lits, lo, hi):
    if hi is not None: cl.extend(CardEnc.atmost(lits, hi, vpool=pool, encoding=EncType.seqcounter).clauses)
    if lo is not None and lo > 0: cl.extend(CardEnc.atleast(lits, lo, vpool=pool, encoding=EncType.seqcounter).clauses)
for v in vreps:
    outs = [a(v, w) for w in range(N) if w != v]; ins = [a(w, v) for w in range(N) if w != v]
    if 'reg10' in opts:
        card(outs, q - 1, q - 1); card(ins, q - 1, q - 1)
    else:
        card(outs, None, q - 1); card(ins, None, q - 1)
    if 'deg' in opts:
        lo, hi = map(int, opts['deg'].split('-'))
        card([e(v, w) for w in range(N) if w != v], lo, hi)
print('vars', pool.top, 'clauses', len(cl), flush=True)
with Cadical153(bootstrap_with=cl) as s:
    r = s.solve()
    print('DROP', arg, 'RESULT', 'SAT' if r else 'UNSAT', flush=True)
    if r:
        m = set(l for l in s.get_model() if l > 0)
        arcs = [(u, w) for u in range(N) for w in range(N) if u != w and a(u, w) in m]
        out = opts.get('out', 'witness_%d.txt' % N)
        with open(out, 'w') as f:
            f.write('%d %d\n' % (N, len(arcs)))
            for u, w in arcs: f.write('%d %d\n' % (u, w))
        print('WITNESS', len(arcs), 'arcs written to', out)
