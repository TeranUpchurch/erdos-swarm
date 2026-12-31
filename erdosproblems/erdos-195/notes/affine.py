"""Search for one-sided orderings of Z for Erdos 195. Finite tests only.

Normalize the first entry to 0. For each residue i mod q suppose some
F(x) = +/- q*x + b, b = i mod q, embeds the entire order into itself.
The restriction of the order to any such copy has the same AP property.
No such self-similarity is assumed in the original question.
"""
import argparse
import itertools
import json
import time
from pysat.solvers import Solver


def check(n, q, width, budget, lag, stride=1, strict=False):
    start = time.monotonic()
    vals = range(-n, n + 1)
    ids = {e: i for i, e in enumerate(itertools.combinations(vals, 2), 1)}
    def lt(a, b):
        assert a != b
        return ids[a, b] if a < b else -ids[b, a]

    out = dict(n=n, q=q, width=width, lag=lag, stride=stride, strict=strict)
    with Solver(name='cadical195') as s:
        for a in vals:
            if a:
                s.add_clause([lt(0, a)])
            for b in vals:
                if lag and abs(b) > lag * abs(a):
                    s.add_clause([lt(a, b)])
            for d in range(1, (n-a)//3+1):
                cmp = [lt(a+j*d, a+(j+1)*d) for j in range(3)]
                s.add_clause(cmp)
                s.add_clause([-x for x in cmp])
        for a, b, c in itertools.combinations(vals, 3):
            ab, bc, ac = lt(a,b), lt(b,c), lt(a,c)
            s.add_clause([-ab,-bc,ac])
            s.add_clause([ab,bc,-ac])

        # A strictly increasing injection on natural ranks never lowers a
        # rank. For stride > 1 only compare source pairs at that spacing
        # (a relaxation, still requiring the rank bound).
        choices = {}
        for i in range(q):
            options = []
            for b in range(-width, width+1):
                if b % q != i:
                    continue
                for m in (-q,q):
                    v = len(ids) + len(choices) + 1
                    choices[v] = (m,b)
                    options.append(v)
                    xs = [x for x in vals if m*x+b in vals]
                    for x in xs:
                        # Fixing rank j forces an increasing injection to fix
                        # all ranks through j. These affine maps cannot fix two points.
                        if strict and m*x+b == x and x != 0:
                            s.add_clause([-v])
                        if m*x+b != x:
                            s.add_clause([-v,lt(x,m*x+b)])
                    for x,y in itertools.combinations(xs,2):
                        if (y-x)%stride:
                            continue
                        f, g = lt(x,y),lt(m*x+b,m*y+b)
                        s.add_clause([-v,-f,g])
                        s.add_clause([-v,f,-g])
            assert options
            s.add_clause(options)

        s.conf_budget(budget)
        ok = s.solve_limited()
        out.update(status={True:'FINITE', False:'EXCLUDED', None:'UNKNOWN'}[ok],
                   seconds=round(time.monotonic()-start,3), conflicts=s.accum_stats()['conflicts'])
        if ok:
            model = set(s.get_model())
            order = sorted(vals,key=lambda a: sum(lt(b,a) in model for b in vals if a!=b))
            maps = [choices[v] for v in choices if v in model]
            rank = {x:i for i,x in enumerate(order)}
            assert order[0]==0 and {b%q for m,b in maps}==set(range(q))
            for a in order:
                for d in range(1,(n-a)//3+1):
                    w,x,y,z=(rank[a+i*d] for i in range(4))
                    assert not (w<x<y<z or w>x>y>z)
                if lag:
                    assert all(rank[a]<rank[b] for b in vals if abs(b)>lag*abs(a))
            for m,b in maps:
                xs = [x for x in order if m*x+b in vals]
                if strict:
                    assert all(x==0 or m*x+b != x for x in xs)
                assert all(rank[x]<=rank[m*x+b] for x in xs)
                assert all(rank[m*x+b]<rank[m*y+b] for x,y in itertools.combinations(xs,2)
                           if (y-x)%stride==0)
            out.update(maps=maps,order=order)
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('job',choices=['github','circle','test','strict'])
    job=ap.parse_args().job
    if job=='test':
        assert check(3,2,1,5000,0)['status']=='FINITE'
        assert check(15,2,1,5000,1)['status']=='EXCLUDED'
        print('checks passed')
    elif job=='strict':
        for q,w in [(5,4),(7,6),(3,6),(4,8),(5,10),(6,12),(7,14)]:
            print(json.dumps(check(60,q,w,25000,0,strict=True)),flush=True)
    else:
        for n in (12,20,32,44,60):
            for q in range(2,8):
                width = q-1 if job=='github' else 2*q
                for lag in (0, 8):
                    print(json.dumps(check(n,q,width,30000,lag)),flush=True)
