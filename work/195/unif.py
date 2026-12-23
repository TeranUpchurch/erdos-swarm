"""general orders: S=[-Z,Z] in the middle, everything else outside S; Z<|x|<=R all left of S; x0 right of S. No lag otherwise."""
import sys
from pt import run
Z,R,x0=map(int,sys.argv[1:4])
def ex(s,L,ix):
    for x in ix:
        if abs(x)<=Z: continue
        for z in range(-Z,Z+1):
            s.add_clause([-L[ix[x]][ix[0]],L[ix[x]][ix[z]]]); s.add_clause([L[ix[x]][ix[0]],-L[ix[x]][ix[z]]])
        if abs(x)<=R: s.add_clause([L[ix[x]][ix[0]]])
    s.add_clause([-L[ix[x0]][ix[0]]])
for M in map(int,sys.argv[4:]):
    o=run(M,10**6,1,1,extra=ex)
    if o is None: break
    i=o.index(0); left=set(o[:i])
    print('+',''.join('L' if x in left else 'R' for x in range(R+1,M+1)))
    print('-',''.join('L' if -x in left else 'R' for x in range(R+1,M+1)))
