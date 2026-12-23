"""weak-order cell SAT with ratio-r geometric cut points. args: r lo M w fr D..."""
import sys
from weak import solve
from weak2 import strict
from gen import tuples
r=float(sys.argv[1]); lo=int(sys.argv[2]); M=int(sys.argv[3]); w=int(sys.argv[4]); fr=[float(eval(x)) for x in sys.argv[5].split(',')]
b=set(); s=1.0
while lo*s<M:
    for f in fr:
        x=int(round(f*lo*s))
        if x<M: b.add(x)
    s*=r
b=sorted(b)+[M]
t,n=tuples(M,b[0],b,b[0]-1 if w==0 else 1,w)
nm=lambda c: '0' if c==0 else ('+' if c>0 else '-')+str(b[abs(c)-1])
for D in map(int,sys.argv[6:]):
    solve(t,list(range(-n,n+1)),extra=strict(n,D),label=f'r={r} b={b[:8]}.. w={w} D={D}',names=nm,show=n<20)
