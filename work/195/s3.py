"""antisymmetric under x->-x, and x->3x order reversing; lag lam"""
import sys
from pt import run
from ss import mk
from sym import refl
b,num,sg,anti=map(int,sys.argv[1:5])
def ex(s,L,ix):
    if anti: refl(0,-1)(s,L,ix)
    if sg: mk(b,[0],[sg])(s,L,ix)
for M in map(int,sys.argv[5:]):
    if run(M,num,1,1,extra=ex,show=M<=81) is None: break
