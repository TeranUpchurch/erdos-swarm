# coarse list of open cells of a piece (after stage 1 + stage 2 results), largest first
# usage: python open12.py t dm piece minext
import sys,glob
from cells11 import *
t=Fr(sys.argv[1]); dm=float(sys.argv[2]); piece=sys.argv[3]; me=float(sys.argv[4])
tag='%s_%s'%(piece,str(t).replace('/','_')); res={}
for f in glob.glob('cells11_%s_*.pkl'%tag): res.update(pickle.load(open(f,'rb')))
st=Bd(MASS3,stat8.E6,range(3),6,t,libS(),'static'); L=lins3(t,piece); stack=[root3(t,piece)]; op=[]; pre=set()
for k in res:
    for i in range(len(k)): pre.add(k[:i])
while stack:
    P=stack.pop()
    if P.path in res: continue
    if simple(P,st,L) is not None: continue
    ext=(P.F.max(0)-P.F.min(0)).max()
    if ext<=dm and (P.path not in pre or ext<=me): op.append(P)
    else: stack+=bis(P)
print(len(op),'open')
for P in sorted(op,key=lambda P:[round(float(x),2) for x in cent(P)]): print([round(float(x),3) for x in P.F.min(0)[1:]],[round(float(x),3) for x in P.F.max(0)[1:]],'sum',round(float(P.F[:,1:].sum(1).max()),3))
