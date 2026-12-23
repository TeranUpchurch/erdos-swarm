import sys,itertools
from pt import run
from ss import mk
Ms=[20,30,45,60,80,100]
for b,digs,nums in [(2,(0,1),(1000,)),(3,(-1,0,1),(9,1000)),(4,(-1,0,1,2),(4,8,1000)),(5,(-2,-1,0,1,2),(4,8)),(6,(-2,-1,0,1,2,3),(4,8))]:
    for num in nums:
        print('base',b,num,flush=True)
        for M in Ms:
            if run(M,num,1,1,extra=mk(b,digs,[-1]*b)) is None: break
