import sys,itertools
from pt import run
from ss import mk
b=int(sys.argv[1]); digs=list(map(int,sys.argv[2].split(',')))
for num in map(int,sys.argv[3].split(',')):
    for sg in ([(-1,)*len(digs)] if len(sys.argv)>5 else itertools.product((-1,1),repeat=len(digs))):
        print('signs',sg,'lam',num,flush=True)
        for M in map(int,sys.argv[4].split(',')):
            if run(M,num,1,1,extra=mk(b,digs,sg)) is None: break
