from common import *
bad,S,A=setup([(0,1),(2,3),(4,5),(6,7),(8,9)],10)
print(len(bad),A.shape)
print(solve(A,False)[:2]); t=time.time(); r=solve(A,True,400); print(r[:3],time.time()-t)
L=graphs(7); print({k:len(v) for k,v in L.items()})
