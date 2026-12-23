import numpy as np, sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 3000
N=(K+2)**2
tau=np.zeros(N+1,dtype=np.int32)
for d in range(1,N+1): tau[d::d]+=1
from collections import Counter
hist=Counter(); good=[]
for k in range(3,K,2):
    S=k*k; lo=(k-1)**2
    # odd values first-crossing S: landings L = {h(n): odd n<S, h(n)>=S}
    L=set()
    for n in range(S-2,lo-1,-2):
        if n+tau[n]>=S: L.add(int(n+tau[n]))
    hist[len(L)]+=1
    if len(L)<=1: good.append(k)
print(sorted(hist.items())[:10]); print('good',good[:30])
