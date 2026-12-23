import sys, numpy as np
# Greedy two-colour cover heuristic: for primes in increasing order, pick colour and residue
# maximising newly covered points (uncovered in that colour). Report leftovers.
def primes(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def run(x):
    P=primes(x)
    unc=[np.ones(x,bool),np.ones(x,bool)]
    for p in P:
        best=None
        for c in (0,1):
            u=unc[c]
            pad=(-x)%p
            arr=np.concatenate([u,np.zeros(pad,bool)]).reshape(-1,p).sum(axis=0)
            a=int(arr.argmax()); g=int(arr[a])
            if best is None or g>best[0]: best=(g,c,a)
        g,c,a=best
        unc[c][a::p]=False
    return int(unc[0].sum()),int(unc[1].sum()),len(P)
for x in [int(v) for v in sys.argv[1:]]:
    print(x,run(x),flush=True)
