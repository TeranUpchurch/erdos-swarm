# Search counterexamples to erdos_931.variants.exists_prime:
# rad(prod_{i=1..k1}(n1+i)) = rad(prod_{j=1..k2}(n2+j)), 3<=k2<=k1, n2>=n1+k1, and no prime in [n1,n2].
# Then all of n1..n2+k2 are composite (shown by hand), so everything lies strictly inside one prime gap.
import sys
N=int(sys.argv[1])
spf=list(range(N+1))
for i in range(2,int(N**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def rad_set(x):
    s=set()
    while x>1:
        p=spf[x]; s.add(p)
        while x%p==0: x//=p
    return frozenset(s)
primes=[i for i in range(2,N+1) if spf[i]==i]
cnt=0; hits=[]
for a,b in zip(primes,primes[1:]):
    g=b-a
    if g<8: continue
    lo,hi=a+1,b-1   # composites
    R={x:rad_set(x) for x in range(lo,hi+1)}
    for n1 in range(lo,hi+1):           # n1 itself composite (n1 in [n1,n2] must not be prime)
        for k1 in range(3,hi-n1+1):
            SA=frozenset().union(*[R[n1+i] for i in range(1,k1+1)]) if n1+k1<=hi else None
            if SA is None: break
            for n2 in range(n1+k1,hi+1):
                for k2 in range(3,k1+1):
                    if n2+k2>hi: break
                    cnt+=1
                    SB=frozenset().union(*[R[n2+j] for j in range(1,k2+1)])
                    if SA==SB: hits.append((n1,k1,n2,k2)); print('HIT',n1,k1,n2,k2,sorted(SA),flush=True)
print('checked',cnt,'configs up to',N,'hits',len(hits))
