"""Exact coverage by words using only a specified binary window."""
from fractions import Fraction as Q
from check_interval_fold import smooth
from functools import cache

def test(binary):
    @cache
    def S(n):
        return ({0}|{1<<i for i in range(n.bit_length()-1)}) if binary else smooth(n)-{n}
    @cache
    def minimum(n):
        mask=(1<<n)-1
        exp=[0]*(1<<n)
        best=None
        pairs=[]
        for x in range(1,mask):
            u=x&-x
            if x==u:
                for r in S(n):exp[x]|=((x<<r)|(x>>(n-r)))&mask
            else:exp[x]=exp[u]|exp[x-u]
            y=exp[x]
            if y==mask:continue
            v=Q(n*(y.bit_count()-x.bit_count()),x.bit_count()*(n-y.bit_count()))
            if best is None or v<best:best,pairs=v,[]
            if v==best:pairs.append((x,y))
        return best,pairs
    cases=miss=0
    for k in (2,3,4):
        n=1<<k
        mu,pairs=minimum(n)
        for X,Y in pairs:
            x,y=Q(X.bit_count(),n),Q(Y.bit_count(),n)
            eps=y-x
            c=(1+mu*(1-y)+mu*eps)/(1+mu*x)
            for a in range(k):
                for b in range(k-a):
                    m=1<<(k-a-b)
                    small=minimum(m)[0]
                    if small is not None and small<mu:continue
                    def profile(A):
                        for r in range(1<<a):
                            counts=[sum((A>>(r+((i+m*j)<<a)))&1 for j in range(1<<b)) for i in range(m)]
                            for t in range(1,1+(1<<b)):
                                yield Q(sum(z>=t for z in counts),m)
                    p=list(profile(X))
                    W=sum((z-x)**2 for z in p)/len(p)
                    q=list(profile(Y))
                    residual=[v-u-mu*u*(1-v) for u,v in zip(p,q)]
                    assert min(residual)>=0
                    # The logistic remainder has a factor 1+mu.
                    slack=[v-(1+mu)*u/(1+mu*u) for u,v in zip(p,q)]
                    assert sum(slack)/len(p)<=mu*(1+mu)*W
                    def means(z):
                        return [sum(z[i:i+(1<<b)])/(1<<b) for i in range(0,len(z),1<<b)]
                    A,B=means(p),means(q)
                    var=sum((u-x)**2 for u in A)/len(A)
                    assert var<=W
                    def integral(u,v):
                        return ((v-x)*abs(v-x)-(u-x)*abs(u-x))/2
                    cost=sum(integral(u,v) for u,v in zip(A,B))/len(A)
                    assert cost<=eps*sum(abs(u-x) for u in A)/len(A)+mu*W+sum(slack)/len(p)+sum((v-u)**2 for u,v in zip(A,B))/(2*len(A))
                    assert sum((v-u)**2 for u,v in zip(A,B))/len(A)<=eps**2+(mu**2+2*mu*(1+mu))*W
                    full=restricted={i for i in range(n) if X>>i&1}
                    top=x
                    for d in range(1,5):
                        full={(v+s)%n for v in full for s in S(n)}
                        restricted={(v+(s<<a))%n for v in restricted for s in S(m)}
                        top+=eps*c**(d-1)
                        t=(1+mu)**d
                        F=lambda z:t*z/(1+(t-1)*z)
                        assert all(z>=F(w) for w,z in zip(p,profile(sum(1<<v for v in restricted))))
                        assert Q(len(full),n)<=top
                        assert Q(len(full-restricted),n)<=top-F(x)+t*(t-1)*W
                        cases+=1
                        miss+=int(full!=restricted)
    print('binary' if binary else 'smooth',cases,miss)
if __name__=='__main__':
    test(False)
    test(True)
