# Sanity check of inequality (2) in partial.md on finite B2[2] sets (it holds for any set with r<=4).
import numpy as np, random
def greedy(M,p,seed):
    rng=random.Random(seed); A=[]; cnt=np.zeros(2*M+2,int)
    for n in range(1,M+1):
        if rng.random()>p: continue
        s=np.array(A+[n])+n
        if (cnt[s]<2).all(): cnt[s]+=1; A.append(n)
    return np.array(A),cnt
for p in (1,.3):
    A,cnt=greedy(30000,p,1); assert cnt.max()<=2
    for q in (1e-2,1e-3,3e-4):
        r=(1-q)**.5; f=lambda x:(x**A.astype(float)).sum()
        F=f(r*r); U=q*F*F
        L=1<<18; v=np.zeros(L); v[A]=r**A.astype(float)
        assert abs((abs(np.fft.fft(v))**2).mean()-F)<1e-6*F
        t=2*np.pi*(np.arange(L)+.5)/L; I=(1/abs(1-r*np.exp(1j*t))).mean()
        rhs=U*I+((4*U-U*U)/q)**.5
        print(p,q,len(A),"U=%.4f lhs=%.3f rhs=%.3f"%(U,F,rhs),F<=rhs)
        assert F<=rhs
