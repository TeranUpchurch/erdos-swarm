"""Check cyclic affine transport with nonunit branches. Desktop Codex 2027-01-02."""
from itertools import product
from collections import Counter, deque
from check_chain_sort import smooth


def test(t,k):
    L=1<<k
    a=t//4
    S=smooth(L)|{0}
    big={s%L for s in smooth(L<<(6*t))}|{0}
    lo,hi=t,2*t-1
    steps=list(product(range(a+1),repeat=2))
    states=list(product(range(-a,a+1),repeat=2))
    stats=Counter()
    for i,j in states:
        for c,d in steps:
            p=2**c*3**d
            for I,J in product((lo,hi),repeat=2):
                m=2**(I+i)*3**(J+j)
                assert m%p==0 and all((m//p*s)%L in big for s in S)
                for e,f in steps:
                    u,v=i+e-c,j+f-d
                    if (u,v) not in states: continue
                    q=2**e*3**f
                    assert m//p*q==2**(I+u)*3**(J+v)
                    stats["updates"]+=1
    # Close arbitrary zero-translation walks, including all even inverse branches.
    start=7
    Q=deque([(start,0,0)])
    seen=set(Q)
    while Q:
        x,i,j=Q.popleft()
        for c,d in steps:
            p=2**c*3**d
            for e,f in steps:
                u,v=i+e-c,j+f-d
                if (u,v) not in states: continue
                g=2**e
                if p*x%g: continue
                y0=p*x//g*pow(3**f,-1,L//g)%(L//g)
                for y in range(y0,L,L//g):
                    assert (2**(t+u)*3**(t+v)*y-6**t*start)%L==0
                    stats["branches"]+=1
                    if (y,u,v) not in seen:
                        seen.add((y,u,v))
                        Q.append((y,u,v))
    assert any(y!=start and not u and not v for y,u,v in seen)
    return stats


if __name__=="__main__":
    print(test(4,10)+test(8,13))
