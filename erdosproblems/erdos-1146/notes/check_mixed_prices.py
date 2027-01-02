"""Direct order-32 bound with density-dependent mixing. Desktop Codex 2027-01-02."""
from check_prices32 import enumerate_patterns,total
from check_direction_prices import record,F
from check_four_maps import repair,product

def costs():
    info={}
    for g in product(range(3),repeat=4):
        a=record(g)
        if not a:continue
        out=[repair(g,b) for b in range(4)]
        changes=tuple(sum(z)-sum(g) for z in out)
        loss=4*sum(x*x for x in g)-sum(x*x for z in out for x in z)
        assert info.setdefault(a,(changes,loss))==(changes,loss)
    for P in enumerate_patterns():
        active=[a for a in P if a]
        if not active:continue
        counts,val=total(P)
        w=sum(counts)
        Z=[sum(info[a][0][i] for a in active) for i in range(4)]
        cost=sum(info[a][1]-min(r*(4-p)+p*s for p in range(r,5-s))
                 for a in active for r,s in [a[:2]])
        new=(cost+F(sum(x*x for x in Z),32))/8
        yield val,new,w,len(active),Z[0]-Z[1],tuple(sorted(a[:2] for a in active))


def bound(t,data,j):
    v,u,w,a,d,R=data
    m=min(t,4-t,1)**2
    theta=2*m/7
    gain=sum(min(r*(4-p)+p*s+(p-t)**2 for p in range(r,5-s))
             -min(r*(4-p)+p*s for p in range(r,5-s)) for r,s in R)
    return ((1-theta)*v+theta*(u+F(j*d+2*j*j,64))-(gain+j*m)/8)/w


def peak(data,j,i):
    x=F(i,2)
    a,b,c=[bound(x+F(r,4),data,j) for r in range(3)]
    # a + l z + q z^2 at t=x+z/4
    q=(a+c-2*b)/2
    l=b-a-q
    if q<0 and 0<-l/(2*q)<2:
        return a-l*l/(4*q)
    return max(a,c)


if __name__=='__main__':
    C=set(costs())
    high=max(peak(data,j,i) for data in C for i in range(8)
             for j in (0,8-data[3]))
    print(len(C),high)
    assert high==F(23,432)
