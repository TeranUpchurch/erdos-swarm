"""Exact threshold integration for the reflected quotient construction."""
from itertools import product
from collections import Counter
from check_profile_fold import ball

def test(n,L,m):
    edges = {(x,y) for x in range(L) for y in range(L)
             if (x+y+1)%L in {s%L for s in ball(n,m)}}
    # Scale values and the step cost by the same integer.
    costs = [n]*L
    costs[0] = 0
    for _ in range(L):
        costs = [min(costs[(x-s)%L]+int(s!=0) for s in ball(n,1)) for x in range(L)]
    costs = [2*x for x in costs]
    # Add sparse auxiliary shifts separately in the second test.
    return check_trials(costs,edges,2*m),check_rounding(n,L,m,edges)

def check_trials(f,edges,c):
    n = len(f)
    adj = [[] for _ in range(n)]
    for x,y in edges:
        adj[x].append(y)
    stop = Counter()
    keep = Counter()
    for z,u in product(range(n),range(max(f))):
        vals = [f[(x+z)%n] for x in range(n)]
        for x in range(n):
            a,b = vals[x],vals[-1-x]
            if (a>u)!=(b>u):
                stop[x]+=1
            if a>u+c and b<=u-c:
                keep[x]+=1
                for y in adj[x]:
                    assert vals[y]<=u<vals[-1-y]
    for x in range(n):
        diffs=[f[(x+z)%n]-f[(z-x-1)%n] for z in range(n)]
        assert stop[x]==sum(map(abs,diffs))
        assert keep[x]==sum(max(0,d-2*c) for d in diffs)
        assert 0<=stop[x]-2*keep[x]<=4*c*n
    return sum(keep.values())

def check_rounding(n,L,m,edges):
    q=n//L
    masks=[sum(1<<((s-i-1)%n) for s in ball(n,m)) for i in range(n)]
    valid=[mask for mask in range(1<<L)
           if all(not(mask>>i&1 and mask>>j&1) for i,j in edges)]
    total=0
    def visit(mask,rest):
        nonlocal total
        counts=[sum(mask>>x&1 for x in range(i,n,L)) for i in range(L)]
        for I in valid:
            freq=[0]*L
            for t in range(q//2):
                A={i for i,a in enumerate(counts) if a>q-1-t or (a>t and I>>i&1)}
                assert all(i not in A or j not in A for i,j in edges)
                for i in A:
                    freq[i]+=1
                total+=1
            for i,a in enumerate(counts):
                assert 2*freq[i]==a+min(a,q-a)*(2*(I>>i&1)-1)
        while rest:
            v=rest&-rest
            rest^=v
            visit(mask|v,rest&~masks[v.bit_length()-1])
    visit(0,sum(1<<i for i in range(n) if not masks[i]>>i&1))
    return total

if __name__=="__main__":
    L=128
    shifts={s%L for s in ball(256,1)}
    f=[next(i for i in range(4) if x in {s%L for s in ball(256,i)}) for x in range(L)]
    print('smooth',check_trials(f,{(x,(s-x-1)%L) for x in range(L) for s in shifts},1))
    for n,L in [(16,8),(32,8),(32,16)]:
        print(n,L,[test(n,L,m) for m in (1,2)])
    for n in (16,32):
        print('directed cycle',n,check_trials(list(range(n)),
              {(x,y) for x in range(n) for y in range(n) if (x+y+1)%n in (0,1)},1))
