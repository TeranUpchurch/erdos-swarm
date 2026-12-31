"""Exact bitset search for the tail excess. A node limit never certifies a maximum."""
from time import monotonic


def solve(k,limit=500000,closure=False):
    L=1<<k
    P=L//2
    stop=(k+1)*L
    gens={L}
    for a in range(k+1):
        s=1<<a
        while s+L<=stop:
            gens.add(s+L)
            s*=3
    gamma=1
    for g in sorted(gens):
        jump=g
        while jump<=stop:
            gamma|=gamma<<jump
            gamma&=(1<<(stop+1))-1
            jump*=2
    assert (gamma>>(k*L))&((1<<L)-1)==(1<<L)-1
    D=gamma>>L
    n=(k-1)*P
    lows=(1<<P)-1
    eligible=sum(1<<x for x in range(n) if not D>>(2*x+1)&1)
    # Vertices 0..P-1 are targets (reversed low elements), P+x are sources.
    # For a source x, target y is incompatible iff x-y lies in D.
    allbits=lows|(eligible<<P)
    adj=[0]*(n+P)
    rev=int(format(D&((1<<n)-1),f'0{max(n,1)}b')[::-1],2)
    for x in range(n):
        bad=(rev>>(n-1-x))&lows
        adj[P+x]=bad|(((D>>(x+1))&eligible)<<P)
    for y in range(P):
        adj[y]=((D<<y)&eligible)<<P
    required={}
    def prerequisites(i):
        if i not in required:
            a=i if i>=P else P-1-i
            digits=gamma&((1<<(a+1))-1)
            needed=0
            while digits:
                bit=digits&-digits
                z=a-(bit.bit_length()-1)
                needed|=1<<(z if z>=P else P-1-z)
                digits^=bit
            required[i]=needed
        return required[i]
    best=P
    solution=lows
    calls=0
    started=monotonic()

    def visit(pool,count,selected):
        nonlocal best,calls,solution
        calls+=1
        if calls>limit:
            raise RuntimeError(f'node limit reached at order {L}. Lower bound only: {best}')
        if count+pool.bit_count()<=best:
            return
        if not pool>>P:
            best=count+pool.bit_count()
            solution=selected|pool
            return
        # Group candidates into pairwise incompatible classes. Choose the highest
        # target first, then the lowest available source for that target.
        todo=pool
        bound=0
        order=[]
        while todo:
            bound+=1
            group=todo
            while group:
                low=group&lows
                bit=(1<<(low.bit_length()-1)) if low else group&-group
                i=bit.bit_length()-1
                if count+bound>best:
                    order.append((i,bound))
                todo^=bit
                group&=adj[i]&todo
        for i,b in reversed(order):
            if count+b<=best:
                return
            bit=1<<i
            pool^=bit
            if closure:
                need=prerequisites(i)&~selected
                if need&~(pool|bit):
                    continue
                deny=0
                remaining=need
                while remaining:
                    take=remaining&-remaining
                    deny|=adj[take.bit_length()-1]
                    remaining^=take
                if deny&need:
                    continue
                visit(pool&~(deny|need),count+need.bit_count(),selected|need)
            else:
                visit(pool&~adj[i],count+1,selected|bit)

    visit(allbits,0,0)
    T=[x for x in range(n) if solution>>(P+x)&1]
    blocked=0
    for x in T:
        blocked|=adj[P+x]&lows
        assert not adj[P+x]&solution
    assert best==P+len(T)-blocked.bit_count()
    A=[P+x for x in T]+[P-1-y for y in range(P) if not blocked>>y&1]
    assert all(not (gamma>>(x+y+1))&1 for x in A for y in A)
    if k<=10:
        assert best==P
    print(L,eligible.bit_count(),best,calls,round(monotonic()-started,3),flush=True)
    return best,T


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(1,12):
        solve(k)
