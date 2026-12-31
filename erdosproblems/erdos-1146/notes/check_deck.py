"""Exhaustive maximum sets and their deck matchings in small reflected graphs."""
from check_projection import smooth
from collections import Counter


def solve(k):
    N,D,Q=2**k,2**(k-1),2**(k-2)
    S=smooth(k,k)
    mask=(1<<N)-1
    adj=[sum(1<<((s-x-1)%N) for s in S) for x in range(N)]
    can=[mask^a for a in adj]
    initial=sum(1<<x for x in range(N) if not adj[x]>>x&1)
    best=0
    stats=Counter()
    collect=False
    least=N+1
    tight=Counter()
    minima=[]

    def check(A):
        nonlocal best,least
        n=A.bit_count()
        if n<best:
            return
        if n>best:
            stats.clear()
            best=n
        if not collect:
            return
        stats["maxima"]+=1
        B={x for x in range(N) if A>>x&1 and not A>>((x+D)%N)&1}
        H={x:{y for y in B if (x+y+1+D)%N in S} for x in B}
        match={}
        def aug(x,seen):
            for y in H[x]:
                if y not in seen:
                    seen.add(y)
                    if y not in match or aug(match[y],seen):
                        match[y]=x
                        return True
            return False
        assert all(aug(x,set()) for x in B)
        if len(B)<least:
            least=len(B)
            tight.clear()
            minima.clear()
        if len(B)==least:
            minima.append((B,H,match))
        p={x:{t for t in [-1,1] if A>>((x+t*Q)%N)&1} for x in B}
        assert all(not p[x]&p[y] for x in B for y in H[x])
        assert all(not p[match[y]] for y in B if len(p[y])==2)
        diff=sum(1-len(p[x]) for x in B)
        assert diff>=0
        stats["strict"]+=diff>0
        stats["vertices"]+=len(B)
        stats["same_parity"]+=sum((x+y)%2==0 for x in B for y in H[x])
        small=smooth(k-1,k-1)
        stats["extra"]+=sum((x+y+1)%D not in small for x in B for y in H[x])

    def visit(A,P):
        if not P:
            check(A)
            return
        order=[]
        left=P
        color=0
        while left:
            color+=1
            part=left
            while part:
                bit=part&-part
                x=bit.bit_length()-1
                order.append((x,color))
                left^=bit
                part&=adj[x]&~bit
                part&=left
        for x,bound in reversed(order):
            if A.bit_count()+bound<best+int(not collect):
                return
            P^=1<<x
            visit(A|(1<<x),P&can[x])
    visit(0,initial)
    collect=True
    visit(0,initial)
    for B,H,match in minima:
        tight["maxima"]+=1
        for x in B:
            reached={x}
            while True:
                more={match[y] for v in reached for y in H[v]}-reached
                if not more:
                    break
                reached.update(more)
            assert all(H[v]<=reached for v in reached)
            tight["closures"]+=1
    print(N,best,dict(stats),least,dict(tight),flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(3,8):
        solve(k)
