"""Exhaust complementary choices and the cost of branching on small orders."""
from itertools import product
from collections import Counter
from check_interval_fold import smooth

def test(n,steps,limit):
    D=n//2
    stats=Counter()
    def ok(g):
        return all(g[(x+s)%len(g)]<=v+1 for x,v in enumerate(g) for s in steps)
    def var(g):
        return len(g)*sum(x*x for x in g)-sum(g)**2
    best=-1
    opt=Counter()
    for tail in product(range(limit+1),repeat=n-1):
        g=(0,)+tail
        if not ok(g): continue
        stats["functions"]+=1
        l=[min(g[x],g[x+D]) for x in range(D)]
        B=[x for x in range(D) if g[x]!=g[x+D]]
        edges=[(x,y) for x,y in product(B,repeat=2) if l[x]+1==l[y] and (y-x)%D in {s%D for s in steps}]
        delta=D+1
        improvement=-n**4
        for bits in product((0,1),repeat=len(B)):
            s=dict(zip(B,bits))
            a=[v+s.get(x,0) for x,v in enumerate(l)]
            b=[v+int(x in B)-s.get(x,0) for x,v in enumerate(l)]
            valid=all(s[x]==s[y] for x,y in edges)
            assert valid==(ok(a) and ok(b))
            if not valid: continue
            stats["legal"]+=1
            z=sum(a)-sum(b)
            delta=min(delta,abs(z))
            gap=var(g)-4*max(var(a),var(b))
            improvement=max(improvement,-gap)
            term=sum((2*s[x]-1)*(D*(2*l[x]+1)-sum(g)) for x in B)
            assert gap==z*z-2*abs(term)
            if abs(z)==1 and D%2==0:
                stats["one"]+=1
                assert gap<0
            if abs(z)==2 and sum(g)%D:
                assert gap<=0
            def mx(v):
                return [max(v[(i+t)%len(v)] for t in steps) for i in range(len(v))]
            aa,bb,gg,ll=map(mx,(a,b,g,l))
            losses=[min(gg[x],gg[x+D])-ll[x] for x in range(D)]
            gains=[min(aa[x],bb[x])-ll[x] for x in range(D)]
            assert set(losses+gains)<={0,1}
            assert sum(gg)-sum(aa)-sum(bb)==sum(losses)-sum(gains)
        if delta<len(B): stats["balanced"]+=1
        if improvement<0: stats["unavoidable"]+=1
        if var(g)>best:
            opt.clear()
            best=var(g)
        if var(g)==best:opt[(delta,-improvement)]+=1
    return stats,best,opt

if __name__=="__main__":
    for S in ({0,1,2,4},smooth(8)):
        print(test(8,S,3))
