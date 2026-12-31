"""Exhaust global variance, competition, and crossing accounts exactly."""
from itertools import product
from check_interval_fold import smooth

def check(f,tests):
    n=len(f)
    def split(g):
        d=len(g)//2
        return tuple(map(min,g[:d],g[d:])),tuple(map(max,g[:d],g[d:]))
    def envelope(g,T):
        return tuple(max(g[(x+s)%len(g)] for s in T) for x in range(len(g)))
    def visit(g):
        if len(g)==1:
            return 0,[0]*n,[0]*n,[0]*len(tests)
        l,u=split(g)
        d=len(l)
        assert all(0<=b-a<=1 for a,b in zip(l,u))
        V=(sum(u)-sum(l))**2*(n//d)**2*d
        crosses=[0]*n
        ties=[0]*n
        for s in range(n):
            for x in range(d):
                v=(x+s)%(2*d)
                if (g[x]-g[x+d])*(g[v]-g[(v+d)%(2*d)])<0:
                    crosses[s]+=1
                    ties[s]+=int(l[x]==l[v%d])
        counts=[]
        for T in tests:
            low,high=split(envelope(g,T))
            assert high==envelope(u,T)
            e=[a-b for a,b in zip(low,envelope(l,T))]
            assert set(e)<={0,1}
            counts.append(sum(e))
        for child in l,u:
            a,b,c,h=visit(child)
            V+=a
            for i in range(n):
                crosses[i]+=b[i]
                ties[i]+=c[i]
            counts=[x+y for x,y in zip(counts,h)]
        return V,crosses,ties,counts
    V,c,t,b=visit(f)
    assert V==2*n*(n*sum(x*x for x in f)-sum(f)**2)
    for s in range(n):
        diff=[f[(x+s)%n]-f[x] for x in range(n)]
        assert 2*c[s]==sum(x*x for x in diff)
        assert 2*t[s]==sum(map(abs,diff))
    for count,T in zip(b,tests):
        assert count==sum(envelope(f,T))-sum(f)
    return sum(b),sum(c)

if __name__=="__main__":
    for family in [{0,1,2,4},smooth(8)]:
        steps=sorted(family-{0})
        tests=[{0}|{s for i,s in enumerate(steps) if mask>>i&1}
               for mask in range(1<<len(steps))]
        vals=[]
        for tail in product(range(4),repeat=7):
            f=(0,)+tail
            if all(f[(x+s)%8]<=f[x]+1 for x in range(8) for s in family):
                vals.append(check(f,tests))
        print(len(vals),len(vals)*len(tests),list(map(sum,zip(*vals))))
