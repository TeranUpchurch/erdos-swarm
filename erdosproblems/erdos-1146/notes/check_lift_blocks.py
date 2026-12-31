"""Exact coherent block obstruction for one doubling, with integral min-cost flow."""
from fractions import Fraction as Q
from itertools import product
from check_interval_fold import smooth

def cheeger(n,S):
    mask=(1<<n)-1
    def ratio(a):
        b=0
        for s in S:b|=(a<<s)|(a>>(n-s))
        return Q((b&mask).bit_count()-a.bit_count(),min(a.bit_count(),n-a.bit_count()))
    return min(ratio(i) for i in range(1,mask))

def coherent(n,E,A,B):
    links=[(x,n+y,c) for x,y,c in E if x in A and y in B]
    color={}
    for v in range(2*n):
        if v in color:continue
        color[v]=0
        while True:
            old=len(color)
            for x,y,c in links:
                if y in color:color.setdefault(x,c^color[y])
                if x in color:color.setdefault(y,c^color[x])
                if x in color and color[x]^color[y]!=c:return False
            if len(color)==old:break
    return True

def cost(n,edges,A,B,u,c):
    k=c.denominator
    need=[k+t*c.numerator for t in u]+[-k]*n
    flow={e:0 for e in edges}
    while max(need):
        paths={x:(0,[x]) for x in range(n) if need[x]>0}
        arcs=[]
        for (x,y),f in flow.items():
            w=int(x in A and y-n in B)
            arcs.append((x,y,w))
            if f:arcs.append((y,x,-w))
        for _ in range(2*n):
            old=len(paths)
            change=False
            for x,y,w in arcs:
                if x in paths and (y not in paths or paths[x][0]+w<paths[y][0]):
                    assert y not in paths[x][1]
                    paths[y]=(paths[x][0]+w,paths[x][1]+[y])
                    change=True
            if not change:break
        _,p=min(paths[y] for y in paths if need[y]<0)
        es=list(zip(p,p[1:]))
        d=min([need[p[0]],-need[p[-1]]]+[flow[y,x] for x,y in es if x>=n])
        for x,y in es:
            if x<n:flow[x,y]+=d
            else:flow[y,x]-=d
        need[p[0]]-=d
        need[p[-1]]+=d
    return Q(sum(f for (x,y),f in flow.items() if x in A and y-n in B),k)

def test(n,S,c):
    E=[(x,(x+s)%n,(x+s)//n%2) for x in range(n) for s in S]
    edges={(x,n+y) for x,y,z in E}
    assert cheeger(n,{s%n for s in S})>=c
    ok=True
    count=0
    for state in product(range(3),repeat=n):
        A={i for i,z in enumerate(state) if z==1}
        B={i for i,z in enumerate(state) if z==2}
        if 0 not in A or abs(len(A)-len(B))>=c*len(A) or not coherent(n,E,A,B):continue
        for u in product(*[(0,) if i in A else (-1,0,1) for i in range(n)]):
            if sum(u):continue
            count+=1
            if len(A)+len(B)-2*cost(n,edges,A,B,u,c)<c*len(A):
                ok=False
                print('witness',A,B,u)
                break
        if not ok:break
    true=cheeger(2*n,S)
    assert ok==(c<=true)
    print(n,len(S),c,true,count,flush=True)

if __name__=='__main__':
    for S in (smooth(8)-{8},{0,1,2,4}):
        for c in (Q(3,4),Q(1)):test(4,S,c)
    import sys
    if '--large' in sys.argv:
        test(8,smooth(16)-{16},Q(1))
        test(8,{0,1,2,4,8},Q(3,4))
