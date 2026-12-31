"""Check endpoint rerouting and hole bounds. Vertex capacities use split nodes."""
from collections import Counter, deque
from check_projection import smooth


def routed(n,S,m,U,V):
    source,sink=-1,-2
    graph={i:set() for i in range(-2,2*n*(m+1))}
    for v in U:
        graph[source].add(2*v)
    for v in V:
        graph[2*(m*n+v)+1].add(sink)
    for i in range(m+1):
        for x in range(n):
            j=2*(i*n+x)
            graph[j].add(j+1)
            if i<m:
                graph[j+1].update(2*((i+1)*n+(x-s)%n) for s in S)
    for _ in U:
        prev={source:None}
        queue=deque([source])
        while queue and sink not in prev:
            x=queue.popleft()
            for y in graph[x]:
                if y not in prev:
                    prev[y]=x
                    queue.append(y)
        assert sink in prev
        y=sink
        while y!=source:
            x=prev[y]
            graph[x].remove(y)
            graph[y].add(x)
            y=x


def check(n,S,m,stats):
    D=n//2
    R=lambda x:n-1-x
    balls=[{0}]
    for _ in range(m):
        balls.append({(a+b)%n for a in balls[-1] for b in S})
    adj=[sum(1<<((s-i-1)%n) for s in balls[m]) for i in range(n)]
    best=0
    sets=[]
    def visit(x,p):
        nonlocal best
        if not p:
            if x.bit_count()>best:
                best=x.bit_count()
                sets.clear()
            if x.bit_count()==best:
                sets.append(x)
            return
        while p and x.bit_count()+p.bit_count()>=best:
            bit=p&-p
            p^=bit
            visit(x|bit,p&~adj[bit.bit_length()-1])
    visit(0,sum(1<<i for i in range(n) if not (adj[i]>>i)&1))
    for mask in sets:
        A={x for x in range(n) if mask>>x&1}
        B={x for x in A if (x+D)%n not in A}
        E=n-2*len(A)
        assert 2*m*len(B)<=E
        routed(n,S,m,B,{(R(x)+D)%n for x in B})
        stats["maxima"]+=1
        if B and m>=2:
            stats["deep_deck"]+=1
        for t in range(1,m+1):
            H={(x-s)%n for x in A for s in balls[t]}-A
            assert len(H)<=E and len(H)*(1+max(0,m-2*t+1))<=2*t*E
            routed(n,S,m,H,{R(x) for x in A|H})
            stats["hole_flows"]+=1
            stats["routed_units"]+=len(H)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats=Counter()
    for k in range(3,6):
        n=2**k
        for S in [smooth(k,k),{0,1,n//2},{0,1,3,n//2},{0,1,4,5,n//2}]:
            for m in range(1,6):
                check(n,S,m,stats)
    print(dict(stats))
