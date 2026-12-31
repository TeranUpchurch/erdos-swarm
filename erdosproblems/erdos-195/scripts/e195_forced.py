import sys
L1,q,L=1,8,int(sys.argv[1]); Q=q*L
def sh(x):
    a=abs(x)
    if a<L1: return 0
    i,M=0,L1
    while a>=M: M*=q; i+=1
    return i
S=[x for x in range(-Q+1,Q) if abs(x)>=L]
forced=set()  # (b,a): b must precede a
for a in S:
    for b in S:
        if a==b: continue
        c=2*b-a; d=3*b-2*a
        if abs(c)>=Q and abs(d)>=Q and sh(d)>sh(c): forced.add((b,a))
n=len(S); print("shell",L,Q,"size",n,"forced pairs",len(forced),"of",n*(n-1)//2)
# acyclic? closure density via topological layering
import collections
adj=collections.defaultdict(set)
for b,a in forced: adj[b].add(a)
indeg={x:0 for x in S}
for b,a in forced: indeg[a]+=1
layer=[x for x in S if indeg[x]==0]; order=[]; lvl={}
cur=layer; k=0
while cur:
    nxt=[]
    for x in cur:
        order.append(x); lvl[x]=k
        for y in adj[x]:
            indeg[y]-=1
            if indeg[y]==0: nxt.append(y)
    cur=nxt; k+=1
print("acyclic:",len(order)==n,"layers:",k)
# describe sources/sinks
src=[x for x in S if not any((y,x) in forced for y in S)]
print("unconstrained-from-above (sources):",len(src), sorted(src)[:10],"...",sorted(src)[-10:])
# which pairs: sign pattern stats
st=collections.Counter(( 'b+' if b>0 else 'b-', 'a+' if a>0 else 'a-') for b,a in forced); print(st)
