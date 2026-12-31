import itertools
lines=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
a=lambda j:6+j
b=lambda j:11+j
def build(swap):
    E=[]
    for L in lines:
        for j in range(1,6):
            E.append(set(L)|{a(j),b(j)})
    for r in range(3):
        for K in itertools.combinations(range(1,6),r):
            comp=[j for j in range(1,6) if j not in K]
            if (r%2==1) != swap:
                E.append({a(k) for k in K}|{b(j) for j in comp})
            else:
                E.append({a(j) for j in comp}|{b(k) for k in K})
    return E
for swap in (False,True):
    E=build(swap)
    M=[sum(1<<x for x in e) for e in E]
    proper=sum(1 for c in range(1<<17) if all((c&m)!=m and c&m for m in M))
    print(swap,len(M),len(set(M)),all(len(e)==5 for e in E),proper)
    print(M)
