"""A four-cycle with actual smooth steps. Desktop Codex, 2027-01-02."""
from collections import Counter
from check_chain_sort import smooth

n = 1024
a,b = 243,384
L = [1,9,a,6,b,4]
S = smooth(n)
assert all(t in S and 2*t in S for t in L)
f = [0]*n
f[a+10] = 4
for _ in range(4):
    f = [max(f[x],max(f[(x+t)%n] for t in S)-1) for x in range(n)]
assert all(f[(x+t)%n]<=f[x]+1 for x in range(n) for t in S)

one = {n-b}
for t in L[:4]:
    one |= {(x+t)%n for x in one}
one |= {0,4,4+a}
p = list(range(n))
used = {x:[] for x in range(n)}
arcs = {}
for s in L:
    for x in range(n):
        y = (x+s)%n
        if f[y]==f[x]+1 and p[x] in one and p[y] not in one:
            u,v = p[x],p[y]
            word = used[u]+[s]+used[v]
            assert (u+sum(word))%n==v and f[v]-f[u]==len(word)
            arcs[u,v] = word
            used[u].append(s)
            used[v].append(s)
            p[x],p[y] = v,u
    for t in L[:L.index(s)+1]:
        assert all(p[(x+t)%n] in one for x in range(n)
                   if p[x] in one and f[(x+t)%n]==f[x]+1)

assert all((x,y) in arcs for x in (0,n-b) for y in (1,10+a))
count = 0
for u in one:
    for v in one:
        if u>=v: continue
        common = [y for x,y in arcs if x==u and (v,y) in arcs]
        for i,y in enumerate(common):
            for z in common[:i]:
                coeff = Counter(arcs[u,y]+arcs[v,z])
                coeff.subtract(arcs[u,z]+arcs[v,y])
                assert max(map(abs,coeff.values()))==1
                assert sum(coeff.values())==0
                assert sum(s*c for s,c in coeff.items())%n==0
                count += 1
print(len(arcs),count)
