import itertools as it, random
def non2(v,E):
    M=[sum(1<<x for x in e) for e in E]; full=(1<<v)-1
    # backtracking over vertices
    by=[[] for _ in range(v)]
    for m in M: by[m.bit_length()-1].append(m)
    def rec(i,r,b):
        if i==v: return True
        for red in ((1,) if i==0 else (1,0)):
            R=r|(red<<i); B=b|((1-red)<<i); S=R if red else B
            if any(m&S==m for m in by[i]): continue
            if rec(i+1,R,B): return True
        return False
    return not rec(0,0,0)
def chk(name,v,E,k):
    E=[tuple(sorted(e)) for e in E]
    print(name,"v",v,"edges",len(E),"distinct",len(set(E)),"sizes",{len(e) for e in E},"non2col",non2(v,E))
    return E
# Seymour (paper labels 1..11 -> 0..10)
s="1,2,9,10 3,4,9,10 5,6,9,10 7,8,9,10 1,2,9,11 3,4,9,11 5,6,9,11 7,8,9,11 1,2,10,11 3,4,10,11 5,6,10,11 7,8,10,11 1,3,5,8 1,3,6,7 1,4,5,7 1,4,6,7 1,4,6,8 2,3,5,7 2,3,6,7 2,3,6,8 2,4,5,7 2,4,5,8 2,4,6,8"
S=chk("seymour",11,[[int(x)-1 for x in t.split(',')] for t in s.split()],4)
# AHT n=5
F=[(i,(i+1)%7,(i+3)%7) for i in range(7)]
A=list(range(7,12)); B=list(range(12,17))
def core(Fs): return [tuple(e)+(A[j],B[j]) for j in range(5) for e in Fs[j]]
D=[]
for r in (1,2):
    for K in it.combinations(range(5),r):
        if r==1: D.append([A[i] for i in K]+[B[i] for i in range(5) if i not in K])
        else: D.append([A[i] for i in range(5) if i not in K]+[B[i] for i in K])
D.append(A)
H=chk("AHT",17,core([F]*5)+D,5)
print(H)
# all transversal gadgets
pairs=[]
for bits in range(16):
    T=[B[i] if bits>>i&1 else A[i] for i in range(4)]+[A[4]]
    Tc=[A[i] if bits>>i&1 else B[i] for i in range(4)]+[B[4]]
    pairs.append((sum(1<<(x-7) for x in T),sum(1<<(x-7) for x in Tc)))
cols=[]
for c in it.product(range(3),repeat=5): # 0 BB,1 a red,2 b red
    R=sum((1<<j) if x==1 else (1<<(j+5)) if x==2 else 0 for j,x in enumerate(c)); cols.append((R,1023^R))
def cov(m): 
    return sum(1<<k for k,(R,Bl) in enumerate(cols) if m&R==m or m&Bl==m)
C=[(cov(a),cov(b)) for a,b in pairs]; full=(1<<243)-1
good=[]
for ch in range(1<<16):
    u=0
    for k in range(16): u|=C[k][ch>>k&1]
    if u==full: good.append(ch)
print("valid transversal gadgets",len(good))
# orbits under S5 and swapping a<->b in pairs
sets=[frozenset(pairs[k][ch>>k&1] for k in range(16)) for ch in good]
rem=set(sets); orbs=[]
def act(m,p,f): 
    return sum(1<<(p[x%5]+5*((x//5)^(f>>(x%5)&1))) for x in range(10) if m>>x&1)
G=[(p,f) for p in it.permutations(range(5)) for f in range(32)]
tab=[{m:act(m,p,f) for k in pairs for m in k} for p,f in G]
while rem:
    x=next(iter(rem)); o={frozenset(t[m] for m in x) for t in tab}; orbs.append((x,len(o&set(sets)))); rem-=o
print("orbits",len(orbs))
for x,n in orbs: print(n, sorted(tuple(i+7 for i in range(10) if m>>i&1) for m in x))
# different Fano planes per pair
fanos=list({frozenset(frozenset(p[x] for x in e) for e in F) for p in it.permutations(range(7))})
print("fanos",len(fanos))
random.seed(1); ok=0
for t in range(200):
    Fs=[[tuple(e) for e in random.choice(fanos)] for j in range(5)]
    ok+=non2(17,core(Fs)+D)
print("mixed-Fano non2col",ok,"/200")
# S(4,5,11) from ternary Golay
g=[[1,0,0,0,0,0,0,1,1,1,1,1],[0,1,0,0,0,0,1,0,1,2,2,1],[0,0,1,0,0,0,1,1,0,1,2,2],[0,0,0,1,0,0,1,2,1,0,1,2],[0,0,0,0,1,0,1,2,2,1,0,1],[0,0,0,0,0,1,1,1,2,2,1,0]]
hx=set()
for c in it.product(range(3),repeat=6):
    w=[sum(c[i]*g[i][j] for i in range(6))%3 for j in range(12)]
    sup=tuple(j for j in range(12) if w[j])
    if len(sup)==6: hx.add(sup)
W=sorted(h[:-1] for h in hx if 11 in h)
assert all(sum(set(q)<=set(b) for b in W)==1 for q in it.combinations(range(11),4))
chk("S4511",11,W,5); print(len(hx),W)
