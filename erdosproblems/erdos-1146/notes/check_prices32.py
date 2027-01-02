"""Order-32 direction test. Desktop Codex, AI-assisted."""
from check_direction_prices import S, record, F
steps={0,1,2,3,4,6,9,12,18,27}
dist={0:0}
for j in range(1,5):
 for i in list(dist):
  for s in steps:dist.setdefault((i+s)%32,j)
assert len(dist)==32
def compatible(e,f):
 x,y=e; u,v=f
 return dist[(v-x)%32]+dist[(y-u)%32]>=4
def patterns(g, out):
 j=len(g)
 if j==16:
  E=tuple((2*i,2*h) for i in range(16) for h in range(i%4,16,4) if g[h]-g[i]==2)
  out[E]=tuple(sorted(record(g[i::4]) for i in range(4)))
  return
 lo=max([0]+[g[(j+s)%16]-1 for s in S if (j+s)%16<j])
 hi=min([3]+[g[(j-s)%16]+1 for s in S if (j-s)%16<j])
 for x in range(lo,hi+1):patterns(g+(x,),out)
def possible(E):
 v=[0]*len(E)
 for _ in E:
  changed=False
  for i,(x,y) in enumerate(E):
   for j,(u,z) in enumerate(E):
    t=v[i]+dist[(z-x)%32]-2
    if t<v[j]:
     changed=True;v[j]=t
  if not changed:return True
 return not E
def total(pattern):
 active=list(filter(bool,pattern))
 cost=sum(F(8*r*s,r+s)-min(r*(4-p)+p*s for p in range(r,5-s)) for r,s,c,Z in active)
 counts=tuple(sum(c[i] for r,s,c,Z in active) for i in range(3))
 penalty=F(sum(sum(Z[i] for r,s,c,Z in active)**2 for i in range(24)),24*len(pattern))
 return counts,(penalty+cost)/8

def enumerate_patterns():
 out={}
 patterns((0,),out)
 odd={tuple(((x+i)%32,(y+i)%32) for x,y in E):p
      for E,p in out.items() for i in range(1,32,2)}
 return {p+q for E,p in out.items() for G,q in odd.items()
         if all(compatible(e,f) for e in E for f in G) and possible(E+G)}

if __name__=='__main__':
 pairs=enumerate_patterns()
 needs=[total(p) for p in pairs]
 print(len(pairs),max(c[2] for c,v in needs),max(v/sum(c) for c,v in needs if sum(c)))
 assert all(v<=F(19,288)*sum(c) and c[2]<=4 for c,v in needs)
