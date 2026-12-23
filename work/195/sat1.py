import sys,time
from pysat.solvers import Cadical153
def run(Z,R,E,free,show=True):
    M=2*E+3*Z
    ids={}
    def V(k): return ids.setdefault(k,len(ids)+1)
    s=Cadical153()
    def node(x,d):
        v=0
        while d%2==0: d//=2; v+=1
        return v,x%(1<<v),(x>>v)&1
    for x in range(-M,M+1):
        if abs(x)<=R: s.add_clause([-V(x)])
        elif abs(x)>=E: s.add_clause([V(x)])
    for z in range(-Z,Z+1):
        for d in range(-E-Z,E+Z+1):
            if d==0: continue
            a,b,c=z-d,z+d,z+2*d
            v,r,bit=node(b,d)
            if free:
                o=V(('o',v,r)); pre=[-o if bit==0 else o]
            else:
                if bit!=1: continue
                pre=[]
            s.add_clause(pre+[-V(b),-V(c),V(a)]); s.add_clause(pre+[V(b),V(c),-V(a)])
    t=time.time(); r=s.solve(); print((Z,R,E,free),r,round(time.time()-t,1),flush=True)
    if r and show:
        m=set(l for l in s.get_model() if l>0)
        for sg in (1,-1): print(''.join('01'[V(sg*x) in m] for x in range(0,min(E,150)+1)))
        if free: print({k[1:]:int(V(k) in m) for k in ids if isinstance(k,tuple) and k[1]<4})
if __name__=='__main__':
    for Z,R,E in [(0,5,40),(1,5,40),(1,5,100),(2,10,100),(2,10,300),(3,15,300),(3,15,900)]:
        for f in (False,True): run(Z,R,E,f,show=Z<=2)
