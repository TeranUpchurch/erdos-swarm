import sys,time
from pysat.solvers import Cadical153
def node(x,d):
    v=0; d=abs(d)
    while d%2==0: d//=2; v+=1
    return v,x%(1<<v),(x>>v)&1
def build(Z,R,E,nl,opp=True,tau=None):
    """layers 0..K-1 ; nl=(#outside p,#between p and S,#between S and q). layers: ..p..S..q"""
    a,b,c=nl; P=a; S=a+1+b; Q=S+c+1; K=Q+1
    M=5*E+Z; n=[0]; s=Cadical153()
    def new(): n[0]+=1; return n[0]
    T=new(); s.add_clause([T])
    ge={}  # ge[x][i]: layer>=i
    def fixed(x):
        ax=abs(x)
        return S if ax<=Z else P if ax<=R else Q if ax>=E else None
    for x in range(-E,E+1):
        f=fixed(x)
        if f is None:
            g=[T]+[new() for _ in range(K-1)]+[-T]
            for i in range(1,K-1): s.add_clause([-g[i+1],g[i]])
            s.add_clause([-g[S],g[S+1]])   # not in S
        else: g=[T if i<=f else -T for i in range(K+1)]
        ge[x]=g
    qg=[T]*K+[-T]
    G=lambda x: ge[x] if abs(x)<=E else qg
    ori={}
    def O(i,v,r):
        if opp and i==Q: return -O(P,v,r)
        k=(i,v,r)
        if k not in ori: ori[k]=new()
        return ori[k]
    B={}
    def bef(x,y): # literal: x before y (x<y)
        k=(x,y)
        if k in B: return B[k]
        v,r,bit=node(x,y-x)
        fx,fy=fixed(x),fixed(y)
        def o(i):
            l=O(i,v,r); return l if bit==0 else -l
        if fx is not None and fy is not None:
            l=T if fx<fy else -T if fx>fy else o(fx)
        else:
            l=new(); gx,gy=G(x),G(y)
            for i in range(1,K):
                s.add_clause([gx[i],-gy[i],l])   # x<i<=y
                s.add_clause([-gx[i],gy[i],-l])
            for i in range(K):
                if i==S: continue
                e=[-gx[i],gx[i+1],-gy[i],gy[i+1]]
                s.add_clause(e+[-o(i),l]); s.add_clause(e+[o(i),-l])
        B[k]=l; return l
    for d in range(1,2*M//3+1):
        for x in range(-M,M-3*d+1):
            ap=[x,x+d,x+2*d,x+3*d]
            if sum(abs(t)<=Z for t in ap)>1: continue
            if sum(abs(t)<=E for t in ap)==0: continue
            ls=[bef(ap[i],ap[i+1]) for i in range(3)]
            s.add_clause(ls); s.add_clause([-l for l in ls])
    if tau: 
        for (v,r),val in tau.items(): s.add_clause([O(P,v,r)*(1 if val else -1)])
    return s,ge,ori,K,P,S,Q
def run(Z,R,E,nl,show=False,tl=200,**kw):
    t=time.time(); s,ge,ori,K,P,S,Q=build(Z,R,E,nl,**kw); t1=time.time()
    r=s.solve(); print((Z,R,E,nl),r,'build',round(t1-t,1),'solve',round(time.time()-t1,1),flush=True)
    if r and show:
        m=set(l for l in s.get_model() if l>0)
        ev=lambda l:(l in m) if l>0 else (-l not in m)
        for sg in (1,-1):print(''.join(str(max(i for i in range(K) if ev(ge[sg*x][i]))) for x in range(E+1)))
        print({k:int(ev(o)) for k,o in sorted(ori.items()) if k[1]<3})
    return r
if __name__=='__main__':
    z=[(1,(0,0,0)),(4,(0,0,0)),(4,(1,0,0)),(4,(0,1,0)),(4,(0,0,1)),(4,(1,0,1)),(4,(1,1,1))]
    for Z,nl in z: run(Z,5*Z,12*Z,nl,show=True)
