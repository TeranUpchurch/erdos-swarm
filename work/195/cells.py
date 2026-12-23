import sys,time,itertools
from pysat.solvers import Cadical153
def cells(M,m,base,x0=0):
    """cell id per x: (sign,k,sub) ; octave [2^k,2^(k+1)) split in m equal parts (offset base mult)"""
    f={}
    for x in range(-M,M+1):
        if x==0: f[x]=(0,-1,0); continue
        a=abs(x); s=1 if x>0 else -1
        k=a.bit_length()-1; f[x]=(s,k,(a-(1<<k))*m>>k)
    return f
def run(M,m,D=3,k0=0,show=True,sym=False,tl=None):
    """k0: ignore APs with >=2 terms of |x|<2^k0 (only asymptotic consistency)"""
    f=cells(M,m,1); C=sorted(set(f.values()),key=lambda c:(c[1],c[2],c[0])); 
    idx={c:i for i,c in enumerate(C)}; n=len(C)
    s=Cadical153(); vid=[0]
    def new(): vid[0]+=1; return vid[0]
    L=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): L[i][j]=new(); L[j][i]=-L[i][j]
    tw=[new() for _ in range(n)]
    for i,j,k in itertools.permutations(range(n),3): s.add_clause([-L[i][j],-L[j][k],L[i][k]])
    # outward: scale >=k+D never between two of scale<=k
    for i in range(n):
        for j in range(i):
            for l in range(n):
                if C[l][1]>=max(C[i][1],C[j][1])+D:
                    s.add_clause([-L[i][l],-L[l][j]]); s.add_clause([-L[j][l],-L[l][i]])
    fx=[0]*(2*M+1)
    for x in range(-M,M+1): fx[x+M]=idx[f[x]]
    tup=set()
    for d in range(1,2*M//3+1):
        for a in range(0,2*M+1-3*d):
            tup.add((fx[a],fx[a+d],fx[a+2*d],fx[a+3*d]))
    nt=0
    for t in tup:
        a,b,c,e=t
        if a==b==c or b==c==e: continue
        if k0 and sum(C[i][1]<k0 for i in t)>1: continue
        nt+=1
        if a==b and c==e:
            s.add_clause([tw[a],tw[c]]); s.add_clause([-tw[a],-tw[c]]); continue
        ls=[L[p][q] for p,q in zip(t,t[1:]) if p!=q]
        s.add_clause(ls); s.add_clause([-l for l in ls])
    t0=time.time(); r=s.solve(); print((M,m,D,k0),'cells',n,'tuples',nt,r,round(time.time()-t0,1),flush=True)
    if r and show:
        md=s.get_model(); val=lambda l: md[abs(l)-1]*l>0
        o=sorted(range(n),key=lambda i:sum(val(L[j][i]) for j in range(n) if j!=i))
        print(' '.join(('+' if C[i][0]>0 else '-' if C[i][0]<0 else '')+f'{C[i][1]}'+('.%d'%C[i][2] if m>1 else '')+("'" if val(tw[i]) else '') for i in o))
    return r
if __name__=='__main__':
    for M,m in [(63,1),(63,2),(63,3),(127,4),(255,4),(255,8)]:
        for k0 in (0,3): run(M,m,D=3,k0=k0)
