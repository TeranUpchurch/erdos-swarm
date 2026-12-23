import sys
from weak import solve
from gen import tuples
def strict(n,D,cut=0):
    """piece |l|>=|i|+D (or i=0 and |l|>=D0) strictly outside everything of size <=|i|"""
    def e(s,le,tw):
        R=range(-n,n+1)
        for l in R:
            for i in R:
                if abs(l)>=abs(i)+D:
                    s.add_clause([-le[i,l],-le[l,i]])
                    for j in R:
                        if j!=i and abs(l)>=abs(j)+D: s.add_clause([-le[i,l],-le[l,j]])
    return e
def bounds(fr,lo,M):
    b=set()
    k=0
    while lo*2**k<=M:
        for f in fr:
            x=int(round(f*lo*2**k))
            if x<M: b.add(x)
        k+=1
    return sorted(b)+[M]
if __name__=='__main__':
    fr=[float(x) for x in sys.argv[1].split(',')]; lo=int(sys.argv[2]); M=int(sys.argv[3])
    b=bounds(fr,lo,M)
    t,n=tuples(M,b[0],b,b[0]-1 if sys.argv[4]=='0' else 1,int(sys.argv[4]))
    for D in map(int,sys.argv[5:]):
        solve(t,list(range(-n,n+1)),extra=strict(n,D),label=f'fr={fr} lo={lo} M={M} w={sys.argv[4]} D={D}',show=n<14)
