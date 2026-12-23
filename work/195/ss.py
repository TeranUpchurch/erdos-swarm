import sys,itertools
from pt import run
def mk(b,digs,signs,lo=0):
    def extra(s,L,ix):
        xs=sorted(ix)
        for dg,sg in zip(digs,signs):
            for x in xs:
                for y in xs:
                    if x<y and b*x+dg in ix and b*y+dg in ix:
                        l=L[ix[x]][ix[y]]; m=L[ix[b*x+dg]][ix[b*y+dg]]
                        if abs(m)==abs(l) :
                            if m!=sg*l: s.add_clause([l]); s.add_clause([-l])
                            continue
                        m*=sg; s.add_clause([-l,m]); s.add_clause([l,-m])
    return extra
if __name__=='__main__':
    b=int(sys.argv[1]); num=int(sys.argv[2]); digs=list(map(int,sys.argv[3].split(',')))
    for sg in itertools.product((-1,1),repeat=len(digs)):
        print('signs',sg)
        for M in map(int,sys.argv[4:]):
            if run(M,num,1,1,extra=mk(b,digs,sg)) is None: break
