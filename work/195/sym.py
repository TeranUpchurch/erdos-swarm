import sys
from pt import run
def refl(c,sg):
    """order (anti)symmetric under x -> c-x"""
    def e(s,L,ix):
        for x in ix:
            for y in ix:
                if x<y and c-x in ix and c-y in ix:
                    l=L[ix[x]][ix[y]]; m=L[ix[c-x]][ix[c-y]]*sg
                    if m==l: continue
                    if m==-l: s.add_clause([l]); s.add_clause([-l]); continue
                    s.add_clause([-l,m]); s.add_clause([l,-m])
    return e
if __name__=='__main__':
    num,den,c,sg=map(int,sys.argv[1:5])
    for M in map(int,sys.argv[5:]):
        if run(M,num,den,1,extra=refl(c,sg),show=M<=60) is None: break
