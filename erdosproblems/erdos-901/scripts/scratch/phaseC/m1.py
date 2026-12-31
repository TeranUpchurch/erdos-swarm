import re,numpy as np
from sym import *
G=[sum(1<<int(v) for v in m.split(',') if v) for m in re.findall(r'\[([0-9,]+)\]',open('ls_w12_K23b.out').read())]
c=np.arange(2**19,dtype=np.int64); c=c[(c>>7)&1==0]
fr,fb=monov(c,FANO); xr,xb=monov(c,[(7,8),(9,10),(11,12),(13,14)]); U=c[~((fr&xr)|(fb&xb))]
M=np.array([((U&s)==0)|((U&s)==s) for s in G]); cnt=M.sum(0)
print(len(U),(cnt==0).sum(),sorted(int((M[i]&(cnt==1)).sum()) for i in range(len(G))))
