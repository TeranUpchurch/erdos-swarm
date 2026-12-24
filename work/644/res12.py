# summary of the stage-2 results (cells11_*): which requests win where, sizes
import sys,glob,pickle
from cells11 import *
tag=sys.argv[1]; res={}
for f in glob.glob('cells11_%s_*.pkl'%tag): res.update(pickle.load(open(f,'rb')))
from collections import Counter
print(len(res), Counter((v[0],v[1] if v[0]=='reply' else str(v[1])[:4]) for v in res.values()))
print(Counter(x if isinstance(x,str) else ('main','static')[x[0]] for v in res.values() if v[0]=='reply' for _,x in v[3]))
