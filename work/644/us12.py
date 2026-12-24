import pickle,glob,sys
from collections import Counter
res={}
for f in glob.glob('umap11_%s_*.pkl'%sys.argv[1]): res.update(pickle.load(open(f,'rb')))
print(len(res),Counter(v if isinstance(v,str) else (v[-1][0] if v and v[-1][1]=='WIN' else 'LOST') for v in res.values()))
for z,v in sorted(res.items()):
    if not isinstance(v,str) and not (v and v[-1][1]=='WIN'):
        print([round(float(x),3) for x in z],[(n[0],n[1][-6:],n[-1][:1]) for n in v if len(n)>2][:7])
