import pickle, sys
# usage: python seed8.py src.pkl dst.pkl  (merge pattern libraries)
a = pickle.load(open(sys.argv[1], 'rb'))
try: b = pickle.load(open(sys.argv[2], 'rb'))
except Exception: b = []
out = list(b)+[p for p in a if p not in b]
pickle.dump(out, open(sys.argv[2], 'wb')); print(len(b), '->', len(out))
