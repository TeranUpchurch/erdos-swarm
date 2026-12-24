# evaluate one second request: python tw14e.py tl ns req
import sys
from tw14s import evalreq
tl = float(sys.argv[1]); ns = int(sys.argv[2]); req = [float(x) for x in sys.argv[3].split(',')]
print(sum(req), evalreq(req, tl, ns, verbose=True))
