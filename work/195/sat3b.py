import sys
from sat3 import run
Z,R,E=map(int,sys.argv[1:4])
for nl in sys.argv[4:]: run(Z,R,E,tuple(map(int,nl)),show=E<=80)
