"""Check the reported bounds and reconstruct the witnesses directly."""
import sys
from fractions import Fraction
expected={8:1,16:1,32:Fraction(12,13),64:Fraction(25,27)}
for line in sys.stdin:
    n,c,count,z,x=line.split()
    n,z,x=int(n),int(z),int(x)
    assert Fraction(c)==expected.pop(n)
    if x:
        S={0}|{2**i*3**j for i in range(n.bit_length()) for j in range(n.bit_length()) if 2**i*3**j<n}
        X={i for i in range(n) if x>>i&1}
        Z={i for i in range(n) if z>>i&1}
        Y={(v-s)%n for s in S for v in X}
        assert set(range(n))-Y==Z
        assert Fraction(len(Y)-len(X),min(len(X),n-len(X)))==Fraction(c)
    print(line.strip())
assert not expected
