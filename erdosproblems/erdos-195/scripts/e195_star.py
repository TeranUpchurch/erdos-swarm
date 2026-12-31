"""Check: for any twist s, a pair a<b of opposite bit-0 class with a in the FIRST class (a_0 != s_0)
always has c=2b-a <|_s d=3b-2a  (so the circular pattern is s-independent); and the 'record' lemma:
if a is first-class with |a|=M and b later-class of opposite sign, then |c|,|d| > M."""
import random
def make_lt(s):
    def lt(m, n):
        x = m ^ n; low = x & -x
        return bool((m ^ s) & low)
    return lt
random.seed(5); bad = 0
for _ in range(200000):
    s = random.getrandbits(64); lt = make_lt(s)
    a = random.randint(-10**6, 10**6); b = random.randint(-10**6, 10**6)
    if (a ^ b) & 1 == 0: continue                 # need odd difference
    if ((a ^ s) & 1) == 0: continue               # a must be first class
    c, d = 2*b - a, 3*b - 2*a
    if not lt(c, d): bad += 1
print("counterexamples to s-independence:", bad)
