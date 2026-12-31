import sys, time
from e195_sat3 import solve_shell
from e195_sat import check_4ap
L1, q = 1, 8
def sh(x):
    a = abs(x)
    if a < L1: return 0
    i, L = 0, L1
    while a >= L: L *= q; i += 1
    return i
prefix = list(map(int, open('e195_joint_L1_q8_k2.txt').read().split()))
assert sorted(prefix) == list(range(-63, 64)), "prefix not |x|<64"
print("prefix ok, 4AP:", check_4ap(prefix), flush=True)
L, Q = 64, 512
S = [x for x in range(-Q + 1, Q) if abs(x) >= L]
t0 = time.time()
order, info = solve_shell(prefix, S, Q, sh, float(sys.argv[1]))
print(f"shell [64,512) size {len(S)}: {info} ({time.time()-t0:.0f}s)", flush=True)
if order:
    full = prefix + order
    print("brute 4AP on |x|<512:", check_4ap(full), flush=True)
    open('e195_listing_L1_q8_k3.txt', 'w').write(' '.join(map(str, full)))
