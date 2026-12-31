"""Exact shell search + future-dead check (placing x is illegal if some earlier p leaves
y=2x-p and w=3x-2p both unplaced with shell(w) > shell(y))."""
import sys, time, random
sys.setrecursionlimit(100000)
from e195_shells import base_order, check_4ap
from e195_shell2 import reqs
def make_shell_index(L1, q):
    def sh(v):
        a = abs(v); i = 0; L = L1
        if a < L1: return 0
        while a >= L: L *= q; i += 1
        return i
    return sh
def future_ok(x, pos, seq, sh):
    for p in seq:
        y, w = 2*x - p, 3*x - 2*p
        if y not in pos and w not in pos and sh(w) > sh(y): return False
    return True
def fill_shell(seq, pos, S, sh, tlim, rnd):
    t0=time.time(); nodes=[0]
    def rec(rem):
        nodes[0]+=1
        if not rem: return True
        if time.time()-t0>tlim: return None
        R = {x: reqs(x,pos,seq) for x in rem}
        if any(any(w not in rem for w in R[x]) for x in rem): return False
        demand = {x:0 for x in rem}
        for x in rem:
            for w in R[x]: demand[w]+=1
        cand=[x for x in rem if not R[x] and future_ok(x,pos,seq,sh)]
        cand.sort(key=lambda x:(-demand[x], -abs(x) + rnd.random()))
        for x in cand:
            pos[x]=len(seq); seq.append(x); rem.discard(x)
            r=rec(rem)
            if r: return True
            seq.pop(); del pos[x]; rem.add(x)
            if r is None: return None
        return False
    return rec(set(S)), nodes[0]
if __name__=='__main__':
    L1,q,nsh,tl,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
    rnd=random.Random(seed); sh=make_shell_index(L1,q)
    seq=base_order(L1); pos={v:i for i,v in enumerate(seq)}
    ok0 = all(future_ok(seq[i], {v:j for j,v in enumerate(seq[:i])}, seq[:i], sh) for i in range(len(seq)))
    print("base", seq, "future-ok:", ok0)
    L=L1
    for i in range(nsh):
        Q=q*L; S=[x for x in range(-Q+1,Q) if abs(x)>=L]
        r,n=fill_shell(seq,pos,S,sh,tl,rnd)
        print(f"shell {i} [{L},{Q}) size {len(S)}: {'OK' if r else r} nodes {n}",flush=True)
        if not r: break
        L=Q
    print("len",len(seq),"4AP:",check_4ap(seq))
