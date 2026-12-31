"""Exact shell search with requirement propagation."""
import sys, time
sys.setrecursionlimit(100000)
from e195_shells import base_order, check_4ap
def reqs(x, pos, seq):
    out = set()
    for q in seq:
        p = 2*q - x
        if p in pos and pos[p] < pos[q]:
            w = 3*q - 2*p
            if w not in pos: out.add(w)
    return out
def fill_shell(seq, pos, S, Q, tlim):
    t0=time.time(); nodes=[0]
    def rec(rem):
        nodes[0]+=1
        if not rem: return True
        if time.time()-t0>tlim: return None
        R = {x: reqs(x,pos,seq) for x in rem}
        # propagate deadness: requirement outside shell, or requirement dead, or cycle
        dead = {x for x in rem if any(w not in rem for w in R[x])}
        changed=True
        while changed:
            changed=False
            for x in rem:
                if x not in dead and R[x] & dead: dead.add(x); changed=True
        if dead: return False
        # cycle check via DFS on requirement graph
        color={}
        def cyc(u):
            color[u]=1
            for w in R[u]:
                if color.get(w)==1: return True
                if color.get(w) is None and cyc(w): return True
            color[u]=2; return False
        for x in rem:
            if color.get(x) is None and cyc(x): return False
        demand = {x:0 for x in rem}
        for x in rem:
            for w in R[x]: demand[w]+=1
        cand=[x for x in rem if not R[x]]
        cand.sort(key=lambda x:(-demand[x], -abs(x)))
        for x in cand:
            pos[x]=len(seq); seq.append(x); rem.discard(x)
            r=rec(rem)
            if r: return True
            seq.pop(); del pos[x]; rem.add(x)
            if r is None: return None
        return False
    return rec(set(S)), nodes[0]
if __name__ == '__main__':
    L1,q,nsh,tl=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    seq=base_order(L1); pos={v:i for i,v in enumerate(seq)}
    L=L1
    for i in range(nsh):
        Q=q*L; S=[x for x in range(-Q+1,Q) if abs(x)>=L]
        r,n=fill_shell(seq,pos,S,Q,tl)
        print(f"shell {i} [{L},{Q}) size {len(S)}: {'OK' if r else r} nodes {n}",flush=True)
        if not r: break
        L=Q
    print("len",len(seq),"4AP:",check_4ap(seq)); print(seq[:60])
