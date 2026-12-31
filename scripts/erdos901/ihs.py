#!/usr/bin/env python3
"""Erdős #901 phase B (exact): for a permutation group G on v points, compute
    m_G(n) = min #edges of a G-invariant, non-2-colourable n-uniform hypergraph
(or prove m_G(n) > E) by implicit hitting set:

  variables  x_O in {0,1}, one per G-orbit O of n-sets with |O| <= E
  objective  min sum |O| x_O
  rows       for each colouring c in a pool P:  sum_{O kills c} x_O >= 1
             (O kills c iff some edge of O is monochromatic under c)

A union is non-2-colourable iff it kills every colouring, so the MIP optimum over any pool is a
valid LOWER bound for m_G. Loop: solve the MIP; SAT-check the optimal union; if it is
2-colourable add its proper colourings to P, else it is optimal => m_G found.
If the optimum exceeds E (or the MIP is infeasible) we have a proof that m_G > E; the pool is a
certificate (re-checkable by re-solving the MIP on the pool).

Usage: ihs.py <configfile> <shard> <nshards> <secs_per_config> [max_orbits]
Config line: "<n> <E> <groupspec>" (same group language as orbsearch.cpp).
"""
import sys, time, math, random
import numpy as np
from itertools import combinations
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import highspy
from pysat.solvers import Solver


# ---------------- groups (same spec language as orbsearch.cpp) ----------------
def factor(s):
    kind, *rest = s.split(':')
    if kind == 'G':
        v = int(rest[0]); gens = [list(map(int, p.split(','))) for p in ':'.join(rest[1:]).split('/') if p]
        return v, gens
    a = list(map(int, rest))
    if kind == 'cyc':
        v = a[0]; return v, [[(i + 1) % v for i in range(v)]]
    if kind == 'dih':
        v = a[0]; return v, [[(i + 1) % v for i in range(v)], [(v - i) % v for i in range(v)]]
    if kind == 'aff':
        p, d = a
        gens = [[(i + 1) % p for i in range(p)]]
        if d > 1:
            w = next(y for x in range(2, p) for y in [pow(x, (p - 1) // d, p)]
                     if all(pow(y, k, p) != 1 for k in range(1, d)))
            gens.append([w * i % p for i in range(p)])
        return p, gens
    if kind == 'psl':
        p = a[0]; t = [(i + 1) % p for i in range(p)] + [p]
        s_ = [p] + [(-pow(i, p - 2, p)) % p for i in range(1, p)] + [0]
        return p + 1, [t, s_]
    if kind == 'semi':
        k, t = a; return k * t, [[c * k + (i + 1) % k for c in range(t) for i in range(k)]]
    if kind == 'fix':
        return a[0], []
    if kind == 'prod':
        x, y = a
        return x * y, [[((i + 1) % x) * y + j for i in range(x) for j in range(y)],
                       [i * y + (j + 1) % y for i in range(x) for j in range(y)]]
    raise ValueError(s)


def parse_group(spec):
    parts = [factor(p) for p in spec.split('+')]
    v = sum(p[0] for p in parts); gens = []; off = 0
    for pv, pg in parts:
        for g in pg:
            q = list(range(v))
            for i in range(pv): q[off + i] = off + g[i]
            gens.append(q)
        off += pv
    return v, gens


# ---------------- orbits of n-sets (vectorised) ----------------
def nsets(v, n):
    return np.array(list(combinations(range(v), n)), dtype=np.int8)


def orbits(v, n, gens, E):
    S = nsets(v, n)                                    # (N, n)
    w = (np.uint64(1) << np.arange(v, dtype=np.uint64))
    masks = w[S.astype(np.int64)].sum(axis=1).astype(np.uint64)   # sorted ascending? not necessarily
    order = np.argsort(masks); masks_sorted = masks[order]
    N = len(S); rows = []; cols = []
    for g in gens:
        gp = np.array(g, dtype=np.int64)
        img = w[gp[S.astype(np.int64)]].sum(axis=1).astype(np.uint64)
        j = order[np.searchsorted(masks_sorted, img)]
        rows.append(np.arange(N)); cols.append(j)
    if gens:
        A = coo_matrix((np.ones(N * len(gens), dtype=np.int8), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N))
        nc, lab = connected_components(A, directed=True, connection='weak')
    else:
        nc, lab = N, np.arange(N)
    sizes = np.bincount(lab, minlength=nc)
    keep = np.nonzero(sizes <= E)[0]
    remap = -np.ones(nc, dtype=np.int64); remap[keep] = np.arange(len(keep))
    sel = remap[lab] >= 0
    edge_mask = masks[sel]; edge_orb = remap[lab[sel]]
    o = np.argsort(edge_orb, kind='stable')
    return edge_mask[o], edge_orb[o], sizes[keep], nc


# ---------------- 2-colourability via SAT ----------------
def sat_colourings(v, edges, k=8, seed=0):
    """Return up to k proper 2-colourings (as int masks, bit=1 'red') of the hypergraph, [] if none."""
    out = []
    with Solver(name='cadical153') as s:
        for e in edges:
            lits = [i + 1 for i in range(v) if (int(e) >> i) & 1]
            s.add_clause(lits); s.add_clause([-x for x in lits])
        s.add_clause([1])   # symmetry: vertex 0 red
        rnd = random.Random(seed)
        for _ in range(k):
            if not s.solve():
                break
            m = s.get_model(); c = 0
            for lit in m[:v]:
                if lit > 0: c |= 1 << (lit - 1)
            out.append(c)
            s.add_clause([-(i + 1) if (c >> i) & 1 else (i + 1) for i in range(v)])   # block this colouring
    return out


def kill_vector(edge_mask, edge_orb, norb, c):
    c = np.uint64(c)
    x = edge_mask & c
    mono = (x == edge_mask) | (x == 0)
    kv = np.zeros(norb, dtype=bool)
    kv[edge_orb[mono]] = True
    return kv


def run(n, E, spec, secs, max_orbits):
    t0 = time.time()
    v, gens = parse_group(spec)
    if v > 62:
        return f"RESULT SKIP n={n} E={E} group={spec} v={v} reason=v>62"
    if v < 2 * n - 1:
        return f"RESULT SKIP n={n} E={E} group={spec} v={v} reason=v<2n-1"
    em, eo, osz, ntot = orbits(v, n, gens, E)
    norb = len(osz)
    hdr = f"n={n} E={E} group={spec} v={v} orbits={ntot} usable={norb}"
    if norb == 0:
        return f"RESULT EXHAUSTED {hdr} lb=inf iters=0 pool=0 time={time.time()-t0:.1f}s"
    if norb > max_orbits:
        return f"RESULT SKIP {hdr} reason=too_many_orbits"
    # quick exit: union of all usable orbits must itself be non-colourable
    allcols = sat_colourings(v, em, k=1)
    if allcols:
        return f"RESULT EXHAUSTED {hdr} lb=inf(all-usable-colourable) iters=0 pool=0 time={time.time()-t0:.1f}s"

    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('mip_rel_gap', 0.0); h.setOptionValue('threads', 1)
    inf = highspy.kHighsInf
    for k in range(norb):
        h.addVar(0.0, 1.0); h.changeColCost(k, float(osz[k]))
    h.changeColsIntegrality(norb, np.arange(norb, dtype=np.int32), np.array([highspy.HighsVarType.kInteger] * norb))
    pool = []
    rng = random.Random(901)

    def add_row(c):
        kv = kill_vector(em, eo, norb, c)
        idx = np.nonzero(kv)[0].astype(np.int32)
        h.addRow(1.0, inf, len(idx), idx, np.ones(len(idx)))
        pool.append(c)

    for _ in range(200):   # seed: random near-balanced colourings
        perm = list(range(v)); rng.shuffle(perm); r = v // 2 + rng.choice([0, 0, 1, -1])
        c = 0
        for i in perm[:r]: c |= 1 << i
        add_row(c)
    it = 0; lb = 0
    while True:
        it += 1
        if time.time() - t0 > secs:
            return f"RESULT TIMEOUT {hdr} lb={lb} iters={it} pool={len(pool)} time={time.time()-t0:.1f}s"
        h.setOptionValue('time_limit', max(1.0, secs - (time.time() - t0)))
        h.run()
        st = h.getModelStatus()
        if st == highspy.HighsModelStatus.kInfeasible:
            return f"RESULT EXHAUSTED {hdr} lb=inf iters={it} pool={len(pool)} time={time.time()-t0:.1f}s"
        if st != highspy.HighsModelStatus.kOptimal:
            return f"RESULT TIMEOUT {hdr} lb={lb} iters={it} pool={len(pool)} status={st} time={time.time()-t0:.1f}s"
        obj = round(h.getInfo().objective_function_value)
        lb = obj
        if obj > E:
            return f"RESULT EXHAUSTED {hdr} lb={obj} iters={it} pool={len(pool)} time={time.time()-t0:.1f}s"
        x = np.array(h.getSolution().col_value) > 0.5
        sel = x[eo]
        edges = em[sel]
        cols = sat_colourings(v, edges, k=12, seed=it)
        if not cols:
            ed = ' '.join('{' + ','.join(str(i) for i in range(v) if (int(e) >> i) & 1) + '}' for e in edges)
            return (f"RESULT FOUND_OPT {hdr} best={obj} iters={it} pool={len(pool)} time={time.time()-t0:.1f}s\n"
                    f"BEST v={v} m={len(edges)} edges: {ed}")
        for c in cols:
            add_row(c)


def main():
    cfg, shard, ns, secs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    max_orbits = int(sys.argv[5]) if len(sys.argv) > 5 else 30000
    li = 0
    for line in open(cfg):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        li += 1
        if (li - 1) % ns != shard:
            continue
        n, E, spec = line.split()
        try:
            print(run(int(n), int(E), spec, secs, max_orbits), flush=True)
        except Exception as ex:
            print(f"RESULT ERROR n={n} E={E} group={spec} err={type(ex).__name__}:{ex}", flush=True)


if __name__ == '__main__':
    main()
