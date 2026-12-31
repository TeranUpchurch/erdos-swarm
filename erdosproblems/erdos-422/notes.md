# Notes, Erdős 422

Status: `partial.md` has small conditional/dichotomy theorems. Main question untouched. No proof or disproof is in sight.

## Candidate attacks listed
1 small-return rigidity; 2 quasi-periodic cofinite solution (CP-SAT); 3 slope/type calculus with slow classes; 4 residue
(3-adic) patterns; 5 class-wise slow solutions (SAT); 6 upper-bound => growth; 7 bounded-above D=2Q-n; 8 compactness/nonstandard
limit of small returns. All were tried to some extent; 6 gave `partial.md`.

## What was tried
1. **Quasi-periodic solutions with cofinite range** (extends Line 2; `qp.py p-slopes t*p/q`). Slopes 0/1 only: a period p covers < p
   residues, so never cofinite. With at least one fractional slope: p=4,q=2 and p=3,q=3 INFEASIBLE (offsets |c|<=2p);
   p=6,8 (q=2) and p=6,9 (q=3) UNKNOWN after 18 s. Not exhausted; larger runs possible.
2. **Type calculus** (`types.md`, `word.py`): classes mod T constant / slow / n-const / n-slow. Patterns having a constant class
   and covering all residues are INFEASIBLE for T=3..11 (computer check inside this model, with constants <=4T and with two large-parent slow summands forbidden, so slope-1/2 classes are NOT covered); T=12,14 time out.
   So cofinite patterns apparently need all classes nonconstant.
3. **Exact mod-3 reduction** (`abc_sys.py`, checked by `check_abc.py`). If Q(3k)=3a_k+2, Q(3k+1)=3k+1-3b_k, Q(3k+2)=3c_k initially,
   this persists, with a_k=a_{k-c_{k-1}}+c_{b_{k-1}}, b_k=b_{k-c_{k-1}}+c_{k-1}-c_{k-1-a_k}, c_k=1+b_k-b_{b_k}+a_{k-a_k}.
   Linear heuristics: slopes (p,p,2p(1-p)) are neutral for every p, no drift found at first order. About 377000 random starts:
   all growing survivors to k=3000 looked chaotic, none tame. It is the same difficulty as Q. (Not a statement about Q with 1,1.)
4. **Bijective residue patterns** (`perm.py`): y_r=y_{r-y_{r-1}}+y_{r-y_{r-2}} mod T. For T<=9 a permutation exists only for
   T=1,3,9, unique up to shift: (0,2,1), (0,2,7,6,8,4,3,5,1). Mod 3 it is Q(n)=n/2. Looks like a 3-adic solution
   (T=27 untested). So congruences cannot prove omissions for general initial values.
5. **Class-wise slow solutions** (`slow.py`, SAT; steps Q(n)-Q(n-T) in a small set, |2Q-n|<=W, free start up to L). L=30: T=3 steps {0,3}
   dies between N=2.87L and 3.3L, T=2 steps {0,1,2} between 3.3L and 3.8L. L=80: SAT to about 3.4-3.9L (T=2,3,4) and 5L (T=6), then time
   limit. No self-reproducing structure seen. An indefinitely slow solution would give a cofinite range for other initial values.
6. **Small-return rigidity** (Line 1). Small Q(n) with bounded parents gives Q(n-1)=n-a, Q(n-2)=n-b, Q(n-3)=c<=a+b-2 and
   Q(n-1-c)=n-a-Q(b-1). If both parents of n-3 are bounded, the point n-c is again a small return with a'=a+Q(b-1)-c. FAILURE: a
   parent p of n-3 may be unbounded; then Q(p) is just another small return at a smaller scale, and the backward chain ends there.
   Local backward analysis cannot exclude this, since Golomb-type behaviour is a true solution for other starts.
7. **Upper bound => growth** (new, in `partial.md`). limsup Q/n<1 already gives a power lower bound; Q<=n/2+Cn^alpha gives Q>=cn.
8. **D=2Q-n bounded above**: D_n=D_a+D_b-(D_{n-1}+D_{n-2})/2+3/2 shows no direct contradiction: X=2K-D may grow linearly downward.

## Best next ideas
- Prove limsup Q(n)/n<1 for the real Q (needs initial values). Exact identity: with delta(m)=m-Q(m) and parents u,v of m,
  delta(m)=delta(u)+delta(v)+Q(m-1)+Q(m-2)-m. Full points need full pairs u+v ~ m with Q(m-1)+Q(m-2)<=m+delta(m).
- Decide whether Q<=n/2+Cn^alpha forces Q~n/2 (only Q>=cn is proved).
- Run `qp.py 2 2` for p=6,8,12 and `slow.py` with T=6,9 for longer.
