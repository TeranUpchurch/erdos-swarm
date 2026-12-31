# Order-17 reduction for Erdős #835, k = 16 (draft, to be paired with a certified SAT result)

Setting. c: C([32],16) -> {0..16} a proper 17-colouring of J(32,16), i.e. each class C_i is an S(15,16,32) and the
classes partition all 16-sets. Suppose g in Sym(32) has order 17 and c∘g = π∘c for some permutation π of colours
(an automorphism of the colouring up to colour renaming).

Step 1 (cycle type). 17 is prime and 32 < 34, so g is one 17-cycle and fixes a 15-set F.

Step 2 (π is a 17-cycle). π has order 1 or 17. If π = id, every class C_i is g-invariant. Derive C_i at 12 points of F:
the 16-sets of C_i containing those 12 points, minus them, form an SQS(20) on Z_17 ∪ {A,B,C} (A,B,C the other 3 fixed
points) invariant under x -> x+1 on Z_17 fixing A,B,C. The triple {A,B,C} lies in a unique block {s,A,B,C}; applying g
gives the block {s+1,A,B,C}, a second block through {A,B,C}: contradiction. So π is a 17-cycle and g permutes the 17
classes cyclically: C_{π^j(0)} = g^j C_0.

Step 3 (cyclic large set). Derive the whole colouring at a 12-subset of F: the classes give 17 pairwise disjoint SQS(20)
on Z_17 ∪ {A,B,C} covering all 4-sets (a large set LSQS(20)), and they are the translates S, S+1, ..., S+16 of one of them.
So S meets every translation orbit of 4-sets exactly once and is an SQS(20): exactly the instance in gencyc.py ('cyc 20 x').
(The unit {0,A,B,C} in S is WLOG after a translation.)
Deriving at an 11-subset of F instead gives a cyclic large set of S(4,5,21) on Z_17 + 4 fixed points ('cg 17 4').

Conclusion. If 'cyc 20 x' (or 'cg 17 4') is UNSAT, no 17-colouring of J(32,16) has a colour-permuting automorphism of
order 17. Together with veljjanoski's prime orders 19..31 this would cover every prime order > 16.

Caveats. This is NOT the full k=16 case (a colouring may have trivial symmetry), and certainly not all of #835.
Certify UNSAT with DRAT (bench-f / cert.yml) before any claim.
