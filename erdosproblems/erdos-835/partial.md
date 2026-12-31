# Problem 835: partial results

The problem asks whether \(\chi(J(2k,k))>k+1\) for every \(k\ge3\). The case \(k+1\) composite is already settled (Ma–Tang), \(k=10,12\) follow from nonexistence of \(S(4,5,15)\) and \(S(4,5,17)\), and the smallest open case is \(k=16\).

## Reformulations (proof drafts)

- A \((k+1)\)-colouring is a large set of \(k+1\) disjoint Steiner systems \(S(k-1,k,2k)\), each closed under complement.
- \(\chi(J(2k,k))=k+1\) iff the odd graph \(O_k\) partitions into \(k+1\) perfect 1-codes.
- Deriving a colouring at a \((k-4)\)-set gives a large set of Steiner quadruple systems on \(k+4\) points. So nonexistence of LSQS(20) would settle \(k=16\).

## Order-17 reduction (proof draft)

If a 17-colouring of \(J(32,16)\) had an automorphism of order 17 (up to renaming colours), it would cycle the colour classes, and deriving would give a cyclic LSQS(20) on \(\mathbb Z_{17}\) plus three fixed points (and a cyclic large set of \(S(4,5,21)\)). Neither instance is decided, so nothing follows yet. See [the lemma note](notes/LEMMA_order17.md).

## Computational results

- **Certified:** there is no cyclic LSQS(14) on \(\mathbb Z_{11}\) plus three fixed points (CaDiCaL UNSAT, proof verified by drat-trim). This does not concern an open case of the problem.
- Cyclic LSTS(19) exists (SAT), so that derived necessary condition does not exclude cyclic LSQS(20).
- No cyclic LSQS(8) or LSQS(10).
- No three pairwise disjoint systems were found for \(S(3,4,8)\) or \(S(5,6,12)\).
- Local radius-2 and radius-3 obstructions were found only for \(k\) that are already solved.

## Parity route (conditional)

Two lemmas, that certain transition permutations are odd (L1') and that edge permutations are even (E), would imply that no \((k+1)\)-colouring exists for any \(k\ge3\). Both are checked by computer only for small \(k\) and are **unproved** for \(k\ge10\). The 1-factorization reformulation shows parity-uniformity is automatic for \(k=4,6\) but not for \(k\ge8\).

**Conjecture** (unproved): there are no three pairwise disjoint \(S(k-1,k,2k)\). It would settle the problem.
