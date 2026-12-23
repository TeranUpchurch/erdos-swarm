# Prior art for Erdős Problem 1158

## verdict
open

## evidence
- Erdős Ledger (https://erdosledger.com/problems/1158), seen 2026-12-23, lists the problem as OPEN. It records only the t=3, r=2 claim and one obstruction report.
- The plasma-ai claim page and arXiv:2609.22381 (Menezes, v2 2026-10-07) cover only t=3, r=2, and say the other cases remain open. It is an unreviewed preprint.
- arXiv:2611.17378 (read as HTML through a summarizing fetch; a recent preprint) treats only t=4, r=2. It gets exponent 19/5 against the target 31/8, so that case is still open even as a claim.
- The statement at t=2 asks for ex(n,K_{r,r}) ≥ n^{2-1/r-o(1)} for every r, which includes the open K_{4,4} exponent. A search for 2026 progress on K_{4,4} found none.
- The itsdavis.com report gives obstructions to particular algebraic constructions and says it does not resolve the conjecture. The nicogarrr/erdos-1158-ex3 repo gives only small-n exact values and says they do not settle the asymptotic question.
- lefttosolve2 PR 149263 calls itself a 'Reduction' of a sub-goal, not a proof of the full statement. The TheJustinSunPrize item is, going by its title, a Lean formalization of Erdős's 1964 bounds with exponent t - O(r^{1-t}), which is weaker than what is asked.
- Extended searches for disproofs or all-dimension results on the box problem found nothing that settles the statement.

## not checked
- erdosproblems.com, including its comments, was deliberately not opened.
- The lefttosolve2 PR diffs and Lean sources were not read, apart from the summary page of PR 149263. The other batch PRs were not opened.
- The proofs in Menezes's two preprints and any certificates or code were not verified. The author of 2611.17378 is reported as Menezes by the search summary; I did not check the arXiv abstract page.
- Not opened: Gordeev arXiv:2307.04447 and its 2025 corrigendum, Pohoata–Zakharov arXiv:2101.00715, Mubayi arXiv:2507.06390, Chen–Liu–Ye arXiv:2510.07997, and the Conlon–Pohoata–Zakharov full text.
- No systematic scan of the arXiv math.CO listings for the last few weeks; only web search.
- The small-case bounds I give for t=2 and the deletion-method exponents come from background knowledge and were not re-checked against sources.

## known results
- Erdős (1964): ex_t(n,K_t(r)) = O(n^{t - r^{1-t}}), with a lower bound of the form n^{t - C r^{1-t}}.
- t=2: the exponent 2 - 1/r is known for r=2 (C4) and r=3 (Brown's construction). It is open for r≥4.
- t=3, r=2: Menezes (arXiv:2609.22381, unreviewed) claims Θ(n^{11/4}) using a characteristic-2 algebraic construction. The previous lower bound was n^{8/3} (Katz–Krop–Maggioni 2002).
- t=4, r=2: a lower bound of n^{19/5} is claimed (arXiv:2611.17378), up from 15/4 (Gunderson–Rödl–Sidorenko). The target is 31/8.
- General t, r=2: Conlon–Pohoata–Zakharov give n^{t - 1/⌈(2^t - 1)/t⌉} using random multilinear maps. Gordeev recovers related bounds algebraically.
- Unbalanced parts: when the last part is very large relative to the others, the exponent t - 1/(s_1⋯s_{t-1}) is known (Ma–Yuan–Zhang, Pohoata–Zakharov). This does not cover equal parts r.
- arXiv:2603.00715 reports that multilinear maps have many isotropic tuples of 2-dimensional subspaces over suitable extensions, which limits one route to improving the CPZ bound.

## failed approaches
- Random deletion gives only t - t(r-1)/(r^t - 1), well short of t - r^{1-t}.
- Random multilinear maps (CPZ) stop at 1/⌈(2^t-1)/t⌉ rather than 2^{1-t}. arXiv:2603.00715 limits one way of pushing this further.
- Additive-scalar lift models (table plus sum of one scalar per vertex): the Davis/Codex report claims a box always exists in the four-part paired form for d≥6. It also claims odd characteristic is impossible in the sharp affine setting. d=5 is left open.
- Norm-graph and large-part algebraic methods need one part far larger than the others, so they do not reach equal part sizes.

## tractability
1

## attack
A full proof would settle the Zarankiewicz exponent for K_{4,4} and all K_{r,r}, a famous barrier, so only partial cases are realistic.

1. **Raise the t=4, r=2 exponent from 19/5 towards 31/8, or extend the power-map construction to t=5.** Menezes's rectangle lemma, for Q(x)=x^(q²+q) over F_{q³}, gives a concrete base. One could try other field degrees, other permutation monomials, or vector-valued pairings, screened by computer at q=2 and q=4. The obstacle is that box-freeness must hold across every pair of coordinates at once, and the reported rank obstructions rule out the simplest additive-scalar forms for d≥6.

2. **Attack t=3, r=3, targeting n^{3-1/9}.** Look for a tripartite algebraic hypersurface that combines Brown-type norm or sphere equations with the characteristic-2 power-map trick, and test small fields for K_{3,3,3}. The obstacle is that generic algebraic varieties contain grids by dimension counting, so special identities are needed and the search space is very large.

3. **Unconventional: a computer-guided search for symmetric constructions, or for evidence against the conjecture.** Use SAT or exhaustive search for box-free 3- and 4-partite hypergraphs invariant under large groups such as Singer cycles or affine groups over F_{2^m}. Then fit polynomial descriptions to the extremal examples at [4]^4 or [8]^4. The obstacle is that small-n data says little about asymptotic exponents, and a disproof would need a new upper-bound method beating Erdős's counting argument, for which I found no candidate.
