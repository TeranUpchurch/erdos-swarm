# Prior art for Erdős Problem 158

## verdict
open

## evidence
- I found no proof, disproof or claimed full solution of the B2[2] liminf statement. This rests on the searches and pages listed here and is not a proof that none exists.
- formal-conjectures 158.lean (https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/158.lean): erdos_158 is tagged 'research open' with no formal_proof link. Only the Sidon variants are tagged solved.
- Erdős Ledger (https://erdosledger.com/problems/158) says the full question remains open. Its Plasma AI and Davis/Codex entries are unverified partial claims.
- The Plasma claim of 2026-10-19 calls itself partial: it constructs a B2[2] set with A(x) >= x^(sqrt6-2-o(1)). Since the exponent is about 0.449 < 1/2, it does not decide the question.
- 1337isnot1337/solved-conjectures issue 1136 (https://github.com/1337isnot1337/solved-conjectures/issues/1136) states that #158 remains open and describes partial results only.
- itsfinidi/erdos-158-b2-2-sets (https://github.com/itsfinidi/erdos-158-b2-2-sets) states that the problem remains open. Its resolution of the problem is conditional on a sparse-heavy-difference hypothesis.
- Pliego, arXiv:2405.04154 (v2, 2026-12-14): the abstract concerns constructions for large g and does not decide the liminf. A search-tool summary says the paper calls liminf = 0 for B2[g], g >= 2, an open conjecture. I could not read the PDF to confirm this.
- Svyable/erdos-158 is a watchlist repo with no proof. vibemathing/problem-um-ep-158 is a candidate-research repo whose landing page shows no solution or reservation.

## not checked
- erdosproblems.com, not opened by rule, so I did not see its comments or any reservation made there.
- Section 5.4 (B_h[g] sets) of O'Bryant, arXiv:2607.23795. The fetched text cut off before it. The quote 'nothing beyond the trivial bound is known' for g >= 2 comes second-hand from GitHub issue 1136.
- The body text of Pliego's paper (the PDF was unreadable to the fetch tool).
- The original Erdős-Sárközy-Sós 1994 paper, Erdős's 1955 work and Halberstam-Roth.
- The correctness of the sqrt6-2 constructions (Plasma, Davis/Codex) and of the itsfinidi theorems and computations.
- The content of the lefttosolve2/open-math-agents PRs on erdos_158 subgoals R1 and R2. Their titles suggest pieces of a decomposition. I did not read them, so I don't know what was proved or whether that automated effort is still active.
- The Lean source in lean4human/L4H-20261214-092918-F37F. Its landing page says the proposition is undecided without a verified solution.
- The Palomar entries. formal-conjectures uses PALOMAR-2026-12-15-000008 only for the Sidon variant.
- The subfolders, issues and pull requests of the vibemathing repo.

## known results
- Sidon case (B2[1]), Erdős: liminf A(N) sqrt(log N / N) < infinity, so liminf A(N)/sqrt(N) = 0. A Lean formalisation is registered on Palomar. O'Bryant's work (arXiv:2607.23795) gives explicit constants.
- Trivial bound for B2[2]: counting pairs gives A(N) = O(sqrt N).
- Claimed, unreviewed: liminf A(N)/sqrt(N) <= sqrt(8g/pi) for B2[g], which is 4/sqrt(pi) for g = 2 (itsfinidi). This is a constant ceiling, not zero.
- Claimed, unreviewed: for a B2[2] set and any d >= 1, {a : a, a+d in A} has at most one pair-sum collision, so it is Sidon after deleting at most one element (itsfinidi, Theorem 1).
- Claimed, unreviewed: a finite union of Sidon sets has liminf 0, so it cannot be a counterexample (solved-conjectures issue 1136).
- Constructions for g = 2: exponent g/(2g+1) = 2/5 is attributed to earlier work (Cilleruelo, improving Erdős-Rényi). I did not verify the attribution for g = 2 specifically.
- Claimed, unreviewed: an infinite B2[2] set with A(x) >= x^(sqrt6-2-o(1)) for all large x (Plasma AI; Davis and OpenAI Codex).

## failed approaches
- Erdős's Sidon difference-counting argument does not carry over: in B2[2] sets (for example B+T type constructions) small differences can repeat without bound (issue 1136).
- Treating A as a finite union of Sidon sets only rules out that structured class (issue 1136).
- Greedy and finite computations (ratio about 0.73 at 2,000 terms; about 0.63 at n = 4000 as reported in issue 1136) and finite extremal tables say nothing decisive about the liminf.
- Finite-N upper-bound tools give an O(1) or constant ceiling on the liminf but not zero (Svyable notes; itsfinidi).
- Random-type and algebraic constructions reach at most a claimed exponent of about 0.449, below 1/2, so they do not give a counterexample. Issue 1136 reports no slack above sqrt6-2 in that method.
- Partial restrictions in issue 1136 (digit mutual information, rounded quadratics, same-colour sum counts) leave strongly dependent or irregular sets untreated.

## tractability
2

## attack
Run a heavy/sparse difference dichotomy inside Erdős's block-counting argument. First check the near-Sidon lemma: a collision a+b = c+e inside S_d = {a : a, a+d in A} gives (a+d)+b = a+(b+d) = (c+d)+e = c+(e+d), which forces too many representations of a+b+d apart from degenerate cases. So each difference d occurs at most about sqrt(X) times in A up to X. Assume A(x) >= c sqrt(x) for all large x. If heavy short differences are few at some scales, the Sidon-type second-moment argument over blocks should give a contradiction, gaining the usual log factor from averaging over scales. Otherwise, use the large sets S_d together with their translates S_d+d, over many d, to force some sum to have three representations. The obstacle is this second case. One heavy difference is consistent with B2[2] (B+{0,d} type structure), and the bound on a single difference does not control the total over all d <= N. One needs a simultaneous bound on many heavy differences, at many scales, that beats the constant-factor slack. A counterexample would instead need a positive-density-at-every-scale construction, well beyond the current exponent of about 0.45.
