# Prior art for Erdős Problem 830

## verdict
open

## evidence
- formal-conjectures 830.lean: parts.i (infinitely many amicable pairs) and parts.ii (A(x) > x^{1-o(1)}) both tagged 'research open'. Only the upper-bound variants (Erdős o(x), Pomerance exp(-(log x)^{1/3}), Pomerance 2015 stronger) are 'solved'. The lefttosolve 'solved' leads are those upper-bound variants, not the question.
- Yi Yu Zenodo 24738587: proves finiteness only for pairs with bounded shared-prime minimum exponents, and says 'The full problem... remains open'. It is an unreviewed AI-generated preprint with no Lean proof. The other Yu preprints (24766997, 24738621, 24702009) are by the same author and titled as restricted-class bounds. I did not open those three.
- Pollack arXiv 2610.05661 (Oct 2026, proof found by ChatGPT Astra): upper bound x·exp(-(1/2+o(1)) log x·log_3 x/log_2 x) on integers in amicable pairs. This is an upper bound and so goes against the lower-bound conjecture.
- Open PR lefttosolve2/open-math-agents #323784 (parts.i.R1.H2.R1) is explicitly a reduction. It depends on two unproved estimates (count of single primes and their correlation).
- erdosproblemaday.com/report/830: finds no source proving infinitude. It rates Surajit Ghosh's claimed proof invalid, because simultaneous primality is never shown. Nguyen–Pomerance (2019) and Chen–Tang–Zhan (2026) both list infinitude as unknown.
- Chernykh's database holds about 1.255 billion known pairs. This is computation only and says nothing about infinitude.

## not checked
- PR diffs for the merged Lean files (parts.i.R1, R2, parts.ii.R2). The pages did not show the contents. They are likely reductions or conditional statements, but I did not confirm that.
- Zenodo records 24766997, 24738621 and 24702009 (read titles only).
- The vibemathing GitHub repo.
- arXiv listings from the last few weeks beyond the single web search. Coverage of 2026 material was thin.
- The Chen–Tang–Zhan 2026 paper itself (cited only through the report).
- The text of the Pollack paper.

## known results
- Erdős 1955: amicable numbers have density 0.
- Pomerance 1981: A(x) ≤ x·exp(-(log x)^{1/3}).
- Pomerance 2015: A(x) ≤ x·exp(-(1/2+o(1))(log x·log_3 x)^{1/2}).
- Pollack, Oct 2026: A(x) ≤ x·exp(-(1/2+o(1)) log x·log_3 x/log_2 x) (reported).
- Computation: Chernykh's database holds about 1.255e9 pairs, complete for smaller member below 1e20.
- Thābit-type constructions need simultaneous primes and give at most O(log x) pairs up to x, even if the primality conditions always held.
- Yu preprints (unreviewed, AI-assisted): finiteness for restricted exponent classes.

## failed approaches
- Thābit/Euler-type parametric families: they need several simultaneous primes, which is a sieve-parity-type obstruction, and they are too sparse for x^{1-o(1)}.
- Ghosh's claimed proof of infinitude fails because it never shows simultaneous primality.
- Yu's finiteness results show that pairs with bounded exponents at shared primes are finite. Any infinite family therefore needs unbounded shared-prime exponents.
- The PR #323784 reduction stalls on unproved prime count and correlation estimates.

## tractability
1

## attack
The most plausible line is the one in PR #323784: choose cofactor pairs so that a positive discriminant gives two explicit prime candidates, then prove a sieve lower bound for the joint primality of both. The obstacle is that this needs simultaneous primality of a polynomial pair. That is a parity-barrier type problem, and nothing currently known gives it. Even if it worked, a single family would not reach x^{1-o(1)}. The second question is also bounded above by Pollack's x·exp(-c·log x·log_3 x/log_2 x), which is a lot smaller than x. A lower bound of x^{1-o(1)} would need a very dense construction. Infinitude alone looks like a famous open problem with no new idea in sight.
