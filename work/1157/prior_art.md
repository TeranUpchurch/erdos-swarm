# Prior art for Erdős Problem 1157

## verdict
open

## evidence
- I found no source that determines ex_r(n,F) for all r, k, s. The statement's 't,k,r≥2' is evidently a typo for s,k,r. In plain terms it asks for every Brown–Erdős–Sós extremal number.
- The full statement contains long-standing open cases. (k,s)=(6,3) with r=3 is Ruzsa–Szemerédi: known to be o(n^2), but the order of magnitude is not determined. (7,4) is not even known to be o(n^2). (k,s)=(4,4) with r=3 is the Turán problem for the tetrahedron K4^(3), and (4,3) is K4^-. The last two identifications are from background knowledge, not a source checked here.
- Erdős Ledger (https://erdosledger.com/problems/1157) says 'The full question remains open'. Every report it lists is partial, restricted to a regime, or a bound.
- Chao–Huang–Liu, arXiv:2609.38115 (abstract read): leading constants at integer exponents only, excluding r=3, t=2 with even number of edges ≥4. It gives no exact values and nothing outside that family. The plasma-ai claim page also marks it partial.
- formal-conjectures 1157.lean: the main theorem and the Brown–Erdős–Sós variant are tagged 'research open'. Only the 1973 lower bound n^((rs−k)/(s−1)) is tagged solved.
- lefttosolve2 issue #265589: the Lean 'solution' of erdos_1157 encodes an exhaustive search into the answer term. The reviewers call it a restatement with no formula or asymptotic, so it does not count as an answer.
- GitHub repos: anemonautas/erdos-1157 covers (7,4) and says it does not solve it. backlands420/erdos-1157-small-values gives only exact small values of n.
- Searches for a 2026 proof of the Brown–Erdős–Sós conjecture, or new (6,3)/(7,4) bounds in December 2026, turned up no full claim.

## known results
- Brown–Erdős–Sós (1973): ex_r(n,F) ≫ n^((rs−k)/(s−1)) for k>r and s>1. Order n^t is classical at k=(r−t)s+t.
- Ruzsa–Szemerédi: f_3(n;6,3)=o(n^2), with a Behrend-type lower bound of n^(2−o(1)).
- Chao–Huang–Liu (arXiv:2609.38115, v1, unrefereed): lim n^(−t) ex = 2/(t!(2C(r,t)−1)) for an odd number of edges, and 1/(t!C(r,t)) for an even number when r≥4. For r=3, t=2 and an even number ≥4, the constant is strictly above 1/6.
- Bodnár–Pikhurko–Sun–Wang–Zeng (arXiv:2610.03323, abstract read): π(9)=1/5 and π(8)≤5053/26544, where π(k) is the quadratic constant for (k+2,k) triple systems.
- Liu–Wang (arXiv:2612.20709, 13 Dec 2026, unrefereed): f_3(n;10,8)=(3/16+o(1))n^2, which would give π(8)=3/16. Wu–Peng (Zenodo, per the ledger) report a Lean proof of the matching upper bound.
- Kong–Shangguan–Wang (arXiv:2611.05261, seen via ledger and search snippet only): f_3(n,9,6) ≥ n^2 exp(−C(log n)^(2/3)), with analogues for some other parameters.
- arXiv:2603.19345 (search snippet only): the limit of n^(−2) f_3(n;k+2,k) exists for every k≥2.
- Yi Yu (Zenodo, unreviewed, per the ledger): claims exact values for k=n−2 in a restricted range of s.

## failed approaches
- Removal-lemma methods give (6,3) but have not given (7,4). Known progress on the general conjecture is in restricted settings, such as groups and dense triple systems.
- The natural packing construction is not asymptotically optimal for r=3 with an even number of edges ≥4 (Chao–Huang–Liu).
- anemonautas/erdos-1157 reports that two spectral estimates it studied for (7,4) are each equivalent to the conjecture itself, so they give no shortcut. This is AI-assisted and unreviewed.
- Exhaustive-search 'closed forms' in Lean only restate the definition (lefttosolve2 #265589).
- Computer LP and discharging bounds gave only π(8)≤5053/26544 in arXiv:2610.03323. Liu–Wang claim to close that gap by another argument, which I did not read.

## tractability
1

## attack
The full problem is not a realistic target, because it includes (6,3)/(7,4) and hypergraph Turán problems such as K4^(3). The only concrete line is a partial result: determine the quadratic constant π(3,2,s) for one even s≥10, i.e. (12,10) triple systems. Chao–Huang–Liu ask about even s≥8, and Liu–Wang claim s=8. The approach would be to extend the Liu–Wang or Bodnár–Pikhurko et al. discharging/LP upper bounds and match them with a packing construction. The obstacles are that the LP grows quickly with s, the optimal gadget for larger even s is unknown, and others are actively working on these cases. Even success would not resolve Problem 1157.

## not checked
- erdosproblems.com, including its comments and reservations (excluded by robots.txt).
- Full texts and proofs of the arXiv papers. I read abstracts or summaries, and only snippets for 2611.05261 and 2603.19345.
- The Zenodo records (Wu–Peng, Yi Yu) and Math0 PR #205, beyond the ledger's and status.json's summaries. None is described as solving the full problem.
- GitHub PRs lefttosolve2 #185601 and #323411, and formal-conjectures #7349, #11033 and #1989. I did not open them; I checked the current Lean file and issue #265589 instead.
- No direct browse of recent arXiv listings, and no search of social media or forums for someone currently reserving the full problem.
- status.json lists no failed sources, so nothing needed retrying.
