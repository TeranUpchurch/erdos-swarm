# Prior art for Erdős Problem 531

## verdict
open

## evidence
- The problem asks for an estimate of F(k). I found no source that gives matching upper and lower bounds or otherwise claims to settle its growth. The best bounds found are about one exponential apart: double-exponential below, a height-3 tower above.
- tunaovul/erdos531-folkman-bounds-palomar (December 2026, AI-generated proofs checked in Lean, not reviewed by a human expert) claims F(k) <= tw_3(200k^2) = 2^(2^(2^(200k^2))) and a lower bound of about (k^2/4e^2)*2^(2^k/(k-1)). It says whether F(k) is double exponential remains open. https://github.com/tunaovul/erdos531-folkman-bounds-palomar
- Alex Chengyu Li's Zenodo preprint (2026-11-28) claims a lower bound only: F(k,r) > floor(r^(2^k/(k+4)) - 4k^2) for k >= 14. It states that the growth of F(k,2) remains open. https://zenodo.org/records/24615408
- Palomar PALOMAR-2026-12-03-000031 (liuhua) formalizes only Folkman's theorem and the Erdős–Spencer lower bound 2^(ck^2/log k). These are known results.
- teorth/erdosproblems issue #628 reports small values only: F(2)=9, F(3)=54, F(4)>=397, F(5)>=1514. It claims no upper bounds. https://github.com/teorth/erdosproblems/issues/628
- google-deepmind/formal-conjectures PR #8743 and issue #774 formalize the statement and known variants. The issue shows the status as open, and the contributor's plan there is formalization, not a solution.

## not checked
- erdosproblems.com, including its comment thread, was not opened (excluded by its robots.txt).
- The full text of Li's preprint and of Christ Xu's manuscript (Chr4st repository) was not read. Xu's bound is known to me only through a secondary summary.
- Sanders' paper: I read only the abstract, which gives R_A(r) <= exp(exp(r^(O_A(1)))). The PDF text could not be extracted. That it implies a bounded-height tower in k for F(k) is the tunaovul repository's statement, not my own check.
- Taylor (1981) was not opened. The tower height 4k-3 is as reported by the tunaovul repository.
- None of the Lean proofs were built or audited.
- Dominic H's double-exponential van der Waerden repository: I saw only its stated theorem. I did not check its correctness or its consequences for finite sums.
- The tunaovul repository mentions stronger upper bounds reported to its authors without a written source. I could not trace these.
- The contents of the nakata-app, xiao98, liuhua3251, crabsatellite and lefttosolve2 repositories and pull requests, and the TheJustinSunPrize items, were not individually opened. Their titles or summaries indicate partial bounds or formalizations.
- MathOverflow, zbMATH and citation databases were not searched directly.

## known results
- Folkman's theorem: F(k) exists.
- Erdős–Spencer (1989): F(k) >= 2^(ck^2/log k).
- Balogh, Eberhard, Narayanan, Treglown, Wagner (2017, arXiv:1703.02473): F(k) >= 2^(2^(k-1)/k).
- Unreviewed, 2026: Li claims F(k) > 2^(2^k/(k+4)) - 4k^2 for k >= 14. Xu reportedly claims about c*k^2*2^(2^(k-1)/(k-1)). The tunaovul repository claims about (k^2/4e^2)*2^(2^k/(k-1)), checked in Lean.
- Upper bounds: Taylor (1981) gives a tower of height 4k-3. Sanders (2020, arXiv:1904.07581) reportedly implies bounded tower height. The tunaovul repository claims tw_3(200k^2), checked in Lean, with earlier stepping stones tw_{2k-2}(2k+2) and tw_4(300k).
- Small values: F(2)=9 and F(3)=54 (computational, reproduced independently), F(4)>=397, F(5)>=1514.

## failed approaches
- Iterative van der Waerden or disjoint-unions arguments (Taylor and the earlier Lean tower bound) give tower height that grows linearly in k.
- Sanders-style density-increment with nested progressions, as used by tunaovul, stops at height 3. That is still one exponential above the lower bounds.
- Random colourings based on odd parts (Balogh et al., then local lemma and rank refinements by Xu, Li and tunaovul) only improve second-order terms in the exponent 2^k/k. They do not change the double-exponential shape.
- The first-moment method (Erdős–Spencer) gives only 2^(ck^2/log k).
- SAT and search methods settle only k <= 3 and give lower-bound witnesses for k = 4 and 5. They say nothing about asymptotics.

## tractability
2

## attack
The realistic target is the upper bound: prove F(k) <= 2^(2^(k^C)), which would match the lower bounds up to the polynomial in the top exponent. One line is to revisit the Sanders-style scheme in the height-3 proof and replace its local inverse and density-increment step with the quantitative machinery behind the claimed December 2026 double-exponential bound for progressions in dense sets (hdPotato34/van-der-waerden). The obstacle is that building k generators needs nested structures, and both the uniformity-norm losses (at degree growing with k) and the restarts after a density gain compound exponentials. The tunaovul authors say that applying that work appears to give height 3 again, only with a smaller top entry, and that deduction is not written up. A new idea is therefore needed to remove one exponential. The repository is also being actively developed, so there is a real risk of being overtaken.
