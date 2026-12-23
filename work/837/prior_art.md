# Prior art for Erdős Problem 837

## verdict
open

## evidence
- I found no source that says which densities are in A_3. The sources I read on the ledger, GitHub and arXiv leads either decide particular values or intervals, or say the classification is not done. Whether 2/9 is in A_3 (equivalent to whether 2/9 is a jump) is still reported as open.
- CAVEAT, check this first: github.com/lefttosolve2/open-math-agents/pull/261249 has a 540-line Lean file proofs/Erdos837.erdos_837.lean for the formal-conjectures statement. Its OMA.answer is {α in [0,1] : there are c > α and s ≥ 3 such that for all t ≥ s, the lower cut of the row-t finite packing/extremal table equals α}. From the definitions as quoted to me by the page fetcher, this reads as a restatement of jumping via finite forbidden families. It decides no particular α, such as 2/9, so I do not count it as a mathematical answer. If the swarm's rule is that any accepted Lean 'answer' blocks a problem, change the verdict to answered_or_claimed. I did not compile the file.
- github.com/AbrahamCete/erdos-837-lean: its README says it does not decide whether 2/9 is a jump and does not classify all jumps.
- itsdavis.com/solved-conjectures/results/liu-mubayi-nonjump/: claims only particular non-jumps and intervals, says the first non-jump is unknown, and says it has had no external review.
- erdosproblemaday.com/report/837: labelled PARTIAL.
- github.com/1337isnot1337/solved-conjectures/issues/1383: the author explicitly does not claim the full classification in 837 and released the 3-uniform endpoint claim.
- google-deepmind/formal-conjectures issue 9956: only about 1 having to be in the answer set (a degenerate case). The formal answer there was still a sorry.

## not checked
- erdosproblems.com, including its comments (excluded by robots.txt).
- Balogh, Lidický, Pfender, Volec (hexagonmath.org/pdf/2612.00285v2): the PDF text could not be extracted, so the claims 2/7 ∈ A_3 and (2/7, 8/27) ∩ A_3 = ∅ are taken from the ledger lead only.
- The Zenodo record 25370845 (Ledesma Márquez) was not opened; I read the companion Lean repository's README instead.
- The text of Shaw's journal article (doi 10.1016/j.ejc.2026.104400) and of Liu–Pikhurko arXiv 2605.25914 was not opened for the ledger's specific deductions.
- The Lean file in PR 261249 was read only through a summarising fetcher. It was not compiled or audited for sorry or axioms, including in its imports.
- Arxiv listings for recent weeks were not browsed directly; only web search was used.
- The GitHub issue 1337isnot1337/solved-conjectures/issues/1413 (uniformities 5–9, not k=3) and formal-conjectures issue 969 were not opened.

## known results
- 0 ∈ A_3, and A_3 ∩ [0, 2/9) = {0} (from Erdős's theorem that [0, 2/9) consists of jumps, up to 2/9).
- 1 ∈ A_3 in a degenerate sense (formal-conjectures issue 9956 and PR 9955).
- Whether 2/9 is a jump, and so whether 2/9 ∈ A_3, is open. It is Erdős's prize question; sources give both $500 and $1000.
- Frankl–Rödl (1984): not every density in [0,1) is a jump for k ≥ 3.
- Baber–Talbot: every α in [0.2299, 0.2316) is a jump, so these are not in A_3 apart from possible boundary subtleties. The Erdős-Problem-a-Day audit puts the true endpoint at α* = (189+15√5)/961, excluded. Whether α* is a jump is unresolved.
- Ledger claim, not verified by me: the broken tetrahedron Turán density theorem gives 2/7 ∈ A_3 and (2/7, 8/27) ∩ A_3 = ∅ (Balogh, Lidický, Pfender, Volec).
- Liu–Mubayi (arXiv 2605.13567): 4/9 is a non-jump, so it is not in A_3. They conjecture it is the smallest non-jump.
- Shaw: 6(5√5−2)/121 ≈ 0.4552 is a non-jump, and finite-pattern Frankl–Rödl cannot go below it.
- Ledger claim, not verified: Liu–Pikhurko (arXiv 2605.25914) implies A_3 misses an interval [1−δ_3, 1).
- Unreviewed or Lean-only claims of further non-jumps near 0.2404, 0.2425, 0.2431, between 0.33025 and 0.331, inside (0.400, 0.405) and just below 4/9 (Ledesma Márquez; Davis with Codex).
- The Cete Lean repository also states that a jump at α* would imply a jump at 2/9.

## failed approaches
- Erdős's suggested route to showing 2/9 is a jump, using a particular small family F*, does not work: 2/9 is not a threshold for that family (noted in Baber–Talbot, 'Hypergraphs do jump').
- The finite-pattern Frankl–Rödl method cannot give 3-graph non-jumps below about 0.4552 (Shaw). Liu–Mubayi went to 4/9 by modifying the construction, and say 4/9 is the natural barrier for that approach. The unreviewed claims of much lower non-jumps would contradict this expectation if correct, so treat them with care.
- Flag-algebra interval arguments (Baber–Talbot) give jumps only in a short window just above 2/9, not at 2/9 itself. Non-jump work indicates that any jump size at 2/9 is tiny (below 10^-4), so settling it needs new techniques.
- Claiming α* ∈ A_3 from the rounded endpoint 0.2316 fails: the strict Lagrangian condition only covers values below α*.

## tractability
1

## attack
Determining all of A_3 means classifying which 3-graph densities are jumps and which of those are attained at the boundary. That includes the famous 2/9 question, so do not attempt the full problem. The only concrete sub-line is to decide whether α* = (189+15√5)/961 is a jump. You would need a flag-algebra certificate for a finite forbidden family with Turán density exactly α*, where every member has Lagrangian strictly greater than α*. The obstacle is that the Baber–Talbot certificate relies on a strict Lagrangian gap that disappears at the endpoint, where F* = {123,124,125,345} attains α*. By the Cete repository's conditional result, success would also imply a jump at 2/9, so this is at least as hard as the prize question. It would be a partial result either way. A cheaper but lower-value task is to independently verify the reported 2/7 ∈ A_3 deduction.
