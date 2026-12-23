# Prior art for Erdős Problem 195

## verdict
open

## evidence
- I found no proof, claim or disproof settling whether k = 3 or k = 4. Known: k ≥ 3 (Davis, Entringer, Graham, Simmons 1977) and k ≤ 4 (Adenwalla, arXiv:2211.04451, a permutation of ℤ with no monotone 5-term AP; this improves Geneson's 6-term construction).
- Erdős Ledger (https://erdosledger.com/problems/195) lists the problem as Open. Its accepted entries are the Geneson and Adenwalla bounds, and its December 2026 reports are partial.
- The leq_4_bound and leq_5_bound 'solved' leads (formal-conjectures, Left to Solve, Palomar) are bound variants, not the determination of k.
- https://arxiv.org/abs/2609.13350 (W. Thompson, 11 Sep 2026) avoids 4-APs only when the first term lies in a finite set, and says the general question is unsettled.
- https://github.com/Roma-Shem/erdos-195-partial-results and https://github.com/Alex-lop/erdos-195-197-paper both state that #195 is open.
- http://samuel-stephens.com/research/erdos-195-196 says the answer is '3 or 4, and nobody knows which'.
- https://github.com/1337isnot1337/solved-conjectures/issues/810 had a working claim on the full one-sided problem. It was released on 12 Dec 2026 with no resolution.
- https://github.com/Iro007/erdos-problem-195 says it does not settle k. The lean4human repo page states the target and shows no verified proof or disproof (Lean files not inspected).
- The #196 results for ℕ (arXiv:2609.12780; a Kohlmeyer–Kruer Lean proof) give a 4-AP-free permutation of the positive integers. This does not transfer directly to ℤ.

## known results
- 3 ≤ k ≤ 4 for one-sided permutations (bijections ℕ → ℤ), the reading used by Erdős Ledger and formal-conjectures after PR 5808.
- Geneson: ℤ can be permuted with no monotone 6-term AP. Adenwalla (arXiv:2211.04451): no monotone 5-term AP.
- Claimed, Lean, unreviewed (Alex-lop): listings of ℤ with no monotone 4-AP of odd difference, or of difference not divisible by 4, and for each t none whose difference is not divisible by 2^t. Another has only finitely many for each 2-adic valuation of the difference.
- Claimed, Lean, unreviewed (Roma-Shem): a listing of ℤ in which every monotone 4-AP has exactly two negative terms. Up to reversal the only surviving shape is (−(2s+t), −s, t, 2t+s).
- Geneson (arXiv:2608.12604): there are subsets of ℤ with lower symmetric density approaching 1 that can be permuted without monotone 4-APs. Alex-lop claims a single density-1 set.
- Thompson (arXiv:2609.13350): for any finite set A there is an enumeration of ℤ with no monotone 4-AP whose first term is in A.
- Claimed, unreviewed (rolottr): any 4-AP-free enumeration of ℤ has limsup T(r)/r ≥ 3.6563, where T(r) is the last position used by [−r, r].
- ℕ analogue (#196): 4-AP-free permutations are claimed in arXiv:2609.12780 and in a Lean proof.

## failed approaches
- Splicing Ho's ℕ listing with its mirror image under any merge schedule, or merging 'P1 halves' from Ho-type recursions (Alex-lop).
- Using the Ho or Kohlmeyer–Kruer ℕ listings in Roma-Shem's reduction: they fail the reduced condition, with witness (15, 4, −7, −18).
- Listings with bounded lag (every earlier entry ≤ c × a later entry, plus a constant): Roma-Shem rules out c = 2. Alex-lop claims lag below 2 is impossible in Lean and lag ≤ 9/2 by SAT.
- Exactly self-similar or homogeneous (scale-invariant) key orders (Stephens, Alex-lop).
- Magnitude blocks listing one residue class at a time, several clean block layouts, and Thompson-style prefix certificates, which do not reach the full statement.
- A direct transfer of Ho's construction to ℤ fails by an explicit counterexample (Stephens). Iro007 gives a parity-block reflection obstruction under stated conditions.
- Reinserting the deleted zones of the density-one construction in the same or any binary order creates progressions (Alex-lop, stated for one instance).

## tractability
2

## attack
Aim for a positive construction (k = 3). Start from Roma-Shem's reduction, where only the shape (−(2s+t), −s, t, 2t+s) survives. With negatives listed in order of size, the problem becomes a condition on listings of ℕ. Either build such a listing by modifying the Ho/Kohlmeyer–Kruer recursion to enforce that condition, or prove that none exists. The obstacle is that the existing ℕ listings fail it (15, 4, −7, −18), computer searches have found neither a listing nor a contradiction, and lag bounds force any construction to delay some entries very far. A negative result there would only rule out this ansatz, not show k = 4. Many AI-assisted groups are working this area in parallel, so check for new claims before and during any attempt.

## not checked
- erdosproblems.com/195 and its comments, not opened as instructed.
- No Lean code was built or audited, and none of the constructions or proofs was verified.
- Full PDFs of the arXiv papers were not read; summaries came from abstract pages, search snippets and README fetches by a small model.
- Repos not opened: vibemathing, AbrahamCete, llopez-s, Javilop, rolottr (ledger summary only), the separate Alex-lop repos, and the math0 PR 186.
- The plasma-ai claim pages, Left to Solve pages and open pull requests were judged from their titles in status.json.
- Private or unposted work, social media and MathOverflow were not specifically searched.
