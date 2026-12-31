# Prior art for Erdős Problem 467

## verdict
open

## evidence
- Fetched Yi Yu's Zenodo 24763556: it says 'The full problem remains open'. It treats a restricted model (fixed partition, primes up to the target length use residue 0). It gets length about (√π/2)x/√log x, well short of x. Its obstruction also applies only in that model.
- Fetched Cinna Davis's page: it calls itself a partial result. It shows H(x) ≫ x/U(x) with U = loglog x/logloglog x. Equivalently, a prime cutoff of order X·U(X) is enough to cover [1,X] in both colours. That is a larger cutoff than the statement allows (cutoff x, interval length x). The sharpness claim holds only for restricted middle-band classes sharing one centre per colour.
- Davis's conditional bound: if the full statement held for arbitrarily large X, then liminf A(k)/(k log k) ≤ π/4. That would contradict a prediction in Erdős 1204. This suggests the full statement is hard or possibly false.
- Patrick White / Claude: fractional-knapsack obstructions rule out any two-colour cover for every integer 2≤x≤7012. This is a small-case negative result only. Javilop repo: computer-assisted claim that the cutoff must exceed 10^8, which I did not verify. 'For all large x' is not contradicted by either.
- Lean/GitHub leads (formal-conjectures statements, Erdos467.erdos_467.R1 PRs, solved-conjectures PRs) look like formalizations or partial results. I did not see a claimed full proof.

## not checked
- Contents of Zenodo 24763518 and 24721866 (they appear to be companion restricted-model preprints).
- Javilop repo and vibemathing repo details, including the exact >10^8 claim.
- Merged lefttosolve2 PRs 2024/8484/11385 (Erdos467 R1, R1.H1). They may be a reduction or a partial result, not the full statement.
- arXiv search for later or independent work. I did not run any arXiv or general web search beyond the leads.
- Erdős–Graham original text and Erdős 1204 for the exact relation to A(k).
- erdosproblems.com (excluded by rule).

## known results
- Erdős–Graham two-colour prime covering problem: the question is whether primes ≤ x can be split into two non-empty classes, each with residues chosen so that both classes cover [1,x).
- Davis (Dec 2026, AI-assisted, unreviewed): cover of [1,X] in both colours with primes up to about X·U(X), U = loglog X/logloglog X. Sharp in the restricted common-centre model.
- Yi Yu (Dec 2026, AI-assisted preprints): in the fixed-partition, residue-0 model, the threshold is √π/2 · x/√log x. A 'π/4' threshold appears in a restricted model.
- Computational: no cover exists for 2≤x≤7012 (White/Claude, relaxation inconclusive at 7013). A claimed cutoff above 10^8 (Javilop), unverified.

## failed approaches
- Sieve-style constructions with a common centre per colour (residue 0 or one shared centre) lose a factor U(X) in the cutoff, or a factor √log x in length. This is the sharp barrier in those models.
- Fixed-partition, residue-0 constructions cap at about x/√log x. Reaching length x needs varied residues, in the style of Erdős–Selfridge/Jacobsthal-type coverings.
- Small-x searches and LP/knapsack relaxations only exclude x ≤ 7012 and give no direction for large x.

## tractability
2

## attack
1) Probabilistic or semi-random construction with unrestricted residues. The restricted models fail because the residues share a centre. Instead choose residues by a nibble or LP-duality argument, with random a_p for each colour, to beat the U(X) loss. The obstacle is that the density budget is tight: the sum of 1/p over each colour must be about log log x-ish, and the cover must be nearly perfect near the boundary, so you need a Rosser/Iwaniec-type sieve with a sharp constant.

2) Disproof or conditional contradiction. Davis's reduction ties the statement to the Jacobsthal-type constant π/4 versus Erdős 1204. Try to show a true lower bound on covering by primes ≤ x (a large-sieve or fundamental-lemma bound) and hence falsity for large x. The obstacle is that proving that bound would break the known Jacobsthal-function barriers, with the best known bounds being Iwaniec/Westzynthius–Maier–Ford–Green–Konyagin–Tao type.

3) Unconventional idea: treat the partition as a discrete optimisation. Run an ILP or SAT/local-search for moderate x (10^4 to 10^6) with free residues, using the White knapsack relaxation as a bound. Find where the relaxation becomes feasible, since 7013 is already inconclusive. Then extrapolate the minimal slack, or find a structured pattern such as residues from a CRT lattice, to see whether a genuine cover exists at some x. The obstacle is that the search space is huge, and a finite example would not prove 'for all large x'.
