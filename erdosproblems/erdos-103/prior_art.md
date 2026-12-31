# Prior art for Erdős Problem 103

## verdict
open

## evidence
- I found no source that proves, disproves or claims to settle h(n) -> infinity. status.json has no blocks and no failed_sources.
- github.com/rathmango/erdos-103, the most active effort, states that both the main conjecture and the weaker 'h(n) >= 2 for all large n' are open. Its work is ongoing and partial.
- zenodo.org/records/24698469 (Yi Yu, deletion bounds) gives multiplicity only when the minimum diameter D(n) has a plateau, and says the full problem remains open. zenodo.org/records/24701225 also says open.
- hexagonmath.org/abs/2612.00324v1 (Jeong, AI-generated and not human-checked) gives defect bounds and conditional multiplicity results. It does not resolve the limit.
- zenodo.org/records/25087848 (Psykovsky): the record description gives dimension and multiplicity results for plateaus and does not claim to solve Problem 103.
- MathWorld 'Minimum-Diameter Point Set' and erdosproblemaday.com/problem/103 both list the problem as open. The latter shows a submission by ToskElCalcetin dated 2026-12-23 marked 'claimed: PARTIAL'; its content was not visible.
- github.com/lefttosolve2/open-math-agents PR 137713 (R2) is a reduction into unproved leaves, not a proof. The other PRs from that project that I did not open are unverified.

## not checked
- erdosproblems.com, including its comment thread (excluded by the rules).
- Full PDFs of the Zenodo and Hexagon preprints. I read only landing pages or abstracts, as summarised by the fetch tool.
- No Lean code or Palomar certificate was inspected or run.
- Most lefttosolve2 PRs. PR 289093 did not show the statement of its Erdos103 file, and the other open and merged PRs besides 137713 were not opened.
- The content of the 'claimed: PARTIAL' submission on erdosproblemaday.
- The sup-norm preprints and the n=9, 10, 12, 13 records, beyond their lead text and MathWorld's summary.
- The full text of Schürmann 2002 and Bezdek-Fodor 1999.
- Literature on rattlers in large dense disk packings (Lubachevsky-Graham): one search returned nothing on it.

## known results
- h(n) = 1 for n <= 7, and h(8) is infinite because one point can move inside a regular heptagon (Bateman-Erdős for small n; Bezdek-Fodor 1999).
- Unreviewed, computer-assisted or Lean claims (Jeong): h(9) = 1 is reported by another contributor (hanchu); h(10) = h(12) = h(13) = 1; h(11) is infinite. So h is not monotone, and small-n data include h = 1 after the first infinite value.
- Schürmann 2002: for large n, minimum-diameter configurations are not hexagonal lattice subsets (an Erdős conjecture).
- Plateau results (unreviewed): if D(n+1) = D(n) with n >= 3 then h(n) is infinite (Jeong, Lean/Palomar). Yi Yu gives weaker linear or sqrt(n) lower bounds and a two-step plateau giving a continuum. No plateau beyond D(2) = D(3) is known.
- Asymptotically D(n) = sqrt(2*sqrt(3)*n/pi) - c_n, with claimed 1/250 <= liminf c_n <= limsup c_n <= sqrt(3)/2 (Jeong, unreviewed).
- Open even in the weak form: whether h(n) >= 2 for all large n. Exact D(n) and h(n) at n = 48, 55, 61, 91 are open.

## failed approaches
- Deleting points from a larger minimiser gives many incongruent sets only when D(n) has a plateau. Nothing shows plateaus occur for large n.
- Symmetric hexagonal or curved-hexagon (6k-gon) families give many equal-diameter configurations at n = 1+3k(k+1), but they are not optimal for k >= 8 (claimed in Lean), with numerical counterexamples already at k = 6, 7.
- Lattice-subset constructions cannot be minimisers for large n (Schürmann; the rathmango project claims this for covolume > sqrt(3)/2).
- Caging and degree arguments give structure only under the assumption h(n) < infinity, with no contradiction derived.
- Finite exact enumeration (n <= 13) does not bear on the limit.

## tractability
2

## attack
1) Force a rattler or flex in every large minimiser. A single movable point gives h(n) = infinity, which would prove the conjecture if it holds for all large n. A possible route is to combine Schürmann's non-lattice deformation and the second-order defect bound to locate incoherent regions (grain boundaries or the curved outer layers) with more space than contacts can pin down. The obstacle is that nothing controls the local structure of an exact optimiser, and energy bounds of order sqrt(n) do not force even one free point. The weaker goal h(n) >= 2 on a density-one or infinite set of n, by comparing increments D(n+1)-D(n) with the deletion bounds, is a more realistic target.\n\n2) Disproof by computation. Run large-scale numerical optimisation of the minimum diameter for n of about 20 to 500, classify rattlers and near-ties, and see whether rigid, apparently unique optima keep recurring. If they do, that suggests liminf h(n) = 1. The obstacle is that global optimality cannot be certified at large n and no finite set of n decides a limit. A disproof would need an infinite family with proven unique optima, such as a highly symmetric curved packing, and the known symmetric families lose optimality.\n\n3) Unconventional: treat large minimisers as a random-like landscape and use real algebraic geometry. Consider D(n) as the minimum of a semialgebraic problem and ask whether an (n+1)-point optimiser must satisfy a rigidity count (contacts plus diameter pairs at least the degrees of freedom) that boundary curvature makes impossible to satisfy everywhere. A Maxwell-type count with a discharging argument on the contact and diameter graphs might show a deficit, hence a flex, for all large n. The obstacle is that optimality only forces a self-stress on a rigid sub-framework. The count allows that sub-framework to be fully braced, and no known inequality makes the deficit strictly positive. The plausible outcome of hours of compute is a conditional or structural result, not a resolution.
