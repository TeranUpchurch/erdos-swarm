# Prior art for Erdős Problem 644

## verdict
open

## evidence
- I found no proof, disproof or claim of either full question: f(k,7)=(1+o(1))3k/4, or existence of c_r for every r>=3. Only r=3..6 are settled.
- r=3..6 (Erdős, Fon-Der-Flaass, Kostochka, Tuza 1992), as quoted on the plasma-ai claim page: f(k,3)=2k, f(k,4)=ceil(3k/2), f(k,5)=ceil(5k/4), f(k,6)=k. So c_3=2, c_4=3/2, c_5=5/4, c_6=1, and the second question is open only for r>=7. https://raw.githubusercontent.com/plasma-ai/erdos/main/wiki/problems/set_systems/E0644/claims/1992_01_01_erdos_fon_der_flaass_kostochka_tuza.md
- plasma-ai (2026-10-19, unreviewed): f(k,r)<=max(ceil(3k/4)+1, r-1) for r>=9. It says nothing about r=7 or 8 and does not show that f(k,r)/k converges. https://raw.githubusercontent.com/plasma-ai/erdos/main/wiki/problems/set_systems/E0644/claims/2026_10_19_plasma_ai.md
- cubres/erdos-644-research (unreviewed draft, ceil(6k/7)) and cartiyoungercousin/erdos644 (ceil(3001k/3500)+3; floor(3k/4)+18 only under a 9-member hypothesis) both say the problem is still open.
- lean4human L4H-20261217 '...ThreeQuartersAsymptotic' sounds like a proof, but the fetched page lists the statement as undecided with no verified proof. I did not inspect its Lean files.
- lefttosolve2/open-math-agents PR 290922 (Erdos644 parts.ii) is conditional: it proves the target from unproven near-superadditivity hypotheses H1 (r=4) and H2 (r>=5). Only the first 100,000 of about 109,000 characters were read. https://github.com/lefttosolve2/open-math-agents/pull/290922
- google-deepmind/formal-conjectures 644.lean still marks parts.i and parts.ii 'research open' with sorry.
- Davis's page proves 3/4 only for a restricted additive-score threshold model and states that it does not give the coefficient for arbitrary families or convergence for fixed r. https://itsdavis.com/solved-conjectures/results/erdos-local-transversals/
- the-omega-institute/trureturing issue 9792 and erdosproblemaday.com/report/644 (2026) both record the questions as open.

## not checked
- The erdosproblems.com page and comment thread (excluded by robots.txt), so a reservation or comment claim there would be missed.
- Full texts of Erdős et al. 1992, Fon-Der-Flaass–Kostochka–Woodall 1999 and Kostochka 2002. Their bounds and formulas come from secondary pages.
- The proofs in the Zenodo and GitHub upper-bound preprints (Crick, Xiang, Moreno Ruiz, Hashimoto, f3rnandomoreno, xccElephant). None were verified or built.
- arXiv:2610.02945: only its abstract was read. plasma-ai reports that it claims f(k,7)<=ceil((6k+3)/7)+1 for k>=150.
- The other lefttosolve2 pull requests (including 334431, 299850, 312382, 309131) and the vibemathing and Ovidio1988 repos. The f(12,7) reports are finite cases only.
- The arXiv API was queried once, for 'transversals' with '(7,2)', and returned nothing. That is weak evidence of absence.

## known results
- f(k,3)=2k, f(k,4)=ceil(3k/2), f(k,5)=ceil(5k/4), f(k,6)=k (1992).
- Fon-Der-Flaass, Kostochka, Woodall 1999: f(4m,7)>=3m+1 for m>=10 and f(k,7)<=ceil(7k/8) for k>=8. Since f(k,7) is monotone in k, liminf f(k,7)/k>=3/4, so part (i) is exactly whether limsup<=3/4.
- Hashimoto (claimed): f(4m+1,7)>=3m+2.
- Claimed, unreviewed upper bounds on limsup f(k,7)/k: 173/200 (Xiang), 6/7 (cubres; arXiv:2610.02945 as reported), 37/44 (Crick), 157/187, about 0.8396 (Moreno Ruiz, 2026-12-21, the smallest seen).
- Claimed for r=8: about 4k/5 (Crick; Moreno Ruiz).
- Claimed for r>=9: limsup<=3/4 (plasma-ai; a similar 9-member bound in cartiyoungercousin).

## failed approaches
- Crick (claimed): one linear system used for seven edges is infeasible from slope 115/137 upward within [5/6,1). It limits that method only and gives no bound on f(k,7). https://zenodo.org/records/25560268
- Additive-score threshold constructions on a bounded number of blocks cannot beat 3/4 (Davis, claimed), so a counterexample has to be non-threshold.
- The FKW parity construction reaches only about 3k/4 and, per the 1999 paper as reported, fails at m=2.
- Proving convergence by supermultiplicativity fails: Hashimoto reports counterexamples such as f(40,7)<=35<8f(5,7). No near-superadditivity or subadditivity principle in k is known.
- trureturing issue 9792 (reported): iid random matrices (under restrictions), Cartesian union with auxiliary families and a single-coset code route did not give a 3/4 mechanism or counterexample.
- The Bucić–Korándi–Sudakov general local-to-global estimates do not improve the 1999 bound for (7,2), per erdosproblemaday.

## tractability
2

## attack
1) Disproof search with profile families. Split the vertices into d=4 to 8 blocks and allow all k-sets whose block-intersection vector lies in a set P that is non-convex or has parity or congruence conditions, possibly indexed by Fano or other design incidences. In the k-to-infinity limit, (7,2) becomes a finite disjunctive LP/SAT check over 7-tuples of profiles, and tau is a covering optimisation. Use CEGAR or MILP to look for tau/k>3/4. Obstacles: threshold-type P is capped at 3/4 (Davis), the number of 7-tuples grows fast, and the FKW bound may well be tight.\n\n2) Upper bound by a smarter adaptive choice of the seven test edges. Treat it as a two-player game (choose a set of about ck vertices, receive an edge avoiding it) and synthesise the decision tree with an LP oracle, using more branching and Venn-atom variables than the existing linear systems. A matching infeasibility certificate would suggest new lower-bound structures. Obstacles: the current systems stall near 0.84, one has a proven barrier at 115/137, the gap to 0.75 is large, and several groups are actively pushing the constant. The r=8 case, where the claimed bound is about 0.8 against a 3/4 target from r>=9, may be an easier step.\n\n3) Unconventional: settle the existence of c_r (r>=7) without finding its value, through a limit object. Encode extremal families as measurable set systems on an atomless vertex space, or as closed sets of profiles, and show that any finite (r,2) family with tau=ck can be blown up into a family with uniformity Mk and tau about cMk. A route is fractional or randomised amplification that preserves the local 2-transversal property, for example by sampling from type-closures. Obstacle: ordinary blow-up does not increase tau, the (r,2) property is fragile under products, extremal families may need an unbounded number of atoms, and Hashimoto's counterexamples rule out naive supermultiplicativity.
