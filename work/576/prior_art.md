# Prior art for Erdős Problem 576

## verdict
open

## evidence
- I found no source that determines ex(n;Q_k) for all k, or even the order for Q_3.
- google-deepmind/formal-conjectures 576.lean tags both the main statement erdos_576 and variants.three_dimensional (ex(n;Q_3)=Θ(n^{8/5})) as 'research open'. The 'solved' variants are only classical bounds and Q_3 minus an edge.
- tunaovul and TWildberger repos and the Palomar entries concern Q_3−e = Θ(n^{3/2}) or the Janzer–Sudakov upper bound. These are variants or partial results, not the full question.
- hexagonmath.org/abs/2612.00032v1 (1 Dec 2026, AI-generated and unreviewed) improves only the constant in the n^{3/2} lower bound for Q_3 (about 0.7326). It says the order of growth is still open.
- github.com/HaogeBob/erdos576-cube claims small exact values (SAT axioms) and a constant above 0.7431 for Q_3. It says explicitly that it does not settle #576. These claims are self-reported.
- github.com/vibemathing/problem-um-ep-576-... is tagged candidate-only and open-problem, with no claimed resolution.
- lefttosolve2/open-math-agents PR 340107 has an opaque node ID (erdos-576.R1.H1) and states no theorem on the PR page. Nothing indicates it resolves the problem.
- Searches for a 2026 improvement or a claimed resolution on arXiv and the web found none. arXiv:2611.25244 studies ex(Q_n,Q_d) inside a hypercube host, which is a different quantity.

## not checked
- The statements behind the lefttosolve.com node pages (the PR page does not show them), and the other lefttosolve2 PRs listed in status.json.
- No Lean code was built or audited, and the Palomar entries were not opened.
- The original Erdős–Simonovits 1970 paper was not read.
- The proofs or SAT certificates in the Hexagon draft and the HaogeBob repo were not verified.
- No systematic check of papers citing Janzer–Sudakov, or of the arXiv math.CO listings for the last few weeks. Recent coverage relies on web search.
- erdosproblems.com was deliberately not opened.
- failed_sources in status.json was empty, so nothing needed retrying.

## known results
- Erdős–Simonovits (1970): ex(n;Q_3)=O(n^{8/5}), still the best upper bound for Q_3 that I found. Erdős asked whether n^{8/5} is the true order.
- Q_3 lower bound: order n^{3/2}, from C_4 ⊂ Q_3. Constant improvements (about 0.707, 0.7326, >0.7431) are unreviewed, recent claims.
- Erdős–Simonovits (1970): ex(n;Q_3−e)=Θ(n^{3/2}).
- Füredi and Alon–Krivelevich–Sudakov: ex(n;Q_d)=O(n^{2−1/d}). Sudakov–Tomon improved this to o(n^{2−1/d}).
- Janzer–Sudakov (arXiv:2211.02015): ex(n;Q_d)=O_d(n^{2−1/(d−1)+1/((d−1)2^{d−1})}) for d≥3. For d=3 this gives 13/8, weaker than 8/5.
- Probabilistic deletion: ex(n;Q_d)=Ω(n^{2−(2^d−2)/(d·2^{d−1}−1)}). For d=3 this gives only n^{16/11}, below n^{3/2}.
- Füredi (arXiv:1307.1062) revisits the Erdős–Simonovits cube theorem. It appeared in search results, but I did not open it.

## failed approaches
- Random deletion for lower bounds: gives n^{16/11} for Q_3, weaker than the trivial C_4-free construction.
- Blow-ups or vertex replacements of C_4-free or K_{2,3}-free graphs: they improve only the constant, not the exponent 3/2. The HaogeBob repo reports that ex(n;{K_{2,3},Q_3}) is (1/√2+o(1))n^{3/2}, so avoiding K_{2,3} limits that family.
- General bounded-degree and dependent random choice bounds: stop at n^{2−1/d} up to o(1).
- The Janzer–Sudakov method gives a real power saving for large d but does not beat 8/5 for d=3, and leaves a large gap to the lower bound of about n^{2−2/d}.

## tractability
1

## attack
The full question, for all k, is a famous barrier. The only sensible narrow target is Q_3: find a cube-free construction with ω(n^{3/2}) edges, for example an algebraic or random-algebraic bipartite graph with density above n^{-1/2} whose defining equations rule out the 8-vertex cube. Such a graph must contain many C_4s, so the C_4-free and blow-up constructions that only improve constants cannot be used. It also has to beat the deletion bound of 16/11 by a structural mechanism, and no such mechanism is known. On the upper side, lowering 8/5 would need something beyond the C_6-in-neighbourhood counting style of argument, which has not moved since 1970.
