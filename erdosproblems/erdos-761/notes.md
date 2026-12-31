# Notes, Problem 761

Status: partial result in `partial.md` (Schrijver graphs, asymptotically sharp for Kneser graphs too;
iterated generalized Mycielskians). Full question untouched. `check.py` = sanity checks, all pass.

## What works: "overlapping bicliques" transfer (Lemma 2 of partial.md)
If H has chi(H)>q and each x in H has a set F_x in V(G), with F_x, F_y completely joined for xy in E(H),
and an orientation makes every (|F|/q) x (|F|/q) sub-biclique cyclic, then delta(G)>q (colour x by its
majority class). The F_x may overlap; that is what makes it apply to Kneser-like graphs.
- Special case: lexicographic blow-up G[N], N >= C q log q (q=chi(G)-1), has delta = chi(G). So every
  graph is homomorphically equivalent to one with delta=chi. delta is NOT controlled by homomorphism type.
- SG(n,k): F_x = k-subsets of a stable (k+c)-set. Mycielskians: use only levels 0,1; F = {y} x 2^A.
- Orientation of K*m is pulled back from a fixed finite pattern, so |K| does not matter.

## Attacks that stop, and where
1. Purely random orientation, union bound: only delta >= c chi/log n. Local version, sketched and not
   written up: delta(G) >= chi/(4 log2 Delta + C), by the weighted Local Lemma over connected sets of
   average degree >= d (acyclic orientations of G[S] <= prod(deg+1), connected sets <= (e Delta)^|S|).
   Useless when Delta >= 2^{c chi}.
2. Graphs with a topological bound t and Delta ~ 2^{Ct} (projective quadrangulations, fine nets): exactly
   borderline for 1. One colour class has index >= t/q and contains K_{a,b}, a+b ~ t/q, but the counting
   loses a constant. Would need: topologically s-chromatic subsets of locally bipartite graphs have
   average degree superlinear in s (false in general: vertices with simplex-boundary links have degree
   ~s, "stacked" examples), or a container/entropy bound for acyclic sets.
3. All topologically t-chromatic graphs through Lemma 2: need the map S^d -> Hom(K_2,G), x -> (A(x),B(x)),
   with |A(x)| always large. Generic (minimal) quadrangulations have |A|+|B| <= d+2, so |A| gets small.
   Fails at thin bicliques.
4. Transfer by homomorphism G -> H: pullback orientations give chi->(D_G) <= chi->(D_H), so they only
   lower-bound delta(H) by pullbacks; worst orientations of G need not be pullbacks.
5. Disproof by known bounded-delta candidates: Zykov and classical Mycielski graphs have chi_f -> infinity,
   so Mohar-Wu already gives delta -> infinity. (Believed also for Burling-type graphs; from memory, not
   checked.) Kneser, Schrijver, generalized Mycielski are now excluded. No candidate family survived.
   A counterexample must have, hereditarily: Delta >= 2^{c chi}, small chi_f, no fuzzy blow-up of a
   graph of chromatic number > q.

## Best next ideas
- Projective quadrangulations / edge-critical subgraphs of Schrijver graphs (Kaiser-Stehlik), where
  bicliques are thin (2^{t/2} x 2^{t/2} locally but with few directions to move). First unsolved test case.
- Weaken "completely joined" in Lemma 2 to "dense/expanding between F_x and F_y": any bipartite pattern in
  which linear-size subsets span a dicycle suffices. This would reach C_4-free-type graphs with structure.
- Improve Theorem B(2) from t/2 to t-O(log t) by letting all coordinates carry the richness.
