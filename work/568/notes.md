# Notes on 568

## Next (best untried ideas first)
1. **Close the K4* window √m ≪ Δ(Γ) ≪ m^{2/3} (N=Cm, conditional on R(K4*,K_n)=O(n²)).** Notation (partial.md Lemma 10):
   D=degree, t=average degree inside N(x), s=#{y: codeg(x,y)=2} ≥ t²D up to logs. Exponents base m: D=m^δ, t=m^τ.
   The x-argument wins if τ ≤ δ−1/2, or if s ≥ Nm^{−o(1)} and τ ≥ 3/2−2δ. It fails for τ between δ−1/2 and 2δ−1
   when s ≤ m^{1−c}. So the bad case has every vertex with only m^{1−c} partners of codegree 2, while the average
   codegree D²/N ≫ t. In K4*-free graphs a common neighbourhood of size ≥ 3 is INDEPENDENT. This fact is not
   used at all yet. Try: pairs (x,y) with codegree about D²/N, and unions of their independent common sets.
2. **Global count for K₁+C_{2k} minus a spoke.** Lemma 7 (K4* = W_4 minus a spoke) improves the Theorem 14 exponent from
   5/4 to 13/12 at k=2. Look for the analogue at k=3 (now 9/8), using a 2k-cycle supersaturation count.
3. Theorem 13 has losses m^{o(1)}. Decide whether the exact property α(S) ≥ c√|S| (constant c) also allows
   N=m^{3/2−o(1)}: take about log m scales instead of L.
4. Loss (A) (one log for near-regular H) is untouched; see research.md round 3, ideas 1–2 (packing theorem).

## Round 3 (2026-12-23): Part II of partial.md, written with full proofs
All statements are proved there. Novelty was checked only against research.md and prior_art.md (offline).
- **Lemma 8/Thm 9 (unconditional):** R(K4*,H)=O(m^{5/4}) for all H. O(m) if H is O(m^{1/3})-degenerate after deleting
  O(m^{1/3}) vertices. Extends BGS: K_n replaced by all H, no bipartite assumption.
- **Lemma 10/Thm 12:** the clique hypothesis for K4* gives O(m^{13/12}(log m)^{3/2}).
- **Thm 13 (barrier):** the hereditary square-root property with m^{o(1)} losses cannot beat m^{3/2−o(1)}. This is a
  multi-scale random blow-up. Containers-only plans are dead; G-freeness must enter.
- **Thm 14:** if ex(n,G−z)=O(n^{1+γ}), γ ≤ 1/2: exponents 1/2+1/(2−2γ) unconditional, 3/4+1/(4−4γ) conditional.
- **Main trick (reusable).** H-vertices of degree > N/D number only O(mD/N) ≪ D when N ≥ Cm. So if N(x) (x of maximum degree
  D) can host just those, everything else embeds greedily in one step. No payment per scale.
- `check3.py` passes (a few seconds). Sanity checks only.

### Attacks of this round that stopped
- *r-fold union of neighbourhoods* N(x_1),…,N(x_r), pairwise sparse, to lower the density from t/D to t/(rD). Going to
  N(x_2)∩Y_{x_1} costs a factor N/s each time. Works only if s ≥ (1−o(1))N. Dead otherwise.
- *J chosen among y with codegree ≤ c·D²/N* instead of exactly 2: cross density D/N is no better than all of V, so
  it helps only when t ≥ D²/N, which misses the window.
- *N_U(x) inside a container set U*: |N_U(x)| is about |U|/d, too small for the remaining H-vertices unless N ≥ m^{1+c}.
- *Amplification* (from a bad host build a K4*-free graph with too small α, contradicting the hypothesis): random
  blow-up of Γ by clouds of size M must have density ≤ M^{−1/2} to stay K4*-free, and then α' ≥ N·M^{1/2} is much too
  large. Dead in this form.
- *Containers before the degree step* (independent set only) gives 8/7 instead of 13/12.

## Round 2 (2026-12-23): incomplete
- Its write-up was stopped partway and is not on disk. Round 3 did not recover it; everything in Part II was
  derived afresh. `check2.py` belongs to that round; its lemma numbers do not refer to the present partial.md.

## Attempt 1
**Proved (partial.md Part I, known results):** vertex gluing costs a constant: R(G1·G2,H) <= (2ab+1)R(G1,H)+R(G2,H).
So 568 reduces to 2-connected G. Already in Bradač–Gishboliner–Sudakov and Balister–Schelp–Simonovits.

**Tried, and where it stopped**
- 2-cuts (gluing along an edge). Rich/poor on EDGES gives Γ=Γ1∪Γ2 with Γ1 G2-free. For G1=K3 the poor
  part Γ2 has max degree <= k·v(H). Hitting sets are now per edge, so vertex colouring with O(1) classes
  does not kill the poor copies. Even for H=K_n: an independent I in Γ1 with |I|=C'n can still have Γ2[I]
  of degree about n/L, and random sampling does not bring that down to O(1). Getting past this would give a
  reduction towards 3-connected G.
- H=K_{a,b}, a<=b, N=Cab. If Γ has no empty a×b, every S with |S|>=b has density >~1/a, so N(v) has size
  ~b and again density 1/a. That handles only G = vertex+forest; the next neighbourhood has size b/a, below
  the scale where the density information holds. Hereditary α(S)>=c√|S| did not rescue it.
- Easy facts (known): (i) ex(n,G)=O(n^{3/2}) => size-linear: put H-vertices of degree
  >ε√N in a Turán independent set, embed the rest greedily. (ii) G=K1+forest:
  Γ-neighbourhoods are forest-free, so Δ(Γ)=O(v(H)); all such G are K4-minor-free anyway.
- Disproof: heuristic only. For a random host, first-moment counting makes cliques the worst H for given m,
  and single-scale random blowups gave no counterexample. No candidate G found.
