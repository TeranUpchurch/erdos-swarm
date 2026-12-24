# Notes on 568

## Round 2 (2026-12-23): incomplete
- `partial.md` is known material (Bradač–Gishboliner–Sudakov, Balister–Schelp–Simonovits); now labelled so.
- New work was done this round, but its write-up was stopped by a safety classifier partway through and is
  not on disk. No new theorem is recorded, so treat nothing from this round as proved.
- `check2.py` ran and passed. It only sanity-checks small finite statements and is not a proof. Its
  docstring refers to lemma and theorem numbers that do not exist in `partial.md`.

## Attempt 1
**Proved (partial.md):** vertex gluing costs a constant: R(G1·G2,H) <= (2ab+1)R(G1,H)+R(G2,H).
So 568 reduces to 2-connected G. Novelty not checked (offline); look in EFRS 1993 first.

**Tried, and where it stopped**
- 2-cuts (gluing along an edge). Rich/poor on EDGES gives Γ=Γ1∪Γ2 with Γ1 G2-free. For G1=K3 the poor
  part Γ2 has max degree <= k·v(H). Hitting sets are now per edge, so vertex colouring with O(1) classes
  does not kill the poor copies. Even for H=K_n: an independent I in Γ1 with |I|=C'n can still have Γ2[I]
  of degree about n/L, and random sampling does not bring that down to O(1). Getting past this would give a
  reduction towards 3-connected G.
- H=K_{a,b}, a<=b, N=Cab. If Γ has no empty a×b, every S with |S|>=b has density >~1/a, so N(v) has size
  ~b and again density 1/a. That handles only G = vertex+forest; the next neighbourhood has size b/a, below
  the scale where the density information holds. Hereditary α(S)>=c√|S| did not rescue it.
- Easy facts (sketched, not written up): (i) ex(n,G)=O(n^{3/2}) => size-linear: put H-vertices of degree
  >ε√N in a Turán independent set, embed the rest greedily (probably known). (ii) G=K1+forest:
  Γ-neighbourhoods are forest-free, so Δ(Γ)=O(v(H)); all such G are K4-minor-free anyway.
- Disproof: heuristic only. For a random host, first-moment counting makes cliques the worst H for given m,
  and single-scale random blowups gave no counterexample. No candidate G found.
