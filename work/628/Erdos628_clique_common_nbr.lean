import Mathlib

-- General-k clique common-neighborhood colorability theorem for ALL k ≥ 4 and ALL n ∈ ℕ
-- (Erdős Problem #628 — Double-Critical Graph Conjecture):
--
-- For ANY non-apex k-chromatic double-critical graph G with no isolated vertices, and ANY
-- r-clique K ⊆ V(G) with 1 ≤ r ≤ k - 2:
--   `G[⋂_{w ∈ K} N(w)]` is `(k - 2 - r)`-colorable!
--
-- Unified corollaries (all proved below):
--   • r = 1 (vertex u):       G[N(u)] is (k - 3)-colorable (antiRank).
--   • r = 2 (edge uv):        G[N(u) ∩ N(v)] is (k - 4)-colorable (bipartite at k = 6!).
--   • r = k - 3 (K_{k-3}):    ⋂_{w ∈ K} N(w) is an INDEPENDENT SET (so the first absorption layer
--                             around any K_{k-2} in OMA H1 splits into k - 2 independent sets!).
--   • r = k - 2 (K_{k-2}):    ⋂_{w ∈ K} N(w) = ∅, recovering K_{k-1}-free (ω(G) ≤ k - 2)!

namespace Erdos628CliqueCommonNbr

open SimpleGraph
open scoped Classical

private def dropColorK {m : ℕ} (hm : 1 ≤ m) (a x : Fin m) (h : x ≠ a) : Fin (m - 1) :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColorK_ne {m : ℕ} (hm : 1 ≤ m) {a x y : Fin m}
    (hx : x ≠ a) (hy : y ≠ a) (hxy : x ≠ y) :
    dropColorK hm a x hx ≠ dropColorK hm a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColorK, hxlt, hylt] at hval <;> omega

/-- Base case (`r = 1`): every non-apex vertex `v` has a `(k - 3)`-colorable neighborhood. -/
theorem antiRank_of_non_apex {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (v : Fin n) (hnonapex : ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x) :
    (G.induce {z : Fin n | G.Adj v z}).Colorable (k - 3) := by
  by_cases hedge : ∃ a b : Fin n, a ≠ v ∧ ¬ G.Adj v a ∧ b ≠ v ∧ ¬ G.Adj v b ∧ G.Adj a b
  · obtain ⟨a, b, hav, hnva, hbv, hnvb, hab⟩ := hedge
    obtain ⟨c⟩ := hdbl hab
    have hv_in : v ∈ ({a, b} : Set (Fin n))ᶜ := by simp [hav.symm, hbv.symm]
    have hz_in : ∀ (z : Fin n), G.Adj v z → z ∈ ({a, b} : Set (Fin n))ᶜ := by
      intro z hvz hza
      rcases hza with rfl | rfl
      · exact hnva hvz
      · exact hnvb hvz
    have hm : 1 ≤ k - 2 := by omega
    have hcol : (G.induce {z : Fin n | G.Adj v z}).Colorable ((k - 2) - 1) :=
      ⟨Coloring.mk
        (fun z => dropColorK hm (c ⟨v, hv_in⟩) (c ⟨z.1, hz_in z.1 z.2⟩)
          (fun he => c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨v, hv_in⟩ ⟨z.1, hz_in z.1 z.2⟩ from z.2) he.symm))
        (fun {p q} hpq => dropColorK_ne hm _ _
          (c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨p.1, hz_in p.1 p.2⟩ ⟨q.1, hz_in q.1 q.2⟩ from hpq)))⟩
    have heq : (k - 2) - 1 = k - 3 := by omega
    rwa [heq] at hcol
  · push Not at hedge
    obtain ⟨x, hxv, hnvx⟩ := hnonapex
    obtain ⟨w, hxw⟩ := hnoiso x
    have hvw : G.Adj v w := by
      by_contra hnvw
      have hwv : w ≠ v := fun h => hnvx (h ▸ hxw.symm)
      exact hedge x w hxv hnvx hwv hnvw hxw
    obtain ⟨c⟩ := hdbl hxw
    have hv_in : v ∈ ({x, w} : Set (Fin n))ᶜ := by simp [hxv.symm, hvw.ne]
    have hz_in : ∀ (z : Fin n), G.Adj v z → z ≠ w → z ∈ ({x, w} : Set (Fin n))ᶜ := by
      intro z hvz hzw hzx
      rcases hzx with rfl | rfl
      · exact hnvx hvz
      · exact hzw rfl
    exfalso
    apply hnot
    have hm : 1 ≤ k - 2 := by omega
    let dropV : ∀ (z : Fin n), G.Adj v z → z ≠ w → Fin ((k - 2) - 1) := fun z hvz hzw =>
      dropColorK hm (c ⟨v, hv_in⟩) (c ⟨z, hz_in z hvz hzw⟩)
        (fun he => c.valid (show (G.induce ({x, w} : Set (Fin n))ᶜ).Adj ⟨v, hv_in⟩ ⟨z, hz_in z hvz hzw⟩ from hvz) he.symm)
    let d : Fin n → Fin (k - 1) := fun z =>
      if hzw : z = w then ⟨k - 3, by omega⟩
      else if hvz : G.Adj v z then ⟨(dropV z hvz hzw).val, by omega⟩
      else ⟨k - 2, by omega⟩
    refine ⟨Coloring.mk d ?_⟩
    intro p q hpq
    by_cases hpw : p = w
    · by_cases hqw : q = w
      · exact absurd (hpw.trans hqw.symm) hpq.ne
      · by_cases hvq : G.Adj v q
        · dsimp only [d]; rw [dif_pos hpw, dif_neg hqw, dif_pos hvq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have hlt := (dropV q hvq hqw).isLt; omega
        · dsimp only [d]; rw [dif_pos hpw, dif_neg hqw, dif_neg hvq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
    · by_cases hqw : q = w
      · by_cases hvp : G.Adj v p
        · dsimp only [d]; rw [dif_neg hpw, dif_pos hvp, dif_pos hqw]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have hlt := (dropV p hvp hpw).isLt; omega
        · dsimp only [d]; rw [dif_neg hpw, dif_neg hvp, dif_pos hqw]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
      · by_cases hvp : G.Adj v p
        · by_cases hvq : G.Adj v q
          · dsimp only [d]; rw [dif_neg hpw, dif_pos hvp, dif_neg hqw, dif_pos hvq]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            exact dropColorK_ne hm _ _
              (c.valid (show (G.induce ({x, w} : Set (Fin n))ᶜ).Adj ⟨p, hz_in p hvp hpw⟩ ⟨q, hz_in q hvq hqw⟩ from hpq))
              (Fin.ext hv)
          · dsimp only [d]; rw [dif_neg hpw, dif_pos hvp, dif_neg hqw, dif_neg hvq]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have hlt := (dropV p hvp hpw).isLt; omega
        · by_cases hvq : G.Adj v q
          · dsimp only [d]; rw [dif_neg hpw, dif_neg hvp, dif_neg hqw, dif_pos hvq]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have hlt := (dropV q hvq hqw).isLt; omega
          · by_cases hpv : p = v
            · subst hpv; exact absurd hpq hvq
            · by_cases hqv : q = v
              · subst hqv; exact absurd hpq.symm hvp
              · exact absurd hpq (hedge p q hpv hvp hqv hvq)

/-- Helper: if a graph `H` is `m`-colorable and `K` is an `r`-clique in `H`, then the common
neighborhood of `K` in `H` is `(m - r)`-colorable! -/
theorem colorable_common_nbr_in_colorable {n m : ℕ} (G : SimpleGraph (Fin n))
    {S : Set (Fin n)} (hcol : (G.induce S).Colorable m)
    (K : Finset (Fin n)) (hKS : ∀ w ∈ K, w ∈ S) (hKcl : G.IsClique (K : Set (Fin n))) :
    (G.induce {z : Fin n | z ∈ S ∧ ∀ w ∈ K, G.Adj z w}).Colorable (m - K.card) := by
  obtain ⟨c⟩ := hcol
  -- Colors used on `K` form a Finset `used ⊆ Finset.univ` of cardinality `K.card`.
  let f : K → Fin m := fun w => c ⟨w.1, hKS w.1 w.2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hadj : G.Adj a.1 b.1 := hKcl a.2 b.2 hne'
    exact c.valid (show (G.induce S).Adj ⟨a.1, hKS a.1 a.2⟩ ⟨b.1, hKS b.1 b.2⟩ from hadj) hab
  let used : Finset (Fin m) := Finset.univ.image f
  have hused_card : used.card = K.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  let avail : Finset (Fin m) := Finset.univ \ used
  have havail_card : avail.card = m - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin, hused_card]
  let e : avail ≃ Fin (m - K.card) := Finset.equivFinOfCardEq havail_card
  have hmem_avail : ∀ (z : Fin n), (hzS : z ∈ S) → (∀ w ∈ K, G.Adj z w) → c ⟨z, hzS⟩ ∈ avail := by
    intro z hzS hzK
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact c.valid (show (G.induce S).Adj ⟨z, hzS⟩ ⟨w.1, hKS w.1 w.2⟩ from hzK w.1 w.2) hw.symm
  refine ⟨Coloring.mk (fun z => e ⟨c ⟨z.1, z.2.1⟩, hmem_avail z.1 z.2.1 z.2.2⟩) ?_⟩
  intro a b hab he
  have hsub := e.injective he
  have hceq : c ⟨a.1, a.2.1⟩ = c ⟨b.1, b.2.1⟩ := congrArg Subtype.val hsub
  exact c.valid (show (G.induce S).Adj ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ from hab) hceq

/-- **Main Theorem (`common_nbr_of_clique_colorable`)**:
For ALL `k ≥ 4`, ALL `n ∈ ℕ`, and ANY nonempty clique `K` of size `r ≥ 1` in a non-apex
`k`-chromatic double-critical graph `G` with no isolated vertices, the common neighborhood
`⋂_{w ∈ K} N(w)` is **`(k - 2 - K.card)`-colorable**! -/
theorem common_nbr_of_clique_colorable {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (hnoapex : ∀ v : Fin n, ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x)
    (K : Finset (Fin n)) (hKnon : K.Nonempty) (hKcl : G.IsClique (K : Set (Fin n))) :
    (G.induce {z : Fin n | ∀ w ∈ K, G.Adj z w}).Colorable (k - 2 - K.card) := by
  obtain ⟨u, huK⟩ := hKnon
  have hanti := antiRank_of_non_apex hk G hnot hdbl hnoiso u (hnoapex u)
  let K' : Finset (Fin n) := K.erase u
  have hK'S : ∀ w ∈ K', w ∈ {z : Fin n | G.Adj u z} := by
    intro w hw
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwK : w ∈ K := (Finset.mem_erase.mp hw).2
    exact hKcl huK hwK hwu.symm
  have hK'cl : G.IsClique (K' : Set (Fin n)) :=
    hKcl.subset (Finset.coe_subset.mpr (Finset.erase_subset u K))
  have hcol := colorable_common_nbr_in_colorable G hanti K' hK'S hK'cl
  have hcard : k - 3 - K'.card = k - 2 - K.card := by
    have h1 : K'.card = K.card - 1 := Finset.card_erase_of_mem huK
    have h2 : 1 ≤ K.card := Finset.card_pos.mpr ⟨u, huK⟩
    omega
  rw [hcard] at hcol
  obtain ⟨c⟩ := hcol
  refine ⟨Coloring.mk (fun z => c ⟨z.1, (z.2 u huK).symm, fun w hw => z.2 w (Finset.mem_of_mem_erase hw)⟩) ?_⟩
  intro a b hab
  exact c.valid (show (G.induce {z : Fin n | z ∈ {z : Fin n | G.Adj u z} ∧ ∀ w ∈ K', G.Adj z w}).Adj
    ⟨a.1, (a.2 u huK).symm, fun w hw => a.2 w (Finset.mem_of_mem_erase hw)⟩
    ⟨b.1, (b.2 u huK).symm, fun w hw => b.2 w (Finset.mem_of_mem_erase hw)⟩ from hab)

/-- **Corollary 1 (`edge_common_nbr_colorable`)**: For any edge `uv`, `G[N(u) ∩ N(v)]` is `(k - 4)`-colorable! -/
theorem edge_common_nbr_colorable {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (hnoapex : ∀ v : Fin n, ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x)
    {u v : Fin n} (huv : G.Adj u v) :
    (G.induce {z : Fin n | G.Adj z u ∧ G.Adj z v}).Colorable (k - 4) := by
  let K : Finset (Fin n) := {u, v}
  have hKcl : G.IsClique (K : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, K] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab
  have hcol := common_nbr_of_clique_colorable hk G hnot hdbl hnoiso hnoapex K ⟨u, by simp [K]⟩ hKcl
  have hcard : k - 2 - K.card = k - 4 := by
    have : K.card = 2 := Finset.card_pair huv.ne
    omega
  rw [hcard] at hcol
  obtain ⟨c⟩ := hcol
  refine ⟨Coloring.mk (fun z => c ⟨z.1, fun w hw => by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact z.2.1
    · exact z.2.2⟩) ?_⟩
  intro a b hab
  exact c.valid (show (G.induce {z : Fin n | ∀ w ∈ K, G.Adj z w}).Adj ⟨a.1, _⟩ ⟨b.1, _⟩ from hab)

/-- **Corollary 2 (`km3_clique_common_nbr_independent`)**:
For ANY `(k - 3)`-clique `K` (e.g. a triangle at `k = 6`, or any `(k - 3)`-face of a `K_{k-2}`
in OMA `H1`!), its common neighborhood `⋂_{w ∈ K} N(w)` is an **INDEPENDENT SET**! -/
theorem km3_clique_common_nbr_independent {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (hnoapex : ∀ v : Fin n, ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x)
    (K : Finset (Fin n)) (hKcard : K.card = k - 3) (hKcl : G.IsClique (K : Set (Fin n)))
    {x y : Fin n} (hx : ∀ w ∈ K, G.Adj x w) (hy : ∀ w ∈ K, G.Adj y w) :
    ¬ G.Adj x y := by
  have hKnon : K.Nonempty := Finset.card_pos.mp (by omega)
  have hcol := common_nbr_of_clique_colorable hk G hnot hdbl hnoiso hnoapex K hKnon hKcl
  have h1 : k - 2 - K.card = 1 := by omega
  rw [h1] at hcol
  obtain ⟨c⟩ := hcol
  intro hxy
  exact c.valid (show (G.induce {z : Fin n | ∀ w ∈ K, G.Adj z w}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    (Subsingleton.elim _ _)

end Erdos628CliqueCommonNbr
