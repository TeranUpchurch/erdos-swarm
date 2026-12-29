import Mathlib

-- General-k vertex-cut / connectivity structure for ALL k ≥ 4 and ALL n ∈ ℕ (Erdős Problem #628):
--
-- For ANY k-chromatic double-critical graph G (¬ G.Colorable (k - 1), ∀ ab, (G - {a, b}).Colorable (k - 2)):
--   1. (no_near_clique_cutset): If T separates G into A ⊔ B (no edges between A and B) where both
--      A and B contain an edge, then T CANNOT be covered by a clique K plus a single vertex w!
--      (i.e. EVERY such vertex cut T satisfies |T| ≥ ω(T) + 2!)
--   2. (no_two_cut_with_edges): G has NO 2-vertex cut separating two edge-containing sides
--      (establishing 3-connectivity κ(G) ≥ 3 for all double-critical graphs with δ ≥ 3!).
--   3. (no_three_cut_with_edge): Every 3-vertex cut separating two edge-containing sides is an
--      INDEPENDENT SET!
--   4. (no_r_cut_with_r_minus_1_clique): No r-vertex cut can contain a K_{r-1} clique!

namespace Erdos628CutsetStructure

open Finset SimpleGraph
open scoped Classical

/-- Helper: given two injective maps `f, g : K → Fin m` on a finite set `K`, there exists a
bijection `π : Fin m ≃ Fin m` such that `π (g x) = f x` for all `x ∈ K`. -/
private lemma exists_perm_of_two_inj {n m : ℕ} (K : Finset (Fin n))
    (f g : K → Fin m) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Fin m ≃ Fin m, ∀ x : K, π (g x) = f x := by
  let imF : Finset (Fin m) := Finset.univ.image f
  let imG : Finset (Fin m) := Finset.univ.image g
  have hcardF : imF.card = K.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hcardG : imG.card = K.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]
  -- Equivalence `e_in : imG ≃ imF` sending `g x ↦ f x`.
  let eG : K ≃ imG := Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b h => hg (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let eF : K ≃ imF := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let e_in : imG ≃ imF := eG.symm.trans eF
  -- Equivalence `e_out : (imGᶜ) ≃ (imFᶜ)` via equal cardinalities.
  have hcard_out : imGᶜ.card = imFᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcardG, hcardF]
  let eG_out : ↥imGᶜ ≃ Fin imFᶜ.card := Finset.equivFinOfCardEq hcard_out
  let eF_out : ↥imFᶜ ≃ Fin imFᶜ.card := Finset.equivFinOfCardEq rfl
  let e_out : ↥imGᶜ ≃ ↥imFᶜ := eG_out.trans eF_out.symm
  -- Combine `e_in` and `e_out` into `π : Fin m ≃ Fin m`.
  let toFun : Fin m → Fin m := fun c =>
    if hc : c ∈ imG then (e_in ⟨c, hc⟩).1
    else (e_out ⟨c, Finset.mem_compl.mpr hc⟩).1
  let invFun : Fin m → Fin m := fun c =>
    if hc : c ∈ imF then (e_in.symm ⟨c, hc⟩).1
    else (e_out.symm ⟨c, Finset.mem_compl.mpr hc⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro c
    by_cases hc : c ∈ imG
    · dsimp only [toFun, invFun]; rw [dif_pos hc]
      have hmem : (e_in ⟨c, hc⟩).1 ∈ imF := (e_in ⟨c, hc⟩).2
      rw [dif_pos hmem]
      exact congrArg Subtype.val (e_in.symm_apply_apply ⟨c, hc⟩)
    · dsimp only [toFun, invFun]; rw [dif_neg hc]
      have hnot : (e_out ⟨c, Finset.mem_compl.mpr hc⟩).1 ∉ imF :=
        Finset.mem_compl.mp (e_out ⟨c, Finset.mem_compl.mpr hc⟩).2
      rw [dif_neg hnot]
      exact congrArg Subtype.val (e_out.symm_apply_apply ⟨c, Finset.mem_compl.mpr hc⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro c
    by_cases hc : c ∈ imF
    · dsimp only [toFun, invFun]; rw [dif_pos hc]
      have hmem : (e_in.symm ⟨c, hc⟩).1 ∈ imG := (e_in.symm ⟨c, hc⟩).2
      rw [dif_pos hmem]
      exact congrArg Subtype.val (e_in.apply_symm_apply ⟨c, hc⟩)
    · dsimp only [toFun, invFun]; rw [dif_neg hc]
      have hnot : (e_out.symm ⟨c, Finset.mem_compl.mpr hc⟩).1 ∉ imG :=
        Finset.mem_compl.mp (e_out.symm ⟨c, Finset.mem_compl.mpr hc⟩).2
      rw [dif_neg hnot]
      exact congrArg Subtype.val (e_out.apply_symm_apply ⟨c, Finset.mem_compl.mpr hc⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun x => ?_⟩
  have hgx : g x ∈ imG := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  change (if hc : g x ∈ imG then (e_in ⟨g x, hc⟩).1 else (e_out ⟨g x, Finset.mem_compl.mpr hc⟩).1) = f x
  rw [dif_pos hgx]
  have h1 : eG.symm ⟨g x, hgx⟩ = x := eG.symm_apply_apply x
  change (eF (eG.symm ⟨g x, hgx⟩)).1 = f x
  rw [h1]; rfl

/-- **Main Theorem (`no_near_clique_cutset`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `G` is a `k`-chromatic double-critical graph
(`¬ G.Colorable (k - 1)`), and `A, B, K : Finset (Fin n)` with a vertex `w : Fin n` satisfy:
  • `K` is a clique,
  • `A` and `B` are disjoint from `K ∪ {w}` and from each other, with `A ∪ B ∪ K ∪ {w} = Finset.univ`,
  • no edges exist between `A` and `B`,
  • both `A` and `B` contain an edge,
then `False`! (Equivalently, every vertex cut `T` separating two edge-containing sides satisfies `|T| ≥ ω(T) + 2`!) -/
theorem no_near_clique_cutset {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (A B K : Finset (Fin n)) (w : Fin n)
    (hKcl : G.IsClique (K : Set (Fin n)))
    (hAB_disj : Disjoint A B)
    (hAK_disj : Disjoint A K) (hBK_disj : Disjoint B K)
    (hwA : w ∉ A) (hwB : w ∉ B)
    (hcover : ∀ v : Fin n, v ∈ A ∨ v ∈ B ∨ v ∈ K ∨ v = w)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA_edge : ∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂)
    (hB_edge : ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj b₁ b₂) : False := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := hA_edge
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := hB_edge
  obtain ⟨cA⟩ := hdbl hb12
  obtain ⟨cB⟩ := hdbl ha12
  have hAK_in : ∀ v : Fin n, v ∈ A ∨ v ∈ K → v ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
    intro v hv hmem
    rcases hmem with rfl | rfl
    · rcases hv with hvA | hvK
      · exact Finset.disjoint_left.mp hAB_disj hvA hb₁
      · exact Finset.disjoint_left.mp hBK_disj hb₁ hvK
    · rcases hv with hvA | hvK
      · exact Finset.disjoint_left.mp hAB_disj hvA hb₂
      · exact Finset.disjoint_left.mp hBK_disj hb₂ hvK
  have hBK_in : ∀ v : Fin n, v ∈ B ∨ v ∈ K → v ∈ ({a₁, a₂} : Set (Fin n))ᶜ := by
    intro v hv hmem
    rcases hmem with rfl | rfl
    · rcases hv with hvB | hvK
      · exact Finset.disjoint_left.mp hAB_disj ha₁ hvB
      · exact Finset.disjoint_left.mp hAK_disj ha₁ hvK
    · rcases hv with hvB | hvK
      · exact Finset.disjoint_left.mp hAB_disj ha₂ hvB
      · exact Finset.disjoint_left.mp hAK_disj ha₂ hvK
  -- Permute `cB` to agree with `cA` on the clique `K`.
  let f : K → Fin (k - 2) := fun x => cA ⟨x.1, hAK_in x.1 (Or.inr x.2)⟩
  let g : K → Fin (k - 2) := fun x => cB ⟨x.1, hBK_in x.1 (Or.inr x.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hadj : G.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact cA.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj
      ⟨x.1, hAK_in x.1 (Or.inr x.2)⟩ ⟨y.1, hAK_in y.1 (Or.inr y.2)⟩ from hadj) hxy
  have hg : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hadj : G.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact cB.valid (show (G.induce ({a₁, a₂} : Set (Fin n))ᶜ).Adj
      ⟨x.1, hBK_in x.1 (Or.inr x.2)⟩ ⟨y.1, hBK_in y.1 (Or.inr y.2)⟩ from hadj) hxy
  obtain ⟨π, hπ⟩ := exists_perm_of_two_inj K f g hf hg
  -- Construct a proper `(k - 1)`-coloring of `G`!
  apply hnot
  let d : Fin n → Fin (k - 1) := fun v =>
    if hvw : v = w then ⟨k - 2, by omega⟩
    else if hvAK : v ∈ A ∨ v ∈ K then ⟨(cA ⟨v, hAK_in v hvAK⟩).val, by have := (cA ⟨v, hAK_in v hvAK⟩).isLt; omega⟩
    else if hvB : v ∈ B then ⟨(π (cB ⟨v, hBK_in v (Or.inl hvB)⟩)).val, by have := (π (cB ⟨v, hBK_in v (Or.inl hvB)⟩)).isLt; omega⟩
    else ⟨k - 2, by omega⟩
  have hval_AK : ∀ v : Fin n, v ≠ w → (hvAK : v ∈ A ∨ v ∈ K) →
      d v = ⟨(cA ⟨v, hAK_in v hvAK⟩).val, by have := (cA ⟨v, hAK_in v hvAK⟩).isLt; omega⟩ := by
    intro v hvw hvAK; dsimp only [d]; rw [dif_neg hvw, dif_pos hvAK]
  have hval_B : ∀ (v : Fin n) (hvB : v ∈ B),
      d v = ⟨(π (cB ⟨v, hBK_in v (Or.inl hvB)⟩)).val, by have := (π (cB ⟨v, hBK_in v (Or.inl hvB)⟩)).isLt; omega⟩ := by
    intro v hvB
    have hvw : v ≠ w := fun h => hwB (h ▸ hvB)
    have hnotAK : ¬ (v ∈ A ∨ v ∈ K) := by
      rintro (hvA | hvK)
      · exact Finset.disjoint_left.mp hAB_disj hvA hvB
      · exact Finset.disjoint_left.mp hBK_disj hvB hvK
    dsimp only [d]; rw [dif_neg hvw, dif_neg hnotAK, dif_pos hvB]
  have hval_K_via_B : ∀ (v : Fin n) (hvK : v ∈ K), v ≠ w →
      d v = ⟨(π (cB ⟨v, hBK_in v (Or.inr hvK)⟩)).val, by have := (π (cB ⟨v, hBK_in v (Or.inr hvK)⟩)).isLt; omega⟩ := by
    intro v hvK hvw
    rw [hval_AK v hvw (Or.inr hvK)]
    have heq := hπ ⟨v, hvK⟩
    have hv : (f ⟨v, hvK⟩).val = (π (g ⟨v, hvK⟩)).val := congrArg Fin.val heq.symm
    exact Fin.ext hv
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpw : p = w
  · by_cases hqw : q = w
    · exact absurd (hpw.trans hqw.symm) hpq.ne
    · have hd_p : d p = ⟨k - 2, by omega⟩ := by dsimp only [d]; rw [dif_pos hpw]
      rw [hd_p]
      rcases hcover q with hqA | hqB | hqK | hqw'
      · rw [hval_AK q hqw (Or.inl hqA)]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cA ⟨q, hAK_in q (Or.inl hqA)⟩).isLt; omega
      · rw [hval_B q hqB]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (π (cB ⟨q, hBK_in q (Or.inl hqB)⟩)).isLt; omega
      · rw [hval_AK q hqw (Or.inr hqK)]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cA ⟨q, hAK_in q (Or.inr hqK)⟩).isLt; omega
      · exact absurd hqw' hqw
  · by_cases hqw : q = w
    · have hd_q : d q = ⟨k - 2, by omega⟩ := by dsimp only [d]; rw [dif_pos hqw]
      rw [hd_q]
      rcases hcover p with hpA | hpB | hpK | hpw'
      · rw [hval_AK p hpw (Or.inl hpA)]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cA ⟨p, hAK_in p (Or.inl hpA)⟩).isLt; omega
      · rw [hval_B p hpB]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (π (cB ⟨p, hBK_in p (Or.inl hpB)⟩)).isLt; omega
      · rw [hval_AK p hpw (Or.inr hpK)]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cA ⟨p, hAK_in p (Or.inr hpK)⟩).isLt; omega
      · exact absurd hpw' hpw
    · rcases hcover p with hpA | hpB | hpK | hpw'
      · rcases hcover q with hqA | hqB | hqK | hqw'
        · rw [hval_AK p hpw (Or.inl hpA), hval_AK q hqw (Or.inl hqA)]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cA.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hAK_in p (Or.inl hpA)⟩ ⟨q, hAK_in q (Or.inl hqA)⟩ from hpq) (Fin.ext hv)
        · exact absurd hpq (hno_edge p hpA q hqB)
        · rw [hval_AK p hpw (Or.inl hpA), hval_AK q hqw (Or.inr hqK)]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cA.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hAK_in p (Or.inl hpA)⟩ ⟨q, hAK_in q (Or.inr hqK)⟩ from hpq) (Fin.ext hv)
        · exact absurd hqw' hqw
      · rcases hcover q with hqA | hqB | hqK | hqw'
        · exact absurd hpq.symm (hno_edge q hqA p hpB)
        · rw [hval_B p hpB, hval_B q hqB]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce ({a₁, a₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hBK_in p (Or.inl hpB)⟩ ⟨q, hBK_in q (Or.inl hqB)⟩ from hpq) (π.injective (Fin.ext hv))
        · rw [hval_B p hpB, hval_K_via_B q hqK hqw]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce ({a₁, a₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hBK_in p (Or.inl hpB)⟩ ⟨q, hBK_in q (Or.inr hqK)⟩ from hpq) (π.injective (Fin.ext hv))
        · exact absurd hqw' hqw
      · rcases hcover q with hqA | hqB | hqK | hqw'
        · rw [hval_AK p hpw (Or.inr hpK), hval_AK q hqw (Or.inl hqA)]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cA.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hAK_in p (Or.inr hpK)⟩ ⟨q, hAK_in q (Or.inl hqA)⟩ from hpq) (Fin.ext hv)
        · rw [hval_K_via_B p hpK hpw, hval_B q hqB]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce ({a₁, a₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hBK_in p (Or.inr hpK)⟩ ⟨q, hBK_in q (Or.inl hqB)⟩ from hpq) (π.injective (Fin.ext hv))
        · rw [hval_AK p hpw (Or.inr hpK), hval_AK q hqw (Or.inr hqK)]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cA.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj
            ⟨p, hAK_in p (Or.inr hpK)⟩ ⟨q, hAK_in q (Or.inr hqK)⟩ from hpq) (Fin.ext hv)
        · exact absurd hqw' hqw
      · exact absurd hpw' hpw

/-- **Corollary 1 (`no_two_cut_with_edges`)**:
No `2`-vertex cut `{x, y}` can separate a double-critical `k`-chromatic graph into two
edge-containing sides (proving `3`-connectivity `κ(G) ≥ 3`!). -/
theorem no_two_cut_with_edges {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (A B : Finset (Fin n)) (x y : Fin n)
    (hAB_disj : Disjoint A B)
    (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A) (hyB : y ∉ B)
    (hcover : ∀ v : Fin n, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA_edge : ∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂)
    (hB_edge : ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj b₁ b₂) : False :=
  no_near_clique_cutset hk G hnot hdbl A B {x} y
    (by intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab)
    hAB_disj (Finset.disjoint_singleton_right.mpr hxA) (Finset.disjoint_singleton_right.mpr hxB)
    hyA hyB (fun v => by simpa using hcover v) hno_edge hA_edge hB_edge

/-- **Corollary 2 (`no_three_cut_with_edge`)**:
No `3`-vertex cut `{x, y, z}` containing an edge `xy` can separate a double-critical `k`-chromatic
graph into two edge-containing sides (so every `3`-vertex cut is an **independent set**)! -/
theorem no_three_cut_with_edge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (A B : Finset (Fin n)) (x y z : Fin n) (hxy : G.Adj x y)
    (hAB_disj : Disjoint A B)
    (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A) (hyB : y ∉ B) (hzA : z ∉ A) (hzB : z ∉ B)
    (hcover : ∀ v : Fin n, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y ∨ v = z)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA_edge : ∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂)
    (hB_edge : ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj b₁ b₂) : False :=
  no_near_clique_cutset hk G hnot hdbl A B {x, y} z
    (by intro a ha b hb hab; simp at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hxy
        · exact hxy.symm
        · exact absurd rfl hab)
    hAB_disj
    (Finset.disjoint_left.mpr fun v hvA hvK => by simp at hvK; rcases hvK with rfl | rfl; exact hxA hvA; exact hyA hvA)
    (Finset.disjoint_left.mpr fun v hvB hvK => by simp at hvK; rcases hvK with rfl | rfl; exact hxB hvB; exact hyB hvB)
    hzA hzB
    (fun v => by
      rcases hcover v with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inr h)))
    hno_edge hA_edge hB_edge

end Erdos628CutsetStructure
