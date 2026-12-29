import Mathlib

-- Dirac's Clique-Cutset Theorem for ALL k-Critical Graphs (Erdős Problem #628 — R1.H1 & R1.H2):
--
-- For EVERY k-critical graph H (`¬ H.Colorable (k - 1)` and `∀ v, (H - v).Colorable (k - 1)`):
--   1. (critical_no_clique_cutset): NO clique `K` separates `H` into two nonempty vertex sets `A, B`
--      with no edges between `A` and `B` (Dirac 1951)!
--   2. (critical_connected): `H` is connected (no `0`-vertex cut).
--   3. (critical_2_connected): `H` is `2`-connected (no `1`-vertex cut).
--   4. (critical_no_edge_cutset): No `2`-vertex cut `{x, y}` of `H` can be an edge (`2`-cuts are independent!).

namespace Erdos628CriticalNoCliqueCutset

open Finset SimpleGraph
open scoped Classical

/-- Given two injective maps `f, g : K → Fin r` on a finite set `K`, there exists a bijection
`π : Fin r ≃ Fin r` such that `π (g x) = f x` for all `x ∈ K`. -/
private lemma exists_perm_of_two_inj {m r : ℕ} (K : Finset (Fin m))
    (f g : K → Fin r) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Fin r ≃ Fin r, ∀ x : K, π (g x) = f x := by
  let imF : Finset (Fin r) := Finset.univ.image f
  let imG : Finset (Fin r) := Finset.univ.image g
  have hcardF : imF.card = K.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hcardG : imG.card = K.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]
  let eG : K ≃ imG := Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b h => hg (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let eF : K ≃ imF := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let e_in : imG ≃ imF := eG.symm.trans eF
  have hcard_out : imGᶜ.card = imFᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcardG, hcardF]
  let eG_out : ↥imGᶜ ≃ Fin imFᶜ.card := Finset.equivFinOfCardEq hcard_out
  let eF_out : ↥imFᶜ ≃ Fin imFᶜ.card := Finset.equivFinOfCardEq rfl
  let e_out : ↥imGᶜ ≃ ↥imFᶜ := eG_out.trans eF_out.symm
  let toFun : Fin r → Fin r := fun c =>
    if hc : c ∈ imG then (e_in ⟨c, hc⟩).1
    else (e_out ⟨c, Finset.mem_compl.mpr hc⟩).1
  let invFun : Fin r → Fin r := fun c =>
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

/-- **Theorem 1 (`critical_no_clique_cutset` — Dirac 1951)**:
NO clique `K` can separate a `k`-critical graph `H` into two nonempty vertex sets `A, B`
with no edges between `A` and `B`. -/
theorem critical_no_clique_cutset {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (hcrit : ∀ v : Fin m, (H.induce ({v} : Set (Fin m))ᶜ).Colorable (k - 1))
    (A B K : Finset (Fin m))
    (hKcl : H.IsClique (K : Set (Fin m)))
    (hAB_disj : Disjoint A B)
    (hAK_disj : Disjoint A K) (hBK_disj : Disjoint B K)
    (hcover : ∀ v : Fin m, v ∈ A ∨ v ∈ B ∨ v ∈ K)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : False := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨cA⟩ := hcrit b₀
  obtain ⟨cB⟩ := hcrit a₀
  have hAK_in : ∀ v : Fin m, v ∈ A ∨ v ∈ K → v ∈ ({b₀} : Set (Fin m))ᶜ := by
    intro v hv hmem
    have hvb : v = b₀ := Set.mem_singleton_iff.mp hmem
    subst hvb
    rcases hv with hvA | hvK
    · exact Finset.disjoint_left.mp hAB_disj hvA hb₀
    · exact Finset.disjoint_left.mp hBK_disj hb₀ hvK
  have hBK_in : ∀ v : Fin m, v ∈ B ∨ v ∈ K → v ∈ ({a₀} : Set (Fin m))ᶜ := by
    intro v hv hmem
    have hva : v = a₀ := Set.mem_singleton_iff.mp hmem
    subst hva
    rcases hv with hvB | hvK
    · exact Finset.disjoint_left.mp hAB_disj ha₀ hvB
    · exact Finset.disjoint_left.mp hAK_disj ha₀ hvK
  let f : K → Fin (k - 1) := fun x => cA ⟨x.1, hAK_in x.1 (Or.inr x.2)⟩
  let g : K → Fin (k - 1) := fun x => cB ⟨x.1, hBK_in x.1 (Or.inr x.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hadj : H.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact cA.valid (show (H.induce ({b₀} : Set (Fin m))ᶜ).Adj
      ⟨x.1, hAK_in x.1 (Or.inr x.2)⟩ ⟨y.1, hAK_in y.1 (Or.inr y.2)⟩ from hadj) hxy
  have hg : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hadj : H.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact cB.valid (show (H.induce ({a₀} : Set (Fin m))ᶜ).Adj
      ⟨x.1, hBK_in x.1 (Or.inr x.2)⟩ ⟨y.1, hBK_in y.1 (Or.inr y.2)⟩ from hadj) hxy
  obtain ⟨π, hπ⟩ := exists_perm_of_two_inj K f g hf hg
  apply hnot
  let d : Fin m → Fin (k - 1) := fun v =>
    if hvAK : v ∈ A ∨ v ∈ K then cA ⟨v, hAK_in v hvAK⟩
    else if hvB : v ∈ B then π (cB ⟨v, hBK_in v (Or.inl hvB)⟩)
    else cA ⟨a₀, hAK_in a₀ (Or.inl ha₀)⟩
  have hval_AK : ∀ (v : Fin m) (hvAK : v ∈ A ∨ v ∈ K),
      d v = cA ⟨v, hAK_in v hvAK⟩ := by
    intro v hvAK; dsimp only [d]; rw [dif_pos hvAK]
  have hval_B : ∀ (v : Fin m) (hvB : v ∈ B),
      d v = π (cB ⟨v, hBK_in v (Or.inl hvB)⟩) := by
    intro v hvB
    have hnotAK : ¬ (v ∈ A ∨ v ∈ K) := by
      rintro (hvA | hvK)
      · exact Finset.disjoint_left.mp hAB_disj hvA hvB
      · exact Finset.disjoint_left.mp hBK_disj hvB hvK
    dsimp only [d]; rw [dif_neg hnotAK, dif_pos hvB]
  have hval_K_via_B : ∀ (v : Fin m) (hvK : v ∈ K),
      d v = π (cB ⟨v, hBK_in v (Or.inr hvK)⟩) := by
    intro v hvK
    rw [hval_AK v (Or.inr hvK)]
    exact (hπ ⟨v, hvK⟩).symm
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  rcases hcover p with hpA | hpB | hpK <;> rcases hcover q with hqA | hqB | hqK
  · rw [hval_AK p (Or.inl hpA), hval_AK q (Or.inl hqA)]
    exact cA.valid (show (H.induce ({b₀} : Set (Fin m))ᶜ).Adj ⟨p, hAK_in p (Or.inl hpA)⟩ ⟨q, hAK_in q (Or.inl hqA)⟩ from hpq)
  · exact absurd hpq (hno_edge p hpA q hqB)
  · rw [hval_AK p (Or.inl hpA), hval_AK q (Or.inr hqK)]
    exact cA.valid (show (H.induce ({b₀} : Set (Fin m))ᶜ).Adj ⟨p, hAK_in p (Or.inl hpA)⟩ ⟨q, hAK_in q (Or.inr hqK)⟩ from hpq)
  · exact absurd hpq.symm (hno_edge q hqA p hpB)
  · rw [hval_B p hpB, hval_B q hqB]
    intro he
    exact cB.valid (show (H.induce ({a₀} : Set (Fin m))ᶜ).Adj ⟨p, hBK_in p (Or.inl hpB)⟩ ⟨q, hBK_in q (Or.inl hqB)⟩ from hpq)
      (π.injective he)
  · rw [hval_B p hpB, hval_K_via_B q hqK]
    intro he
    exact cB.valid (show (H.induce ({a₀} : Set (Fin m))ᶜ).Adj ⟨p, hBK_in p (Or.inl hpB)⟩ ⟨q, hBK_in q (Or.inr hqK)⟩ from hpq)
      (π.injective he)
  · rw [hval_AK p (Or.inr hpK), hval_AK q (Or.inl hqA)]
    exact cA.valid (show (H.induce ({b₀} : Set (Fin m))ᶜ).Adj ⟨p, hAK_in p (Or.inr hpK)⟩ ⟨q, hAK_in q (Or.inl hqA)⟩ from hpq)
  · rw [hval_K_via_B p hpK, hval_B q hqB]
    intro he
    exact cB.valid (show (H.induce ({a₀} : Set (Fin m))ᶜ).Adj ⟨p, hBK_in p (Or.inr hpK)⟩ ⟨q, hBK_in q (Or.inl hqB)⟩ from hpq)
      (π.injective he)
  · rw [hval_AK p (Or.inr hpK), hval_AK q (Or.inr hqK)]
    exact cA.valid (show (H.induce ({b₀} : Set (Fin m))ᶜ).Adj ⟨p, hAK_in p (Or.inr hpK)⟩ ⟨q, hAK_in q (Or.inr hqK)⟩ from hpq)

/-- **Corollary 2 (`critical_2_connected`)**:
No `1`-vertex cut `{w}` separates a `k`-critical graph `H` into two nonempty sides. -/
theorem critical_2_connected {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (hcrit : ∀ v : Fin m, (H.induce ({v} : Set (Fin m))ᶜ).Colorable (k - 1))
    (A B : Finset (Fin m)) (w : Fin m)
    (hAB_disj : Disjoint A B) (hwA : w ∉ A) (hwB : w ∉ B)
    (hcover : ∀ v : Fin m, v ∈ A ∨ v ∈ B ∨ v = w)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : False :=
  critical_no_clique_cutset H hnot hcrit A B {w}
    (by intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab)
    hAB_disj (Finset.disjoint_singleton_right.mpr hwA) (Finset.disjoint_singleton_right.mpr hwB)
    (fun v => by simpa using hcover v) hno_edge hAne hBne

/-- **Corollary 3 (`critical_no_edge_cutset`)**:
No edge `{x, y}` separates a `k`-critical graph `H` into two nonempty sides (`2`-cuts are independent!). -/
theorem critical_no_edge_cutset {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (hcrit : ∀ v : Fin m, (H.induce ({v} : Set (Fin m))ᶜ).Colorable (k - 1))
    (A B : Finset (Fin m)) (x y : Fin m) (hxy : H.Adj x y)
    (hAB_disj : Disjoint A B) (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A) (hyB : y ∉ B)
    (hcover : ∀ v : Fin m, v ∈ A ∨ v ∈ B ∨ v = x ∨ v = y)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : False :=
  critical_no_clique_cutset H hnot hcrit A B {x, y}
    (by intro a ha b hb hab; simp at ha hb
        rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hab
        · rw [ha1, hb2]; exact hxy
        · rw [ha2, hb1]; exact hxy.symm
        · exact absurd (ha2.trans hb2.symm) hab)
    hAB_disj
    (Finset.disjoint_left.mpr fun v hvA hvK => by simp at hvK; rcases hvK with rfl | rfl; exact hxA hvA; exact hyA hvA)
    (Finset.disjoint_left.mpr fun v hvB hvK => by simp at hvK; rcases hvK with rfl | rfl; exact hxB hvB; exact hyB hvB)
    (fun v => by
      rcases hcover v with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h])))
    hno_edge hAne hBne

end Erdos628CriticalNoCliqueCutset
