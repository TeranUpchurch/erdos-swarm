import Mathlib

-- General-k Stiebitz Maximal Uniquely-(k - 2)-Colorable Chain Theorem for ALL k ≥ 4 and ALL n ∈ ℕ
-- (Erdős Problem #628 — Double-Critical Graph Conjecture):
--
-- Lifts the core engine of Stiebitz's 1987 k = 5 proof (`Built`, `exists_terminal_prefix`,
-- `two_common_outside`, and `exists_two_obstructed_extensions`) from `k = 5` (`m = 3`) to
-- **ALL `k ≥ 4`** (`m = k - 2`) and **ALL `n ∈ ℕ`**!
--
-- Main Theorem (`exists_two_obstructed_extensions`):
--   In ANY `k`-chromatic (`k ≥ 4`) double-critical graph `G` with an edge, there exists a
--   uniquely `(k - 2)`-colorable induced subgraph `s`, an edge `x y` inside `s`, and **two distinct
--   common neighbors `u ≠ v` of `x` and `y` outside `s`** such that NEITHER `insert u s` NOR
--   `insert v s` is uniquely `(k - 2)`-colorable!
--
-- At `k = 5`, `u` and `v` hitting `2` colors of `s` forces them to hit ALL `3` colors (`u, v ∈ S`),
-- yielding `K_4`. At `k ≥ 6`, `u, v` hit `≥ 2` colors of `s` and either lie in `S` (hitting all
-- `k - 2` colors) or miss `≥ 2` colors (landing in `O`).

namespace Erdos628StiebitzChainGeneralK

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
theorem common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact hcond ⟨Fin.ext hv.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnotc : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnotc]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨x, hx⟩).isLt; omega
  refine ⟨Coloring.mk dFun ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu; exact hu_prop q hpq
  by_cases hpv : p = v
  · subst hpv; exact hv_prop q hpq
  by_cases hqu : q = u
  · subst hqu; exact (hu_prop p hpq.symm).symm
  by_cases hqv : q = v
  · subst hqv; exact (hv_prop p hpq.symm).symm
  have hp : p ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hpu, hpv]
  have hq : q ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hqu, hqv]
  rw [hd_mem p hp, hd_mem q hq]
  split_ifs with hpR hqR
  · exact absurd (hpR.1.trans hqR.1.symm)
      (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)

/-- A vertex subset `s` is uniquely `m`-colorable if it is `m`-colorable and all `m`-colorings of
`G[s]` induce the same color-class equivalence relation on `s`. -/
def UniqueMCol {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (s : Finset (Fin n)) : Prop :=
  (G.induce (s : Set (Fin n))).Colorable m ∧
  ∀ (c₁ c₂ : (G.induce (s : Set (Fin n))).Coloring (Fin m)) (a b : s),
    c₁ a = c₁ b ↔ c₂ a = c₂ b

theorem uniqueMCol_of_clique {n m : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (hcl : G.IsClique (s : Set (Fin n))) (hcard : s.card ≤ m) :
    UniqueMCol G m s := by
  refine ⟨?_, ?_⟩
  · let e : s ≃ Fin s.card := Finset.equivFinOfCardEq rfl
    refine ⟨Coloring.mk (fun v => ⟨(e v).val, by have := (e v).isLt; omega⟩) ?_⟩
    intro a b hab he
    have hv := congrArg Fin.val he; dsimp at hv
    exact hab.ne (e.injective (Fin.ext hv))
  · intro c₁ c₂ a b
    constructor <;> intro he
    · by_contra hne
      have hab : a.1 ≠ b.1 := fun h => hne (by rw [Subtype.ext h])
      exact c₁.valid (show (G.induce (s : Set (Fin n))).Adj a b from hcl a.2 b.2 hab) he
    · by_contra hne
      have hab : a.1 ≠ b.1 := fun h => hne (by rw [Subtype.ext h])
      exact c₂.valid (show (G.induce (s : Set (Fin n))).Adj a b from hcl a.2 b.2 hab) he

/-- A Stiebitz chain of uniquely `m`-colorable induced subgraphs, growing one connected vertex at a time. -/
inductive BuiltK {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Finset (Fin n) → Prop
  | empty : BuiltK G m ∅
  | insert {s : Finset (Fin n)} {v : Fin n} :
      BuiltK G m s → v ∉ s → (s = ∅ ∨ ∃ u ∈ s, G.Adj v u) →
      UniqueMCol G m (insert v s) → BuiltK G m (insert v s)

theorem BuiltK.uniqueMCol {n m : ℕ} (hm : 0 ≤ m) {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (h : BuiltK G m s) : UniqueMCol G m s := by
  cases h with
  | empty => exact uniqueMCol_of_clique G ∅ (by simp) (by simp)
  | insert _ _ _ hu => exact hu

private theorem BuiltK.latest {n m : ℕ} {G : SimpleGraph (Fin n)} {s t : Finset (Fin n)}
    (h : BuiltK G m s) (hst : t ⊆ s) (ht : t.Nonempty) :
    ∃ x ∈ t, ∃ p : Finset (Fin n), BuiltK G m p ∧ p ⊆ s ∧ x ∉ p ∧ t.erase x ⊆ p := by
  induction h generalizing t with
  | empty =>
    obtain ⟨x, hx⟩ := ht
    exact (Finset.notMem_empty x (hst hx)).elim
  | @insert s v hs hv _ _ ih =>
    by_cases hvt : v ∈ t
    · refine ⟨v, hvt, s, hs, Finset.subset_insert _ _, hv, ?_⟩
      intro u hu
      exact (Finset.mem_insert.mp (hst (Finset.mem_of_mem_erase hu))).resolve_left (Finset.mem_erase.mp hu).1
    · have hsub : t ⊆ s := by
        intro u hu
        exact (Finset.mem_insert.mp (hst hu)).resolve_left (fun he => hvt (he ▸ hu))
      obtain ⟨x, hx, p, hp, hps, hxp, htpx⟩ := ih hsub ht
      exact ⟨x, hx, p, hp, hps.trans (Finset.subset_insert _ _), hxp, htpx⟩

private theorem builtK_pair {n m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n))
    {x y : Fin n} (hxy : G.Adj x y) : BuiltK G m {x, y} := by
  have h1 : BuiltK G m {y} :=
    BuiltK.insert BuiltK.empty (Finset.notMem_empty y) (Or.inl rfl)
      (uniqueMCol_of_clique G {y} (by simp) (by simp; omega))
  exact BuiltK.insert h1 (by simpa using hxy.ne) (Or.inr ⟨y, Finset.mem_singleton_self y, hxy⟩)
    (uniqueMCol_of_clique G {x, y}
      (by intro a ha b hb hab; simp at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hxy
          · exact hxy.symm
          · exact absurd rfl hab)
      (by rw [Finset.card_pair hxy.ne]; omega))

/-- **Theorem 1 (`exists_terminal_prefix`)**:
In ANY graph `G` with an edge and ANY `m ≥ 2`, there exists a maximal Stiebitz chain `s` with a
prefix `p ⊆ s` and an edge `z w' ∈ s \ p` whose in-chain common neighbors all lie in `p`. -/
theorem exists_terminal_prefix {n m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin n))
    {x y : Fin n} (hxy : G.Adj x y) :
    ∃ s p : Finset (Fin n), UniqueMCol G m s ∧ UniqueMCol G m p ∧ p ⊆ s ∧
      (∀ v : Fin n, v ∉ s → (∃ u ∈ s, G.Adj v u) → ¬ UniqueMCol G m (insert v s)) ∧
      ∃ z ∈ s, ∃ w ∈ s, G.Adj z w ∧ z ∉ p ∧ w ∉ p ∧
        ∀ u ∈ s, G.Adj u z → G.Adj u w → u ∈ p := by
  let family := (Finset.univ : Finset (Finset (Fin n))).filter (BuiltK G m)
  have hb : ({x, y} : Finset (Fin n)) ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, builtK_pair hm G hxy⟩
  obtain ⟨s, hs, hmax⟩ := family.exists_max_image Finset.card ⟨_, hb⟩
  have hsBuilt : BuiltK G m s := (Finset.mem_filter.mp hs).2
  have hcard : 2 ≤ s.card := by
    have h := hmax _ hb
    rw [Finset.card_pair hxy.ne] at h
    exact h
  have hterminal : ∀ v : Fin n, v ∉ s → (∃ u ∈ s, G.Adj v u) → ¬ UniqueMCol G m (insert v s) := by
    intro v hv hne hu
    have hB : insert v s ∈ family :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, BuiltK.insert hsBuilt hv (Or.inr hne) hu⟩
    have h := hmax _ hB
    rw [Finset.card_insert_of_notMem hv] at h
    omega
  cases hsBuilt with
  | empty => simp at hcard
  | @insert t z ht hzt hprev hu_s =>
    have hne : t ≠ ∅ := by intro ht'; simp [ht'] at hcard
    obtain ⟨w, hw, hzw⟩ := hprev.resolve_left hne
    let nbrs := t.filter (G.Adj z)
    have hN : nbrs.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hzw⟩⟩
    obtain ⟨w', hw', p, hp, hpt, hwp, hcover⟩ := ht.latest (Finset.filter_subset _ _) hN
    have hwt : w' ∈ t := (Finset.mem_filter.mp hw').1
    have hzw' : G.Adj z w' := (Finset.mem_filter.mp hw').2
    refine ⟨insert z t, p, hu_s, hp.uniqueMCol (by omega), hpt.trans (Finset.subset_insert _ _),
      hterminal, z, Finset.mem_insert_self _ _, w', Finset.mem_insert_of_mem hwt, hzw',
      fun hz => hzt (hpt hz), hwp, ?_⟩
    intro u hu huz huw
    have hut : u ∈ t := (Finset.mem_insert.mp hu).resolve_left huz.ne
    exact hcover (Finset.mem_erase.mpr ⟨huw.ne, Finset.mem_filter.mpr ⟨hut, huz.symm⟩⟩)

/-- **Main Theorem 2 (`exists_two_obstructed_extensions`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph `G` with an edge,
there exists a uniquely `(k - 2)`-colorable induced subgraph `s`, an edge `x y` inside `s`, and
**two distinct common neighbors `u ≠ v` of `x` and `y` outside `s`** such that NEITHER `insert u s`
NOR `insert v s` is uniquely `(k - 2)`-colorable! -/
theorem exists_two_obstructed_extensions {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {e₁ e₂ : Fin n} (he : G.Adj e₁ e₂) :
    ∃ (s : Finset (Fin n)) (x y u v : Fin n),
      UniqueMCol G (k - 2) s ∧
      x ∈ s ∧ y ∈ s ∧ G.Adj x y ∧
      u ∉ s ∧ v ∉ s ∧ u ≠ v ∧
      G.Adj u x ∧ G.Adj u y ∧ G.Adj v x ∧ G.Adj v y ∧
      ¬ UniqueMCol G (k - 2) (insert u s) ∧
      ¬ UniqueMCol G (k - 2) (insert v s) := by
  obtain ⟨s, p, hs, hp, hps, hterm, x, hxs, y, hys, hxy, hxp, hyp, hprefix⟩ :=
    exists_terminal_prefix (by omega : 2 ≤ k - 2) G he
  obtain ⟨cs⟩ := hs.1
  obtain ⟨c⟩ := hdbl hxy
  have hp_in : ∀ w : p, w.1 ∈ ({x, y} : Set (Fin n))ᶜ := by
    intro w hw
    rcases hw with hwx | hwy
    · exact hxp (hwx ▸ w.2)
    · exact hyp (hwy ▸ w.2)
  let cp_from_s : (G.induce (p : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun w => cs ⟨w.1, hps w.2⟩)
      (fun {a b} hab => cs.valid (show (G.induce (s : Set (Fin n))).Adj ⟨a.1, hps a.2⟩ ⟨b.1, hps b.2⟩ from hab))
  let cp_from_c : (G.induce (p : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun w => c ⟨w.1, hp_in w⟩)
      (fun {a b} hab => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨a.1, hp_in a⟩ ⟨b.1, hp_in b⟩ from hab))
  -- Let `A = {w ∈ p : G.Adj w x ∧ G.Adj w y}` (the in-chain common neighbors of `x` and `y`).
  let A : Finset p := Finset.univ.filter (fun w : p => G.Adj w.1 x ∧ G.Adj w.1 y)
  let cols_c : Finset (Fin (k - 2)) := A.image (fun w => cp_from_c w)
  let cols_s : Finset (Fin (k - 2)) := A.image (fun w => cp_from_s w)
  -- Since `p` is uniquely `(k - 2)`-colorable, `cp_from_c` and `cp_from_s` have the same fibers on `A`,
  -- hence `cols_c.card ≤ cols_s.card`!
  have hcard_le : cols_c.card ≤ cols_s.card := by
    have hex : ∀ j ∈ cols_c, ∃ w ∈ A, cp_from_c w = j := fun j hj => Finset.mem_image.mp hj
    let g : Fin (k - 2) → Fin (k - 2) := fun j =>
      if hj : j ∈ cols_c then cp_from_s (Classical.choose (hex j hj)) else j
    have hsub : cols_c.image g ⊆ cols_s := by
      intro col hcol
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hcol
      dsimp only [g]; rw [dif_pos hj]
      exact Finset.mem_image.mpr ⟨Classical.choose (hex j hj), (Classical.choose_spec (hex j hj)).1, rfl⟩
    have hinj : Set.InjOn g cols_c := by
      intro j₁ hj₁ j₂ hj₂ hgeq
      have hj₁' : j₁ ∈ cols_c := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ cols_c := Finset.mem_coe.mp hj₂
      dsimp only [g] at hgeq
      rw [dif_pos hj₁', dif_pos hj₂'] at hgeq
      have hc := (hp.2 cp_from_s cp_from_c (Classical.choose (hex j₁ hj₁')) (Classical.choose (hex j₂ hj₂'))).mp hgeq
      rw [(Classical.choose_spec (hex j₁ hj₁')).2, (Classical.choose_spec (hex j₂ hj₂')).2] at hc
      exact hc
    calc cols_c.card = (cols_c.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ cols_s.card := Finset.card_le_card hsub
  -- `cols_s` avoids BOTH `cs x` and `cs y` (which are distinct!), so `cols_s.card ≤ (k - 2) - 2`.
  have hcs_xy : cs ⟨x, hxs⟩ ≠ cs ⟨y, hys⟩ :=
    cs.valid (show (G.induce (s : Set (Fin n))).Adj ⟨x, hxs⟩ ⟨y, hys⟩ from hxy)
  have hcols_s_sub : cols_s ⊆ Finset.univ \ {cs ⟨x, hxs⟩, cs ⟨y, hys⟩} := by
    intro col hcol
    obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hcol
    obtain ⟨_, hwx, hwy⟩ := Finset.mem_filter.mp hwA
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cs.valid (show (G.induce (s : Set (Fin n))).Adj ⟨w.1, hps w.2⟩ ⟨x, hxs⟩ from hwx),
           cs.valid (show (G.induce (s : Set (Fin n))).Adj ⟨w.1, hps w.2⟩ ⟨y, hys⟩ from hwy)⟩
  have hrem_card : 2 ≤ (Finset.univ \ cols_c).card := by
    have h1 := Finset.card_le_card hcols_s_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hcs_xy] at h1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  -- Pick two distinct colors `j₁ ≠ j₂ ∈ Finset.univ \ cols_c`!
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ cols_c).card)
  have h2_pos : 0 < ((Finset.univ \ cols_c).erase j₁).card := by
    rw [Finset.card_erase_of_mem hj₁]; omega
  obtain ⟨j₂, hj₂er⟩ := Finset.card_pos.mp h2_pos
  have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂er).1
  have hj₂ : j₂ ∈ Finset.univ \ cols_c := (Finset.mem_erase.mp hj₂er).2
  -- Each `j ∉ cols_c` gives a common neighbor of `x` and `y` OUTSIDE `s`!
  have hout_of_col : ∀ j ∈ Finset.univ \ cols_c,
      ∃ z : Fin n, ∃ hz : z ∈ ({x, y} : Set (Fin n))ᶜ,
        z ∉ s ∧ G.Adj z x ∧ G.Adj z y ∧ c ⟨z, hz⟩ = j := by
    intro j hj
    obtain ⟨z, hz, hxz, hyz, hcz⟩ := common_color_in_every_col (by omega) G hnot hxy c j
    have hznot : z ∉ s := by
      intro hzs
      have hzp : z ∈ p := hprefix z hzs hxz.symm hyz.symm
      have hj_in : j ∈ cols_c := Finset.mem_image.mpr
        ⟨⟨z, hzp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm, hyz.symm⟩, hcz⟩
      exact (Finset.mem_sdiff.mp hj).2 hj_in
    exact ⟨z, hz, hznot, hxz.symm, hyz.symm, hcz⟩
  obtain ⟨u, hu_in, hu_not, hux, huy, hcu⟩ := hout_of_col j₁ hj₁
  obtain ⟨v, hv_in, hv_not, hvx, hvy, hcv⟩ := hout_of_col j₂ hj₂
  have huv_ne : u ≠ v := by
    intro heq
    have : c ⟨u, hu_in⟩ = c ⟨v, hv_in⟩ := by congr 1; exact Subtype.ext heq
    exact hj₂_ne (hcv.symm.trans (this.symm.trans hcu))
  exact ⟨s, x, y, u, v, hs, hxs, hys, hxy, hu_not, hv_not, huv_ne, hux, huy, hvx, hvy,
    hterm u hu_not ⟨x, hxs, hux⟩, hterm v hv_not ⟨x, hxs, hvx⟩⟩

end Erdos628StiebitzChainGeneralK
