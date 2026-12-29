import Mathlib

-- General-k Order Lower Bound for ALL k ≥ 4 and ALL n ∈ ℕ (Erdős Problem #628):
-- Combines our kernel-verified `deg_ge_k_add_one` (KPT 2010: δ(G) ≥ k + 1 for all k ≥ 4)
-- with our kernel-verified `general_k_min_deg_order_bound` (n ≥ δ + ⌈δ / (k - 3)⌉ + 2) to prove:
--
--   1. (non_apex_order_ge_ceil_formula):
--        (k + 1) + ((k + 1) + k - 4) / (k - 3) + 2 ≤ n
--   2. (non_apex_order_ge_k_add_5):
--        k + 5 ≤ n   (for ALL k ≥ 4 and ALL non-apex k-chromatic double-critical graphs!)
--
-- (100% pure Mathlib Lean 4 proof.)

namespace Erdos628OrderGeKAdd5

open Finset SimpleGraph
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

private theorem common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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

private theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hsurj : ∀ col : Fin (k - 2), ∃ z ∈ cn, ∃ hz : z ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨z, hz⟩ = col := by
    intro col
    obtain ⟨z, hz, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩, hz, hcz⟩
  let f : Fin (k - 2) → Fin n := fun col => Classical.choose (hsurj col)
  have hf_mem : ∀ col : Fin (k - 2), f col ∈ cn := fun col => (Classical.choose_spec (hsurj col)).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [huy.ne.symm, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  have hyz : G.Adj y z := huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hyz) hcz.symm

private theorem antiRank_of_non_apex {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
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
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have hlt := (dropV q hvq hqw).isLt; omega
        · dsimp only [d]; rw [dif_pos hpw, dif_neg hqw, dif_neg hvq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
    · by_cases hqw : q = w
      · by_cases hvp : G.Adj v p
        · dsimp only [d]; rw [dif_neg hpw, dif_pos hvp, dif_pos hqw]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have hlt := (dropV p hvp hpw).isLt; omega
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
            intro he; have hv := congrArg Fin.val he; dsimp at hv; have hlt := (dropV p hvp hpw).isLt; omega
        · by_cases hvq : G.Adj v q
          · dsimp only [d]; rw [dif_neg hpw, dif_neg hvp, dif_neg hqw, dif_pos hvq]
            intro he; have hv := congrArg Fin.val he; dsimp at hv; have hlt := (dropV q hvq hqw).isLt; omega
          · by_cases hpv : p = v
            · subst hpv; exact absurd hpq hvq
            · by_cases hqv : q = v
              · subst hqv; exact absurd hpq.symm hvp
              · exact absurd hpq (hedge p q hpv hvp hqv hvq)

private theorem deg_ge_k_add_one {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (u : Fin n) (hnonapex : ∃ x : Fin n, x ≠ u ∧ ¬ G.Adj u x) :
    k + 1 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  by_contra hlt
  change ¬ k + 1 ≤ Nu.card at hlt
  have hNu_le : Nu.card ≤ k := by omega
  obtain ⟨v₀, huv₀⟩ := hnoiso u
  have hNu_ge : k - 1 ≤ Nu.card := by
    let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
    have hsub : insert v₀ cn ⊆ Nu := by
      intro z hz
      simp only [Finset.mem_insert, cn, Nu, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with rfl | ⟨huz, _⟩
      · exact huv₀
      · exact huz
    have hvnot : v₀ ∉ cn := by simp [cn]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvnot] at hle
    have hcn : k - 2 ≤ cn.card := common_nbrs_ge (by omega) G hnot hdbl huv₀
    omega
  have hNu_clique : ∀ y ∈ Nu, ∀ x ∈ Nu, y ≠ x → G.Adj y x := by
    intro y hy x hx hyx
    by_contra hnyx
    have huy : G.Adj u y := (Finset.mem_filter.mp hy).2
    have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
    let cn_y := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj y z)
    let non_y := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ y ∧ ¬ G.Adj y z)
    have hpart : cn_y ∪ non_y = Nu.erase y := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase, cn_y, non_y, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨huz, hyz⟩ | ⟨huz, hzy, _⟩)
        · exact ⟨hyz.ne.symm, huz⟩
        · exact ⟨hzy, huz⟩
      · rintro ⟨hzy, huz⟩
        by_cases hyz : G.Adj y z
        · exact Or.inl ⟨huz, hyz⟩
        · exact Or.inr ⟨huz, hzy, hyz⟩
    have hdisj : Disjoint cn_y non_y := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    have hsum : cn_y.card + non_y.card = Nu.card - 1 := by
      have h1 := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hy] at h1
      exact h1
    have hcn_ge : k - 2 ≤ cn_y.card := common_nbrs_ge (by omega) G hnot hdbl huy
    have hnon_le : non_y.card ≤ 1 := by omega
    have hx_in_non : x ∈ non_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hyx.symm, hnyx⟩
    have hnon_eq : non_y = {x} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx_in_non) (by simpa using hnon_le)).symm
    exact no_non_nbr_deg_one (by omega) G hnot hdbl hux huy hyx (fun h => hnyx h.symm)
      (fun z huz hzy hzx => by
        by_contra hnyz
        have hz_in : z ∈ non_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzy, hnyz⟩
        rw [hnon_eq, Finset.mem_singleton] at hz_in
        exact hzx hz_in)
  obtain ⟨c⟩ := antiRank_of_non_apex hk G hnot hdbl hnoiso u hnonapex
  let f : Nu → Fin (k - 3) := fun z => c ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have hadj : G.Adj a.1 b.1 := hNu_clique a.1 a.2 b.1 b.2 hne'
    exact c.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj
      ⟨a.1, (Finset.mem_filter.mp a.2).2⟩ ⟨b.1, (Finset.mem_filter.mp b.2).2⟩ from hadj) hab
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  omega

/-- **Main Theorem 1 (`non_apex_order_ge_ceil_formula`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, every non-apex `k`-chromatic double-critical graph `G`
with no isolated vertices satisfies:
  `(k + 1) + ((k + 1) + k - 4) / (k - 3) + 2 ≤ n`! -/
theorem non_apex_order_ge_ceil_formula {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (hnoapex : ∀ v : Fin n, ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x) :
    (k + 1) + ((k + 1) + k - 4) / (k - 3) + 2 ≤ n := by
  have hδ : ∀ v : Fin n, k + 1 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card :=
    fun v => deg_ge_k_add_one hk G hnot hdbl hnoiso v (hnoapex v)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hnot ⟨Coloring.mk (fun v => v.elim0) (fun {v} => v.elim0)⟩
  let u : Fin n := ⟨0, hn_pos⟩
  obtain ⟨cu⟩ := antiRank_of_non_apex hk G hnot hdbl hnoiso u (hnoapex u)
  let Nu : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => G.Adj u w)
  let F : Fin (k - 3) → Finset (Fin n) := fun i =>
    Nu.filter (fun w => ∃ hw : G.Adj u w, cu ⟨w, hw⟩ = i)
  have hsum_eq : ∑ i : Fin (k - 3), (F i).card = Nu.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter]
      constructor
      · rintro ⟨_, hwNu, _⟩; exact hwNu
      · intro hwNu
        have huw : G.Adj u w := (Finset.mem_filter.mp hwNu).2
        exact ⟨cu ⟨w, huw⟩, hwNu, huw, rfl⟩
    · intro i _ j _ hij
      show Disjoint (F i) (F j)
      rw [Finset.disjoint_left]
      intro w hwi hwj
      obtain ⟨_, _, hi⟩ := Finset.mem_filter.mp hwi
      obtain ⟨_, _, hj⟩ := Finset.mem_filter.mp hwj
      exact hij (hi.symm.trans hj)
  have hex_large : ∃ i : Fin (k - 3), ((k + 1) + k - 4) / (k - 3) ≤ (F i).card := by
    by_contra hsmall
    push Not at hsmall
    have hlt_all : ∀ i : Fin (k - 3), (F i).card + 1 ≤ ((k + 1) + k - 4) / (k - 3) :=
      fun i => hsmall i
    have hsum_le : ∑ i : Fin (k - 3), ((F i).card + 1) ≤ ∑ _i : Fin (k - 3), (((k + 1) + k - 4) / (k - 3)) :=
      Finset.sum_le_sum (fun i _ => hlt_all i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_le
    simp only [smul_eq_mul, mul_one] at hsum_le
    rw [hsum_eq] at hsum_le
    have hNu : k + 1 ≤ Nu.card := hδ u
    have hdiv : (k - 3) * (((k + 1) + k - 4) / (k - 3)) ≤ (k + 1) + k - 4 :=
      Nat.mul_div_le ((k + 1) + k - 4) (k - 3)
    omega
  obtain ⟨i, hi_card⟩ := hex_large
  have hceil_ge2 : 2 ≤ ((k + 1) + k - 4) / (k - 3) := by
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 3)).mpr (by omega)
  obtain ⟨v, hvFi⟩ := Finset.card_pos.mp (show 0 < (F i).card by omega)
  have hFi_ind : ∀ a ∈ F i, ∀ b ∈ F i, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨_, hua, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hub, hcb⟩ := Finset.mem_filter.mp hb
    exact cu.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨a, hua⟩ ⟨b, hub⟩ from hab) (hca.trans hcb.symm)
  let Nv : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => G.Adj v w)
  have hdisj : Disjoint Nv (F i) := by
    rw [Finset.disjoint_left]
    intro w hwNv hwFi
    exact hFi_ind v hvFi w hwFi (Finset.mem_filter.mp hwNv).2
  let R : Finset (Fin n) := Finset.univ \ (Nv ∪ F i)
  obtain ⟨cv⟩ := antiRank_of_non_apex hk G hnot hdbl hnoiso v (hnoapex v)
  have hR_edge : ∃ a b : Fin n, a ∈ R ∧ b ∈ R ∧ G.Adj a b := by
    by_contra hno_edge
    push Not at hno_edge
    apply hnot
    let d : Fin n → Fin (k - 1) := fun z =>
      if hzv : G.Adj v z then ⟨(cv ⟨z, hzv⟩).val, by omega⟩
      else if z ∈ F i then ⟨k - 3, by omega⟩
      else ⟨k - 2, by omega⟩
    refine ⟨Coloring.mk d ?_⟩
    intro p q hpq
    by_cases hpv : G.Adj v p
    · by_cases hqv : G.Adj v q
      · dsimp only [d]; rw [dif_pos hpv, dif_pos hqv]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact cv.valid (show (G.induce {z : Fin n | G.Adj v z}).Adj ⟨p, hpv⟩ ⟨q, hqv⟩ from hpq) (Fin.ext hv)
      · by_cases hqF : q ∈ F i
        · dsimp only [d]; rw [dif_pos hpv, dif_neg hqv, if_pos hqF]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cv ⟨p, hpv⟩).isLt; omega
        · dsimp only [d]; rw [dif_pos hpv, dif_neg hqv, if_neg hqF]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cv ⟨p, hpv⟩).isLt; omega
    · by_cases hqv : G.Adj v q
      · by_cases hpF : p ∈ F i
        · dsimp only [d]; rw [dif_neg hpv, if_pos hpF, dif_pos hqv]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cv ⟨q, hqv⟩).isLt; omega
        · dsimp only [d]; rw [dif_neg hpv, if_neg hpF, dif_pos hqv]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cv ⟨q, hqv⟩).isLt; omega
      · by_cases hpF : p ∈ F i
        · by_cases hqF : q ∈ F i
          · exact absurd hpq (hFi_ind p hpF q hqF)
          · dsimp only [d]; rw [dif_neg hpv, if_pos hpF, dif_neg hqv, if_neg hqF]
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
        · by_cases hqF : q ∈ F i
          · dsimp only [d]; rw [dif_neg hpv, if_neg hpF, dif_neg hqv, if_pos hqF]
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
          · have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Nv, hpv, hpF]⟩
            have hqR : q ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Nv, hqv, hqF]⟩
            exact absurd hpq (hno_edge p q hpR hqR)
  obtain ⟨a, b, haR, hbR, hab⟩ := hR_edge
  have hR_card : 2 ≤ R.card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ R := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab.ne
    exact hpair ▸ Finset.card_le_card hsub
  have hunion : (Nv ∪ F i).card + R.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nv ∪ F i))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [add_comm] at h1
    exact h1
  have hNv_card : k + 1 ≤ Nv.card := hδ v
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- **Main Theorem 2 (`non_apex_order_ge_k_add_5`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, every non-apex `k`-chromatic double-critical graph `G`
with no isolated vertices has at least **`k + 5`** vertices (`k + 5 ≤ n`)! -/
theorem non_apex_order_ge_k_add_5 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (hnoapex : ∀ v : Fin n, ∃ x : Fin n, x ≠ v ∧ ¬ G.Adj v x) :
    k + 5 ≤ n := by
  have h1 := non_apex_order_ge_ceil_formula hk G hnot hdbl hnoiso hnoapex
  have h2 : 2 ≤ ((k + 1) + k - 4) / (k - 3) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k - 3)).mpr (by omega)
  omega

end Erdos628OrderGeKAdd5
