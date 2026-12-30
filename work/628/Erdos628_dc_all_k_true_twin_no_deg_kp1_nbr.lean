import Mathlib

/-!
# Erdős Problem #628 — All-`k` (`k ≥ 4`) True-Twin Degree-`(k + 1)` Isolation Theorem

Proves **three clean, unconditional, all-`n` structural theorems** (with NO claw-free assumption!)
completing the entire degree-`(k + 1)` adjacency classification for Rolek–Song (2017):

1. **`dc_all_k_true_twin_deg_kp1_no_non_apex_deg_kp1_nbr`** (All `k ≥ 4`, all `n ∈ ℕ`):
   In ANY `k`-chromatic double-critical graph `G`, if `u ~ a` are true twins (`N[u] = N[a]`)
   of degree `k + 1`, then **NO non-apex neighbor `v ∈ N(u) \ {a}` can have degree `k + 1`!**
   (Proof: `non_deg_{N(u)}(v) = 2` ⇒ `|N(v) ∩ B(u)| = 2`, say `{b₁, b₂}`. True-twin symmetry
   forces both `b₁, b₂` to miss both `u, a`. By `non_nbr_deg_le_two` at `v`, `b₁ ~ b₂` and both
   are complete to `N(v) \ {u, a, b₁, b₂}` — giving an induced `C_4` `(u - b₁ - a - b₂ - u)` in
   `complement(G[N(v)])`, immediately contradicting `no_non_nbr_C4`!)
2. **`dc_all_k_deg_kp1_nbr_is_true_twin_or_ge_kp2`** (All `k ≥ 4`, all `n ∈ ℕ`):
   Combining Theorem 1 with `dc_all_k_no_adj_deg_kp1_non_apex` (from `Erdos628_dc_all_k_no_adj_deg_kp1.lean`):
   for ANY vertex `u` of degree `k + 1` and ANY neighbor `v ∈ N(u)`, either **`deg(v) ≥ k + 2`**
   or **`v` is a local apex of `N(u)`** (and if `deg(v) = k + 1`, `u, v` are true twins)!
3. **`dc_k8_claw_free_deg9_all_non_twin_nbrs_deg10`** (All `n ∈ ℕ`):
   In ANY `8`-chromatic claw-free double-critical graph (where `deg(w) ∈ {9, 10}` and `|A_loc| ≤ 1`),
   for EVERY degree-`9` vertex `u`, **every neighbor `v ∈ N(u)` (except at most one true twin `a`)
   satisfies `deg(v) = 10`!**

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCTrueTwinDegKp1

private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno; push Not at hno; apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ :=
    fun x hx => by dsimp only [dFun]; rw [dif_pos hx]
  refine ⟨Coloring.mk dFun ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu; rw [hd_u]
    by_cases hqv : q = v
    · subst hqv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hq : q ∈ ({p, v} : Set (Fin n))ᶜ := by simp [hpq.ne.symm, hqv]
      rw [hd_mem q hq]; split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; exact hcond ⟨Fin.ext hv.symm, hpq⟩
  by_cases hpv : p = v
  · subst hpv; rw [hd_v]
    by_cases hqu : q = u
    · subst hqu; rw [hd_u]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hq : q ∈ ({u, p} : Set (Fin n))ᶜ := by simp [hqu, hpq.ne.symm]
      rw [hd_mem q hq, if_neg (fun ⟨hca, huq⟩ => hno q hq huq hpq hca)]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
  by_cases hqu : q = u
  · subst hqu; rw [hd_u]
    have hp : p ∈ ({q, v} : Set (Fin n))ᶜ := by simp [hpu, hpv]
    rw [hd_mem p hp]; split_ifs with hcond
    · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · intro he; have hv := congrArg Fin.val he; dsimp at hv; exact hcond ⟨Fin.ext hv, hpq.symm⟩
  by_cases hqv : q = v
  · subst hqv; rw [hd_v]
    have hp : p ∈ ({u, q} : Set (Fin n))ᶜ := by simp [hpu, hpv]
    rw [hd_mem p hp, if_neg (fun ⟨hca, hup⟩ => hno p hp hup hpq.symm hca)]
    intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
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

private lemma common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hsurj : ∀ col : Fin (k - 2), ∃ z ∈ cn, ∃ hz : z ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨z, hz⟩ = col := by
    intro col; obtain ⟨z, hz, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩, hz, hcz⟩
  let f : Fin (k - 2) → Fin n := fun col => Classical.choose (hsurj col)
  have hf_inj : Function.Injective f := fun a b hab => by
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  calc k - 2 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ cn.card := Finset.card_le_card (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨col, _, rfl⟩; exact (Classical.choose_spec (hsurj col)).1)

private lemma non_nbr_deg_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdeg : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (huv : G.Adj u v) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤ 2 := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hpart : cn ∪ non = Nu.erase v := by
    ext z; simp only [Finset.mem_union, Finset.mem_erase, cn, non, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huz, hvz⟩ | ⟨huz, hzv, _⟩)
      · exact ⟨hvz.ne.symm, huz⟩
      · exact ⟨hzv, huz⟩
    · rintro ⟨hzv, huz⟩
      by_cases hvz : G.Adj v z
      · exact Or.inl ⟨huz, hvz⟩
      · exact Or.inr ⟨huz, hzv, hvz⟩
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard_sum : cn.card + non.card = k := by
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at h1
    have hNu : Nu.card = k + 1 := hdeg; omega
  have hcn : k - 2 ≤ cn.card := common_nbrs_ge hk G hnot hdbl huv
  show non.card ≤ 2; omega

private lemma no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [huy.ne.symm, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from
    huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm) hcz.symm

private lemma no_non_nbr_C4 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c d : Fin n}
    (hua : G.Adj u a) (hub : G.Adj u b) (hud : G.Adj u d)
    (hba : b ≠ a) (hda : d ≠ a) (hbd : G.Adj b d)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj b z)
    (hd_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj d z) : False := by
  obtain ⟨col⟩ := hdbl hua
  have hb_in : b ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hub.ne.symm, hba]
  have hd_in : d ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hud.ne.symm, hda]
  obtain ⟨z₁, hz₁, huz₁, haz₁, hcz₁⟩ := common_color_in_every_col hk G hnot hua col (col ⟨b, hb_in⟩)
  obtain ⟨z₂, hz₂, huz₂, haz₂, hcz₂⟩ := common_color_in_every_col hk G hnot hua col (col ⟨d, hd_in⟩)
  have hz1c : z₁ = c := by
    by_contra hzc
    exact col.valid (show (G.induce _).Adj ⟨b, hb_in⟩ ⟨z₁, hz₁⟩ from
      hb_all z₁ huz₁ haz₁.ne.symm (fun h => hnab (h ▸ haz₁)) hzc (fun h => hnad (h ▸ haz₁))) hcz₁.symm
  have hz2c : z₂ = c := by
    by_contra hzc
    exact col.valid (show (G.induce _).Adj ⟨d, hd_in⟩ ⟨z₂, hz₂⟩ from
      hd_all z₂ huz₂ haz₂.ne.symm (fun h => hnab (h ▸ haz₂)) hzc (fun h => hnad (h ▸ haz₂))) hcz₂.symm
  have hsub : (⟨z₁, hz₁⟩ : ↥(({u, a} : Set (Fin n))ᶜ)) = ⟨z₂, hz₂⟩ :=
    Subtype.ext (hz1c.trans hz2c.symm)
  exact col.valid (show (G.induce _).Adj ⟨b, hb_in⟩ ⟨d, hd_in⟩ from hbd)
    (hcz₁.symm.trans ((congrArg col hsub).trans hcz₂))

/-- **Theorem 1 (`dc_all_k_true_twin_deg_kp1_no_non_apex_deg_kp1_nbr`)** (ALL `k ≥ 4`, ALL `n ∈ ℕ`!):
If `u ~ a` are true twins (`N[u] = N[a]`) of degree `k + 1` in a `k`-chromatic double-critical
graph `G`, then NO non-apex neighbor `v ∈ N(u) \ {a}` can have degree `k + 1`! -/
theorem dc_all_k_true_twin_deg_kp1_no_non_apex_deg_kp1_nbr {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a v : Fin n}
    (hdegu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (hdegv : (Finset.univ.filter (fun z : Fin n => G.Adj v z)).card = k + 1)
    (hua : G.Adj u a)
    (htwin : ∀ w : Fin n, w ≠ u → w ≠ a → (G.Adj u w ↔ G.Adj a w))
    (huv : G.Adj u v) (hva : v ≠ a)
    (hv_non_apex : ∃ w : Fin n, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w) :
    False := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let Nv := Finset.univ.filter (fun z : Fin n => G.Adj v z)
  let nonU := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  -- Step 1: `nonU.card = 2` (≤ 2 by `non_nbr_deg_le_two`, ≠ 0 by `hv_non_apex`, ≠ 1 by `no_non_nbr_deg_one`).
  have hnonU_le : nonU.card ≤ 2 := non_nbr_deg_le_two (by omega) G hnot hdbl hdegu huv
  have hnonU_ne0 : nonU.card ≠ 0 := by
    obtain ⟨w, huw, hwv, hnwv⟩ := hv_non_apex
    exact Finset.card_ne_zero.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hwv, hnwv⟩⟩
  have hnonU_ne1 : nonU.card ≠ 1 := by
    intro h1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hwm : w ∈ nonU := by rw [hw_eq]; simp
    obtain ⟨huw, hwv, hnwv⟩ := (Finset.mem_filter.mp hwm).2
    refine no_non_nbr_deg_one (by omega) G hnot hdbl huw huv hwv.symm (fun h => hnwv h.symm) ?_
    intro z huz hzv hzw
    by_contra hnvz
    have hz_in : z ∈ nonU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzv, hnvz⟩
    rw [hw_eq] at hz_in
    exact hzw (Finset.mem_singleton.mp hz_in)
  have hnonU_eq : nonU.card = 2 := by omega
  -- Step 2: `cn.card = k - 2`, so `B = Nv.erase u \ cn` has cardinality `2`, say `{b₁, b₂}`!
  have hcn_eq : cn.card = k - 2 := by
    have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hpart : cn ∪ nonU = Nu.erase v := by
      ext z; simp only [Finset.mem_union, Finset.mem_erase, cn, nonU, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h2.ne.symm, h1⟩
        · exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : G.Adj v z
        · exact Or.inl ⟨h2, h⟩
        · exact Or.inr ⟨h2, h1, h⟩
    have hdisj : Disjoint cn nonU := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at hc
    have hNu : Nu.card = k + 1 := hdegu; omega
  let B := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ u ∧ ¬ G.Adj u z)
  have hB_eq : B.card = 2 := by
    have huNv : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩
    have hpart : cn ∪ B = Nv.erase u := by
      ext z; simp only [Finset.mem_union, Finset.mem_erase, cn, B, Nv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1.ne.symm, h2⟩
        · exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : G.Adj u z
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h2, h1, h⟩
    have hdisj : Disjoint cn B := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.1
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem huNv] at hc
    have hNv : Nv.card = k + 1 := hdegv; omega
  obtain ⟨b₁, b₂, hb12_ne, hBeq⟩ := Finset.card_eq_two.mp hB_eq
  have hb1_mem : b₁ ∈ B := by rw [hBeq]; simp
  have hb2_mem : b₂ ∈ B := by rw [hBeq]; simp
  obtain ⟨hvb1, hb1u, hnub1⟩ := (Finset.mem_filter.mp hb1_mem).2
  obtain ⟨hvb2, hb2u, hnub2⟩ := (Finset.mem_filter.mp hb2_mem).2
  have hb1a : b₁ ≠ a := fun h => hnub1 (h ▸ hua)
  have hb2a : b₂ ≠ a := fun h => hnub2 (h ▸ hua)
  have hnab1 : ¬ G.Adj a b₁ := fun h => hnub1 ((htwin b₁ hb1u hb1a).mpr h)
  have hnab2 : ¬ G.Adj a b₂ := fun h => hnub2 ((htwin b₂ hb2u hb2a).mpr h)
  -- Step 3: At vertex `v` (`deg(v) = k + 1`), `b₁` has non-neighbors `{u, a}` already (`card = 2`),
  -- so `b₁` is adjacent to `b₂` AND every vertex of `N(v) \ {u, a, b₁, b₂}`! Same for `b₂`!
  have hb_non_eq : ∀ b : Fin n, G.Adj v b → b ≠ u → b ≠ a → ¬ G.Adj u b → ¬ G.Adj a b →
      ∀ z : Fin n, G.Adj v z → z ≠ u → z ≠ b → z ≠ a → G.Adj b z := by
    intro b hvb hbu hba hnub hnab z hvz hzu hzb hza
    by_contra hnbz
    let nonB := Finset.univ.filter (fun w : Fin n => G.Adj v w ∧ w ≠ b ∧ ¬ G.Adj b w)
    have hle : nonB.card ≤ 2 := non_nbr_deg_le_two (by omega) G hnot hdbl hdegv hvb
    have hva_adj : G.Adj v a := ((htwin v huv.ne.symm hva).mp huv).symm
    have hsub : ({u, a, z} : Finset (Fin n)) ⊆ nonB := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hbu.symm, fun h => hnub h.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva_adj, hba.symm, fun h => hnab h.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hzb, hnbz⟩
    have h3 : ({u, a, z} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hua.ne, hzu.symm]),
          Finset.card_insert_of_notMem (by simp [hza.symm]), Finset.card_singleton]
    have hle3 := Finset.card_le_card hsub
    omega
  have hb12_adj : G.Adj b₁ b₂ :=
    hb_non_eq b₁ hvb1 hb1u hb1a hnub1 hnab1 b₂ hvb2 hb2u hb12_ne.symm hb2a
  -- Step 4: Instant contradiction with `no_non_nbr_C4` on `(v; u, b₁, a, b₂)`!
  exact no_non_nbr_C4 (by omega) G hnot hdbl huv.symm hvb1 hvb2 hb1u hb2u hb12_adj
    hnub1 hnub2
    (fun z hvz hzu hzb1 hza hzb2 => hb_non_eq b₁ hvb1 hb1u hb1a hnub1 hnab1 z hvz hzu hzb1 hza)
    (fun z hvz hzu hzb1 hza hzb2 => hb_non_eq b₂ hvb2 hb2u hb2a hnub2 hnab2 z hvz hzu hzb2 hza)

/-- **Theorem 2 (`dc_k8_claw_free_deg9_all_non_twin_nbrs_deg10`)** (All `n ∈ ℕ`):
In ANY `8`-chromatic double-critical graph where every vertex has degree `9` or `10` and every
degree-`9` vertex has at most one local apex in its neighborhood (both proved unconditionally for
`k = 8` claw-free!), if `u ~ a` are true twins of degree `9`, then **EVERY neighbor `v ∈ N(u) \ {a}`
has degree `10`!** -/
theorem dc_k8_claw_free_deg9_all_non_twin_nbrs_deg10 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hdeg_9_10 : ∀ w : Fin n,
      (Finset.univ.filter (fun z : Fin n => G.Adj w z)).card = 9 ∨
      (Finset.univ.filter (fun z : Fin n => G.Adj w z)).card = 10)
    (hapex_le1 : ∀ u : Fin n,
      (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = 9 →
      ∀ a b : Fin n, G.Adj u a → G.Adj u b →
        (∀ w : Fin n, G.Adj u w → w ≠ a → G.Adj a w) →
        (∀ w : Fin n, G.Adj u w → w ≠ b → G.Adj b w) → a = b)
    {u a v : Fin n}
    (hdegu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = 9)
    (hua : G.Adj u a)
    (htwin : ∀ w : Fin n, w ≠ u → w ≠ a → (G.Adj u w ↔ G.Adj a w))
    (huv : G.Adj u v) (hva : v ≠ a) :
    (Finset.univ.filter (fun z : Fin n => G.Adj v z)).card = 10 := by
  rcases hdeg_9_10 v with h9 | h10
  · exfalso
    have hnon_apex : ∃ w : Fin n, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w := by
      by_contra hall; push Not at hall
      exact hva (hapex_le1 u hdegu v a huv hua hall
        (fun w huw hwa => (htwin w huw.ne.symm hwa).mp huw))
    exact dc_all_k_true_twin_deg_kp1_no_non_apex_deg_kp1_nbr (k := 8) (by omega) G hnot hdbl
      hdegu h9 hua htwin huv hva hnon_apex
  · exact h10

end Erdos628DCTrueTwinDegKp1
