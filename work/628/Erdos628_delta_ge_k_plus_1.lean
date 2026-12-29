import Mathlib

-- General-k Minimum Degree Bound δ(G) ≥ k + 1 for ALL k ≥ 4 and ALL n ∈ ℕ (Erdős Problem #628):
-- Formalizes Kawarabayashi–Pedersen–Toft (2010)'s foundational theorem in pure Mathlib Lean 4:
--   For EVERY non-apex vertex `u` in a `k`-chromatic (`k ≥ 4`) double-critical graph `G`
--   (¬ G.Colorable (k - 1), ∀ ab, (G - {a, b}).Colorable (k - 2), no isolated vertices):
--     `k + 1 ≤ deg(u)`!
--
-- Proof (100% pure math, zero case analysis):
--   1. Every edge `uv` has ≥ k - 2 common neighbors (`common_nbrs_ge`), so `deg(u) ≥ k - 1`.
--   2. If `deg(u) ≤ k`, then every `v ∈ N(u)` has at most 1 non-neighbor in `N(u) \ {v}`.
--   3. By strict non-domination (`no_non_nbr_deg_one`), NO `v ∈ N(u)` can have exact non-neighbor
--      degree 1 in `N(u) \ {v}`, so `N(u)` must be a CLIQUE of size `deg(u) ≥ k - 1`.
--   4. By `antiRank_of_non_apex`, `G[N(u)]` is `(k - 3)`-colorable, contradicting a clique of
--      size `≥ k - 1 > k - 3`!

namespace Erdos628DeltaGeKPlus1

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

theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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

theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [huy.ne.symm, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  have hyz : G.Adj y z := huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hyz) hcz.symm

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

/-- **Main Theorem (`deg_ge_k_add_one`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, every non-apex vertex `u` in a `k`-chromatic double-critical
graph `G` with no isolated vertices satisfies **`k + 1 ≤ deg(u)`**! -/
theorem deg_ge_k_add_one {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hnoiso : ∀ z : Fin n, ∃ w : Fin n, G.Adj z w)
    (u : Fin n) (hnonapex : ∃ x : Fin n, x ≠ u ∧ ¬ G.Adj u x) :
    k + 1 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  by_contra hlt
  change ¬ k + 1 ≤ Nu.card at hlt
  have hNu_le : Nu.card ≤ k := by omega
  -- First, `k - 1 ≤ Nu.card` (pick any neighbor `v` of `u`, it has ≥ `k - 2` common neighbors with `u`).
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
  -- Second, every `y ∈ Nu` has at most 1 non-neighbor in `Nu \ {y}`, hence ZERO (by `no_non_nbr_deg_one`),
  -- so `Nu` is a CLIQUE!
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
  -- Third, `G[Nu]` is `(k - 3)`-colorable (`antiRank_of_non_apex`), contradicting a clique of size ≥ `k - 1`!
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

end Erdos628DeltaGeKPlus1
