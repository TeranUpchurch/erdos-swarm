import Mathlib

/-!
# Erdős Problem #628 — General-`k` `K_4`-Free Double-Critical No-Apex & Order Bound (`n ≥ 2k + 2`)

For EVERY `k ≥ 5` and EVERY `n ∈ ℕ`, let `G` be a `K_4`-free `k`-chromatic
double-critical graph on `Fin n` with no isolated vertices.

1. **`dc_K4_free_no_apex`**: `G` has NO apex vertex (every vertex `u` has a non-neighbor `b ≠ u`).
   *Proof (6 lines):* If `a` is adjacent to all other vertices, `G - a` is not `(k - 2)`-colorable
   (`k - 2 ≥ 3`), so `G - a` has an edge `u v`; by double-criticality, `u v` has `≥ k - 2 ≥ 3`
   common neighbors, hence a common neighbor `w ≠ a`, forming a `K_4 = {a, u, v, w}`, contradiction!
2. **`dc_K4_free_order_ge_2k_plus_2`**: Combining `dc_K4_free_no_apex`, `dc_K4_free_deg_ge_2k_sub_2`
   (`δ(G) ≥ 2k - 2`), and `dc_non_apex_deg_le_n_sub_4` (`deg(u) + 4 ≤ n`), we obtain:
     **`2 * k + 2 ≤ n`**!
   In particular: `n ≥ 14` for `K_4`-free `k = 6`, and `n ≥ 16` for `K_4`-free `k = 7`!

Pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCK4FreeOrder

private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
      else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
        else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

private lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem
    have hspec := (Finset.mem_filter.mp hz).2
    rcases hmem with rfl | rfl
    · exact hspec.1.ne rfl
    · exact hspec.2.ne rfl
  let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
    intro col _
    obtain ⟨z, _, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- **Theorem 1 (`dc_K4_free_no_apex`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, no `K_4`-free `k`-chromatic double-critical graph
can have an apex vertex! -/
theorem dc_K4_free_no_apex {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf4 : G.CliqueFree 4)
    (a : Fin n) :
    ∃ b : Fin n, b ≠ a ∧ ¬ G.Adj a b := by
  by_contra hno; push Not at hno
  -- G - a must have an edge u v (otherwise G - a is 1-colorable, so G is 2-colorable, contradicting k ≥ 4!)
  have hedge : ∃ u v : Fin n, u ≠ a ∧ v ≠ a ∧ G.Adj u v := by
    by_contra hno_e; push Not at hno_e
    apply hnot
    refine ⟨Coloring.mk (fun x => if x = a then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_⟩
    intro x y hxy
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact absurd (hxa.trans hya.symm) hxy.ne
    · simp [hxa, hya]
    · simp [hxa, hya]
    · exact absurd hxy (hno_e x y hxa hya)
  obtain ⟨u, v, hua, hva, huv⟩ := hedge
  -- Edge u v has ≥ k - 2 ≥ 2 common neighbors, hence a common neighbor w ≠ a!
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_ge : 2 ≤ cn.card := by
    have := common_nbr_card_ge (by omega) G hnot hdbl huv; change k - 2 ≤ cn.card at this; omega
  have hpos : 0 < (cn.erase a).card := by
    by_cases ha : a ∈ cn
    · rw [Finset.card_erase_of_mem ha]; omega
    · rw [Finset.erase_eq_of_notMem ha]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
  have huw : G.Adj u w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2.1
  have hvw : G.Adj v w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2.2
  have hau : G.Adj a u := hno u hua
  have hav : G.Adj a v := hno v hva
  have haw : G.Adj a w := hno w hwa
  -- {a, u, v, w} is a K_4, contradicting K_4-free!
  let K : Finset (Fin n) := {a, u, v, w}
  have hK_card : K.card = 4 := by
    simp [K, hau.ne, hav.ne, haw.ne, huv.ne, huw.ne, hvw.ne]
  have hK_clique : G.IsClique (K : Set (Fin n)) := by
    intro p hp q hq hpq
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact hau
    · exact hav
    · exact haw
    · exact hau.symm
    · exact absurd rfl hpq
    · exact huv
    · exact huw
    · exact hav.symm
    · exact huv.symm
    · exact absurd rfl hpq
    · exact hvw
    · exact haw.symm
    · exact huw.symm
    · exact hvw.symm
    · exact absurd rfl hpq
  exact hcf4 K ⟨hK_clique, hK_card⟩

/-- Helper: every non-neighbor `b` of `u` misses at least `2` neighbors of `u`, so `deg(b) + 4 ≤ n`. -/
private lemma dc_non_apex_deg_le_n_sub_4 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hu_nbr : ∃ w : Fin n, G.Adj u w) :
    (Finset.univ.filter (fun v : Fin n => G.Adj b v)).card + 4 ≤ n := by
  let M : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj b w)
  have hM2 : 2 ≤ M.card := by
    by_contra hlt; push Not at hlt
    have hchoose : ∃ w : Fin n, G.Adj u w ∧ ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj b x := by
      by_cases hM : M.Nonempty
      · obtain ⟨w, hwM⟩ := hM
        have hw := (Finset.mem_filter.mp hwM).2
        refine ⟨w, hw.1, fun x hux hxw => ?_⟩
        by_contra hnbx
        have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hnbx⟩
        have hpair : ({w, x} : Finset (Fin n)) ⊆ M := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ M.card := (Finset.card_pair hxw.symm).symm.trans_le (Finset.card_le_card hpair)
        omega
      · obtain ⟨w, huw⟩ := hu_nbr
        refine ⟨w, huw, fun x hux _ => ?_⟩
        by_contra hnbx; exact hM ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hnbx⟩⟩
    obtain ⟨w, huw, hall⟩ := hchoose
    obtain ⟨c⟩ := hdbl huw
    have hbw : b ≠ w := fun h => hnb (h ▸ huw)
    have hb_in : b ∈ ({u, w} : Set (Fin n))ᶜ := by simp [hbu, hbw]
    obtain ⟨x, hx_in, hux, _, hcx⟩ := common_color_in_every_col (by omega) G hnot huw c (c ⟨b, hb_in⟩)
    have hxw : x ≠ w := fun h => hx_in (by simp [h])
    exact c.valid (show (G.induce ({u, w} : Set (Fin n))ᶜ).Adj ⟨b, hb_in⟩ ⟨x, hx_in⟩ from hall x hux hxw) hcx.symm
  let N_b : Finset (Fin n) := Finset.univ.filter (fun v => G.Adj b v)
  let nonN : Finset (Fin n) := insert b (insert u M)
  have hu_not_M : u ∉ M := by simp [M]
  have hb_not_M : b ∉ M := by simp [M, hnb]
  have hnonN_card : 4 ≤ nonN.card := by
    rw [Finset.card_insert_of_notMem (by simp [hbu, hb_not_M]), Finset.card_insert_of_notMem hu_not_M]; omega
  have hdisj : Disjoint N_b nonN := by
    rw [Finset.disjoint_left]; intro x hxN hxnon
    have hbx : G.Adj b x := (Finset.mem_filter.mp hxN).2
    simp only [nonN, Finset.mem_insert] at hxnon
    rcases hxnon with rfl | rfl | hxM
    · exact hbx.ne rfl
    · exact hnb hbx.symm
    · exact (Finset.mem_filter.mp hxM).2.2 hbx
  have hsum : N_b.card + nonN.card ≤ n := by
    calc N_b.card + nonN.card = (N_b ∪ nonN).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  change N_b.card + 4 ≤ n; omega

/-- **Theorem 2 (`dc_K4_free_order_ge_2k_plus_2`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, any `K_4`-free `k`-chromatic double-critical graph
with `δ(G) ≥ 2k - 2` (proved unconditionally in `Erdos628_dc_K4_free_delta_2k_sub_2.lean`)
and no isolated vertices satisfies:
  **`2 * k + 2 ≤ n`**! -/
theorem dc_K4_free_order_ge_2k_plus_2 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf4 : G.CliqueFree 4)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hdelta : ∀ v : Fin n, 2 * (k - 1) ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card) :
    2 * k + 2 ≤ n := by
  have hn_pos : 0 < n := by
    by_contra h0
    exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
      (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
  let b : Fin n := ⟨0, hn_pos⟩
  obtain ⟨u, hub, hnb⟩ := dc_K4_free_no_apex (by omega) G hnot hdbl hcf4 b
  have hle := dc_non_apex_deg_le_n_sub_4 (by omega) G hnot hdbl hub.symm (fun h => hnb h.symm) (hno_iso u)
  have hge := hdelta b
  omega

end Erdos628DCK4FreeOrder
