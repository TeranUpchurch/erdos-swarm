import Mathlib

-- General-k Double-Critical `ω(G) = k - 2` Complement Structure for ALL k ≥ 4 (Erdős Problem #628, OMA R1.H1.R1.H3.R1.H1):
--
-- For ANY `k`-chromatic double-critical graph `G` (`k ≥ 4`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`) that contains a `K_{k-2}` clique `Q` (so `ω(G) = k - 2`):
--   1. (compl_max_clique_not_bipartite): `G - Q` is NOT `2`-colorable (`χ(G - Q) ≥ 3`),
--      giving a `(3, k - 2)`-Tihany split unconditionally!
--   2. (edge_outside_max_clique_le_k_sub_4_in_Q): For EVERY edge `ab` in `G - Q`,
--      `|N(a) ∩ N(b) ∩ Q| ≤ k - 4` (otherwise `{a, b}` + `k - 3` common neighbors in `Q` form a `K_{k-1}`!).
--   3. (edge_outside_max_clique_two_common_nbrs_outside): Consequently, EVERY edge `ab` in `G - Q`
--      has AT LEAST `2` common neighbors INSIDE `G - Q` (`|N(a) ∩ N(b) ∩ Qᶜ| ≥ 2`) —
--      so EVERY edge in `G - Q` lies in a `K_4^-` (diamond) inside `G - Q`!
--   4. (nonisolated_outside_max_clique_deg_ge_3): Every vertex in `G - Q` incident to an edge in
--      `G - Q` has degree `≥ 3` inside `G - Q`!

namespace Erdos628DCMaxCliqueComplement

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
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

/-- **Theorem 1 (`compl_max_clique_not_bipartite`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `G` is `k`-chromatic (`¬ G.Colorable (k - 1)`), `K_{k-1}`-free,
and `Q` is a `K_{k-2}` clique, then `G - Q` is NOT `2`-colorable (`χ(G - Q) ≥ 3`)! -/
theorem compl_max_clique_not_bipartite {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) (hcf : G.CliqueFree (k - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2) :
    ¬ (G.induce (Q : Set (Fin n))ᶜ).Colorable 2 := by
  rintro ⟨cR⟩
  have hmiss : ∀ z : Fin n, z ∉ Q → ∃ q : Q, ¬ G.Adj z q.1 := by
    intro z hzQ
    by_contra hall
    push Not at hall
    apply hcf (insert z Q)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hxQ <;> rcases hy with hy1 | hyQ
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1]; exact hall ⟨y, hyQ⟩
      · rw [hy1]; exact (hall ⟨x, hxQ⟩).symm
      · exact hQcl hxQ hyQ hxy
    · rw [Finset.card_insert_of_notMem hzQ, hQcard]; omega
  let eQ : Q ≃ Fin (k - 2) := Finset.equivFinOfCardEq hQcard
  let d : Fin n → Fin (k - 1) := fun z =>
    if hzQ : z ∈ Q then ⟨(eQ ⟨z, hzQ⟩).val, by have := (eQ ⟨z, hzQ⟩).isLt; omega⟩
    else if cR ⟨z, hzQ⟩ = 1 then ⟨k - 2, by omega⟩
    else ⟨(eQ (Classical.choose (hmiss z hzQ))).val, by have := (eQ (Classical.choose (hmiss z hzQ))).isLt; omega⟩
  have hd_Q : ∀ (z : Fin n) (hzQ : z ∈ Q),
      d z = ⟨(eQ ⟨z, hzQ⟩).val, by have := (eQ ⟨z, hzQ⟩).isLt; omega⟩ := by
    intro z hzQ; dsimp only [d]; rw [dif_pos hzQ]
  have hd_R1 : ∀ (z : Fin n) (hzQ : z ∉ Q), cR ⟨z, hzQ⟩ = 1 → d z = ⟨k - 2, by omega⟩ := by
    intro z hzQ hc1; dsimp only [d]; rw [dif_neg hzQ, if_pos hc1]
  have hd_R0 : ∀ (z : Fin n) (hzQ : z ∉ Q), cR ⟨z, hzQ⟩ ≠ 1 →
      d z = ⟨(eQ (Classical.choose (hmiss z hzQ))).val, by have := (eQ (Classical.choose (hmiss z hzQ))).isLt; omega⟩ := by
    intro z hzQ hc0; dsimp only [d]; rw [dif_neg hzQ, if_neg hc0]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpQ : p ∈ Q
  · by_cases hqQ : q ∈ Q
    · rw [hd_Q p hpQ, hd_Q q hqQ]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eQ.injective (Fin.ext hv)))
    · by_cases hqc : cR ⟨q, hqQ⟩ = 1
      · rw [hd_Q p hpQ, hd_R1 q hqQ hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eQ ⟨p, hpQ⟩).isLt; omega
      · rw [hd_Q p hpQ, hd_R0 q hqQ hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eQ.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss q hqQ)
        rw [← heq] at hspec; exact hspec hpq.symm
  · by_cases hqQ : q ∈ Q
    · by_cases hpc : cR ⟨p, hpQ⟩ = 1
      · rw [hd_R1 p hpQ hpc, hd_Q q hqQ]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eQ ⟨q, hqQ⟩).isLt; omega
      · rw [hd_R0 p hpQ hpc, hd_Q q hqQ]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eQ.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss p hpQ)
        rw [heq] at hspec; exact hspec hpq
    · have hcneq : cR ⟨p, hpQ⟩ ≠ cR ⟨q, hqQ⟩ :=
        cR.valid (show (G.induce (Q : Set (Fin n))ᶜ).Adj ⟨p, hpQ⟩ ⟨q, hqQ⟩ from hpq)
      by_cases hpc : cR ⟨p, hpQ⟩ = 1
      · have hqc : cR ⟨q, hqQ⟩ ≠ 1 := fun h => hcneq (hpc.trans h.symm)
        rw [hd_R1 p hpQ hpc, hd_R0 q hqQ hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eQ (Classical.choose (hmiss q hqQ))).isLt; omega
      · have hqc : cR ⟨q, hqQ⟩ = 1 := Fin.ext (by
          have := (cR ⟨p, hpQ⟩).isLt; have := (cR ⟨q, hqQ⟩).isLt
          have h1 : (cR ⟨p, hpQ⟩).val ≠ (cR ⟨q, hqQ⟩).val := fun h => hcneq (Fin.ext h)
          have h2 : (cR ⟨p, hpQ⟩).val ≠ 1 := fun h => hpc (Fin.ext h)
          omega)
        rw [hd_R0 p hpQ hpc, hd_R1 q hqQ hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eQ (Classical.choose (hmiss p hpQ))).isLt; omega

/-- **Theorem 2 (`edge_outside_max_clique_le_k_sub_4_in_Q`)**:
For EVERY edge `ab` disjoint from a `K_{k-2}` clique `Q` in a `K_{k-1}`-free graph (`k ≥ 4`),
`|N(a) ∩ N(b) ∩ Q| ≤ k - 4`! -/
theorem edge_outside_max_clique_le_k_sub_4_in_Q {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hcf : G.CliqueFree (k - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n)))
    {a b : Fin n} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : G.Adj a b) :
    (Q.filter (fun z => G.Adj a z ∧ G.Adj b z)).card ≤ k - 4 := by
  by_contra hgt
  push Not at hgt
  let S := Q.filter (fun z => G.Adj a z ∧ G.Adj b z)
  have hS_ge : k - 3 ≤ S.card := by change k - 4 < S.card at hgt; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hS_ge
  have hRQ : R ⊆ Q := hRsub.trans (Finset.filter_subset _ _)
  have haR : a ∉ R := fun h => haQ (hRQ h)
  have hbR : b ∉ R := fun h => hbQ (hRQ h)
  have ha_not : a ∉ insert b R := by
    intro h; rcases Finset.mem_insert.mp h with rfl | hR; exact hab.ne rfl; exact haR hR
  let K := insert a (insert b R)
  apply hcf K
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with hx1 | hx2 | hxR <;> rcases hy with hy1 | hy2 | hyR
    · exact absurd (hx1.trans hy1.symm) hxy
    · rw [hx1, hy2]; exact hab
    · rw [hx1]; exact (Finset.mem_filter.mp (hRsub hyR)).2.1
    · rw [hx2, hy1]; exact hab.symm
    · exact absurd (hx2.trans hy2.symm) hxy
    · rw [hx2]; exact (Finset.mem_filter.mp (hRsub hyR)).2.2
    · rw [hy1]; exact (Finset.mem_filter.mp (hRsub hxR)).2.1.symm
    · rw [hy2]; exact (Finset.mem_filter.mp (hRsub hxR)).2.2.symm
    · exact hQcl (hRQ hxR) (hRQ hyR) hxy
  · rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hbR, hRcard]; omega

/-- **Theorem 3 (`edge_outside_max_clique_two_common_nbrs_outside`)**:
For EVERY edge `ab` in `G - Q` (where `Q` is a `K_{k-2}` clique in a `k`-chromatic double-critical
`K_{k-1}`-free graph, `k ≥ 4`), `a` and `b` have AT LEAST `2` common neighbors INSIDE `G - Q`! -/
theorem edge_outside_max_clique_two_common_nbrs_outside {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf : G.CliqueFree (k - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n)))
    {a b : Fin n} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : G.Adj a b) :
    2 ≤ (Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ G.Adj a z ∧ G.Adj b z)).card := by
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)
  let cnIn := Q.filter (fun z => G.Adj a z ∧ G.Adj b z)
  let cnOut := Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ G.Adj a z ∧ G.Adj b z)
  have hge : k - 2 ≤ cn.card := common_nbr_card_ge (by omega) G hnot hdbl hab
  have hle : cnIn.card ≤ k - 4 := edge_outside_max_clique_le_k_sub_4_in_Q hk G hcf Q hQcl haQ hbQ hab
  have hsub : cn ⊆ cnIn ∪ cnOut := by
    intro z hz
    obtain ⟨haz, hbz⟩ := (Finset.mem_filter.mp hz).2
    by_cases hzQ : z ∈ Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzQ, haz, hbz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ, haz, hbz⟩)
  have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le cnIn cnOut)
  change 2 ≤ cnOut.card
  omega

/-- **Corollary 4 (`nonisolated_outside_max_clique_deg_ge_3`)**:
Every vertex `a ∈ G - Q` incident to an edge in `G - Q` has degree `≥ 3` inside `G - Q`! -/
theorem nonisolated_outside_max_clique_deg_ge_3 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf : G.CliqueFree (k - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n)))
    {a b : Fin n} (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : G.Adj a b) :
    3 ≤ (Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ G.Adj a z)).card := by
  let cnOut := Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ G.Adj a z ∧ G.Adj b z)
  have h2 : 2 ≤ cnOut.card :=
    edge_outside_max_clique_two_common_nbrs_outside hk G hnot hdbl hcf Q hQcl haQ hbQ hab
  have hb_not : b ∉ cnOut := by
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.2.2.ne rfl
  have hsub : insert b cnOut ⊆ Finset.univ.filter (fun z : Fin n => z ∉ Q ∧ G.Adj a z) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hcn
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbQ, hab⟩
    · obtain ⟨hzQ, haz, _⟩ := (Finset.mem_filter.mp hcn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ, haz⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hb_not] at hle
  omega

end Erdos628DCMaxCliqueComplement
