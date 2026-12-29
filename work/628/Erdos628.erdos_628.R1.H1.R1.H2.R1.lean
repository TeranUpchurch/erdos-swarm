import OMAReductions.R_Erdos628_erdos_628_R1_H1_R1

-- Reduction Erdos628.erdos_628.R1.H1.R1.H2.R1 of step Erdos628.erdos_628.R1.H1.R1.H2
-- Structural invariants for the double-critical k = 5 branch (Mozhan / Stiebitz 1987).

/-!
# Erdős 628, step H2 (`k = 5`): double-critical structural invariants

A counterexample `G` to `OMA.R_Erdos628_erdos_628_R1_H1_R1.H2` is a `5`-chromatic, `K_5`-free,
`5`-vertex-critical graph on `Fin n` that is double-critical: for every edge `uv`,
`G.induce ({u, v} : Set (Fin n))ᶜ` is `3`-colorable.

Proved unconditionally below (no extra hypotheses):
1. `common_color_in_every_3col`: for every edge `uv`, every `3`-coloring of `G - u - v` uses all
   `3` colors on `N(u) ∩ N(v)`.
2. `common_nbr_card_ge_three`: for every edge `uv`, `3 ≤ |N(u) ∩ N(v)|`.
3. `min_deg_ge_six`: for every vertex `u`, `6 ≤ deg(u)`.
4. `common_nbr_bipartite`: for every edge `uv`, `G.induce (N(u) ∩ N(v))` is `2`-colorable.
5. `nbr_three_colorable`: for every vertex `u`, `G.induce N(u)` is `3`-colorable.

The residual hypothesis `H1` packages these five proved structural invariants together with
double-criticality.
-/

namespace OMA.R_Erdos628_erdos_628_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

/-! ## Basic colorability helpers -/

private lemma colorable_of_chromaticNumber_lt {α : Type*} (H : SimpleGraph α) {m : ℕ}
    (hlt : H.chromaticNumber < ((m + 1 : ℕ) : ℕ∞)) : H.Colorable m := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
  cases h : H.chromaticNumber with
  | top => simp [h] at hlt
  | coe c =>
    rw [h] at hlt
    have hc : c < m + 1 := by exact_mod_cast hlt
    exact_mod_cast Nat.le_of_lt_succ hc

private lemma not_colorable_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞)) : ¬ G.Colorable 4 := by
  intro h
  have hle := h.chromaticNumber_le
  rw [hχ] at hle
  norm_num at hle

private lemma colorable_three_of_edge_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (hbad : ¬ ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (2 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (4 : ℕ∞))
    {u v : Fin n} (huv : G.Adj u v) :
    (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3 := by
  have hs : (G.induce ({u, v} : Set (Fin n))).chromaticNumber ≥ (2 : ℕ∞) := by
    have hu : u ∈ ({u, v} : Set (Fin n)) := by simp
    have hv : v ∈ ({u, v} : Set (Fin n)) := by simp
    exact two_le_chromaticNumber_of_adj (G := G.induce ({u, v} : Set (Fin n)))
      (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (by simpa using huv)
  have hlt : (G.induce ({u, v} : Set (Fin n))ᶜ).chromaticNumber < (4 : ℕ∞) := by
    by_contra hge
    exact hbad ⟨{u, v}, hs, not_lt.mp hge⟩
  exact colorable_of_chromaticNumber_lt _ (by simpa using hlt)

/-- Drop one forbidden color from `Fin (m + 1)` to obtain `Fin m`. -/
private def dropColor {m : ℕ} (a x : Fin (m + 1)) (h : x ≠ a) : Fin m :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColor_ne {m : ℕ} {a x y : Fin (m + 1)} (hx : x ≠ a) (hy : y ≠ a)
    (hxy : x ≠ y) : dropColor a x hx ≠ dropColor a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  dsimp [dropColor] at hval
  split_ifs at hval <;> omega

private lemma colorable_nbr_of_apex_colorable {α : Type*} (H : SimpleGraph α) (u : α)
    {S : Set α} (hS : ∀ z ∈ S, H.Adj u z) {m : ℕ}
    (hcol : (H.induce (insert u S)).Colorable (m + 1)) :
    (H.induce S).Colorable m := by
  obtain ⟨c⟩ := hcol
  let hu : u ∈ insert u S := Set.mem_insert u S
  refine ⟨Coloring.mk (fun z =>
    dropColor (c ⟨u, hu⟩) (c ⟨z.1, Set.mem_insert_of_mem u z.2⟩)
      (fun he => c.valid (show (H.induce (insert u S)).Adj ⟨u, hu⟩ ⟨z.1, Set.mem_insert_of_mem u z.2⟩
        from hS z.1 z.2) he.symm)) ?_⟩
  intro x y hxy
  exact dropColor_ne _ _ (c.valid hxy)

private lemma not_colorable_two_of_triangle {α : Type*} (H : SimpleGraph α)
    {a b c : α} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ¬ H.Colorable 2 := by
  intro ⟨col⟩
  have h1 : (col a).val ≠ (col b).val := fun h => col.valid hab (Fin.ext h)
  have h2 : (col a).val ≠ (col c).val := fun h => col.valid hac (Fin.ext h)
  have h3 : (col b).val ≠ (col c).val := fun h => col.valid hbc (Fin.ext h)
  omega

/-! ## Theorem 1: Common color in every 3-coloring of `G - u - v` -/

/-- For every edge `uv`, every proper `3`-coloring of `G - u - v` uses all `3` colors on
the common neighborhood `N(u) ∩ N(v)`. -/
theorem common_color_in_every_3col {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin 3))
    (a : Fin 3) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = a := by
  by_contra hno
  push Not at hno
  apply not_colorable_four G hχ
  let dFun : Fin n → Fin 4 := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = a ∧ G.Adj u x then 3 else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨a.val, by omega⟩ else 3
  have hd_u : dFun u = ⟨a.val, by omega⟩ := by
    simp [dFun]
  have hd_v : dFun v = 3 := by
    have hvu : v ≠ u := huv.ne.symm
    simp [dFun, hvu]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = a ∧ G.Adj u x then 3 else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx
    simp [dFun, hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv
      rw [hd_v]
      intro he
      have := congrArg Fin.val he
      omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he
        have := congrArg Fin.val he
        omega
      · intro he
        have := congrArg Fin.val he
        have hca : c ⟨x, hx⟩ = a := Fin.ext this.symm
        exact hcond ⟨hca, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu
      rw [hd_u]
      intro he
      have := congrArg Fin.val he
      omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnot : ¬ (c ⟨x, hx⟩ = a ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnot]
      intro he
      have := congrArg Fin.val he
      omega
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
  · exact absurd (hpR.1.trans hqR.1.symm) (c.valid hpq)
  · intro he
    have := congrArg Fin.val he
    omega
  · intro he
    have := congrArg Fin.val he
    omega
  · intro he
    have := congrArg Fin.val he
    exact c.valid hpq (Fin.ext this)

/-! ## Theorem 2: At least 3 common neighbors for every edge -/

/-- Every edge `uv` has at least `3` common neighbors. -/
theorem common_nbr_card_ge_three {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    {u v : Fin n} (huv : G.Adj u v) :
    3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let C : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hex : ∀ a : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = a :=
    common_color_in_every_3col G hχ huv c
  let f : Fin 3 → Fin n := fun a => Classical.choose (hex a)
  have hf_spec : ∀ a : Fin 3, ∃ (hz : f a ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u (f a) ∧ G.Adj v (f a) ∧ c ⟨f a, hz⟩ = a :=
    fun a => Classical.choose_spec (hex a)
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨ha, _, _, hca⟩ := hf_spec a
    obtain ⟨hb, _, _, hcb⟩ := hf_spec b
    have hsub : (⟨f a, ha⟩ : ({u, v} : Set (Fin n))ᶜ) = ⟨f b, hb⟩ := Subtype.ext hab
    rw [← hca, ← hcb, hsub]
  have hsub : Finset.univ.image f ⊆ C := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hua, hva, _⟩ := hf_spec a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua, hva⟩
  calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-! ## Theorem 3: Minimum degree at least 6 -/

/-- Every vertex of a `K_5`-free, `5`-vertex-critical, double-critical `5`-chromatic graph
has degree at least `6`. -/
theorem min_deg_ge_six {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hfree : G.CliqueFree 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (5 : ℕ∞))
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    (u : Fin n) :
    6 ≤ (Finset.univ.filter (G.Adj u)).card := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  have huN : u ∉ N := by simp [N]
  have hNnon : N.Nonempty := by
    by_contra h
    have hempty : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hno_adj : ∀ y : Fin n, ¬ G.Adj u y := by
      intro y huy
      have hy : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩
      rw [hempty] at hy
      exact Finset.notMem_empty _ hy
    obtain ⟨c⟩ := colorable_of_chromaticNumber_lt (G.induce ({u}ᶜ : Set (Fin n))) (by simpa using hcrit u)
    apply not_colorable_four G hχ
    refine ⟨Coloring.mk (fun x => if hx : x = u then (0 : Fin 4) else c ⟨x, hx⟩) ?_⟩
    intro a b hab
    by_cases ha : a = u
    · subst ha; exact absurd hab (hno_adj b)
    by_cases hb : b = u
    · subst hb; exact absurd hab.symm (hno_adj a)
    simp only [dif_neg ha, dif_neg hb]
    exact c.valid hab
  have hCommon : ∀ y ∈ N, 3 ≤ (N.filter (G.Adj y)).card := by
    intro y hy
    have h3 := common_nbr_card_ge_three G hχ hdbl (Finset.mem_filter.mp hy).2
    have heq : N.filter (G.Adj y) = Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj y z) := by
      ext z; simp [N]
    rwa [heq]
  obtain ⟨x, hx⟩ := hNnon
  have hNge4 : 4 ≤ N.card := by
    have hC := hCommon x hx
    have hxnot : x ∉ N.filter (G.Adj x) := by simp
    have hsub : insert x (N.filter (G.Adj x)) ⊆ N :=
      Finset.insert_subset hx (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot] at hle
    omega
  by_contra hlt
  have hsmall : N.card < 6 := Nat.lt_of_not_ge hlt
  have hclique : G.IsClique (N : Set (Fin n)) := by
    intro a ha b hb hab
    by_contra hnab
    have haN : a ∈ N := ha
    have hbN : b ∈ N := hb
    have hua : G.Adj u a := (Finset.mem_filter.mp haN).2
    have hub : G.Adj u b := (Finset.mem_filter.mp hbN).2
    obtain ⟨c⟩ := hdbl hub
    have haT : a ∈ ({u, b} : Set (Fin n))ᶜ := by simp [hua.ne.symm, hab]
    obtain ⟨z, hzT, huz, hbz, hcz⟩ := common_color_in_every_3col G hχ hub c (c ⟨a, haT⟩)
    have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
    have hza : z ≠ a := fun h => hnab (h ▸ hbz.symm)
    have hzb : z ≠ b := hbz.ne.symm
    have hnaz : ¬ G.Adj a z := fun h => c.valid h hcz.symm
    let C : Finset (Fin n) := N.filter (G.Adj a)
    have hC : 3 ≤ C.card := hCommon a haN
    have hdisj : Disjoint C {a, b, z} := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have hap : G.Adj a p := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hap.ne rfl
      · exact hnab hap
      · exact hnaz hap
    have hTcard : ({a, b, z} : Finset (Fin n)).card = 3 := by
      simp [hab, hza.symm, hzb.symm]
    have hsub : C ∪ {a, b, z} ⊆ N := by
      apply Finset.union_subset (Finset.filter_subset _ _)
      exact Finset.insert_subset haN (Finset.insert_subset hbN (Finset.singleton_subset_iff.mpr hzN))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hTcard] at hle
    omega
  have hcl' : G.IsClique ((insert u N : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (Finset.mem_filter.mp hb).2
    · exact ((Finset.mem_filter.mp ha).2).symm
    · exact hclique ha hb hab
  have hcard5 : 5 ≤ (insert u N).card := by
    rw [Finset.card_insert_of_notMem huN]
    omega
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hcard5
  have hQcl : G.IsNClique 5 Q := ⟨hcl'.subset (Finset.coe_subset.mpr hQsub), hQcard⟩
  exact hfree Q hQcl

/-! ## Theorem 4: Common neighborhood of every edge is bipartite -/

/-- A closed vertex sequence of length `m` inside `H` (indices wrap mod `m`). -/
private def IsClosedSeq {α : Type*} (H : SimpleGraph α) (m : ℕ) (f : Fin m → α) : Prop :=
  ∀ i : Fin m, H.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)

private lemma exists_injective_odd_cycle {α : Type*} (H : SimpleGraph α)
    (h : ∃ m : ℕ, Odd m ∧ ∃ f : Fin m → α, IsClosedSeq H m f) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ ∃ f : Fin m → α, Function.Injective f ∧ IsClosedSeq H m f := by
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨hodd, f, hf⟩ := hm
    have hm_pos : 0 < m := by
      rcases hodd with ⟨k, rfl⟩; omega
    have hm_ge3 : 3 ≤ m := by
      rcases hodd with ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk
        have h0 := hf ⟨0, by omega⟩
        simp at h0
        exact absurd rfl h0.ne
      · omega
    by_cases hinj : Function.Injective f
    · exact ⟨m, hodd, hm_ge3, f, hinj, hf⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
      obtain ⟨a, b, hab_lt, hab_eq⟩ : ∃ a b : Fin m, a.val < b.val ∧ f a = f b := by
        rcases Nat.lt_or_gt_of_ne (fun he => hij_ne (Fin.ext he)) with hlt | hgt
        · exact ⟨i, j, hlt, hij_eq⟩
        · exact ⟨j, i, hgt, hij_eq.symm⟩
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by omega
      let m2 := m - d
      have hm2_pos : 0 < m2 := by omega
      have hm2_lt : m2 < m := by omega
      by_cases hd_odd : Odd d
      · apply ih d hd_lt
        refine ⟨hd_odd, fun k => f ⟨a.val + k.val, by omega⟩, ?_⟩
        intro k
        have hstep := hf ⟨a.val + k.val, by omega⟩
        dsimp only at hstep ⊢
        by_cases hlast : k.val + 1 < d
        · have hmod1 : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hlast
          have hmod2 : (a.val + k.val + 1) % m = a.val + k.val + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod1, hmod2, add_assoc] using hstep
        · have hk_eq : k.val + 1 = d := by omega
          have hmod1 : (k.val + 1) % d = 0 := by rw [hk_eq, Nat.mod_self]
          have hmod2 : (a.val + k.val + 1) % m = b.val := by
            have : a.val + k.val + 1 = b.val := by omega
            rw [this, Nat.mod_eq_of_lt b.isLt]
          have hfeq : f ⟨a.val, by omega⟩ = f ⟨b.val, b.isLt⟩ := hab_eq
          have hstep' : H.Adj (f ⟨a.val + k.val, by omega⟩) (f ⟨b.val, b.isLt⟩) := by
            simpa [hmod2] using hstep
          simpa [hmod1, hfeq] using hstep'
      · have hm2_odd : Odd m2 := by
          rcases hodd with ⟨k, hk⟩
          rw [Nat.not_odd_iff_even] at hd_odd
          rcases hd_odd with ⟨r, hr⟩
          exact ⟨k - r, by omega⟩
        apply ih m2 hm2_lt
        let g : Fin m2 → α := fun k =>
          if hka : k.val < a.val then f ⟨k.val, by omega⟩ else f ⟨k.val + d, by omega⟩
        refine ⟨hm2_odd, g, ?_⟩
        intro k
        dsimp only [g]
        by_cases h1 : k.val + 1 < a.val
        · have hk : k.val < a.val := by omega
          have hmod1 : (k.val + 1) % m2 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep := hf ⟨k.val, by omega⟩
          simpa [hk, h1, hmod1, hmod2] using hstep
        · by_cases h2 : k.val + 1 = a.val
          · have hk : k.val < a.val := by omega
            have hmod1 : (k.val + 1) % m2 = a.val := by rw [h2, Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (k.val + 1) % m = a.val := by rw [h2, Nat.mod_eq_of_lt a.isLt]
            have hstep := hf ⟨k.val, by omega⟩
            have hstep' : H.Adj (f ⟨k.val, by omega⟩) (f a) := by
              simpa [hmod2] using hstep
            have had : a.val + d = b.val := by omega
            have hfb : f ⟨a.val + d, by omega⟩ = f a := by
              simpa [had] using hab_eq.symm
            simp only [hk, hmod1, lt_irrefl, dif_pos, dif_neg, hfb]
            exact hstep'
          · by_cases h3 : k.val + 1 < m2
            · have hk : ¬ k.val < a.val := by omega
              have hnext : ¬ k.val + 1 < a.val := by omega
              have hmod1 : (k.val + 1) % m2 = k.val + 1 := Nat.mod_eq_of_lt h3
              have hmod2 : (k.val + d + 1) % m = k.val + 1 + d := by
                have : k.val + d + 1 = k.val + 1 + d := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              have hstep := hf ⟨k.val + d, by omega⟩
              simpa [hk, hnext, hmod1, hmod2] using hstep
            · have hklast : k.val + 1 = m2 := by omega
              have hk : ¬ k.val < a.val := by omega
              have hmod1 : (k.val + 1) % m2 = 0 := by rw [hklast, Nat.mod_self]
              have hkd : k.val + d + 1 = m := by omega
              have hmod2 : (k.val + d + 1) % m = 0 := by rw [hkd, Nat.mod_self]
              have hstep := hf ⟨k.val + d, by omega⟩
              have hstep' : H.Adj (f ⟨k.val + d, by omega⟩) (f ⟨0, hm_pos⟩) := by
                simpa [hmod2] using hstep
              simp only [hk, hmod1, dif_neg]
              by_cases ha0 : 0 < a.val
              · simpa [ha0] using hstep'
              · have ha_eq : a.val = 0 := by omega
                have hfb : f ⟨d, by omega⟩ = f ⟨0, hm_pos⟩ := by
                  have hba : b.val = d := by omega
                  have ha_fin : a = ⟨0, hm_pos⟩ := Fin.ext ha_eq
                  have hb_fin : b = ⟨d, by omega⟩ := Fin.ext hba
                  simpa [ha_fin, hb_fin] using hab_eq.symm
                simpa [ha0, hfb] using hstep'

private lemma exists_odd_closed_seq_of_not_colorable_two {α : Type*} (H : SimpleGraph α)
    (hnot : ¬ H.Colorable 2) :
    ∃ m : ℕ, Odd m ∧ ∃ f : Fin m → α, IsClosedSeq H m f := by
  by_contra hno
  push Not at hno
  have no_odd_walk : ∀ (x : α) (w : H.Walk x x), Even w.length := by
    intro x w
    by_contra hneven
    rw [Nat.not_even_iff_odd] at hneven
    have hm_pos : 0 < w.length := by
      rcases hneven with ⟨k, hk⟩; omega
    let f : Fin w.length → α := fun i => w.getVert i.val
    apply hno w.length hneven f
    intro i
    by_cases hlast : i.val + 1 < w.length
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [f, hmod] using w.adj_getVert_succ hlast
    · have hi_eq : i.val + 1 = w.length := by omega
      have hmod : (i.val + 1) % w.length = 0 := by rw [hi_eq, Nat.mod_self]
      have hlast_v : w.getVert w.length = w.getVert 0 := by simp
      have hadj := w.adj_getVert_succ (show i.val < w.length from i.isLt)
      rw [hi_eq, hlast_v] at hadj
      simpa [f, hmod] using hadj
  apply hnot
  let rep : α → α := fun x => (H.connectedComponentMk x).out
  let col : α → Fin 2 := fun x =>
    if ∃ w : H.Walk (rep x) x, Even w.length then 0 else 1
  refine ⟨Coloring.mk col ?_⟩
  intro x y hxy
  have hcomp : H.connectedComponentMk x = H.connectedComponentMk y :=
    ConnectedComponent.sound hxy.reachable
  have hrep : rep x = rep y := by simp [rep, hcomp]
  dsimp only [col]
  rw [hrep]
  by_cases hx : ∃ w : H.Walk (rep y) x, Even w.length
  · by_cases hy : ∃ w : H.Walk (rep y) y, Even w.length
    · exfalso
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      let closed : H.Walk (rep y) (rep y) := wx.append (Walk.cons hxy wy.reverse)
      have hev := no_odd_walk (rep y) closed
      have hlen : closed.length = wx.length + (1 + wy.length) := by
        simp [closed]
      rw [hlen] at hev
      rcases hwx with ⟨a, ha⟩
      rcases hwy with ⟨b, hb⟩
      rcases hev with ⟨c, hc⟩
      omega
    · simp [hx, hy]
  · have hy : ∃ w : H.Walk (rep y) y, Even w.length := by
      have hreach : H.Reachable (rep y) x := by
        have := ConnectedComponent.eq.mp (show H.connectedComponentMk (rep y) = H.connectedComponentMk y by
          simp [rep])
        exact this.trans hxy.symm.reachable
      obtain ⟨wx⟩ := hreach
      have hwx_odd : Odd wx.length := by
        rw [← Nat.not_even_iff_odd]
        exact fun hev => hx ⟨wx, hev⟩
      refine ⟨wx.concat hxy, ?_⟩
      rcases hwx_odd with ⟨a, ha⟩
      refine ⟨a + 1, ?_⟩
      simp [ha]; omega
    simp [hx, hy]

/-- For every edge `uv`, the common neighborhood `N(u) ∩ N(v)` is bipartite (`2`-colorable). -/
theorem common_nbr_bipartite {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : G.CliqueFree 5)
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    {u v : Fin n} (huv : G.Adj u v) :
    (G.induce {z : Fin n | G.Adj u z ∧ G.Adj v z}).Colorable 2 := by
  let S : Set (Fin n) := {z : Fin n | G.Adj u z ∧ G.Adj v z}
  by_contra hnot
  obtain ⟨m, hodd, hm_ge3, fsub, hfinj, hfclosed⟩ :=
    exists_injective_odd_cycle (G.induce S)
      (exists_odd_closed_seq_of_not_colorable_two (G.induce S) hnot)
  let f : Fin m → Fin n := fun i => (fsub i).1
  have hf_mem : ∀ i : Fin m, G.Adj u (f i) ∧ G.Adj v (f i) := fun i => (fsub i).2
  have hf_inj : Function.Injective f := fun i j hij => hfinj (Subtype.ext hij)
  have hf_adj : IsClosedSeq G m f := hfclosed
  by_cases hm3 : m = 3
  · subst hm3
    let Q : Finset (Fin n) := {u, v, f 0, f 1, f 2}
    have h01 : f 0 ≠ f 1 := fun h => by
      have := hf_inj h; exact absurd (congrArg Fin.val this) (by decide)
    have h02 : f 0 ≠ f 2 := fun h => by
      have := hf_inj h; exact absurd (congrArg Fin.val this) (by decide)
    have h12 : f 1 ≠ f 2 := fun h => by
      have := hf_inj h; exact absurd (congrArg Fin.val this) (by decide)
    have hu_f : ∀ i : Fin 3, u ≠ f i := fun i => (hf_mem i).1.ne
    have hv_f : ∀ i : Fin 3, v ≠ f i := fun i => (hf_mem i).2.ne
    have hQcard : Q.card = 5 := by
      simp [Q, huv.ne, hu_f 0, hu_f 1, hu_f 2, hv_f 0, hv_f 1, hv_f 2, h01, h02, h12]
    have ha01 : G.Adj (f 0) (f 1) := by simpa using hf_adj 0
    have ha12 : G.Adj (f 1) (f 2) := by simpa using hf_adj 1
    have ha20 : G.Adj (f 2) (f 0) := by simpa using hf_adj 2
    have hQcl : G.IsClique (Q : Set (Fin n)) := by
      intro p hp q hq hpq
      simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hpq
      · exact huv
      · exact (hf_mem 0).1
      · exact (hf_mem 1).1
      · exact (hf_mem 2).1
      · exact huv.symm
      · exact (hf_mem 0).2
      · exact (hf_mem 1).2
      · exact (hf_mem 2).2
      · exact (hf_mem 0).1.symm
      · exact (hf_mem 0).2.symm
      · exact ha01
      · exact ha20.symm
      · exact (hf_mem 1).1.symm
      · exact (hf_mem 1).2.symm
      · exact ha01.symm
      · exact ha12
      · exact (hf_mem 2).1.symm
      · exact (hf_mem 2).2.symm
      · exact ha20
      · exact ha12.symm
    exact hfree Q ⟨hQcl, hQcard⟩
  · have hm_ge5 : 5 ≤ m := by
      rcases hodd with ⟨k, rfl⟩; omega
    -- Apply double-criticality to the edge (f 0, f 1): {u, v, f 2, f 3} is a K_4 in G - f 0 - f 1.
    have h01_adj : G.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
      have h := hf_adj ⟨0, by omega⟩
      have hmod : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    have h23_adj : G.Adj (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) := by
      have h := hf_adj ⟨2, by omega⟩
      have hmod : (2 + 1) % m = 3 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    let a := f ⟨0, by omega⟩
    let b := f ⟨1, by omega⟩
    let p := f ⟨2, by omega⟩
    let q := f ⟨3, by omega⟩
    have hu_ab : u ∈ ({a, b} : Set (Fin n))ᶜ := by
      simp [a, b, (hf_mem ⟨0, by omega⟩).1.ne, (hf_mem ⟨1, by omega⟩).1.ne]
    have hv_ab : v ∈ ({a, b} : Set (Fin n))ᶜ := by
      simp [a, b, (hf_mem ⟨0, by omega⟩).2.ne, (hf_mem ⟨1, by omega⟩).2.ne]
    have hp_ab : p ∈ ({a, b} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => absurd (congrArg Fin.val (hf_inj h)) (by omega),
             fun h => absurd (congrArg Fin.val (hf_inj h)) (by omega)⟩
    have hq_ab : q ∈ ({a, b} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => absurd (congrArg Fin.val (hf_inj h)) (by omega),
             fun h => absurd (congrArg Fin.val (hf_inj h)) (by omega)⟩
    obtain ⟨c⟩ := hdbl h01_adj
    have hne1 : (c ⟨u, hu_ab⟩).val ≠ (c ⟨v, hv_ab⟩).val := fun h => c.valid huv (Fin.ext h)
    have hne2 : (c ⟨u, hu_ab⟩).val ≠ (c ⟨p, hp_ab⟩).val := fun h => c.valid (hf_mem ⟨2, by omega⟩).1 (Fin.ext h)
    have hne3 : (c ⟨u, hu_ab⟩).val ≠ (c ⟨q, hq_ab⟩).val := fun h => c.valid (hf_mem ⟨3, by omega⟩).1 (Fin.ext h)
    have hne4 : (c ⟨v, hv_ab⟩).val ≠ (c ⟨p, hp_ab⟩).val := fun h => c.valid (hf_mem ⟨2, by omega⟩).2 (Fin.ext h)
    have hne5 : (c ⟨v, hv_ab⟩).val ≠ (c ⟨q, hq_ab⟩).val := fun h => c.valid (hf_mem ⟨3, by omega⟩).2 (Fin.ext h)
    have hne6 : (c ⟨p, hp_ab⟩).val ≠ (c ⟨q, hq_ab⟩).val := fun h => c.valid h23_adj (Fin.ext h)
    omega

/-! ## Theorem 5: Every neighborhood is 3-colorable -/

private lemma common_color_in_every_2col {α : Type*} (H : SimpleGraph α)
    (hnot3 : ¬ H.Colorable 3)
    {u v : α} (huv : H.Adj u v)
    (c : (H.induce ({u, v} : Set α)ᶜ).Coloring (Fin 2))
    (a : Fin 2) :
    ∃ z : α, ∃ (hz : z ∈ ({u, v} : Set α)ᶜ),
      H.Adj u z ∧ H.Adj v z ∧ c ⟨z, hz⟩ = a := by
  by_contra hno
  push Not at hno
  apply hnot3
  let dFun : α → Fin 3 := fun x =>
    if hx : x ∈ ({u, v} : Set α)ᶜ then
      if c ⟨x, hx⟩ = a ∧ H.Adj u x then 2 else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨a.val, by omega⟩ else 2
  have hd_u : dFun u = ⟨a.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = 2 := by simp [dFun, huv.ne.symm]
  have hd_mem : ∀ (x : α) (hx : x ∈ ({u, v} : Set α)ᶜ),
      dFun x = if c ⟨x, hx⟩ = a ∧ H.Adj u x then 2 else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; simp [dFun, hx]
  have hu_prop : ∀ x : α, H.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have := congrArg Fin.val he; omega
    · have hx : x ∈ ({u, v} : Set α)ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have := congrArg Fin.val he; omega
      · intro he; have := congrArg Fin.val he
        exact hcond ⟨Fin.ext this.symm, hux⟩
  have hv_prop : ∀ x : α, H.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have := congrArg Fin.val he; omega
    · have hx : x ∈ ({u, v} : Set α)ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnot : ¬ (c ⟨x, hx⟩ = a ∧ H.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnot]
      intro he; have := congrArg Fin.val he; omega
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
  have hp : p ∈ ({u, v} : Set α)ᶜ := by simp [hpu, hpv]
  have hq : q ∈ ({u, v} : Set α)ᶜ := by simp [hqu, hqv]
  rw [hd_mem p hp, hd_mem q hq]
  split_ifs with hpR hqR
  · exact absurd (hpR.1.trans hqR.1.symm) (c.valid hpq)
  · intro he; have := congrArg Fin.val he; omega
  · intro he; have := congrArg Fin.val he; omega
  · intro he; have := congrArg Fin.val he; exact c.valid hpq (Fin.ext this)

/-- Two vertex-disjoint edges in a `K_3`-free non-`2`-colorable graph. -/
private lemma two_disjoint_edges_of_not_colorable_two {α : Type*} (H : SimpleGraph α)
    (hnot2 : ¬ H.Colorable 2) (hfree3 : H.CliqueFree 3) :
    ∃ u v x y : α, H.Adj u v ∧ H.Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
  have hedge : ∃ u v, H.Adj u v := by
    by_contra hno; push Not at hno
    exact hnot2 ⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun {v w} h => absurd h (hno v w))⟩
  obtain ⟨u, v, huv⟩ := hedge
  have avoid : ∀ w : α, ∃ a b, H.Adj a b ∧ a ≠ w ∧ b ≠ w := by
    intro w; by_contra hno; push Not at hno
    apply hnot2
    refine ⟨Coloring.mk (fun z => if z = w then (0 : Fin 2) else 1) ?_⟩
    intro a b hab
    by_cases ha : a = w
    · have hb : b ≠ w := fun hb => hab.ne (ha.trans hb.symm)
      simp [ha, hb]
    · have hb : b = w := hno a b hab ha
      simp [hb, ha]
  obtain ⟨a, b, hab, hau, hbu⟩ := avoid u
  obtain ⟨a', b', hab', hav', hbv'⟩ := avoid v
  by_cases h1 : a ≠ v ∧ b ≠ v
  · exact ⟨u, v, a, b, huv, hab, hau, h1.1, hbu, h1.2⟩
  by_cases h2 : a' ≠ u ∧ b' ≠ u
  · exact ⟨u, v, a', b', huv, hab', h2.1, hav', h2.2, hbv'⟩
  obtain ⟨w, hvw, hwu⟩ : ∃ w, H.Adj v w ∧ w ≠ u := by
    rcases not_and_or.mp h1 with h | h
    · push Not at h; subst h; exact ⟨b, hab, hbu⟩
    · push Not at h; subst h; exact ⟨a, hab.symm, hau⟩
  obtain ⟨x, hux, hxv⟩ : ∃ x, H.Adj u x ∧ x ≠ v := by
    rcases not_and_or.mp h2 with h | h
    · push Not at h; subst h; exact ⟨b', hab', hbv'⟩
    · push Not at h; subst h; exact ⟨a', hab'.symm, hav'⟩
  by_cases hwx : w = x
  · subst hwx
    exact absurd (is3Clique_triple_iff.mpr ⟨huv, hux, hvw⟩) (hfree3 {u, v, w})
  · exact ⟨v, w, u, x, hvw, hux, huv.ne, hwu.symm, hxv, fun h => hwx h.symm⟩

/-- A nonempty finite triangle-free graph with minimum degree at least `2` contains two
vertex-disjoint edges. -/
private lemma exists_disjoint_edges_of_min_deg_two {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (S : Finset α) (hSne : S.Nonempty)
    (hdeg : ∀ v ∈ S, ∃ w1 ∈ S, ∃ w2 ∈ S, w1 ≠ w2 ∧ H.Adj v w1 ∧ H.Adj v w2)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) :
    ∃ a b c d : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ H.Adj a b ∧ H.Adj c d := by
  let IsPath : ℕ → Prop := fun m =>
    ∃ f : Fin m → α, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ (i : ℕ) (hi : i + 1 < m), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  have h1 : IsPath 1 := by
    obtain ⟨y, hy⟩ := hSne
    refine ⟨fun _ => y, ?_, fun _ => hy, fun i hi => by omega⟩
    intro a b _; exact Subsingleton.elim a b
  have hbound : ∀ m, IsPath m → m ≤ S.card := by
    intro m ⟨f, hinj, hmem, _⟩
    have hsub : Finset.univ.image f ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmem i
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let m := Nat.findGreatest IsPath S.card
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (hbound 1 h1) h1
  have hm_path : IsPath m := Nat.findGreatest_spec (m := 1) (hbound 1 h1) h1
  obtain ⟨f, hfinj, hfmem, hfadj⟩ := hm_path
  have extend_false : ∀ w ∈ S, H.Adj (f ⟨m - 1, by omega⟩) w → ∃ j : Fin m, f j = w := by
    intro w hw hvw
    by_contra hnot
    push Not at hnot
    let g : Fin (m + 1) → α := fun i => if h : i.val < m then f ⟨i.val, h⟩ else w
    have hginj : Function.Injective g := by
      intro i j hij
      dsimp only [g] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (congrArg Fin.val (hfinj hij))
      · exact absurd hij (hnot ⟨i.val, hi⟩)
      · exact absurd hij.symm (hnot ⟨j.val, hj⟩)
      · exact Fin.ext (by omega)
    have hgmem : ∀ i : Fin (m + 1), g i ∈ S := by
      intro i; dsimp only [g]; split_ifs with hi
      · exact hfmem ⟨i.val, hi⟩
      · exact hw
    have hgadj : ∀ (i : ℕ) (hi : i + 1 < m + 1), H.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
      intro i hi
      dsimp only [g]
      by_cases hi2 : i + 1 < m
      · simp only [show i < m by omega, hi2, dif_pos]
        exact hfadj i hi2
      · have hi_eq : i = m - 1 := by omega
        simp only [show i < m by omega, hi2, dif_pos, dif_neg]
        simpa [hi_eq] using hvw
    have hsucc : IsPath (m + 1) := ⟨g, hginj, hgmem, hgadj⟩
    have hle : m + 1 ≤ m := Nat.le_findGreatest (hbound (m + 1) hsucc) hsucc
    omega
  obtain ⟨w1, hw1, w2, hw2, hwne, hvw1, hvw2⟩ := hdeg (f ⟨m - 1, by omega⟩) (hfmem ⟨m - 1, by omega⟩)
  obtain ⟨j1, hj1⟩ := extend_false w1 hw1 hvw1
  obtain ⟨j2, hj2⟩ := extend_false w2 hw2 hvw2
  have hjne : j1 ≠ j2 := fun h => hwne (by rw [← hj1, ← hj2, h])
  have hm_ge2 : 2 ≤ m := by omega
  obtain ⟨j, hj_lt, hj_adj⟩ : ∃ j : Fin m, j.val + 2 ≤ m - 1 ∧ H.Adj (f ⟨m - 1, by omega⟩) (f j) := by
    have hj1_lt : j1.val ≠ m - 1 := fun h => by
      have : f ⟨m - 1, by omega⟩ = w1 := by
        simpa [Fin.ext h] using hj1
      exact hvw1.ne this
    have hj2_lt : j2.val ≠ m - 1 := fun h => by
      have : f ⟨m - 1, by omega⟩ = w2 := by
        simpa [Fin.ext h] using hj2
      exact hvw2.ne this
    by_cases h1p : j1.val = m - 2
    · have h2p : j2.val ≠ m - 2 := fun h => hjne (Fin.ext (by omega))
      exact ⟨j2, by omega, by simpa [hj2] using hvw2⟩
    · exact ⟨j1, by omega, by simpa [hj1] using hvw1⟩
  have hnot_tri : j.val + 2 ≠ m - 1 := by
    intro heq
    have ha := hfadj j.val (by omega)
    have hb := hfadj (j.val + 1) (by omega)
    have hb' : H.Adj (f ⟨j.val + 1, by omega⟩) (f ⟨m - 1, by omega⟩) := by
      have : j.val + 1 + 1 = m - 1 := by omega
      simpa [this] using hb
    exact htri (f j) (hfmem j) (f ⟨j.val + 1, by omega⟩) (hfmem _)
      (f ⟨m - 1, by omega⟩) (hfmem _) ⟨ha, hb', hj_adj.symm⟩
  have hj3 : j.val + 3 < m := by omega
  refine ⟨f j, f ⟨j.val + 1, by omega⟩, f ⟨j.val + 2, by omega⟩, f ⟨j.val + 3, hj3⟩,
    hfmem _, hfmem _, hfmem _, hfmem _, ?_, ?_, ?_, ?_, hfadj j.val (by omega), hfadj (j.val + 2) hj3⟩
  · intro h; have := congrArg Fin.val (hfinj h); omega
  · intro h; have := congrArg Fin.val (hfinj h); omega
  · intro h; have := congrArg Fin.val (hfinj h); omega
  · intro h; have := congrArg Fin.val (hfinj h); omega

/-- No `K_4`-free, `4`-chromatic, `4`-vertex-critical, double-critical finite graph exists. -/
private lemma no_double_critical_four_k4_free {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    (hnot3 : ¬ H.Colorable 3)
    (hfree4 : H.CliqueFree 4)
    (hcrit4 : ∀ v : α, (H.induce ({v}ᶜ : Set α)).Colorable 3)
    (hdbl2 : ∀ {a b : α}, H.Adj a b → (H.induce ({a, b} : Set α)ᶜ).Colorable 2) :
    False := by
  have hedge : ∃ x y : α, H.Adj x y := by
    by_contra hno; push Not at hno
    exact hnot3 ⟨Coloring.mk (fun _ => (0 : Fin 3)) (fun {v w} h => absurd h (hno v w))⟩
  obtain ⟨x, y, hxy⟩ := hedge
  let Nx : Finset α := Finset.univ.filter (H.Adj x)
  have hNx_bipartite : (H.induce (Nx : Set α)).Colorable 2 := by
    by_contra hnot2
    have hBnot3 : ¬ (H.induce (insert x (Nx : Set α))).Colorable 3 := by
      intro h3
      exact hnot2 (colorable_nbr_of_apex_colorable H x (fun z hz => (Finset.mem_filter.mp hz).2) h3)
    have hBuniv : insert x (Nx : Set α) = Set.univ := by
      by_contra hne
      have hex : ∃ w : α, w ∉ insert x (Nx : Set α) := by
        by_contra hall; push Not at hall
        exact hne (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨w, hw⟩ := hex
      obtain ⟨c⟩ := hcrit4 w
      exact hBnot3 ⟨Coloring.mk (fun z => c ⟨z.1, fun hzw => hw (hzw ▸ z.2)⟩)
        (fun h => c.valid h)⟩
    have hx_univ : ∀ z : α, z ≠ x → H.Adj x z := by
      intro z hzx
      have hz : z ∈ insert x (Nx : Set α) := by rw [hBuniv]; trivial
      rcases hz with rfl | hz
      · exact absurd rfl hzx
      · exact (Finset.mem_filter.mp hz).2
    let K := H.induce ({x}ᶜ : Set α)
    have hKnot2 : ¬ K.Colorable 2 := by
      intro ⟨c⟩
      apply hnot3
      refine ⟨Coloring.mk (fun z => if hz : z = x then (2 : Fin 3) else ⟨(c ⟨z, hz⟩).val, by omega⟩) ?_⟩
      intro a b hab
      by_cases ha : a = x
      · subst ha; simp only [dif_pos, dif_neg hab.ne.symm]; intro he; have := congrArg Fin.val he; omega
      by_cases hb : b = x
      · subst hb; simp only [dif_neg ha, dif_pos]; intro he; have := congrArg Fin.val he; omega
      simp only [dif_neg ha, dif_neg hb]
      intro he; have := congrArg Fin.val he; exact c.valid hab (Fin.ext this)
    have hKfree3 : K.CliqueFree 3 := by
      intro Q hQ
      have hcard3 : Q.card = 3 := hQ.2
      let Q' : Finset α := insert x (Q.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hxQ : x ∉ Q.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro hx; obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp hx; exact hz rfl
      have hQ'card : Q'.card = 4 := by
        rw [Finset.card_insert_of_notMem hxQ, Finset.card_map, hcard3]
      have hQ'cl : H.IsClique (Q' : Set α) := by
        intro a ha b hb hab
        simp only [Q', Finset.mem_coe, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
        rcases ha with rfl | ⟨⟨a, ha'⟩, haQ, rfl⟩ <;>
          rcases hb with rfl | ⟨⟨b, hb'⟩, hbQ, rfl⟩
        · exact absurd rfl hab
        · exact hx_univ b hb'
        · exact (hx_univ a ha').symm
        · exact hQ.1 haQ hbQ (fun he => hab (congrArg Subtype.val he))
      exact hfree4 Q' ⟨hQ'cl, hQ'card⟩
    obtain ⟨a, b, c, d, hab, hcd, hca, hcb, hda, hdb⟩ :=
      two_disjoint_edges_of_not_colorable_two K hKnot2 hKfree3
    have hx_ab : x ∈ ({a.1, b.1} : Set α)ᶜ := by simp [a.2.symm, b.2.symm]
    have hc_ab : c.1 ∈ ({a.1, b.1} : Set α)ᶜ := by
      simp [fun h => hca (Subtype.ext h), fun h => hcb (Subtype.ext h)]
    have hd_ab : d.1 ∈ ({a.1, b.1} : Set α)ᶜ := by
      simp [fun h => hda (Subtype.ext h), fun h => hdb (Subtype.ext h)]
    exact not_colorable_two_of_triangle (H.induce ({a.1, b.1} : Set α)ᶜ)
      (a := ⟨x, hx_ab⟩) (b := ⟨c.1, hc_ab⟩) (c := ⟨d.1, hd_ab⟩)
      (hx_univ c.1 c.2) (hx_univ d.1 d.2) hcd (hdbl2 hab)
  have hNx_deg : ∀ v ∈ Nx, ∃ w1 ∈ Nx, ∃ w2 ∈ Nx, w1 ≠ w2 ∧ H.Adj v w1 ∧ H.Adj v w2 := by
    intro v hv
    have hxv : H.Adj x v := (Finset.mem_filter.mp hv).2
    obtain ⟨c⟩ := hdbl2 hxv
    obtain ⟨w1, _, hxw1, hvw1, hc1⟩ := common_color_in_every_2col H hnot3 hxv c 0
    obtain ⟨w2, _, hxw2, hvw2, hc2⟩ := common_color_in_every_2col H hnot3 hxv c 1
    have hne : w1 ≠ w2 := by
      intro he
      have : (0 : Fin 2) = 1 := by
        rw [← hc1, ← hc2]
        congr 1
        exact Subtype.ext he
      omega
    exact ⟨w1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw1⟩,
           w2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw2⟩, hne, hvw1, hvw2⟩
  have hNx_tri : ∀ a ∈ Nx, ∀ b ∈ Nx, ∀ c ∈ Nx, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
    intro a ha b hb c hc ⟨hab, hbc, hac⟩
    exact not_colorable_two_of_triangle (H.induce (Nx : Set α))
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hac hbc hNx_bipartite
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hac, had, hbc, hbd, hab, hcd⟩ :=
    exists_disjoint_edges_of_min_deg_two H Nx
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩ hNx_deg hNx_tri
  have hx_ab : x ∈ ({a, b} : Set α)ᶜ := by
    simp [(Finset.mem_filter.mp ha).2.ne, (Finset.mem_filter.mp hb).2.ne]
  have hc_ab : c ∈ ({a, b} : Set α)ᶜ := by simp [hac.symm, hbc.symm]
  have hd_ab : d ∈ ({a, b} : Set α)ᶜ := by simp [had.symm, hbd.symm]
  exact not_colorable_two_of_triangle (H.induce ({a, b} : Set α)ᶜ)
    (a := ⟨x, hx_ab⟩) (b := ⟨c, hc_ab⟩) (c := ⟨d, hd_ab⟩)
    (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2 hcd (hdbl2 hab)

/-- Every neighborhood `N(u)` of a `K_5`-free, `5`-vertex-critical, double-critical `5`-chromatic
graph is `3`-colorable. -/
theorem nbr_three_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hfree : G.CliqueFree 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (5 : ℕ∞))
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    (u : Fin n) :
    (G.induce {z : Fin n | G.Adj u z}).Colorable 3 := by
  by_contra hnot3
  have hBnot4 : ¬ (G.induce (insert u {z : Fin n | G.Adj u z})).Colorable 4 := by
    intro h4
    exact hnot3 (colorable_nbr_of_apex_colorable G u (fun _ hz => hz) h4)
  have hu_univ : ∀ z : Fin n, z ≠ u → G.Adj u z := by
    intro z hzu
    by_contra hnu
    have hsub : insert u {w : Fin n | G.Adj u w} ⊆ ({z}ᶜ : Set (Fin n)) := by
      intro w hw hwz
      rcases hw with rfl | hw
      · exact hzu hwz.symm
      · exact hnu (hwz ▸ hw)
    obtain ⟨c⟩ := colorable_of_chromaticNumber_lt (G.induce ({z}ᶜ : Set (Fin n))) (by simpa using hcrit z)
    exact hBnot4 ⟨Coloring.mk (fun w => c ⟨w.1, hsub w.2⟩) (fun h => c.valid h)⟩
  let H := G.induce ({u}ᶜ : Set (Fin n))
  have hHnot3 : ¬ H.Colorable 3 := by
    intro ⟨c⟩
    apply not_colorable_four G hχ
    refine ⟨Coloring.mk (fun z => if hz : z = u then (3 : Fin 4) else ⟨(c ⟨z, hz⟩).val, by omega⟩) ?_⟩
    intro a b hab
    by_cases ha : a = u
    · subst ha; simp only [dif_pos, dif_neg hab.ne.symm]; intro he; have := congrArg Fin.val he; omega
    by_cases hb : b = u
    · subst hb; simp only [dif_neg ha, dif_pos]; intro he; have := congrArg Fin.val he; omega
    simp only [dif_neg ha, dif_neg hb]
    intro he; have := congrArg Fin.val he; exact c.valid hab (Fin.ext this)
  have hHfree4 : H.CliqueFree 4 := by
    intro Q hQ
    let Q' : Finset (Fin n) := insert u (Q.map ⟨Subtype.val, Subtype.val_injective⟩)
    have huQ : u ∉ Q.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hu; obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp hu; exact hz rfl
    have hQ'card : Q'.card = 5 := by
      rw [Finset.card_insert_of_notMem huQ, Finset.card_map, hQ.2]
    have hQ'cl : G.IsClique (Q' : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Q', Finset.mem_coe, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
      rcases ha with rfl | ⟨⟨a, ha'⟩, haQ, rfl⟩ <;>
        rcases hb with rfl | ⟨⟨b, hb'⟩, hbQ, rfl⟩
      · exact absurd rfl hab
      · exact hu_univ b hb'
      · exact (hu_univ a ha').symm
      · exact hQ.1 haQ hbQ (fun he => hab (congrArg Subtype.val he))
    exact hfree Q' ⟨hQ'cl, hQ'card⟩
  have hHcrit4 : ∀ v : ({u}ᶜ : Set (Fin n)), (H.induce ({v}ᶜ : Set ({u}ᶜ : Set (Fin n)))).Colorable 3 := by
    intro v
    have hcol4 := colorable_of_chromaticNumber_lt (G.induce ({v.1}ᶜ : Set (Fin n))) (by simpa using hcrit v.1)
    let S : Set (Fin n) := {z | z ≠ u ∧ z ≠ v.1}
    have hsub : insert u S ⊆ ({v.1}ᶜ : Set (Fin n)) := by
      intro z hz
      rcases hz with rfl | hz
      · exact v.2.symm
      · exact hz.2
    obtain ⟨c4⟩ := hcol4
    have hS3 : (G.induce S).Colorable 3 :=
      colorable_nbr_of_apex_colorable G u (fun z hz => hu_univ z hz.1)
        ⟨Coloring.mk (fun z => c4 ⟨z.1, hsub z.2⟩) (fun h => c4.valid h)⟩
    obtain ⟨c3⟩ := hS3
    exact ⟨Coloring.mk (fun z => c3 ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩) (fun h => c3.valid h)⟩
  have hHdbl2 : ∀ {a b : ({u}ᶜ : Set (Fin n))}, H.Adj a b →
      (H.induce ({a, b} : Set ({u}ᶜ : Set (Fin n)))ᶜ).Colorable 2 := by
    intro a b hab
    let S : Set (Fin n) := {z | z ≠ u ∧ z ≠ a.1 ∧ z ≠ b.1}
    have hsub : insert u S ⊆ ({a.1, b.1} : Set (Fin n))ᶜ := by
      intro z hz
      rcases hz with rfl | hz
      · simp [a.2.symm, b.2.symm]
      · simp [hz.2.1, hz.2.2]
    obtain ⟨c3⟩ := hdbl hab
    have hS2 : (G.induce S).Colorable 2 :=
      colorable_nbr_of_apex_colorable G u (fun z hz => hu_univ z hz.1)
        ⟨Coloring.mk (fun z => c3 ⟨z.1, hsub z.2⟩) (fun h => c3.valid h)⟩
    obtain ⟨c2⟩ := hS2
    exact ⟨Coloring.mk (fun z => c2 ⟨z.1.1, z.1.2,
      fun h => z.2 (Or.inl (Subtype.ext h)), fun h => z.2 (Or.inr (Subtype.ext h))⟩)
      (fun h => c2.valid h)⟩
  exact no_double_critical_four_k4_free H hHnot3 hHfree4 hHcrit4 hHdbl2

/-! ## Residual hypothesis and reduction theorem -/

/-- Residual hypothesis for the `k = 5` double-critical branch, strengthened with all five
unconditionally proved structural invariants. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (5 : ℕ∞) →
    G.CliqueFree 5 →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (5 : ℕ∞)) →
    (∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3) →
    (∀ {u v : Fin n}, G.Adj u v →
      ∀ c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ a : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
          G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = a) →
    (∀ {u v : Fin n}, G.Adj u v →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card) →
    (∀ u : Fin n, 6 ≤ (Finset.univ.filter (G.Adj u)).card) →
    (∀ {u v : Fin n}, G.Adj u v →
      (G.induce {z : Fin n | G.Adj u z ∧ G.Adj v z}).Colorable 2) →
    (∀ u : Fin n, (G.induce {z : Fin n | G.Adj u z}).Colorable 3) →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (2 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (4 : ℕ∞)

theorem main : H1 → OMA.R_Erdos628_erdos_628_R1_H1_R1.H2 := by
  intro h1
  unfold OMA.R_Erdos628_erdos_628_R1_H1_R1.H2
  intro n k G hχ hfree hcrit hk
  subst hk
  by_contra hbad
  have hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3 :=
    fun huv => colorable_three_of_edge_compl G (by simpa using hbad) huv
  have h1_inv := fun {u v : Fin n} (huv : G.Adj u v) =>
    common_color_in_every_3col G (by simpa using hχ) huv
  have h2_inv := fun {u v : Fin n} (huv : G.Adj u v) =>
    common_nbr_card_ge_three G (by simpa using hχ) hdbl huv
  have h3_inv := fun u : Fin n =>
    min_deg_ge_six G (by simpa using hχ) hfree (by simpa using hcrit) hdbl u
  have h4_inv := fun {u v : Fin n} (huv : G.Adj u v) =>
    common_nbr_bipartite G hfree hdbl huv
  have h5_inv := fun u : Fin n =>
    nbr_three_colorable G (by simpa using hχ) hfree (by simpa using hcrit) hdbl u
  exact hbad (by simpa using h1 n G (by simpa using hχ) hfree (by simpa using hcrit)
    hdbl h1_inv h2_inv h3_inv h4_inv h5_inv)

end OMA.R_Erdos628_erdos_628_R1_H1_R1_H2_R1
