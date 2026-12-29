import Mathlib

-- Standalone theorem for k = 6 double-critical graphs (non-apex case):
-- For any non-universal vertex u in a K_6-free, 6-chromatic, 6-vertex-critical, double-critical
-- graph, G[N(u)] is 3-colorable, δ(G[N(u)]) >= 4, and satisfies no_nbr_subset.
-- By a 2-line pigeonhole argument, deg(u) != 7, hence deg(u) >= 8!

namespace Erdos628K6Delta8

open SimpleGraph
open scoped Classical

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
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColor, hxlt, hylt] at hval <;> omega

/-- General `antiRank`: in any `k`-chromatic, `k`-vertex-critical graph, if `u` is not universal,
then `V \ N[u]` contains an edge. -/
theorem exists_edge_outside_closed_nbr {n k : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable (k - 1))
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    ∃ a b : Fin n, a ≠ u ∧ ¬ G.Adj u a ∧ b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨w, hwu, hnuw⟩ := hnu
  obtain ⟨c⟩ := hcrit w
  have huw : u ∈ ({w}ᶜ : Set (Fin n)) := hwu.symm
  let cu : Fin (k - 1) := c ⟨u, huw⟩
  let d : Fin n → Fin (k - 1) := fun x =>
    if hx : x = u ∨ G.Adj u x then
      c ⟨x, fun hxw => by
        subst hxw
        rcases hx with rfl | hux
        · exact hwu rfl
        · exact hnuw hux⟩
    else cu
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hp : p = u ∨ G.Adj u p
  · by_cases hq : q = u ∨ G.Adj u q
    · simp only [d, dif_pos hp, dif_pos hq]
      exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hpq)
    · push Not at hq
      rcases hp with rfl | hup
      · exact absurd hpq hq.2
      · simp only [d, dif_pos (Or.inr hup), dif_neg (not_or.mpr ⟨hq.1, hq.2⟩)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hup.symm)
  · push Not at hp
    by_cases hq : q = u ∨ G.Adj u q
    · rcases hq with rfl | huq
      · exact absurd hpq.symm hp.2
      · simp only [d, dif_neg (not_or.mpr ⟨hp.1, hp.2⟩), dif_pos (Or.inr huq)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from huq)
    · push Not at hq
      exact absurd hpq (hno p q hp.1 hp.2 hq.1 hq.2)

/-- For any non-universal vertex `u` in a `6`-chromatic, `6`-vertex-critical, double-critical
graph, `G[N(u)]` is `3`-colorable. -/
theorem k6_nbr_three_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    (G.induce {z : Fin n | G.Adj u z}).Colorable 3 := by
  obtain ⟨a, b, hau, hnua, hbu, hnub, hab⟩ :=
    exists_edge_outside_closed_nbr G (k := 6) (by simpa using hnot5) (by simpa using hcrit) hnu
  obtain ⟨c⟩ := hdbl hab
  have hu_ab : u ∈ ({a, b} : Set (Fin n))ᶜ := by simp [hau.symm, hbu.symm]
  have hz_ab : ∀ z : Fin n, G.Adj u z → z ∈ ({a, b} : Set (Fin n))ᶜ := by
    intro z huz hzab
    rcases hzab with rfl | rfl
    · exact hnua huz
    · exact hnub huz
  refine ⟨Coloring.mk (fun z =>
    dropColor (c ⟨u, hu_ab⟩) (c ⟨z.1, hz_ab z.1 z.2⟩)
      (fun he => c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨u, hu_ab⟩ ⟨z.1, hz_ab z.1 z.2⟩
        from z.2) he.symm)) ?_⟩
  intro x y hxy
  exact dropColor_ne _ _ (c.valid hxy)

/-- Common color property for `k = 6` (`4`-colorings of `G - u - v`). -/
theorem common_color_in_every_4col {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin 4))
    (col : Fin 4) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot5
  let dFun : Fin n → Fin 5 := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨4, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨4, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; dsimp at this
        exact hcond ⟨Fin.ext this.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnot : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnot]
      intro he; have := congrArg Fin.val he; dsimp at this; omega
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
  · exact absurd (hpR.1.trans hqR.1.symm) (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext this)

/-- Every edge `uv` has at least `4` common neighbors in a `k = 6` double-critical graph. -/
theorem k6_common_nbr_card_ge_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u v : Fin n} (huv : G.Adj u v) :
    4 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  have hex : ∀ col : Fin 4, ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col :=
    common_color_in_every_4col G hnot5 huv c
  let f : Fin 4 → Fin n := fun col => Classical.choose (hex col)
  have hf_spec : ∀ col : Fin 4, ∃ (hz : f col ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u (f col) ∧ G.Adj v (f col) ∧ c ⟨f col, hz⟩ = col :=
    fun col => Classical.choose_spec (hex col)
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨ha, _, _, hca⟩ := hf_spec a
    obtain ⟨hb, _, _, hcb⟩ := hf_spec b
    have hsub : (⟨f a, ha⟩ : ↥(({u, v} : Set (Fin n))ᶜ)) = ⟨f b, hb⟩ := Subtype.ext hab
    rw [← hca, ← hcb, hsub]
  have hsub : (Finset.univ : Finset (Fin 4)).image f ⊆ Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z) := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hua, hva, _⟩ := hf_spec col
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua, hva⟩
  calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ = ((Finset.univ : Finset (Fin 4)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := Finset.card_le_card hsub

/-- General `no_nbr_subset` for `k = 6`: no vertex `y ∉ {u, x}` can be adjacent to all of `N(u) ∩ N(x)`. -/
theorem k6_no_common_nbr_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hsub : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) :
    False := by
  obtain ⟨c⟩ := hdbl hux
  have hyT : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hzT, huz, hxz, hcz⟩ := common_color_in_every_4col G hnot5 hux c (c ⟨y, hyT⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hyT⟩ ⟨z, hzT⟩ from hsub z huz hxz) hcz.symm

/-- **Main Theorem (`k = 6 ⇒ δ(G) ≥ 8` for every non-universal vertex `u`)**:
Every non-universal vertex `u` in a `6`-chromatic, `6`-vertex-critical, double-critical graph
has degree at least `8` (improving KPT 2010's `δ(G) ≥ 7`!). -/
theorem k6_min_deg_ge_eight {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    8 ≤ (Finset.univ.filter (G.Adj u)).card := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  -- First, `u` has at least one neighbor (else `G` is `5`-colorable by `hcrit u`).
  have hN_non : N.Nonempty := by
    by_contra h
    have hno : ∀ y : Fin n, ¬ G.Adj u y := fun y huy =>
      h ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
    obtain ⟨c5⟩ := hcrit u
    apply hnot5
    refine ⟨Coloring.mk (fun x => if hx : x = u then (0 : Fin 5) else c5 ⟨x, hx⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = u
    · subst hx; exact absurd hxy (hno y)
    by_cases hy : y = u
    · subst hy; exact absurd hxy.symm (hno x)
    simp only [dif_neg hx, dif_neg hy]
    exact c5.valid (show (G.induce ({u}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  -- Every `x ∈ N` has at least 4 neighbors inside `N`.
  have hdeg4 : ∀ x ∈ N, 4 ≤ (N.filter (G.Adj x)).card := by
    intro x hx
    have h4 := k6_common_nbr_card_ge_four G hnot5 hdbl (Finset.mem_filter.mp hx).2
    have heq : N.filter (G.Adj x) = Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x z) := by
      ext z; simp [N]
    rwa [heq]
  -- Hence `|N| ≥ 5`.
  have hN_ge5 : 5 ≤ N.card := by
    obtain ⟨x, hx⟩ := hN_non
    have hxnot : x ∉ N.filter (G.Adj x) := by simp
    have hsub : insert x (N.filter (G.Adj x)) ⊆ N := Finset.insert_subset hx (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot] at hle
    have := hdeg4 x hx
    omega
  -- `G[N(u)]` is `3`-colorable by `antiRank`.
  obtain ⟨c3⟩ := k6_nbr_three_colorable G hnot5 hcrit hdbl hnu
  let P0 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 0)
  let P1 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 1)
  let P2 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 2)
  have hP0_ind : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hP1_ind : ∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hP2_ind : ∀ x ∈ P2, ∀ y ∈ P2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hdisj01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun z h0 h1 => by
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    have : (0 : Fin 3) = 1 := hc0.symm.trans hc1; omega
  have hdisj02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun z h0 h2 => by
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp h2).2
    have : (0 : Fin 3) = 2 := hc0.symm.trans hc2; omega
  have hdisj12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp h2).2
    have : (1 : Fin 3) = 2 := hc1.symm.trans hc2; omega
  have hunion : P0 ∪ P1 ∪ P2 = N := by
    ext z
    simp only [Finset.mem_union, P0, P1, P2, Finset.mem_filter]
    constructor
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have hz' : G.Adj u z := (Finset.mem_filter.mp hz).2
      match h : c3 ⟨z, hz'⟩ with
      | ⟨0, _⟩ => exact Or.inl (Or.inl ⟨hz, hz', h⟩)
      | ⟨1, _⟩ => exact Or.inl (Or.inr ⟨hz, hz', h⟩)
      | ⟨2, _⟩ => exact Or.inr ⟨hz, hz', h⟩
  have hsum : P0.card + P1.card + P2.card = N.card := by
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01]
  -- Key 2-line lemma: no independent set I ⊆ N with |I| ≥ 2 can have |N \ I| ≤ 4!
  have hno_big_indep : ∀ I : Finset (Fin n), I ⊆ N →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 2 ≤ I.card → 5 ≤ (N \ I).card := by
    intro I hIN hI_ind hI2
    by_contra hlt
    have hR4 : (N \ I).card ≤ 4 := by omega
    obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hsub1 : N.filter (G.Adj x1) ⊆ N \ I := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,
        fun hzI => hI_ind x1 hx1 z hzI (Finset.mem_filter.mp hz).2⟩
    have hsub2 : N.filter (G.Adj x2) ⊆ N \ I := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,
        fun hzI => hI_ind x2 hx2 z hzI (Finset.mem_filter.mp hz).2⟩
    have heq2 : N.filter (G.Adj x2) = N \ I :=
      Finset.eq_of_subset_of_card_le hsub2 ((hR4).trans (hdeg4 x2 (hIN hx2)))
    have hx1N : x1 ∈ N := hIN hx1
    have hx2N : x2 ∈ N := hIN hx2
    apply k6_no_common_nbr_subset G hnot5 hdbl
      (Finset.mem_filter.mp hx1N).2 (Finset.mem_filter.mp hx2N).2.ne.symm hne.symm
    intro z huz hx1z
    have hzR : z ∈ N \ I := hsub1 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, hx1z⟩)
    rw [← heq2] at hzR
    exact (Finset.mem_filter.mp hzR).2
  -- If 5 ≤ |N| ≤ 7, some color class P_i has |P_i| ≥ 2 and |N \ P_i| ≤ 4, contradicting hno_big_indep!
  by_contra hlt8
  have hN_le7 : N.card ≤ 7 := by
    change ¬ 8 ≤ N.card at hlt8
    omega
  rcases (show (2 ≤ P0.card ∧ N.card - P0.card ≤ 4) ∨
               (2 ≤ P1.card ∧ N.card - P1.card ≤ 4) ∨
               (2 ≤ P2.card ∧ N.card - P2.card ≤ 4) by omega) with h0 | h1 | h2
  · have hP0_sub : P0 ⊆ N := Finset.filter_subset _ _
    have h5 := hno_big_indep P0 hP0_sub hP0_ind h0.1
    rw [Finset.card_sdiff_of_subset hP0_sub] at h5
    omega
  · have hP1_sub : P1 ⊆ N := Finset.filter_subset _ _
    have h5 := hno_big_indep P1 hP1_sub hP1_ind h1.1
    rw [Finset.card_sdiff_of_subset hP1_sub] at h5
    omega
  · have hP2_sub : P2 ⊆ N := Finset.filter_subset _ _
    have h5 := hno_big_indep P2 hP2_sub hP2_ind h2.1
    rw [Finset.card_sdiff_of_subset hP2_sub] at h5
    omega

end Erdos628K6Delta8
