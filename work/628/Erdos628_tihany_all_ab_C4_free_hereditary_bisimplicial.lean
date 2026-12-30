import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for ALL `(s, t)` on `C_4`-free graphs with hereditary
bisimplicial vertices (hence ALL even-hole-free graphs)

**Main theorem (`tihany_C4free_hereditary_bisimplicial`, ALL `s, t ≥ 2`, ALL `n`)**: let `G` be a
graph on `Fin n` with no induced `C_4`, such that every non-empty vertex set `S` contains a vertex
whose neighbourhood inside `S` is the union of two cliques. If `¬ G.Colorable (s + t - 2)` and
`G` has no `K_{s+t-1}`, then `G` has vertex-disjoint induced subgraphs of chromatic number `≥ s` and
`≥ t`.

By Chudnovsky–Seymour (JCTB 2023), every non-empty even-hole-free graph has a bisimplicial vertex.
Even-hole-free graphs are `C_4`-free and closed under induced subgraphs. So this covers every
even-hole-free graph, for every `(s, t)` (Z.-X. Song, arXiv 2607.20376, 2026).

Proof:
* `tihany_clique` (Song, Lemma 2.1): if `K` is a clique in a non-`(|K| + r - 1)`-colourable `G[S]`
  with no `K_{|K|+r}`, and the common neighbours of `K` in `S` form a clique, then
  `G[S \ K]` is not `r`-colourable.
* Take a minimal non-`(s + t - 2)`-colourable `S`. It has minimum degree `≥ s + t - 2`. Take a
  bisimplicial vertex `v` with `N_S(v) = X ⊔ Y`, `|X| ≥ |Y|`, so `|X| ≥ s - 1`.
* `C_4`-freeness nests the sets `N_Y(a)` for `a ∈ X`. For `a₀ ∈ X` with smallest `N_Y(a₀)`, every
  `a ∈ X` is complete to `N_Y(a₀)`. So `K = {v} ∪ K'` (`a₀ ∈ K' ⊆ X`, `|K'| = s - 1`) has its
  common neighbours inside the clique `X ∪ N_Y(a₀)`. This splits `G` as `K` versus the rest.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyC4FreeBisimplicial

variable {n : ℕ}

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

lemma colN_of_induce (G : SimpleGraph (Fin n)) {T : Set (Fin n)} {S : Finset (Fin n)}
    (hST : ∀ x ∈ S, x ∈ T) {k : ℕ} (h : (G.induce T).Colorable k) : ColN G S k := by
  obtain ⟨C⟩ := h
  refine ⟨fun v => if hv : v ∈ T then (C ⟨v, hv⟩).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos (hST v hv)]
    exact (C _).isLt
  · intro a ha b hb hab
    simp only [dif_pos (hST a ha), dif_pos (hST b hb)]
    intro e
    exact C.valid (show (G.induce T).Adj ⟨a, hST a ha⟩ ⟨b, hST b hb⟩ from hab) (Fin.ext e)

lemma colorable_of_colN_univ (G : SimpleGraph (Fin n)) {k : ℕ} (h : ColN G Finset.univ k) :
    G.Colorable k := by
  obtain ⟨c, hb, hp⟩ := h
  exact ⟨Coloring.mk (fun v => ⟨c v, hb v (Finset.mem_univ v)⟩)
    (fun {a b} hab e => hp a (Finset.mem_univ a) b (Finset.mem_univ b) hab (congrArg Fin.val e))⟩

/-- A proper colouring with values `< k + 1` that never uses the value `i0 ≤ k` compresses to `k`
colours. -/
lemma colN_compress (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (g : Fin n → ℕ) (k i0 : ℕ)
    (hi0 : i0 ≤ k) (hlt : ∀ v ∈ S, g v < k + 1) (hne : ∀ v ∈ S, g v ≠ i0)
    (hp : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → g a ≠ g b) : ColN G S k := by
  refine ⟨fun v => if g v < i0 then g v else g v - 1, ?_, ?_⟩
  · intro v hv
    have := hlt v hv
    have := hne v hv
    dsimp only
    split_ifs <;> omega
  · intro a ha b hb hab
    have h1 := hp a ha b hb hab
    have := hne a ha
    have := hne b hb
    dsimp only
    split_ifs <;> omega

/-- **Song, Lemma 2.1 (Tihany cliques)**: a clique whose common neighbourhood is a clique cannot be
removed while keeping the chromatic number low. -/
lemma tihany_clique (G : SimpleGraph (Fin n)) (S K : Finset (Fin n)) (_hKS : K ⊆ S) (r : ℕ)
    (hr : 1 ≤ r) (hKcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (hnot : ¬ ColN G S (K.card + r - 1)) (hcf : G.CliqueFree (K.card + r))
    (hNc : ∀ x ∈ S, x ∉ K → (∀ a ∈ K, G.Adj x a) → ∀ y ∈ S, y ∉ K → (∀ a ∈ K, G.Adj y a) →
      x ≠ y → G.Adj x y) :
    ¬ ColN G (S \ K) r := by
  rintro ⟨c, hcb, hcp⟩
  have hwit : ∀ i < r, ∃ w ∈ S \ K, c w = i ∧ ∀ a ∈ K, G.Adj w a := by
    by_contra hno
    push Not at hno
    obtain ⟨i0, hi0, hno⟩ := hno
    apply hnot
    let e := K.equivFin
    let idx : Fin n → ℕ := fun x => if h : x ∈ K then (e ⟨x, h⟩).val else 0
    have hidx_lt : ∀ x ∈ K, idx x < K.card := fun x hx => by
      simp only [idx, dif_pos hx]
      exact (e _).isLt
    have hidx_inj : ∀ x ∈ K, ∀ y ∈ K, idx x = idx y → x = y := by
      intro x hx y hy h
      simp only [idx, dif_pos hx, dif_pos hy] at h
      have := e.injective (Fin.ext h)
      exact congrArg Subtype.val this
    let miss : Fin n → Fin n := fun w => if h : ∃ a ∈ K, ¬ G.Adj w a then h.choose else w
    have hmiss : ∀ w ∈ S \ K, c w = i0 → miss w ∈ K ∧ ¬ G.Adj w (miss w) := by
      intro w hw hcw
      have h := hno w hw hcw
      simp only [miss, dif_pos h]
      exact h.choose_spec
    let tgt : Fin n → Fin n := fun x => if x ∈ K then x else miss x
    let mv : Fin n → Prop := fun x => x ∈ K ∨ c x = i0
    let g : Fin n → ℕ := fun x => if mv x then r + idx (tgt x) else c x
    have hg : ∀ x, g x = if mv x then r + idx (tgt x) else c x := fun x => rfl
    have htgt_in : ∀ x ∈ K, tgt x = x := fun x hx => by simp only [tgt, if_pos hx]
    have htgt_out : ∀ x, x ∉ K → tgt x = miss x := fun x hx => by simp only [tgt, if_neg hx]
    have hSK : ∀ x ∈ S, x ∉ K → x ∈ S \ K := fun x hx hxK => Finset.mem_sdiff.mpr ⟨hx, hxK⟩
    have htgtK : ∀ x ∈ S, mv x → tgt x ∈ K := by
      intro x hx hmv
      by_cases hxK : x ∈ K
      · rw [htgt_in x hxK]; exact hxK
      · rw [htgt_out x hxK]
        exact (hmiss x (hSK x hx hxK) (hmv.resolve_left hxK)).1
    apply colN_compress G S g (K.card + r - 1) i0 (by omega)
    · intro x hx
      rw [hg x]
      split_ifs with hmv
      · have := hidx_lt _ (htgtK x hx hmv); omega
      · have hxK : x ∉ K := fun h => hmv (Or.inl h)
        have := hcb x (hSK x hx hxK); omega
    · intro x hx
      rw [hg x]
      split_ifs with hmv
      · omega
      · exact fun h => hmv (Or.inr h)
    · intro x hx y hy hxy heq
      rw [hg x, hg y] at heq
      by_cases hmx : mv x <;> by_cases hmy : mv y
      · rw [if_pos hmx, if_pos hmy] at heq
        have ht := hidx_inj _ (htgtK x hx hmx) _ (htgtK y hy hmy) (by omega)
        by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
        · rw [htgt_in x hxK, htgt_in y hyK] at ht
          exact hxy.ne ht
        · rw [htgt_in x hxK, htgt_out y hyK] at ht
          have := (hmiss y (hSK y hy hyK) (hmy.resolve_left hyK)).2
          rw [← ht] at this
          exact this hxy.symm
        · rw [htgt_out x hxK, htgt_in y hyK] at ht
          have := (hmiss x (hSK x hx hxK) (hmx.resolve_left hxK)).2
          rw [ht] at this
          exact this hxy
        · exact hcp x (hSK x hx hxK) y (hSK y hy hyK) hxy
            ((hmx.resolve_left hxK).trans (hmy.resolve_left hyK).symm)
      · rw [if_pos hmx, if_neg hmy] at heq
        have hyK : y ∉ K := fun h => hmy (Or.inl h)
        have := hcb y (hSK y hy hyK)
        omega
      · rw [if_neg hmx, if_pos hmy] at heq
        have hxK : x ∉ K := fun h => hmx (Or.inl h)
        have := hcb x (hSK x hx hxK)
        omega
      · rw [if_neg hmx, if_neg hmy] at heq
        have hxK : x ∉ K := fun h => hmx (Or.inl h)
        have hyK : y ∉ K := fun h => hmy (Or.inl h)
        exact hcp x (hSK x hx hxK) y (hSK y hy hyK) hxy heq
  obtain ⟨w0, _⟩ := hwit 0 hr
  have : Nonempty (Fin n) := ⟨w0⟩
  choose! w hwS hwc hwK using hwit
  have hwinj : Set.InjOn w ↑(Finset.range r) := by
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [← hwc i hi', ← hwc j hj', h]
  have hdisj : Disjoint K ((Finset.range r).image w) := by
    rw [Finset.disjoint_left]
    intro x hxK hxW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxW
    exact (Finset.mem_sdiff.mp (hwS i (Finset.mem_range.mp hi))).2 hxK
  apply hcf (K ∪ (Finset.range r).image w)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp (Finset.mem_coe.1 hx) with hxK | hxW <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.1 hy) with hyK | hyW
    · exact hKcl x hxK y hyK hxy
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyW
      exact (hwK j (Finset.mem_range.mp hj) x hxK).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxW
      exact hwK i (Finset.mem_range.mp hi) y hyK
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxW
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyW
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hiS := Finset.mem_sdiff.mp (hwS i hi')
      have hjS := Finset.mem_sdiff.mp (hwS j hj')
      exact hNc _ hiS.1 hiS.2 (hwK i hi') _ hjS.1 hjS.2 (hwK j hj') hxy
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hwinj, Finset.card_range]

/-- **Song (2026), Theorem 1.4, the case `s ≤ t`.** -/
theorem tihany_C4free_bisimplicial_le {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (G : SimpleGraph (Fin n))
    (hC4 : ∀ x z w y : Fin n, x ≠ w → z ≠ y → G.Adj x z → G.Adj z w → G.Adj w y → G.Adj y x →
      ¬ G.Adj x w → ¬ G.Adj z y → False)
    (hbis : ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∃ A B : Finset (Fin n),
      (∀ u, (u ∈ S ∧ G.Adj v u) ↔ (u ∈ A ∨ u ∈ B)) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b))
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  -- a minimal non-`(s + t - 2)`-colourable vertex set `S`
  have hex : ∃ m, ∃ S : Finset (Fin n), S.card = m ∧ ¬ ColN G S (s + t - 2) :=
    ⟨n, Finset.univ, by simp, fun h => hnot (colorable_of_colN_univ G h)⟩
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hex
  have hSmin : ∀ v ∈ S, ColN G (S.erase v) (s + t - 2) := by
    intro v hv
    by_contra h
    have hlt : (S.erase v).card < Nat.find hex := by
      rw [Finset.card_erase_of_mem hv]
      have := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    exact Nat.find_min hex hlt ⟨S.erase v, rfl, h⟩
  -- minimum degree `≥ s + t - 2` inside `S`
  have hdeg : ∀ v ∈ S, s + t - 2 ≤ (S.filter (G.Adj v)).card := by
    intro v hv
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hcb, hcp⟩ := hSmin v hv
    have hU : ((S.filter (G.Adj v)).image c).card < (Finset.range (s + t - 2)).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨j, hj, hjU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
    apply hSnot
    refine ⟨Function.update c v j, ?_, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · rw [hxv, Function.update_self]
        exact Finset.mem_range.mp hj
      · rw [Function.update_of_ne hxv]
        exact hcb x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    · intro a ha b hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact absurd (hav.trans hbv.symm) hab.ne
      · rw [hav, Function.update_self, Function.update_of_ne hbv]
        intro e
        apply hjU
        rw [e]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hb, by rw [← hav]; exact hab⟩)
      · rw [hbv, Function.update_self, Function.update_of_ne hav]
        intro e
        apply hjU
        rw [← e]
        exact Finset.mem_image_of_mem c
          (Finset.mem_filter.mpr ⟨ha, by rw [← hbv]; exact hab.symm⟩)
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hcp a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hSnot
    rw [h]
    exact ⟨fun _ => 0, fun v hv => absurd hv (Finset.notMem_empty v),
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  -- a bisimplicial vertex `v`, with `N_S(v) = X ⊔ Y`, `|Y| ≤ |X|`
  obtain ⟨v, hvS, A0, B0, hAB0, hA0, hB0⟩ := hbis S hSne
  obtain ⟨X, Y, hXY, hX, hY, hdisj, hYX⟩ : ∃ X Y : Finset (Fin n),
      (∀ u, (u ∈ S ∧ G.Adj v u) ↔ (u ∈ X ∨ u ∈ Y)) ∧
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∧ (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → G.Adj a b) ∧
      Disjoint X Y ∧ Y.card ≤ X.card := by
    have hB' : ∀ a ∈ B0 \ A0, ∀ b ∈ B0 \ A0, a ≠ b → G.Adj a b := fun a ha b hb hab =>
      hB0 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab
    have hiff : ∀ u, (u ∈ S ∧ G.Adj v u) ↔ (u ∈ A0 ∨ u ∈ B0 \ A0) := by
      intro u
      rw [hAB0 u, Finset.mem_sdiff]
      tauto
    by_cases hc : (B0 \ A0).card ≤ A0.card
    · exact ⟨A0, B0 \ A0, hiff, hA0, hB', Finset.disjoint_sdiff, hc⟩
    · exact ⟨B0 \ A0, A0, fun u => by rw [hiff u]; tauto, hB', hA0, Finset.sdiff_disjoint,
        by omega⟩
  have hXN : ∀ a ∈ X, a ∈ S ∧ G.Adj v a := fun a ha => (hXY a).mpr (Or.inl ha)
  have hYN : ∀ a ∈ Y, a ∈ S ∧ G.Adj v a := fun a ha => (hXY a).mpr (Or.inr ha)
  have hNv : S.filter (G.Adj v) = X ∪ Y := by
    ext u
    rw [Finset.mem_filter, Finset.mem_union]
    exact hXY u
  have hcardN : (S.filter (G.Adj v)).card = X.card + Y.card := by
    rw [hNv, Finset.card_union_of_disjoint hdisj]
  have hXcard : s - 1 ≤ X.card := by
    have := hdeg v hvS
    omega
  -- `C_4`-freeness: the vertex `a₀ ∈ X` with fewest `Y`-neighbours is dominated
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0X, ha0min⟩ :=
    Finset.exists_min_image X (fun a => (Y.filter (G.Adj a)).card) hXne
  have hchain : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a0 b → G.Adj a b := by
    intro a ha b hb hab0
    by_contra hab
    have ha0a : a0 ≠ a := fun e => hab (by rw [← e]; exact hab0)
    have hle := ha0min a ha
    obtain ⟨w, hwY, hwa, hwa0⟩ : ∃ w ∈ Y, G.Adj a w ∧ ¬ G.Adj a0 w := by
      by_contra hno
      push Not at hno
      have hsub : Y.filter (G.Adj a) ⊆ (Y.filter (G.Adj a0)).erase b := by
        intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_erase.mpr ⟨fun e => hab (by rw [← e]; exact hx.2), ?_⟩
        exact Finset.mem_filter.mpr ⟨hx.1, hno x hx.1 hx.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hab0⟩)] at h1
      have h2 : 0 < (Y.filter (G.Adj a0)).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hab0⟩⟩
      omega
    have hbw : b ≠ w := fun e => hwa0 (by rw [← e]; exact hab0)
    exact hC4 a0 b w a
      (fun e => Finset.disjoint_left.mp hdisj ha0X (by rw [e]; exact hwY))
      (fun e => Finset.disjoint_left.mp hdisj ha (by rw [← e]; exact hb))
      hab0 (hY b hb w hwY hbw) hwa.symm (hX a ha a0 ha0X (Ne.symm ha0a)) hwa0
      (fun h => hab h.symm)
  -- the Tihany clique `K = {v} ∪ K'`
  obtain ⟨K', hK'1, hK'X, hK'card⟩ := Finset.exists_subsuperset_card_eq
    (show ({a0} : Finset (Fin n)) ⊆ X from Finset.singleton_subset_iff.mpr ha0X)
    (by rw [Finset.card_singleton]; omega) hXcard
  have ha0K' : a0 ∈ K' := hK'1 (Finset.mem_singleton_self a0)
  have hvK' : v ∉ K' := fun h => G.loopless.irrefl v (hXN v (hK'X h)).2
  set K := insert v K' with hKdef
  have hKcard : K.card = s := by
    rw [hKdef, Finset.card_insert_of_notMem hvK', hK'card]
    omega
  have hKS : K ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hvS
    · exact (hXN x (hK'X hx')).1
  have hKcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact (hXN b (hK'X hb')).2
    · exact (hXN a (hK'X ha')).2.symm
    · exact hX a (hK'X ha') b (hK'X hb') hab
  have hNcK : ∀ x ∈ S, x ∉ K → (∀ a ∈ K, G.Adj x a) → x ∈ X ∨ (x ∈ Y ∧ G.Adj a0 x) := by
    intro x hx _ hxK
    have hvx : G.Adj v x := (hxK v (Finset.mem_insert_self v K')).symm
    rcases (hXY x).mp ⟨hx, hvx⟩ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (hxK a0 (Finset.mem_insert_of_mem ha0K')).symm⟩
  have hNc : ∀ x ∈ S, x ∉ K → (∀ a ∈ K, G.Adj x a) → ∀ y ∈ S, y ∉ K →
      (∀ a ∈ K, G.Adj y a) → x ≠ y → G.Adj x y := by
    intro x hx hxK hxA y hy hyK hyA hxy
    rcases hNcK x hx hxK hxA with hx' | ⟨hxY, hx0⟩ <;>
      rcases hNcK y hy hyK hyA with hy' | ⟨hyY, hy0⟩
    · exact hX x hx' y hy' hxy
    · exact hchain x hx' y hyY hy0
    · exact (hchain y hy' x hxY hx0).symm
    · exact hY x hxY y hyY hxy
  have hT := tihany_clique G S K hKS (t - 1) (by omega) hKcl
    (by rw [hKcard, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hSnot)
    (by rw [hKcard, show s + (t - 1) = s + t - 1 by omega]; exact hcf) hNc
  refine ⟨(K : Set (Fin n)), (K : Set (Fin n))ᶜ, disjoint_compl_right, ?_, ?_⟩
  · intro h
    obtain ⟨c, hcb, hcp⟩ := colN_of_induce G (S := K) (fun x hx => hx) h
    have hlt : (Finset.range (s - 1)).card < K.card := by
      rw [Finset.card_range, hKcard]
      omega
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := c) (fun a ha => Finset.mem_range.mpr (hcb a ha))
    exact hcp x hx y hy (hKcl x hx y hy hxy) hc
  · intro h
    exact hT (colN_of_induce G (fun x hx => by simpa using (Finset.mem_sdiff.mp hx).2) h)

/-- **Erdős–Lovász Tihany for ALL `(s, t)` on `C_4`-free graphs whose induced subgraphs all have a
bisimplicial vertex** (Song 2026, Theorem 1.4; ALL `n`). With Chudnovsky–Seymour this covers every
even-hole-free graph. -/
theorem tihany_C4free_hereditary_bisimplicial {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (G : SimpleGraph (Fin n))
    (hC4 : ∀ x z w y : Fin n, x ≠ w → z ≠ y → G.Adj x z → G.Adj z w → G.Adj w y → G.Adj y x →
      ¬ G.Adj x w → ¬ G.Adj z y → False)
    (hbis : ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, ∃ A B : Finset (Fin n),
      (∀ u, (u ∈ S ∧ G.Adj v u) ↔ (u ∈ A ∨ u ∈ B)) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b) ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b))
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  rcases le_total s t with h | h
  · exact tihany_C4free_bisimplicial_le hs h G hC4 hbis hnot hcf
  · obtain ⟨B, A, hBA, hB, hA⟩ := tihany_C4free_bisimplicial_le ht h G hC4 hbis
      (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])
    exact ⟨A, B, hBA.symm, hA, hB⟩

end Erdos628TihanyC4FreeBisimplicial
