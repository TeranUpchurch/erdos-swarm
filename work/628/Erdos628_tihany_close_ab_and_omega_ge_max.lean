import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for ALL `(s, t)` when `ω(G) ≥ max(s, t)`, and for ALL
`|s - t| ≤ 2` when `ω(G) ≥ min(s, t)`

**Theorem A (`tihany_omega_ge_max`, ALL `s, t ≥ 2`, ALL `n`)**: if `¬ G.Colorable (s + t - 2)`,
`G` has no `K_{s+t-1}`, and `G` has a clique of size `≥ max(s, t)`, then `G` has vertex-disjoint
induced subgraphs of chromatic number `≥ s` and `≥ t`.

**Theorem B (`tihany_s_s_plus_two`, ALL `s ≥ 2`)**: the same for `(s, s + 2)` when `G` contains `K_s`
and no `K_{s+2}`.

**Capstone (`tihany_close_of_clique`)**: Tihany holds for every `(s, t)` with `|s - t| ≤ 2` once `G`
contains `K_{min(s,t)}`. Examples: `(4, 4)` for all graphs with `ω ≥ 4`, and `(s, s)`, `(s, s ± 1)`,
`(s, s ± 2)` for all `s` with `ω ≥ min(s, t)`.

Proofs (after Longbrake–Tariq 2024, Lemma 2.3 and Theorem 3.1, with the gaps filled in):
* `witness`: if `G - K` is `r`-colourable for a clique `K` with `χ(G) > |K| + r - 1`, every colour
  class meets the common neighbourhood of `K`.
* `grow`: in a counterexample, a clique `X` of size `q ∈ [max(s,t), s+t-2]` extends. Otherwise
  replace `X`-vertices of an `s`-subset one at a time by outside common neighbours, keeping one
  blocked vertex `x*`, until an `s`-clique is disjoint from a `t`-clique `⊆ X`.
* Theorem B: take a maximal chain `x_1, …, x_s, a_1, a_2, …` in which any `s + 1` consecutive
  vertices form a clique. In every `(s + 1)`-colouring such a chain is periodic (`chain_rep`). The
  common neighbours of the last `s` vertices `L` then take at most two colours in any
  `(s + 1)`-colouring of `G - L`. This contradicts `witness`, which needs `s + 1 ≥ 3` colours.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyCliqueCases

variable {n : ℕ}

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `K` is a clique. -/
def IsClq (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

/-- Common neighbours of `K` outside `K`. -/
noncomputable def Nc (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∉ K ∧ ∀ a ∈ K, G.Adj w a)

lemma ColN.mono {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : ℕ} (h : ColN G S a)
    (hab : a ≤ b) : ColN G S b := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => lt_of_lt_of_le (hc v hv) hab, hp⟩

lemma ColN.sub {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {k : ℕ} (h : ColN G S k)
    (hTS : T ⊆ S) : ColN G T k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => hc v (hTS hv), fun a ha b hb => hp a (hTS ha) b (hTS hb)⟩

lemma card_le_of_clique {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {m : ℕ}
    (hK : IsClq G K) (h : ColN G K m) : K.card ≤ m := by
  obtain ⟨c, hc, hp⟩ := h
  have := Finset.card_le_card_of_injOn c (t := Finset.range m)
    (fun a ha => Finset.mem_range.mpr (hc a ha))
    (by
      intro a ha b hb e
      by_contra hne
      exact hp a ha b hb (hK a ha b hb hne) e)
  simpa using this

lemma isClq_insert {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {w : Fin n} (hX : IsClq G X)
    (hw : ∀ a ∈ X, G.Adj w a) : IsClq G (insert w X) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact absurd rfl hab
  · exact hw b hb'
  · exact (hw a ha').symm
  · exact hX a ha' b hb' hab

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

/-! ## The witness lemma -/

/-- **Witness lemma**: if `G - K` is `r`-coloured by `c` and `χ(G) > |K| + r - 1`, then every colour
`< r` appears on a common neighbour of the clique `K`. -/
lemma witness (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) (_hKcl : IsClq G K) (r : ℕ)
    (hnot : ¬ ColN G Finset.univ (K.card + r - 1)) (c : Fin n → ℕ)
    (hcb : ∀ v, v ∉ K → c v < r) (hcp : ∀ a, a ∉ K → ∀ b, b ∉ K → G.Adj a b → c a ≠ c b) :
    ∀ i < r, ∃ w, w ∉ K ∧ c w = i ∧ ∀ a ∈ K, G.Adj w a := by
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
  have hmiss : ∀ w, w ∉ K → c w = i0 → miss w ∈ K ∧ ¬ G.Adj w (miss w) := by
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
  have htgtK : ∀ x, mv x → tgt x ∈ K := by
    intro x hmv
    by_cases hxK : x ∈ K
    · rw [htgt_in x hxK]; exact hxK
    · rw [htgt_out x hxK]
      exact (hmiss x hxK (hmv.resolve_left hxK)).1
  apply colN_compress G Finset.univ g (K.card + r - 1) i0 (by omega)
  · intro x _
    rw [hg x]
    split_ifs with hmv
    · have := hidx_lt _ (htgtK x hmv); omega
    · have hxK : x ∉ K := fun h => hmv (Or.inl h)
      have := hcb x hxK; omega
  · intro x _
    rw [hg x]
    split_ifs with hmv
    · omega
    · exact fun h => hmv (Or.inr h)
  · intro x _ y _ hxy heq
    rw [hg x, hg y] at heq
    by_cases hmx : mv x <;> by_cases hmy : mv y
    · rw [if_pos hmx, if_pos hmy] at heq
      have ht := hidx_inj _ (htgtK x hmx) _ (htgtK y hmy) (by omega)
      by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
      · rw [htgt_in x hxK, htgt_in y hyK] at ht
        exact hxy.ne ht
      · rw [htgt_in x hxK, htgt_out y hyK] at ht
        have := (hmiss y hyK (hmy.resolve_left hyK)).2
        rw [← ht] at this
        exact this hxy.symm
      · rw [htgt_out x hxK, htgt_in y hyK] at ht
        have := (hmiss x hxK (hmx.resolve_left hxK)).2
        rw [ht] at this
        exact this hxy
      · exact hcp x hxK y hyK hxy ((hmx.resolve_left hxK).trans (hmy.resolve_left hyK).symm)
    · rw [if_pos hmx, if_neg hmy] at heq
      have hyK : y ∉ K := fun h => hmy (Or.inl h)
      have := hcb y hyK
      omega
    · rw [if_neg hmx, if_pos hmy] at heq
      have hxK : x ∉ K := fun h => hmx (Or.inl h)
      have := hcb x hxK
      omega
    · rw [if_neg hmx, if_neg hmy] at heq
      have hxK : x ∉ K := fun h => hmx (Or.inl h)
      have hyK : y ∉ K := fun h => hmy (Or.inl h)
      exact hcp x hxK y hyK hxy heq

lemma nc_card {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} (hKcl : IsClq G K) {r : ℕ}
    (hnot : ¬ ColN G Finset.univ (K.card + r - 1)) (hc : ColN G (Finset.univ \ K) r) :
    r ≤ (Nc G K).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  obtain ⟨c, hcb, hcp⟩ := hc
  have hw := witness G K hKcl r hnot c
    (fun v hv => hcb v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    (fun a ha b hb => hcp a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
  obtain ⟨w0, _⟩ := hw 0 hr
  have : Nonempty (Fin n) := ⟨w0⟩
  choose! w hwK hwc hwA using hw
  have hinj : Set.InjOn w ↑(Finset.range r) := by
    intro i hi j hj h
    rw [← hwc i (Finset.mem_range.mp hi), ← hwc j (Finset.mem_range.mp hj), h]
  have hsub : (Finset.range r).image w ⊆ Nc G K := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hwK i (Finset.mem_range.mp hi), hwA i (Finset.mem_range.mp hi)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  exact this

lemma hS_of_no_split {s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin n)) (r : ℕ)
    (hno : ¬ ∃ A B : Set (Fin n), Disjoint A B ∧ ¬ (G.induce A).Colorable (s - 1) ∧
      ¬ (G.induce B).Colorable r) :
    ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) r := by
  intro S hS hSc
  by_contra h
  apply hno
  refine ⟨(S : Set (Fin n)), (S : Set (Fin n))ᶜ, disjoint_compl_right, ?_, ?_⟩
  · intro hc
    have := card_le_of_clique hS (colN_of_induce G (fun x hx => hx) hc)
    omega
  · intro hc
    exact h (colN_of_induce G (fun x hx => by simpa using (Finset.mem_sdiff.mp hx).2) hc)

lemma exists_out {F X Y : Finset (Fin n)} (hsub : ∀ y ∈ F, y ∈ X → y ∈ Y)
    (hlt : Y.card < F.card) : ∃ y ∈ F, y ∉ X := by
  by_contra h
  push Not at h
  have : F ⊆ Y := fun y hy => hsub y hy (h y hy)
  have := Finset.card_le_card this
  omega

/-! ## Theorem A: `ω ≥ max(s, t)` -/

/-- **Clique growth** (Longbrake–Tariq, Lemma 2.3): in a counterexample, every clique of size
`q ∈ [max(s, t), s + t - 2]` has a common neighbour outside it. -/
lemma grow {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) {G : SimpleGraph (Fin n)}
    (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (X : Finset (Fin n)) (hXcl : IsClq G X) (hXs : s ≤ X.card) (hXt : t ≤ X.card)
    (hXk : X.card ≤ s + t - 2) : ∃ w, w ∉ X ∧ ∀ a ∈ X, G.Adj w a := by
  by_contra hno
  push Not at hno
  have hnc : ∀ L : Finset (Fin n), IsClq G L → L.card = s → t - 1 ≤ (Nc G L).card := by
    intro L hL hLc
    exact nc_card hL (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot)
      (hS L hL hLc)
  have claim : ∀ j, 1 ≤ j → j ≤ s + t - X.card → ∃ A B : Finset (Fin n), Disjoint A X ∧ B ⊆ X ∧
      A.card = j ∧ B.card = s - j ∧ IsClq G (A ∪ B) ∧
      ∃ x ∈ X, x ∉ B ∧ ∃ a ∈ A, ¬ G.Adj a x := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj2
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · -- base: an `s`-subset `B0` of `X` and an outside common neighbour `y`
        obtain ⟨B0, hB0X, hB0c⟩ := Finset.exists_subset_card_eq hXs
        have hB0cl : IsClq G B0 := fun a ha b hb hab => hXcl a (hB0X ha) b (hB0X hb) hab
        have h1 := hnc B0 hB0cl hB0c
        have hsd := Finset.card_sdiff_of_subset hB0X
        obtain ⟨y, hyN, hyX⟩ := exists_out (F := Nc G B0) (X := X) (Y := X \ B0)
          (fun y hy hyX => by
            simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact Finset.mem_sdiff.mpr ⟨hyX, hy.1⟩) (by omega)
        simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and] at hyN
        obtain ⟨x, hxX, hyx⟩ := hno y hyX
        have hxB0 : x ∉ B0 := fun h => hyx (hyN.2 x h)
        obtain ⟨b, hb⟩ : B0.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨{y}, B0.erase b, Finset.disjoint_singleton_left.mpr hyX,
          (Finset.erase_subset b B0).trans hB0X, Finset.card_singleton y, ?_, ?_,
          x, hxX, fun h => hxB0 (Finset.mem_of_mem_erase h), y, Finset.mem_singleton_self y, hyx⟩
        · rw [Finset.card_erase_of_mem hb, hB0c]
        · intro a ha c hc hac
          rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at ha hc; exact absurd (ha.trans hc.symm) hac
          · rw [Finset.mem_singleton] at ha
            rw [ha]; exact hyN.2 c (Finset.mem_of_mem_erase hc)
          · rw [Finset.mem_singleton] at hc
            rw [hc]; exact (hyN.2 a (Finset.mem_of_mem_erase ha)).symm
          · exact hB0cl a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc) hac
      · obtain ⟨A, B, hAX, hBX, hAc, hBc, hcl, x, hxX, hxB, a, haA, hax⟩ := ih hjpos (by omega)
        have hdisjAB : Disjoint A B := Finset.disjoint_of_subset_right hBX hAX
        have hLc : (A ∪ B).card = s := by
          rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega
        have h1 := hnc (A ∪ B) hcl hLc
        have hsd := Finset.card_sdiff_of_subset hBX
        have hxXB : x ∈ X \ B := Finset.mem_sdiff.mpr ⟨hxX, hxB⟩
        have hYc := Finset.card_erase_of_mem hxXB
        obtain ⟨y, hyN, hyX⟩ := exists_out (F := Nc G (A ∪ B)) (X := X) (Y := (X \ B).erase x)
          (fun y hy hyX => by
            simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hyX, fun h =>
              hy.1 (Finset.mem_union_right _ h)⟩⟩
            rintro rfl
            exact hax (hy.2 a (Finset.mem_union_left _ haA)).symm) (by omega)
        simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and] at hyN
        obtain ⟨b, hb⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
        have hyA : y ∉ A := fun h => hyN.1 (Finset.mem_union_left _ h)
        refine ⟨insert y A, B.erase b, ?_, (Finset.erase_subset b B).trans hBX, ?_, ?_, ?_,
          x, hxX, fun h => hxB (Finset.mem_of_mem_erase h), a, Finset.mem_insert_of_mem haA, hax⟩
        · rw [Finset.disjoint_insert_left]; exact ⟨hyX, hAX⟩
        · rw [Finset.card_insert_of_notMem hyA, hAc]
        · rw [Finset.card_erase_of_mem hb, hBc]; omega
        · have hsub : insert y A ∪ B.erase b ⊆ insert y (A ∪ B) := by
            intro z hz
            rcases Finset.mem_union.mp hz with hz | hz
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_of_mem_erase hz))
          have hcl' := isClq_insert hcl hyN.2
          exact fun u hu v hv huv => hcl' u (hsub hu) v (hsub hv) huv
  obtain ⟨A, B, hAX, hBX, hAc, hBc, hcl, -⟩ := claim (s + t - X.card) (by omega) le_rfl
  have hdisjAB : Disjoint A B := Finset.disjoint_of_subset_right hBX hAX
  have hLc : (A ∪ B).card = s := by
    rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega
  have hcol := hS (A ∪ B) hcl hLc
  have hTsub : X \ B ⊆ Finset.univ \ (A ∪ B) := by
    intro z hz
    obtain ⟨hzX, hzB⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
    intro hz'
    rcases Finset.mem_union.mp hz' with hzA | hzB'
    · exact Finset.disjoint_left.mp hAX hzA hzX
    · exact hzB hzB'
  have hTcl : IsClq G (X \ B) := fun u hu v hv huv =>
    hXcl u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  have := card_le_of_clique hTcl (hcol.sub hTsub)
  have hsd := Finset.card_sdiff_of_subset hBX
  omega

/-- **Theorem A (Longbrake–Tariq, Lemma 2.3, Tihany form)**: for ALL `s, t ≥ 2`, Tihany holds whenever
`G` contains a clique of size `≥ max(s, t)`. -/
theorem tihany_omega_ge_max {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQs : s ≤ Q.card) (hQt : t ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) G (t - 1) hno
  have hnot' : ¬ ColN G Finset.univ (s + t - 2) := fun h => hnot (colorable_of_colN_univ G h)
  have hQcl : IsClq G Q := fun a ha b hb hab => hQ ha hb hab
  have key : ∀ m, ∀ X : Finset (Fin n), IsClq G X → s ≤ X.card → t ≤ X.card →
      X.card + m = s + t - 1 → False := by
    intro m
    induction m with
    | zero =>
      intro X hX _ _ hc
      exact hcf X ⟨fun a ha b hb hab => hX a ha b hb hab, by omega⟩
    | succ m ih =>
      intro X hX h1 h2 hc
      obtain ⟨w, hwX, hwA⟩ := grow hs ht hnot' hS X hX h1 h2 (by omega)
      have hcard := Finset.card_insert_of_notMem hwX
      exact ih (insert w X) (isClq_insert hX hwA) (by omega) (by omega) (by omega)
  by_cases hbig : s + t - 1 ≤ Q.card
  · obtain ⟨K, hKQ, hKc⟩ := Finset.exists_subset_card_eq hbig
    exact hcf K ⟨fun a ha b hb hab => hQ (hKQ ha) (hKQ hb) hab, hKc⟩
  · exact key (s + t - 1 - Q.card) Q hQcl hQs hQt (by omega)

/-- `ω = s` exactly: an `s`-clique with no common neighbour gives the split (any `t`). -/
theorem tihany_omega_eq_s {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf1 : G.CliqueFree (s + 1))
    (X : Finset (Fin n)) (hX : G.IsClique (X : Set (Fin n))) (hXc : X.card = s) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) G (t - 1) hno
  have hXcl : IsClq G X := fun a ha b hb hab => hX ha hb hab
  have h1 := nc_card hXcl (r := t - 1)
    (by rw [hXc, show s + (t - 1) - 1 = s + t - 2 by omega]
        exact fun h => hnot (colorable_of_colN_univ G h)) (hS X hXcl hXc)
  obtain ⟨w, hw⟩ : (Nc G X).Nonempty := Finset.card_pos.mp (by omega)
  simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hcl := isClq_insert hXcl hw.2
  exact hcf1 (insert w X) ⟨fun a ha b hb hab => hcl a ha b hb hab,
    by rw [Finset.card_insert_of_notMem hw.1, hXc]⟩

/-! ## Theorem B: `(s, s + 2)` with `K_s` and no `K_{s+2}` -/

/-- A chain: positions `< ℓ` lie in `X`, later positions avoid `X`, `c` is injective, and positions at
distance `≤ ℓ` are adjacent. -/
def Chain (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (ℓ M : ℕ) (c : ℕ → Fin n) : Prop :=
  (∀ i < ℓ, c i ∈ X) ∧ (∀ i, ℓ ≤ i → i < M → c i ∉ X) ∧
    (∀ i < M, ∀ j < M, c i = c j → i = j) ∧
    (∀ i j, i < j → j < M → j ≤ i + ℓ → G.Adj (c i) (c j))

lemma chain_le {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {ℓ M : ℕ} {c : ℕ → Fin n}
    (h : Chain G X ℓ M c) : M ≤ n := by
  have hinj : Set.InjOn c ↑(Finset.range M) := fun i hi j hj e =>
    h.2.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) e
  have := Finset.card_le_univ ((Finset.range M).image c)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin] at this
  exact this

lemma chain_extend {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {ℓ M : ℕ} {c : ℕ → Fin n}
    (h : Chain G X ℓ M c) (hM : ℓ ≤ M) {z : Fin n} (hzX : z ∉ X) (hzc : ∀ i < M, c i ≠ z)
    (hzadj : ∀ i, M - ℓ ≤ i → i < M → G.Adj (c i) z) :
    Chain G X ℓ (M + 1) (Function.update c M z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hupd : ∀ i, i < M → Function.update c M z i = c i := fun i hi =>
    Function.update_of_ne (show i ≠ M by omega) z c
  have hupdM : Function.update c M z M = z := Function.update_self M z c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hupd i (by omega)]; exact h1 i hi
  · intro i hi1 hi2
    by_cases hiM : i = M
    · rw [hiM, hupdM]; exact hzX
    · rw [hupd i (by omega)]; exact h2 i hi1 (by omega)
  · intro i hi j hj e
    by_cases hiM : i = M <;> by_cases hjM : j = M
    · rw [hiM, hjM]
    · rw [hiM, hupdM, hupd j (by omega)] at e
      exact absurd e.symm (hzc j (by omega))
    · rw [hjM, hupdM, hupd i (by omega)] at e
      exact absurd e (hzc i (by omega))
    · rw [hupd i (by omega), hupd j (by omega)] at e
      exact h3 i (by omega) j (by omega) e
  · intro i j hij hj hji
    by_cases hjM : j = M
    · rw [hjM, hupdM, hupd i (by omega)]
      exact hzadj i (by omega) (by omega)
    · rw [hupd i (by omega), hupd j (by omega)]
      exact h4 i j hij (by omega) hji

lemma eq_of_missing {ℓ : ℕ} (F : Finset ℕ) (hF : F.card = ℓ) (hFsub : ∀ x ∈ F, x < ℓ + 1)
    {a b : ℕ} (ha : a < ℓ + 1) (hb : b < ℓ + 1) (haF : a ∉ F) (hbF : b ∉ F) : a = b := by
  by_contra hab
  have hsub : insert b (insert a F) ⊆ Finset.range (ℓ + 1) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_range.mpr hb
    · exact Finset.mem_range.mpr ha
    · exact Finset.mem_range.mpr (hFsub x hx)
  have hbaF : b ∉ insert a F := by
    rw [Finset.mem_insert]
    push Not
    exact ⟨Ne.symm hab, hbF⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hbaF, Finset.card_insert_of_notMem haF, Finset.card_range] at this
  omega

section Window

variable {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {ℓ : ℕ} {col : Fin n → ℕ} {lo hi : ℕ}

lemma window_card
    (hadj : ∀ i j, lo ≤ i → i < j → j < hi → j ≤ i + ℓ → G.Adj (c i) (c j))
    (hcp : ∀ i j, lo ≤ i → i < hi → lo ≤ j → j < hi → G.Adj (c i) (c j) → col (c i) ≠ col (c j))
    {a : ℕ} (ha : lo ≤ a) (hb : a + ℓ ≤ hi) :
    ((Finset.range ℓ).image (fun m => col (c (a + m)))).card = ℓ := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro m1 hm1 m2 hm2 e
  have h1 := Finset.mem_range.mp hm1
  have h2 := Finset.mem_range.mp hm2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hcp _ _ (by omega) (by omega) (by omega) (by omega)
      (hadj _ _ (by omega) (by omega) (by omega) (by omega)) e
  · exact hcp _ _ (by omega) (by omega) (by omega) (by omega)
      (hadj _ _ (by omega) (by omega) (by omega) (by omega)) e.symm

lemma col_step
    (hadj : ∀ i j, lo ≤ i → i < j → j < hi → j ≤ i + ℓ → G.Adj (c i) (c j))
    (hcb : ∀ i, lo ≤ i → i < hi → col (c i) < ℓ + 1)
    (hcp : ∀ i j, lo ≤ i → i < hi → lo ≤ j → j < hi → G.Adj (c i) (c j) → col (c i) ≠ col (c j))
    {i : ℕ} (hi1 : lo ≤ i) (hi2 : i + ℓ + 1 < hi) : col (c (i + ℓ + 1)) = col (c i) := by
  apply eq_of_missing ((Finset.range ℓ).image (fun m => col (c (i + 1 + m))))
    (window_card hadj hcp (a := i + 1) (by omega) (by omega))
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact hcb _ (by omega) (by have := Finset.mem_range.mp hm; omega)
  · exact hcb _ (by omega) (by omega)
  · exact hcb _ hi1 (by omega)
  · intro hx
    obtain ⟨m, hm, e⟩ := Finset.mem_image.mp hx
    have hm' := Finset.mem_range.mp hm
    exact hcp _ _ (by omega) (by omega) (by omega) (by omega)
      (hadj _ _ (by omega) (by omega) (by omega) (by omega)) e
  · intro hx
    obtain ⟨m, hm, e⟩ := Finset.mem_image.mp hx
    have hm' := Finset.mem_range.mp hm
    exact hcp _ _ hi1 (by omega) (by omega) (by omega)
      (hadj _ _ hi1 (by omega) (by omega) (by omega)) e.symm

/-- **Periodicity**: in an `(ℓ + 1)`-colouring, the colour of position `i` is that of its
representative in the first window. -/
lemma chain_rep
    (hadj : ∀ i j, lo ≤ i → i < j → j < hi → j ≤ i + ℓ → G.Adj (c i) (c j))
    (hcb : ∀ i, lo ≤ i → i < hi → col (c i) < ℓ + 1)
    (hcp : ∀ i j, lo ≤ i → i < hi → lo ≤ j → j < hi → G.Adj (c i) (c j) → col (c i) ≠ col (c j)) :
    ∀ i, lo ≤ i → i < hi → col (c i) = col (c (lo + (i - lo) % (ℓ + 1))) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro h1 h2
  by_cases hsmall : i - lo < ℓ + 1
  · rw [Nat.mod_eq_of_lt hsmall, show lo + (i - lo) = i by omega]
  · have hstep := col_step hadj hcb hcp (i := i - (ℓ + 1)) (by omega) (by omega)
    rw [show i - (ℓ + 1) + ℓ + 1 = i by omega] at hstep
    have e : (i - (ℓ + 1) - lo) % (ℓ + 1) = (i - lo) % (ℓ + 1) := by
      rw [show i - lo = (i - (ℓ + 1) - lo) + (ℓ + 1) by omega, Nat.add_mod_right]
    rw [hstep, ih (i - (ℓ + 1)) (by omega) (by omega) (by omega), e]

lemma chain_same_col
    (hadj : ∀ i j, lo ≤ i → i < j → j < hi → j ≤ i + ℓ → G.Adj (c i) (c j))
    (hcb : ∀ i, lo ≤ i → i < hi → col (c i) < ℓ + 1)
    (hcp : ∀ i j, lo ≤ i → i < hi → lo ≤ j → j < hi → G.Adj (c i) (c j) → col (c i) ≠ col (c j))
    (hwin : lo + ℓ < hi) {i j : ℕ} (hi1 : lo ≤ i) (hi2 : i < hi) (hj1 : lo ≤ j) (hj2 : j < hi)
    (h : col (c i) = col (c j)) : (i - lo) % (ℓ + 1) = (j - lo) % (ℓ + 1) := by
  rw [chain_rep hadj hcb hcp i hi1 hi2, chain_rep hadj hcb hcp j hj1 hj2] at h
  have h1 := Nat.mod_lt (i - lo) (show 0 < ℓ + 1 by omega)
  have h2 := Nat.mod_lt (j - lo) (show 0 < ℓ + 1 by omega)
  generalize (i - lo) % (ℓ + 1) = ri at h h1
  generalize (j - lo) % (ℓ + 1) = rj at h h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hcp _ _ (by omega) (by omega) (by omega) (by omega)
      (hadj _ _ (by omega) (by omega) (by omega) (by omega)) h
  · exact hcp _ _ (by omega) (by omega) (by omega) (by omega)
      (hadj _ _ (by omega) (by omega) (by omega) (by omega)) h.symm

end Window

/-- **Theorem B (Longbrake–Tariq, Theorem 3.1, Tihany form)**: for ALL `s ≥ 2`, `(s, s + 2)`-Tihany
holds for every graph containing `K_s` and no `K_{s+2}`. -/
theorem tihany_s_s_plus_two {s : ℕ} (hs : 2 ≤ s) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (2 * s)) (hcf : G.CliqueFree (s + 2))
    (X : Finset (Fin n)) (hX : G.IsClique (X : Set (Fin n))) (hXc : X.card = s) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (s + 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) G (s + 1) hno
  have hnot' : ¬ ColN G Finset.univ (2 * s) := fun h => hnot (colorable_of_colN_univ G h)
  have hXcl : IsClq G X := fun a ha b hb hab => hX ha hb hab
  -- the initial chain enumerating `X`
  let e := X.equivFin
  let c0 : ℕ → Fin n := fun i =>
    if h : i < s then (e.symm ⟨i, by omega⟩).val else (e.symm ⟨0, by omega⟩).val
  have hc0 : ∀ i (h : i < s), c0 i = (e.symm ⟨i, by omega⟩).val := fun i h => by
    simp only [c0, dif_pos h]
  have hP0 : ∃ c, Chain G X s s c := by
    refine ⟨c0, fun i hi => by rw [hc0 i hi]; exact (e.symm _).2,
      fun i h1 h2 => absurd h2 (by omega), ?_, ?_⟩
    · intro i hi j hj h
      rw [hc0 i hi, hc0 j hj] at h
      have := e.symm.injective (Subtype.ext h)
      simpa using this
    · intro i j hij hj _
      have hi : i < s := by omega
      rw [hc0 i hi, hc0 j hj]
      apply hXcl _ (e.symm _).2 _ (e.symm _).2
      intro h
      have := e.symm.injective (Subtype.ext h)
      simp at this
      omega
  have hsn : s ≤ n := by
    have := Finset.card_le_univ X
    rw [Fintype.card_fin] at this
    omega
  have hMspec := Nat.findGreatest_spec (P := fun m => ∃ c, Chain G X s m c) hsn hP0
  have hMge := Nat.le_findGreatest (P := fun m => ∃ c, Chain G X s m c) hsn hP0
  have hMmax : ∀ c, ¬ Chain G X s (Nat.findGreatest (fun m => ∃ c, Chain G X s m c) n + 1) c := by
    intro c hc
    exact Nat.findGreatest_is_greatest (P := fun m => ∃ c, Chain G X s m c)
      (Nat.lt_succ_self _) (chain_le hc) ⟨c, hc⟩
  generalize Nat.findGreatest (fun m => ∃ c, Chain G X s m c) n = M at hMspec hMge hMmax
  obtain ⟨c, hc⟩ := hMspec
  obtain ⟨hcX, hcnX, hcinj, hcadj⟩ := hc
  have hext : ∀ z, z ∉ X → (∀ i < M, c i ≠ z) → (∀ i, M - s ≤ i → i < M → G.Adj (c i) z) →
      False := fun z h1 h2 h3 => hMmax _ (chain_extend ⟨hcX, hcnX, hcinj, hcadj⟩ hMge h1 h2 h3)
  -- the last `s` chain vertices
  set L := (Finset.Ico (M - s) M).image c with hL
  have hmemL : ∀ z, z ∈ L ↔ ∃ i, M - s ≤ i ∧ i < M ∧ c i = z := by
    intro z
    rw [hL, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_Ico] at hi
      exact ⟨i, hi.1, hi.2, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      exact ⟨i, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
  have hLc : L.card = s := by
    rw [hL, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro i hi j hj h
      rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
      exact hcinj i hi.2 j hj.2 h
  have hLcl : IsClq G L := by
    intro a ha b hb hab
    obtain ⟨i, hi1, hi2, rfl⟩ := (hmemL a).mp ha
    obtain ⟨j, hj1, hj2, rfl⟩ := (hmemL b).mp hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact hcadj i j h hj2 (by omega)
    · exact (hcadj j i h hi2 (by omega)).symm
  -- colourings `ψ` of `G - L` and `φ` of `G - X`
  obtain ⟨ψ, hψb, hψp⟩ := hS L hLcl hLc
  obtain ⟨φ, hφb, hφp⟩ := hS X hXcl hXc
  have hw := witness G L hLcl (s + 1) (by rw [hLc, show s + (s + 1) - 1 = 2 * s by omega]; exact hnot')
    ψ (fun v hv => hψb v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    (fun a ha b hb => hψp a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
  -- common neighbours of `L` outside `X` lie strictly inside the chain
  have hpos : ∀ z, z ∉ L → (∀ a ∈ L, G.Adj z a) → z ∉ X →
      ∃ b, s ≤ b ∧ b + s < M ∧ c b = z := by
    intro z hzL hzA hzX
    obtain ⟨b, hbM, hcb⟩ : ∃ b < M, c b = z := by
      by_contra h
      push Not at h
      exact hext z hzX h (fun i h1 h2 => (hzA (c i) ((hmemL _).mpr ⟨i, h1, h2, rfl⟩)).symm)
    refine ⟨b, ?_, ?_, hcb⟩
    · by_contra h
      exact hzX (hcb ▸ hcX b (by omega))
    · by_contra h
      exact hzL ((hmemL z).mpr ⟨b, by omega, hbM, hcb⟩)
  -- `φ` and `ψ` on chain segments
  have hadj1 : ∀ i j, s ≤ i → i < j → j < M → j ≤ i + s → G.Adj (c i) (c j) :=
    fun i j _ h1 h2 h3 => hcadj i j h1 h2 h3
  have hφb' : ∀ i, s ≤ i → i < M → φ (c i) < s + 1 := fun i h1 h2 =>
    hφb _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnX i h1 h2⟩)
  have hφp' : ∀ i j, s ≤ i → i < M → s ≤ j → j < M → G.Adj (c i) (c j) → φ (c i) ≠ φ (c j) :=
    fun i j h1 h2 h3 h4 => hφp _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnX i h1 h2⟩) _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnX j h3 h4⟩)
  have hnotL : ∀ i, i + s < M → c i ∉ L := by
    intro i hi h
    obtain ⟨j, hj1, hj2, hj⟩ := (hmemL _).mp h
    have := hcinj j hj2 i (by omega) hj
    omega
  have hadj2 : ∀ i j, s ≤ i → i < j → j < M - s → j ≤ i + s → G.Adj (c i) (c j) :=
    fun i j _ h1 h2 h3 => hcadj i j h1 (by omega) h3
  have hψb' : ∀ i, s ≤ i → i < M - s → ψ (c i) < s + 1 := fun i _ h2 =>
    hψb _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL i (by omega)⟩)
  have hψp' : ∀ i j, s ≤ i → i < M - s → s ≤ j → j < M - s → G.Adj (c i) (c j) →
      ψ (c i) ≠ ψ (c j) :=
    fun i j _ h2 _ h4 => hψp _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL i (by omega)⟩) _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL j (by omega)⟩)
  -- `φ` of a common neighbour of `L` is the colour missing on `L`
  have hφz : ∀ b, s ≤ b → b + s < M → (∀ a ∈ L, G.Adj (c b) a) →
      φ (c b) = φ (c (M - s - 1)) := by
    intro b hb1 hb2 hA
    apply eq_of_missing ((Finset.range s).image (fun m => φ (c (M - s + m))))
      (window_card hadj1 hφp' (a := M - s) (by omega) (by omega))
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact hφb' _ (by omega) (by have := Finset.mem_range.mp hm; omega)
    · exact hφb' _ hb1 (by omega)
    · exact hφb' _ (by omega) (by omega)
    · intro hx
      obtain ⟨m, hm, e⟩ := Finset.mem_image.mp hx
      have hm' := Finset.mem_range.mp hm
      exact hφp' _ _ (by omega) (by omega) hb1 (by omega)
        (hA _ ((hmemL _).mpr ⟨M - s + m, by omega, by omega, rfl⟩)).symm e
    · intro hx
      obtain ⟨m, hm, e⟩ := Finset.mem_image.mp hx
      have hm' := Finset.mem_range.mp hm
      exact hφp' _ _ (by omega) (by omega) (by omega) (by omega)
        (hadj1 _ _ (by omega) (by omega) (by omega) (by omega)).symm e
  -- two common neighbours of `L` outside `X` share their `ψ`-colour
  have hpair : ∀ z z', z ∉ L → (∀ a ∈ L, G.Adj z a) → z ∉ X →
      z' ∉ L → (∀ a ∈ L, G.Adj z' a) → z' ∉ X → ψ z = ψ z' := by
    intro z z' hzL hzA hzX hzL' hzA' hzX'
    obtain ⟨b, hb1, hb2, rfl⟩ := hpos z hzL hzA hzX
    obtain ⟨b', hb1', hb2', rfl⟩ := hpos z' hzL' hzA' hzX'
    have hφeq : φ (c b) = φ (c b') := (hφz b hb1 hb2 hzA).trans (hφz b' hb1' hb2' hzA').symm
    have hres := chain_same_col hadj1 hφb' hφp' (by omega) hb1 (by omega) hb1' (by omega) hφeq
    rw [chain_rep hadj2 hψb' hψp' b hb1 (by omega), chain_rep hadj2 hψb' hψp' b' hb1' (by omega),
      hres]
  -- at most one common neighbour of `L` lies in `X` (no `K_{s+2}`)
  have htwo : ∀ u v, u ∈ X → v ∈ X → u ≠ v → u ∉ L → v ∉ L → (∀ a ∈ L, G.Adj u a) →
      (∀ a ∈ L, G.Adj v a) → False := by
    intro u v hu hv huv huL hvL huA hvA
    have h1 := isClq_insert hLcl hvA
    have h2 := isClq_insert h1 (fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hXcl u hu a hv huv
      · exact huA a ha)
    have huvL : u ∉ insert v L := by
      rw [Finset.mem_insert]; push Not; exact ⟨huv, huL⟩
    exact hcf (insert u (insert v L)) ⟨fun a ha b hb hab => h2 a ha b hb hab,
      by rw [Finset.card_insert_of_notMem huvL, Finset.card_insert_of_notMem hvL, hLc]⟩
  obtain ⟨w0, hw0L, hw0c, hw0A⟩ := hw 0 (by omega)
  obtain ⟨w1, hw1L, hw1c, hw1A⟩ := hw 1 (by omega)
  obtain ⟨w2, hw2L, hw2c, hw2A⟩ := hw 2 (by omega)
  have hne01 : w0 ≠ w1 := fun h => by rw [h] at hw0c; omega
  have hne02 : w0 ≠ w2 := fun h => by rw [h] at hw0c; omega
  have hne12 : w1 ≠ w2 := fun h => by rw [h] at hw1c; omega
  by_cases h0 : w0 ∈ X
  · have h1 : w1 ∉ X := fun h => htwo w0 w1 h0 h hne01 hw0L hw1L hw0A hw1A
    have h2 : w2 ∉ X := fun h => htwo w0 w2 h0 h hne02 hw0L hw2L hw0A hw2A
    have := hpair w1 w2 hw1L hw1A h1 hw2L hw2A h2
    omega
  · by_cases h1 : w1 ∈ X
    · have h2 : w2 ∉ X := fun h => htwo w1 w2 h1 h hne12 hw1L hw2L hw1A hw2A
      have := hpair w0 w2 hw0L hw0A h0 hw2L hw2A h2
      omega
    · have := hpair w0 w1 hw0L hw0A h0 hw1L hw1A h1
      omega

/-! ## Capstone -/

theorem tihany_close_le {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (hts : t ≤ s + 2)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQc : s ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases hT : ∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ t ≤ K.card
  · obtain ⟨K, hK, hKt⟩ := hT
    exact tihany_omega_ge_max hs (by omega) G hnot hcf K hK (by omega) hKt
  · push Not at hT
    have hcfT : ∀ m, t ≤ m → G.CliqueFree m := fun m hm K hK => by
      have := hT K hK.isClique
      rw [hK.card_eq] at this
      omega
    obtain ⟨X, hXQ, hXc⟩ := Finset.exists_subset_card_eq hQc
    have hX : G.IsClique (X : Set (Fin n)) := fun a ha b hb hab => hQ (hXQ ha) (hXQ hb) hab
    have hts' : t = s + 1 ∨ t = s + 2 := by
      have := hT Q hQ
      omega
    rcases hts' with rfl | rfl
    · exact tihany_omega_eq_s hs (by omega) G hnot (hcfT _ le_rfl) X hX hXc
    · have := tihany_s_s_plus_two hs G (by rwa [show s + (s + 2) - 2 = 2 * s by omega] at hnot)
        (hcfT _ le_rfl) X hX hXc
      simpa using this

/-- **Capstone (Longbrake–Tariq 2024, Tihany form, ALL `n`)**: for ALL `s, t ≥ 2` with
`|s - t| ≤ 2`, Tihany holds for every graph containing `K_{min(s, t)}`. -/
theorem tihany_close_of_clique {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : s ≤ t + 2)
    (hts : t ≤ s + 2) (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (s + t - 2))
    (hcf : G.CliqueFree (s + t - 1)) (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n)))
    (hQc : min s t ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  rcases le_total s t with h | h
  · exact tihany_close_le hs h hts G hnot hcf Q hQ (by rwa [min_eq_left h] at hQc)
  · obtain ⟨B, A, hBA, hB, hA⟩ := tihany_close_le ht h hst G (by rwa [Nat.add_comm])
      (by rwa [Nat.add_comm]) Q hQ (by rwa [min_eq_right h] at hQc)
    exact ⟨A, B, hBA.symm, hA, hB⟩

/-- **Example**: `(4, 4)`-Tihany holds for every graph with `ω ≥ 4`. -/
theorem tihany_4_4_of_K4 (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 6)
    (hcf : G.CliqueFree 7) (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n)))
    (hQc : 4 ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 3 ∧ ¬ (G.induce B).Colorable 3 :=
  tihany_close_of_clique (s := 4) (t := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    G hnot hcf Q hQ hQc

end Erdos628TihanyCliqueCases
