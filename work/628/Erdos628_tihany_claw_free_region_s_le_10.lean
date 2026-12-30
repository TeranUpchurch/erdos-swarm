import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for claw-free graphs on the region
# `(s − 1)(s − 2)/2 ≤ t ≤ 4s − 3`, ALL `5 ≤ s ≤ 10`

**Main theorem (`tihany_claw_free_region`, ALL `n`)**: let `5 ≤ s`, `(s − 1)(s − 2) ≤ 2t` and
`t ≤ 4s − 3`. Every claw-free graph `G` with `¬ G.Colorable (s + t − 2)` and no `K_{s+t−1}` has
vertex-disjoint induced subgraphs of chromatic number `≥ s` and `≥ t`. No clique hypothesis is
needed. The region is nonempty exactly for `5 ≤ s ≤ 10`; explicit instances:
* `(6, t)` for `10 ≤ t ≤ 21` (`tihany_6_t_claw_free`);
* `(7, t)` for `15 ≤ t ≤ 25` (`tihany_7_t_claw_free`);
* `(8, t)` for `21 ≤ t ≤ 29` (`tihany_8_t_claw_free`);
* `(9, t)` for `28 ≤ t ≤ 33` (`tihany_9_t_claw_free`);
* `(10, t)` for `36 ≤ t ≤ 37` (`tihany_10_t_claw_free`).

Proof: if `G ⊇ K_s`, apply the Longbrake–Tariq theorem of File #102 (`tihany_claw_free_of_clique`,
reproduced below). Otherwise every neighbourhood has `α ≤ 2` (claw-freeness) and no `K_{s−1}`, so
`deg ≤ (s − 1)s/2 − 2` by the Ramsey bound `R(3, m) ≤ m(m + 1)/2 − 1` for `m ≥ 4` (`ramsey_gen`,
induction from `R(3, 4) = 9`), and greedy colouring uses at most `s + t − 2` colours.

Contents of File #102 (Longbrake–Tariq 2024, Theorem 1.11, Tihany form) are reproduced unchanged
for self-containment.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyClawFreeRegion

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

/-! ## Claw-free machinery (after Longbrake–Tariq 2024, §2 and §4) -/

/-- Claw-freeness: among any three neighbours of a vertex, two are adjacent. -/
def ClawFree (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x a b c : Fin n, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

lemma mem_Nc {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {w : Fin n} :
    w ∈ Nc G K ↔ w ∉ K ∧ ∀ a ∈ K, G.Adj w a := by
  simp [Nc]

lemma isClq_mono {G : SimpleGraph (Fin n)} {K L : Finset (Fin n)} (h : IsClq G L) (hKL : K ⊆ L) :
    IsClq G K := fun a ha b hb hab => h a (hKL ha) b (hKL hb) hab

/-- Swapping one vertex of an `s`-clique for a common neighbour of the clique. -/
lemma swap_clq {G : SimpleGraph (Fin n)} {L : Finset (Fin n)} {s : ℕ} (hL : IsClq G L)
    (hLc : L.card = s) {w z : Fin n} (hw : w ∈ L) (hz : z ∈ Nc G L) :
    IsClq G (insert z (L.erase w)) ∧ (insert z (L.erase w)).card = s := by
  rw [mem_Nc] at hz
  have hzL : z ∉ L.erase w := fun h => hz.1 (Finset.mem_of_mem_erase h)
  refine ⟨isClq_insert (isClq_mono hL (Finset.erase_subset w L))
    (fun a ha => hz.2 a (Finset.mem_of_mem_erase ha)), ?_⟩
  rw [Finset.card_insert_of_notMem hzL, Finset.card_erase_of_mem hw]
  have : 0 < L.card := Finset.card_pos.mpr ⟨w, hw⟩
  omega

section Core

variable {s t : ℕ} {G : SimpleGraph (Fin n)}

/-- **Escape lemma** (LT Lemma 2.7): if the `s`-clique `L` has a vertex non-adjacent to `x ∉ L`,
some common neighbour of `L` is a non-neighbour of `x`. -/
lemma escape (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) {x : Fin n} (hxL : x ∉ L)
    {a : Fin n} (haL : a ∈ L) (hxa : ¬ G.Adj x a) :
    ∃ z ∈ Nc G L, z ≠ x ∧ ¬ G.Adj z x := by
  obtain ⟨c, hcb, hcp⟩ := hS L hL hLc
  have hw := witness G L hL (t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) c
    (fun v hv => hcb v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    (fun a ha b hb => hcp a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
  obtain ⟨w, hwL, hwc, hwA⟩ := hw (c x) (hcb x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩))
  have hwx : w ≠ x := by
    rintro rfl
    exact hxa (hwA a haL)
  refine ⟨w, mem_Nc.mpr ⟨hwL, hwA⟩, hwx, fun hadj => ?_⟩
  exact hcp w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩) x
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩) hadj hwc

/-- **Clearing lemma** (LT Lemmas 2.8 and 2.10): keeping a set `K` fixed, an `s`-clique with a
vertex outside `K` non-adjacent to `x` can be moved until `x` sees nothing of it outside `K`. -/
lemma clear (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (x : Fin n) (K : Finset (Fin n)) :
    ∀ m, ∀ L : Finset (Fin n), IsClq G L → L.card = s → x ∉ L → K ⊆ L →
      (∃ b ∈ L, b ∉ K ∧ ¬ G.Adj x b) → ((L \ K).filter (G.Adj x)).card ≤ m →
      ∃ L' : Finset (Fin n), IsClq G L' ∧ L'.card = s ∧ x ∉ L' ∧ K ⊆ L' ∧
        ∀ b ∈ L', b ∉ K → ¬ G.Adj x b := by
  intro m
  induction m with
  | zero =>
    intro L hL hLc hxL hKL _ hm
    refine ⟨L, hL, hLc, hxL, hKL, fun b hb hbK hxb => ?_⟩
    have : b ∈ (L \ K).filter (G.Adj x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbK⟩, hxb⟩
    have := Finset.card_pos.mpr ⟨b, this⟩
    omega
  | succ m ih =>
    intro L hL hLc hxL hKL hb hm
    by_cases hF : ((L \ K).filter (G.Adj x)) = ∅
    · refine ⟨L, hL, hLc, hxL, hKL, fun b hb hbK hxb => ?_⟩
      have : b ∈ (L \ K).filter (G.Adj x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbK⟩, hxb⟩
      rw [hF] at this
      exact Finset.notMem_empty b this
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      obtain ⟨hwLK, hxw⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwL, hwK⟩ := Finset.mem_sdiff.mp hwLK
      obtain ⟨b, hbL, hbK, hxb⟩ := hb
      obtain ⟨z, hzN, hzx, hzx'⟩ := escape ht hnot hS hL hLc hxL hbL hxb
      obtain ⟨hcl, hcard⟩ := swap_clq hL hLc hwL hzN
      have hzL : z ∉ L := (mem_Nc.mp hzN).1
      have hxz : ¬ G.Adj x z := fun h => hzx' h.symm
      apply ih (insert z (L.erase w)) hcl hcard
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hzx h.symm
        · exact hxL (Finset.mem_of_mem_erase h)
      · intro y hy
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => hwK (e ▸ hy), hKL hy⟩)
      · exact ⟨z, Finset.mem_insert_self _ _, fun h => hzL (hKL h), hxz⟩
      · have hsub : ((insert z (L.erase w)) \ K).filter (G.Adj x) ⊆
            ((L \ K).filter (G.Adj x)).erase w := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          obtain ⟨hy3, hy4⟩ := Finset.mem_sdiff.mp hy1
          rcases Finset.mem_insert.mp hy3 with rfl | hy5
          · exact absurd hy2 hxz
          · obtain ⟨hyw, hyL⟩ := Finset.mem_erase.mp hy5
            exact Finset.mem_erase.mpr ⟨hyw, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hyL, hy4⟩, hy2⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw] at h1
        omega

/-- **Degree bound** (LT Lemma 2.8 + claw-freeness): if some `s`-clique avoids the closed
neighbourhood of `x`, then `deg x ≤ 2 (t - 2)`. -/
lemma deg_le (hclaw : ClawFree G)
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    {x : Fin n} {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) (hxL : x ∉ L)
    (hnb : ∀ b ∈ L, ¬ G.Adj x b) :
    (Finset.univ.filter (G.Adj x)).card ≤ 2 * (t - 2) := by
  obtain ⟨c, hcb, hcp⟩ := hS L hL hLc
  set N := Finset.univ.filter (G.Adj x) with hN
  have hNL : ∀ v ∈ N, v ∉ L := by
    intro v hv hvL
    exact hnb v hvL (Finset.mem_filter.mp hv).2
  have hmem : ∀ v, v ∉ L → v ∈ Finset.univ \ L := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  have hcx := hcb x (hmem x hxL)
  have himg : N.image c ⊆ (Finset.range (t - 1)).erase (c x) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hxv := (Finset.mem_filter.mp hv).2
    exact Finset.mem_erase.mpr ⟨fun e => hcp x (hmem x hxL) v (hmem v (hNL v hv)) hxv e.symm,
      Finset.mem_range.mpr (hcb v (hmem v (hNL v hv)))⟩
  have hfib : ∀ i ∈ N.image c, (N.filter (fun v => c v = i)).card ≤ 2 := by
    intro i _
    by_contra h
    push Not at h
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨haN, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbN, hcb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdN, hcd⟩ := Finset.mem_filter.mp hd
    have hne : ∀ u ∈ N, ∀ v ∈ N, c u = i → c v = i → ¬ G.Adj u v := by
      intro u hu v hv hu' hv' huv
      exact hcp u (hmem u (hNL u hu)) v (hmem v (hNL v hv)) huv (hu'.trans hv'.symm)
    rcases hclaw x a b d (Finset.mem_filter.mp haN).2 (Finset.mem_filter.mp hbN).2
      (Finset.mem_filter.mp hdN).2 hab had hbd with h | h | h
    · exact hne a haN b hbN hca hcb' h
    · exact hne a haN d hdN hca hcd h
    · exact hne b hbN d hdN hcb' hcd h
  have h1 := Finset.card_le_mul_card_image N 2 hfib
  have h2 := Finset.card_le_card himg
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hcx), Finset.card_range] at h2
  calc N.card ≤ 2 * (N.image c).card := h1
    _ ≤ 2 * (t - 1 - 1) := Nat.mul_le_mul_left 2 h2
    _ = 2 * (t - 2) := by rw [Nat.sub_sub]

/-- An `s`-clique in a counterexample has two non-adjacent common neighbours. -/
lemma nonedge (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (hcf : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False)
    {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) :
    ∃ u ∈ Nc G L, ∃ v ∈ Nc G L, u ≠ v ∧ ¬ G.Adj u v := by
  have hN := nc_card hL (r := t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) (hS L hL hLc)
  by_contra hno
  push Not at hno
  have hcl : IsClq G (L ∪ Nc G L) := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hL a ha b hb hab
    · exact ((mem_Nc.mp hb).2 a ha).symm
    · exact (mem_Nc.mp ha).2 b hb
    · exact hno a ha b hb hab
  have hdis : Disjoint L (Nc G L) := Finset.disjoint_left.mpr fun a ha h => (mem_Nc.mp h).1 ha
  have hcard : s + t - 1 ≤ (L ∪ Nc G L).card := by
    rw [Finset.card_union_of_disjoint hdis, hLc]; omega
  obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq hcard
  exact hcf K (isClq_mono hcl hK) hKc

/-- **Common-neighbourhood bound** (LT Lemma 2.9): a clique `H` inside an `s`-clique has at
least `(t - 1) + 3 (s - |H|)` common neighbours. -/
lemma common_nbrs (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (hcf : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False)
    {H L0 : Finset (Fin n)} (hHL0 : H ⊆ L0) (hL0 : IsClq G L0) (hL0c : L0.card = s) :
    t - 1 + 3 * (s - H.card) ≤ (Nc G H).card := by
  set C := Finset.univ.filter (fun L : Finset (Fin n) => H ⊆ L ∧ IsClq G L ∧ L.card = s) with hC
  have hne : C.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHL0, hL0, hL0c⟩⟩
  obtain ⟨L, hLC, hLmin⟩ := C.exists_min_image (fun L => (Nc G L).card) hne
  obtain ⟨-, hHL, hL, hLc⟩ := Finset.mem_filter.mp hLC
  have hmin : ∀ L', H ⊆ L' → IsClq G L' → L'.card = s → (Nc G L).card ≤ (Nc G L').card :=
    fun L' h1 h2 h3 => hLmin L' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
  have hNL := nc_card hL (r := t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) (hS L hL hLc)
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := nonedge ht hnot hS hcf hL hLc
  have huL : u ∉ L := (mem_Nc.mp hu).1
  -- the first replacement vertex `z j`
  have hz : ∀ j ∈ L \ H, ∃ z, z ∈ Nc G (insert u (L.erase j)) ∧ z ≠ j ∧ z ∉ Nc G L := by
    intro j hj
    obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hcl, hcard⟩ := swap_clq hL hLc hjL hu
    have hH' : H ⊆ insert u (L.erase j) := fun y hy =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hjH (e ▸ hy), hHL hy⟩)
    have h1 := hmin _ hH' hcl hcard
    by_contra hno
    push Not at hno
    have hsub : Nc G (insert u (L.erase j)) ⊆ insert j (((Nc G L).erase u).erase v) := by
      intro y hy
      by_cases hyj : y = j
      · rw [hyj]; exact Finset.mem_insert_self _ _
      · have hyN := hno y hy hyj
        obtain ⟨hy1, hy2⟩ := mem_Nc.mp hy
        have hyu : y ≠ u := fun e => hy1 (e ▸ Finset.mem_insert_self _ _)
        have hyv : y ≠ v := by
          rintro rfl
          exact hnuv (hy2 u (Finset.mem_insert_self _ _)).symm
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hyN⟩⟩)
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le j (((Nc G L).erase u).erase v)
    have hv' : v ∈ (Nc G L).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu] at h3
    have : 2 ≤ (Nc G L).card := by
      have := Finset.card_le_card (show ({u, v} : Finset (Fin n)) ⊆ Nc G L by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hu
        · rw [Finset.mem_singleton.mp hy]; exact hv)
      rwa [Finset.card_pair huv] at this
    omega
  choose! z hz1 hz2 hz3 using hz
  have hzj : ∀ j ∈ L \ H, z j ∉ L ∧ ¬ G.Adj (z j) j ∧ ∀ a ∈ L, a ≠ j → G.Adj (z j) a := by
    intro j hj
    obtain ⟨hzn, hza⟩ := mem_Nc.mp (hz1 j hj)
    have hzL : z j ∉ L := by
      intro h
      exact hzn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz2 j hj, h⟩))
    have hadj : ∀ a ∈ L, a ≠ j → G.Adj (z j) a := fun a ha haj =>
      hza a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haj, ha⟩))
    refine ⟨hzL, fun h => hz3 j hj (mem_Nc.mpr ⟨hzL, fun a ha => ?_⟩), hadj⟩
    by_cases haj : a = j
    · rw [haj]; exact h
    · exact hadj a ha haj
  have hzN : ∀ j ∈ L \ H, z j ∈ Nc G (L.erase j) := by
    intro j hj
    obtain ⟨h1, -, h3⟩ := hzj j hj
    exact mem_Nc.mpr ⟨fun h => h1 (Finset.mem_of_mem_erase h), fun a ha =>
      h3 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)⟩
  -- the second replacement vertex `z' j`
  have hz' : ∀ j ∈ L \ H, ∃ z', z' ∈ Nc G (insert (z j) (L.erase j)) ∧ z' ≠ j ∧
      ¬ G.Adj z' j := by
    intro j hj
    obtain ⟨hjL, -⟩ := Finset.mem_sdiff.mp hj
    have hLe : IsClq G (L.erase j) := isClq_mono hL (Finset.erase_subset j L)
    have hcl := isClq_insert hLe (mem_Nc.mp (hzN j hj)).2
    have hzLe : z j ∉ L.erase j := (mem_Nc.mp (hzN j hj)).1
    have hcard : (insert (z j) (L.erase j)).card = s := by
      rw [Finset.card_insert_of_notMem hzLe, Finset.card_erase_of_mem hjL]
      have : 0 < L.card := Finset.card_pos.mpr ⟨j, hjL⟩
      omega
    have hjn : j ∉ insert (z j) (L.erase j) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hz2 j hj h.symm
      · exact Finset.notMem_erase j L h
    obtain ⟨w, hw, hwj, hwj'⟩ := escape ht hnot hS hcl hcard hjn (Finset.mem_insert_self _ _)
      (fun h => (hzj j hj).2.1 h.symm)
    exact ⟨w, hw, hwj, hwj'⟩
  choose! z' hz'1 hz'2 hz'3 using hz'
  have hz'L : ∀ j ∈ L \ H, z' j ∉ L ∧ ∀ a ∈ L, a ≠ j → G.Adj (z' j) a := by
    intro j hj
    obtain ⟨hn, ha⟩ := mem_Nc.mp (hz'1 j hj)
    refine ⟨fun h => hn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz'2 j hj, h⟩)),
      fun a haL haj => ha a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haj, haL⟩))⟩
  have hz'z : ∀ j ∈ L \ H, G.Adj (z' j) (z j) := fun j hj =>
    (mem_Nc.mp (hz'1 j hj)).2 _ (Finset.mem_insert_self _ _)
  -- counting
  set D := L \ H with hD
  have hDc : D.card = s - H.card := by rw [hD, Finset.card_sdiff_of_subset hHL, hLc]
  have hinj : Set.InjOn z ↑D := by
    intro i hi j hj e
    by_contra hij
    exact (hzj i hi).2.1 (e ▸ (hzj j hj).2.2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hinj' : Set.InjOn z' ↑D := by
    intro i hi j hj e
    by_contra hij
    exact hz'3 i hi (e ▸ (hz'L j hj).2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hd12 : Disjoint D (Nc G L) := Finset.disjoint_left.mpr fun a ha h =>
    (mem_Nc.mp h).1 (Finset.mem_sdiff.mp ha).1
  have hd3 : Disjoint (D ∪ Nc G L) (D.image z) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hzj j hj).1 (Finset.mem_sdiff.mp ha).1
    · exact hz3 j hj ha
  have hd4 : Disjoint (D ∪ Nc G L ∪ D.image z) (D.image z') := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (hz'L j hj).1 (Finset.mem_sdiff.mp ha).1
      · exact hz'3 j hj ((mem_Nc.mp ha).2 j (Finset.mem_sdiff.mp hj).1)
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ha
      by_cases hij : i = j
      · subst hij
        exact (mem_Nc.mp (hz'1 i hj)).1 (e ▸ Finset.mem_insert_self _ _)
      · exact (hzj i hi).2.1 (e ▸ (hz'L j hj).2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hsub : D ∪ Nc G L ∪ D.image z ∪ D.image z' ⊆ Nc G H := by
    intro a ha
    rw [mem_Nc]
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨haL, haH⟩ := Finset.mem_sdiff.mp ha
          exact ⟨haH, fun b hb => hL a haL b (hHL hb) (fun e => haH (e ▸ hb))⟩
        · obtain ⟨h1, h2⟩ := mem_Nc.mp ha
          exact ⟨fun h => h1 (hHL h), fun b hb => h2 b (hHL hb)⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
        exact ⟨fun h => (hzj j hj).1 (hHL h), fun b hb =>
          (hzj j hj).2.2 b (hHL hb) (fun e => hjH (e ▸ hb))⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
      exact ⟨fun h => (hz'L j hj).1 (hHL h), fun b hb =>
        (hz'L j hj).2 b (hHL hb) (fun e => hjH (e ▸ hb))⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd12, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn hinj', hDc] at hc
  omega

end Core

/-! ## Main theorem -/

/-- **Erdős–Lovász Tihany for claw-free graphs containing `K_s`** (Longbrake–Tariq 2024,
Theorem 1.11, Tihany form, ALL `n`, no criticality reduction needed): for `2 ≤ s`, `2 ≤ t`,
`t ≤ 4 s - 3`. -/
theorem tihany_claw_free_of_clique {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hts : t + 3 ≤ 4 * s)
    (G : SimpleGraph (Fin n)) (hclaw : ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQc : s ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) G (t - 1) hno
  have hnot' : ¬ ColN G Finset.univ (s + t - 2) := fun h => hnot (colorable_of_colN_univ G h)
  have hcf' : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False :=
    fun K hK hKc => hcf K ⟨fun a ha b hb hab => hK a ha b hb hab, hKc⟩
  obtain ⟨L, hLQ, hLc⟩ := Finset.exists_subset_card_eq hQc
  have hL : IsClq G L := fun a ha b hb hab => hQ (hLQ ha) (hLQ hb) hab
  -- a vertex `u` with an `s`-clique outside its closed neighbourhood
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := nonedge ht hnot' hS hcf' hL hLc
  obtain ⟨huL, huA⟩ := mem_Nc.mp hu
  obtain ⟨a, haL⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hT, hTc⟩ := swap_clq hL hLc haL hv
  have huT : u ∉ insert v (L.erase a) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact huv h
    · exact huL (Finset.mem_of_mem_erase h)
  obtain ⟨L'', hL'', hL''c, huL'', -, hnb⟩ := clear ht hnot' hS u ∅ _ _ hT hTc huT
    (Finset.empty_subset _) ⟨v, Finset.mem_insert_self _ _, Finset.notMem_empty v, hnuv⟩ le_rfl
  have hdeg := deg_le hclaw hS hL'' hL''c huL'' (fun b hb => hnb b hb (Finset.notMem_empty b))
  -- the `s`-clique `L'` through `u`
  obtain ⟨hL', hL'c⟩ := swap_clq hL hLc haL hu
  have huL' : u ∈ insert u (L.erase a) := Finset.mem_insert_self _ _
  obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := nonedge ht hnot' hS hcf' hL' hL'c
  obtain ⟨hpL', hpA⟩ := mem_Nc.mp hp
  obtain ⟨hqL', hqA⟩ := mem_Nc.mp hq
  have hpu : p ≠ u := fun e => hpL' (e ▸ huL')
  obtain ⟨b, hb⟩ : ((insert u (L.erase a)).erase u).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huL', hL'c]; omega)
  obtain ⟨hbu, hbL'⟩ := Finset.mem_erase.mp hb
  -- common neighbours of `{p, u}`
  obtain ⟨hL1, hL1c⟩ := swap_clq hL' hL'c hbL' hp
  have hH : ({p, u} : Finset (Fin n)) ⊆ insert p ((insert u (L.erase a)).erase b) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hbu e.symm, huL'⟩)
  have hcn := common_nbrs ht hnot' hS hcf' hH hL1 hL1c
  rw [Finset.card_pair hpu] at hcn
  -- neighbours of `u` outside `N[p]`
  obtain ⟨hL0, hL0c⟩ := swap_clq hL' hL'c hbL' hq
  have hpL0 : p ∉ insert q ((insert u (L.erase a)).erase b) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hpq h
    · exact hpL' (Finset.mem_of_mem_erase h)
  have huL0 : ({u} : Finset (Fin n)) ⊆ insert q ((insert u (L.erase a)).erase b) := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hbu e.symm, huL'⟩)
  have hqu : q ≠ u := fun e => hqL' (e ▸ huL')
  obtain ⟨L2, hL2, hL2c, hpL2, huL2, hnb2⟩ := clear ht hnot' hS p {u} _ _ hL0 hL0c hpL0 huL0
    ⟨q, Finset.mem_insert_self _ _, fun h => hqu (Finset.mem_singleton.mp h), hnpq⟩ le_rfl
  have huL2' : u ∈ L2 := huL2 (Finset.mem_singleton_self u)
  obtain ⟨c, hc⟩ : (L2.erase u).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huL2', hL2c]; omega)
  have hpc : ¬ G.Adj p c := hnb2 c (Finset.mem_of_mem_erase hc)
    (fun h => Finset.ne_of_mem_erase hc (Finset.mem_singleton.mp h))
  obtain ⟨z, hzN, hzp, hzp'⟩ := escape ht hnot' hS hL2 hL2c hpL2 (Finset.mem_of_mem_erase hc) hpc
  obtain ⟨hzL2, hzA⟩ := mem_Nc.mp hzN
  -- assemble the neighbourhood of `u`
  set Out := insert z (L2.erase u) with hOut
  have hOutc : Out.card = s := by
    rw [hOut, Finset.card_insert_of_notMem (fun h => hzL2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem huL2', hL2c]
    omega
  have hOutp : ∀ w ∈ Out, w ≠ p ∧ ¬ G.Adj w p := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hzp, hzp'⟩
    · refine ⟨fun e => hpL2 (e ▸ Finset.mem_of_mem_erase hw), fun h => hnb2 w
        (Finset.mem_of_mem_erase hw) (fun h' => Finset.ne_of_mem_erase hw
          (Finset.mem_singleton.mp h')) h.symm⟩
  have hdis1 : Disjoint (Nc G {p, u}) Out := by
    rw [Finset.disjoint_left]
    intro w hw hwO
    exact (hOutp w hwO).2 ((mem_Nc.mp hw).2 p (Finset.mem_insert_self _ _))
  have hpnot : p ∉ Nc G {p, u} ∪ Out := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (mem_Nc.mp h).1 (Finset.mem_insert_self _ _)
    · exact (hOutp p h).1 rfl
  have hsub : insert p (Nc G {p, u} ∪ Out) ⊆ Finset.univ.filter (G.Adj u) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (hpA u huL').symm
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact ((mem_Nc.mp hw).2 u (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))).symm
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hzA u huL2').symm
        · exact hL2 u huL2' w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hpnot, Finset.card_union_of_disjoint hdis1, hOutc] at h1
  omega

/-- **Capstone**: Tihany for claw-free graphs with `max(s, t) ≤ 4 min(s, t) - 3` containing
`K_min(s,t)`. -/
theorem tihany_claw_free_of_min_clique {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hts : t + 3 ≤ 4 * s) (hst : s + 3 ≤ 4 * t) (G : SimpleGraph (Fin n)) (hclaw : ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQc : min s t ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  rcases le_total s t with h | h
  · exact tihany_claw_free_of_clique hs ht hts G hclaw hnot hcf Q hQ (by rwa [min_eq_left h] at hQc)
  · obtain ⟨B, A, hBA, hB, hA⟩ := tihany_claw_free_of_clique ht hs hst G hclaw
      (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) Q hQ (by rwa [min_eq_right h] at hQc)
    exact ⟨A, B, hBA.symm, hA, hB⟩
/-- Self-contained `R(3, 3) ≤ 6`: every triangle-free induced subset of size `≥ 6` has an
independent triple. -/
lemma ramsey_3_3_ind {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : 6 ≤ S.card)
    (htf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨v, hvT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let N := (T.erase v).filter (G.Adj v)
  let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : N.card + M.card = 5 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
    rw [Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hTS)), hIcard, ?_⟩
    intro x hx y hy hxy
    have hxN := Finset.mem_filter.mp (hIN hx)
    have hyN := Finset.mem_filter.mp (hIN hy)
    exact htf v (hTS hvT) x (hTS (Finset.mem_of_mem_erase hxN.1))
      y (hTS (Finset.mem_of_mem_erase hyN.1)) hxN.2 hyN.2 hxy
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨M3, hM3M, hM3card⟩ := Finset.exists_subset_card_eq hM3
    obtain ⟨a, b, c, hab, hac, hbc, hM3eq⟩ := Finset.card_eq_three.mp hM3card
    have hmem : ∀ x, x ∈ ({a, b, c} : Finset (Fin n)) → x ∈ T.erase v ∧ ¬ G.Adj v x := by
      intro x hx; rw [← hM3eq] at hx; exact Finset.mem_filter.mp (hM3M hx)
    obtain ⟨haT, hna⟩ := hmem a (by simp)
    obtain ⟨hbT, hnb⟩ := hmem b (by simp)
    obtain ⟨hcT, hnc⟩ := hmem c (by simp)
    have mk_ind : ∀ x y : Fin n, x ≠ y → x ∈ T.erase v → y ∈ T.erase v →
        ¬ G.Adj v x → ¬ G.Adj v y → ¬ G.Adj x y →
        ∃ I ⊆ S, I.card = 3 ∧ ∀ p ∈ I, ∀ q ∈ I, ¬ G.Adj p q := fun x y hxy hxT hyT hnx hny hnxy => by
      refine ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hxT)
        · exact hTS (Finset.mem_of_mem_erase hyT)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hxT).1.symm, (Finset.mem_erase.mp hyT).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hnx hpq
        · exact hny hpq
        · exact hnx hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hny hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        · exact (htf a (hTS (Finset.mem_of_mem_erase haT)) b (hTS (Finset.mem_of_mem_erase hbT))
            c (hTS (Finset.mem_of_mem_erase hcT)) h1 h2 h3).elim
        · exact mk_ind b c hbc hbT hcT hnb hnc h3
      · exact mk_ind a c hac haT hcT hna hnc h2
    · exact mk_ind a b hab haT hbT hna hnb h1

/-- Parity of degree sum on any finite subset: `∑ v ∈ T, |{w ∈ T : G.Adj v w}|` is even. -/
private lemma even_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    Even (∑ v ∈ T, (T.filter (G.Adj v)).card) := by
  have h := (G.induce (T : Set (Fin n))).sum_degrees_eq_twice_card_edges
  have heq : ∑ v ∈ T, (T.filter (G.Adj v)).card =
      ∑ x : ↥(T : Set (Fin n)), (G.induce (T : Set (Fin n))).degree x := by
    rw [← Finset.sum_attach T (fun v => (T.filter (G.Adj v)).card)]
    refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw; simp [(Finset.mem_filter.mp hw).2]
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro y hy; exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by simpa using hy⟩, rfl⟩
  rw [heq, h]; exact ⟨_, by ring⟩

/-- Self-contained `R(3, 4) ≤ 9`: every `K_4`-free induced subset of size `≥ 9` contains an
independent triple. -/
lemma ramsey_3_4_ind {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (S : Finset (Fin n)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  by_contra hno
  have hall5 : ∀ v ∈ T, (T.filter (G.Adj v)).card = 5 := fun v hvT => by
    let N := T.filter (G.Adj v)
    let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
    have hN_eq : (T.erase v).filter (G.Adj v) = N := by
      ext w; simp only [N, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h2.ne.symm, h1⟩, h2⟩⟩
    have hsum : N.card + M.card = 8 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
      rw [hN_eq, Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
    have hN_le5 : N.card ≤ 5 := by
      by_contra h6
      have hNtf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, G.Adj x y → G.Adj x z → ¬ G.Adj y z :=
        fun x hx y hy z hz hxy hxz hyz =>
          hK4 v x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            (Finset.mem_filter.mp hz).2 hxy hxz hyz
      obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3_ind G N (by omega) hNtf
      exact hno ⟨I, hIN.trans ((Finset.filter_subset _ _).trans hTS), hIcard, hIind⟩
    have hM_clq : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnxy
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      refine hno ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hx'.1)
        · exact hTS (Finset.mem_of_mem_erase hy'.1)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hx'.1).1.symm, (Finset.mem_erase.mp hy'.1).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hx'.2 hpq
        · exact hy'.2 hpq
        · exact hx'.2 hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hy'.2 hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    have hM_le3 : M.card ≤ 3 := by
      by_contra h4
      obtain ⟨M4, hM4M, hM4card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ M.card)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < M4.card)
      have ha1 := Finset.card_erase_of_mem ha; rw [hM4card] at ha1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (M4.erase a).card)
      have hb1 := Finset.card_erase_of_mem hb; rw [ha1] at hb1
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((M4.erase a).erase b).card)
      have hc1 := Finset.card_erase_of_mem hc; rw [hb1] at hc1
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((M4.erase a).erase b).erase c).card)
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
      have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
      have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
      have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
      have haM := hM4M ha
      have hbM := hM4M (Finset.mem_of_mem_erase hb)
      have hcM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      have hdM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))
      exact hK4 a b c d (hM_clq a haM b hbM hab) (hM_clq a haM c hcM hac) (hM_clq a haM d hdM had)
        (hM_clq b hbM c hcM hbc) (hM_clq b hbM d hdM hbd) (hM_clq c hcM d hdM hcd)
    show N.card = 5; omega
  have hev := even_sum_deg G T
  have hsum45 : ∑ v ∈ T, (T.filter (G.Adj v)).card = 45 := by
    calc ∑ v ∈ T, (T.filter (G.Adj v)).card = ∑ _v ∈ T, 5 := Finset.sum_congr rfl hall5
      _ = T.card * 5 := by simp
      _ = 45 := by rw [hTcard]
  rw [hsum45] at hev
  obtain ⟨r, hr⟩ := hev; omega


/-! ## Unconditional corollaries for small `s` -/

/-- Greedy colouring: maximum degree `≤ d` gives a proper `(d + 1)`-colouring. -/
lemma colN_of_maxdeg (G : SimpleGraph (Fin n)) (d : ℕ)
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ d) : ColN G Finset.univ (d + 1) := by
  suffices h : ∀ S : Finset (Fin n), ColN G S (d + 1) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun v hv => absurd hv (Finset.notMem_empty v),
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert v S hvS ih =>
    obtain ⟨c, hcb, hcp⟩ := ih
    set U := (S.filter (G.Adj v)).image c with hU
    have hUc : U.card < (Finset.range (d + 1)).card := by
      rw [Finset.card_range, hU]
      have h1 := Finset.card_image_le (s := S.filter (G.Adj v)) (f := c)
      have h2 : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      have := hd v
      omega
    obtain ⟨col, hcol, hcolU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
    have hfree : ∀ b ∈ S, G.Adj v b → c b ≠ col := by
      intro b hb hvb e
      exact hcolU (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩, e⟩)
    refine ⟨Function.update c v col, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · rw [hwv, Function.update_self]; exact Finset.mem_range.mp hcol
      · rw [Function.update_of_ne hwv]
        exact hcb w ((Finset.mem_insert.mp hw).resolve_left hwv)
    · intro a ha b hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact absurd (hav.trans hbv.symm) hab.ne
      · rw [hav, Function.update_self, Function.update_of_ne hbv]
        have hbS := (Finset.mem_insert.mp hb).resolve_left hbv
        exact fun e => hfree b hbS (hav ▸ hab) e.symm
      · rw [hbv, Function.update_self, Function.update_of_ne hav]
        have haS := (Finset.mem_insert.mp ha).resolve_left hav
        exact hfree a haS (hbv ▸ hab.symm)
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hcp a ((Finset.mem_insert.mp ha).resolve_left hav) b
          ((Finset.mem_insert.mp hb).resolve_left hbv) hab

lemma clique_of_le {G : SimpleGraph (Fin n)} {m : ℕ}
    (h : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → m ≤ Q.card → False)
    (K : Finset (Fin n)) (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) (hKc : m ≤ K.card) : False :=
  h K (fun a ha b hb hab => hK a ha b hb hab) hKc

/-- Small cliques from pairwise adjacencies. -/
lemma clq3 {G : SimpleGraph (Fin n)} {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) :
    (∀ x ∈ ({a, b, c} : Finset (Fin n)), ∀ y ∈ ({a, b, c} : Finset (Fin n)), x ≠ y → G.Adj x y) ∧
      3 ≤ ({a, b, c} : Finset (Fin n)).card := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact G.adj_symm (by assumption)
  · have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab.ne, hac.ne]
    have := Finset.card_insert_of_notMem h1
    rw [Finset.card_pair hbc.ne] at this
    omega

lemma clq4 {G : SimpleGraph (Fin n)} {a b c d : Fin n} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) :
    (∀ x ∈ ({a, b, c, d} : Finset (Fin n)), ∀ y ∈ ({a, b, c, d} : Finset (Fin n)), x ≠ y →
      G.Adj x y) ∧ 4 ≤ ({a, b, c, d} : Finset (Fin n)).card := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact G.adj_symm (by assumption)
  · have h1 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab.ne, hac.ne, had.ne]
    have h2 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc.ne, hbd.ne]
    have e1 := Finset.card_insert_of_notMem h1
    have e2 := Finset.card_insert_of_notMem h2
    rw [Finset.card_pair hcd.ne] at e2
    omega

/-- **`(2, t)`-Tihany for ALL claw-free graphs, `2 ≤ t ≤ 5`.** -/
theorem tihany_2_t_claw_free {t : ℕ} (ht : 2 ≤ t) (ht5 : t ≤ 5) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (2 + t - 2)) (hcf : G.CliqueFree (2 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 1 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases hE : ∃ x y : Fin n, G.Adj x y
  · obtain ⟨x, y, hxy⟩ := hE
    have hQ : G.IsClique (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hxy
      · exact hxy.symm
      · exact absurd rfl hab
    exact tihany_claw_free_of_clique (s := 2) le_rfl ht (by omega) G hclaw hnot hcf _ hQ
      (Finset.card_pair hxy.ne).ge
  · push Not at hE
    exact absurd (colorable_of_colN_univ G ((colN_of_maxdeg G 0 (fun v => by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun w _ => hE v w)).mono (by omega))) hnot

/-- **`(3, t)`-Tihany for ALL claw-free graphs, `2 ≤ t ≤ 9`.** -/
theorem tihany_3_t_claw_free {t : ℕ} (ht : 2 ≤ t) (ht9 : t ≤ 9) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (3 + t - 2)) (hcf : G.CliqueFree (3 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h3 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 3 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h3
    exact tihany_claw_free_of_clique (s := 3) (by norm_num) ht (by omega) G hclaw hnot hcf Q hQ hQc
  · push Not at h3
    have hno : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → 3 ≤ Q.card → False :=
      fun Q hQ hQc => absurd hQc (by have := h3 Q hQ; omega)
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
      intro v
      by_contra h
      push Not at h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
      have hva := (Finset.mem_filter.mp ha).2
      have hvb := (Finset.mem_filter.mp hb).2
      have hvc := (Finset.mem_filter.mp hc).2
      rcases hclaw v a b c hva hvb hvc hab hac hbc with h | h | h
      · exact clique_of_le hno _ (clq3 hva hvb h).1 (clq3 hva hvb h).2
      · exact clique_of_le hno _ (clq3 hva hvc h).1 (clq3 hva hvc h).2
      · exact clique_of_le hno _ (clq3 hvb hvc h).1 (clq3 hvb hvc h).2
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 2 hdeg).mono (by omega)))).elim

/-- **`(4, t)`-Tihany for ALL claw-free graphs, `4 ≤ t ≤ 13`** (via `R(3, 3) = 6`). -/
theorem tihany_4_t_claw_free {t : ℕ} (ht : 4 ≤ t) (ht13 : t ≤ 13) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (4 + t - 2)) (hcf : G.CliqueFree (4 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 3 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h4 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 4 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h4
    exact tihany_claw_free_of_clique (s := 4) (by norm_num) (by omega) (by omega) G hclaw hnot hcf
      Q hQ hQc
  · push Not at h4
    have hno : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → 4 ≤ Q.card → False :=
      fun Q hQ hQc => absurd hQc (by have := h4 Q hQ; omega)
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 5 := by
      intro v
      by_contra h
      push Not at h
      set N := Finset.univ.filter (G.Adj v) with hN
      have hvN : ∀ x ∈ N, G.Adj v x := fun x hx => (Finset.mem_filter.mp hx).2
      obtain ⟨I, hIN, hIc, hIind⟩ := ramsey_3_3_ind G N (by omega) (by
        intro x hx y hy z hz hxy hxz hyz
        exact clique_of_le hno _ (clq4 (hvN x hx) (hvN y hy) (hvN z hz) hxy hxz hyz).1
          (clq4 (hvN x hx) (hvN y hy) (hvN z hz) hxy hxz hyz).2)
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < I.card by omega)
      rcases hclaw v a b c (hvN a (hIN ha)) (hvN b (hIN hb)) (hvN c (hIN hc)) hab hac hbc with
        h | h | h
      · exact hIind a ha b hb h
      · exact hIind a ha c hc h
      · exact hIind b hb c hc h
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 5 hdeg).mono (by omega)))).elim

/-- The graph `G` restricted to the vertex set `S` (as a graph on the same vertex type). -/
def restr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **`(5, t)`-Tihany for ALL claw-free graphs, `6 ≤ t ≤ 17`** (via `R(3, 4) = 9`). -/
theorem tihany_5_t_claw_free {t : ℕ} (ht : 6 ≤ t) (ht17 : t ≤ 17) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (5 + t - 2)) (hcf : G.CliqueFree (5 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 4 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h5 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 5 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h5
    exact tihany_claw_free_of_clique (s := 5) (by norm_num) (by omega) (by omega) G hclaw hnot hcf
      Q hQ hQc
  · push Not at h5
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 8 := by
      intro v
      by_contra h
      push Not at h
      set N := Finset.univ.filter (G.Adj v) with hN
      have hvN : ∀ x ∈ N, G.Adj v x := fun x hx => (Finset.mem_filter.mp hx).2
      obtain ⟨I, hIN, hIc, hIind⟩ := ramsey_3_4_ind (restr G N) (by
        intro a b c d hab hac had hbc hbd hcd
        have hva := hvN a hab.2.1
        have hvb := hvN b hab.2.2
        have hvc := hvN c hac.2.2
        have hvd := hvN d had.2.2
        have hQ : G.IsClique (({v, a, b, c, d} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases hy with rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hxy
            | assumption
            | exact G.adj_symm (by assumption)
            | exact hab.1 | exact hac.1 | exact had.1 | exact hbc.1 | exact hbd.1 | exact hcd.1
            | exact hab.1.symm | exact hac.1.symm | exact had.1.symm | exact hbc.1.symm
            | exact hbd.1.symm | exact hcd.1.symm
        have hcard : 5 ≤ ({v, a, b, c, d} : Finset (Fin n)).card := by
          have h1 : v ∉ ({a, b, c, d} : Finset (Fin n)) := by simp [hva.ne, hvb.ne, hvc.ne, hvd.ne]
          have h2 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab.1.ne, hac.1.ne, had.1.ne]
          have h3 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc.1.ne, hbd.1.ne]
          have e1 := Finset.card_insert_of_notMem h1
          have e2 := Finset.card_insert_of_notMem h2
          have e3 := Finset.card_insert_of_notMem h3
          rw [Finset.card_pair hcd.1.ne] at e3
          omega
        have := h5 _ hQ
        omega) N (by omega)
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < I.card by omega)
      have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy h =>
        hIind x hx y hy ⟨h, hIN hx, hIN hy⟩
      rcases hclaw v a b c (hvN a (hIN ha)) (hvN b (hIN hb)) (hvN c (hIN hc)) hab hac hbc with
        h | h | h
      · exact hind a ha b hb h
      · exact hind a ha c hc h
      · exact hind b hb c hc h
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 8 hdeg).mono (by omega)))).elim

/-! ## General Ramsey bound `R(3, m) ≤ m(m + 1)/2 − 1` for `m ≥ 4` -/

/-- A vertex set with no independent triple and no `m`-clique (`m ≥ 4`) has at most
`m(m + 1)/2 − 2` elements, i.e. `R(3, m) ≤ m(m + 1)/2 − 1` (induction from `R(3, 4) = 9`). -/
lemma ramsey_gen (G : SimpleGraph (Fin n)) : ∀ m, 4 ≤ m → ∀ S : Finset (Fin n),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) →
    (∀ K ⊆ S, IsClq G K → K.card < m) → 2 * S.card + 4 ≤ m * (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hα hK
    by_contra hlt
    push Not at hlt
    obtain ⟨I, hIS, hIc, hIind⟩ := ramsey_3_4_ind (restr G S) (by
      intro a b c d hab hac had hbc hbd hcd
      obtain ⟨hcl, hcard⟩ := clq4 hab.1 hac.1 had.1 hbc.1 hbd.1 hcd.1
      have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hab.2.1
        · exact hab.2.2
        · exact hac.2.2
        · exact had.2.2
      have := hK _ hsub hcl
      omega) S (by omega)
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < I.card by omega)
    rcases hα a (hIS ha) b (hIS hb) c (hIS hc) hab hac hbc with h | h | h
    · exact hIind a ha b hb ⟨h, hIS ha, hIS hb⟩
    · exact hIind a ha c hc ⟨h, hIS ha, hIS hc⟩
    · exact hIind b hb c hc ⟨h, hIS hb, hIS hc⟩
  | succ m hm ih =>
    intro S hα hK
    rcases S.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, Finset.card_empty]
      have : 4 * 4 ≤ (m + 1) * (m + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hsplit := Finset.card_filter_add_card_filter_not (s := S.erase v) (fun w => G.Adj v w)
      have hMcl : IsClq G ((S.erase v).filter (fun w => ¬ G.Adj v w)) := by
        intro x hx y hy hxy
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
        have hyv : y ≠ v := (Finset.mem_erase.mp hy1).1
        rcases hα v hv x (Finset.mem_erase.mp hx1).2 y (Finset.mem_erase.mp hy1).2
          (Ne.symm hxv) (Ne.symm hyv) hxy with h | h | h
        · exact absurd h hx2
        · exact absurd h hy2
        · exact h
      have hMc := hK _ (fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2) hMcl
      have hNS : ∀ x ∈ (S.erase v).filter (fun w => G.Adj v w), x ∈ S := fun x hx =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
      have ihN := ih ((S.erase v).filter (fun w => G.Adj v w))
        (fun x hx y hy z hz => hα x (hNS x hx) y (hNS y hy) z (hNS z hz))
        (by
          intro K hKN hKcl
          have hvK : v ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKN h)).1).1 rfl
          have h1 := hK (insert v K) (Finset.insert_subset hv (fun x hx => hNS x (hKN hx)))
            (isClq_insert hKcl (fun a ha => (Finset.mem_filter.mp (hKN ha)).2))
          rw [Finset.card_insert_of_notMem hvK] at h1
          omega)
      have hSc := Finset.card_erase_add_one hv
      have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 := by ring
      rw [e]
      generalize m * (m + 1) = P at ihN ⊢
      omega

/-! ## Claw-free Tihany on the region `(s − 1)(s − 2)/2 ≤ t ≤ 4s − 3` -/

/-- **Erdős–Lovász Tihany for ALL claw-free graphs on the region
`5 ≤ s`, `(s − 1)(s − 2) ≤ 2t`, `t ≤ 4s − 3`** (ALL `n`): with a `K_s`, File #102's
Longbrake–Tariq theorem applies; without one, each neighbourhood has `α ≤ 2` and no `K_{s−1}`,
so `deg ≤ (s − 1)s/2 − 2` by `ramsey_gen` and greedy colouring uses `≤ s + t − 2` colours.
The region is nonempty exactly for `5 ≤ s ≤ 10`. -/
theorem tihany_claw_free_region {s t : ℕ} (hs : 5 ≤ s) (ht : 2 ≤ t) (hts : t + 3 ≤ 4 * s)
    (hreg : (s - 1) * (s - 2) ≤ 2 * t) (G : SimpleGraph (Fin n)) (hclaw : ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases hQ : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ s ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := hQ
    exact tihany_claw_free_of_clique (by omega) ht hts G hclaw hnot hcf Q hQ hQc
  · push Not at hQ
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ s + t - 3 := by
      intro v
      have h := ramsey_gen G (s - 1) (by omega) (Finset.univ.filter (G.Adj v))
        (fun x hx y hy z hz hxy hxz hyz => hclaw v x y z (Finset.mem_filter.mp hx).2
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hxy hxz hyz)
        (fun K hKN hKcl => by
          have hvK : v ∉ K := fun h => G.irrefl (Finset.mem_filter.mp (hKN h)).2
          have hcl := isClq_insert hKcl (fun a ha => (Finset.mem_filter.mp (hKN ha)).2)
          have h1 := hQ (insert v K) (fun a ha b hb hab => hcl a ha b hb hab)
          rw [Finset.card_insert_of_notMem hvK] at h1
          omega)
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 5 := ⟨s - 5, by omega⟩
      have e1 : r + 5 - 1 = r + 4 := by omega
      have e2 : r + 5 - 2 = r + 3 := by omega
      rw [e1] at h
      rw [e1, e2] at hreg
      have e3 : (r + 4) * (r + 4 + 1) = (r + 4) * (r + 3) + 2 * r + 8 := by ring
      rw [e3] at h
      generalize (r + 4) * (r + 3) = P at h hreg
      omega
    exact (hnot (colorable_of_colN_univ G
      ((colN_of_maxdeg G (s + t - 3) hdeg).mono (by omega)))).elim

/-- **`(6, t)`-Tihany for ALL claw-free graphs, `10 ≤ t ≤ 21`.** -/
theorem tihany_6_t_claw_free {t : ℕ} (ht : 10 ≤ t) (ht' : t ≤ 21) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (6 + t - 2)) (hcf : G.CliqueFree (6 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 5 ∧ ¬ (G.induce B).Colorable (t - 1) :=
  tihany_claw_free_region (s := 6) (by norm_num) (by omega) (by omega) (by omega) G hclaw hnot hcf

/-- **`(7, t)`-Tihany for ALL claw-free graphs, `15 ≤ t ≤ 25`.** -/
theorem tihany_7_t_claw_free {t : ℕ} (ht : 15 ≤ t) (ht' : t ≤ 25) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (7 + t - 2)) (hcf : G.CliqueFree (7 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 6 ∧ ¬ (G.induce B).Colorable (t - 1) :=
  tihany_claw_free_region (s := 7) (by norm_num) (by omega) (by omega) (by omega) G hclaw hnot hcf

/-- **`(8, t)`-Tihany for ALL claw-free graphs, `21 ≤ t ≤ 29`.** -/
theorem tihany_8_t_claw_free {t : ℕ} (ht : 21 ≤ t) (ht' : t ≤ 29) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (8 + t - 2)) (hcf : G.CliqueFree (8 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 7 ∧ ¬ (G.induce B).Colorable (t - 1) :=
  tihany_claw_free_region (s := 8) (by norm_num) (by omega) (by omega) (by omega) G hclaw hnot hcf

/-- **`(9, t)`-Tihany for ALL claw-free graphs, `28 ≤ t ≤ 33`.** -/
theorem tihany_9_t_claw_free {t : ℕ} (ht : 28 ≤ t) (ht' : t ≤ 33) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (9 + t - 2)) (hcf : G.CliqueFree (9 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 8 ∧ ¬ (G.induce B).Colorable (t - 1) :=
  tihany_claw_free_region (s := 9) (by norm_num) (by omega) (by omega) (by omega) G hclaw hnot hcf

/-- **`(10, t)`-Tihany for ALL claw-free graphs, `36 ≤ t ≤ 37`.** -/
theorem tihany_10_t_claw_free {t : ℕ} (ht : 36 ≤ t) (ht' : t ≤ 37) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (10 + t - 2)) (hcf : G.CliqueFree (10 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 9 ∧ ¬ (G.induce B).Colorable (t - 1) :=
  tihany_claw_free_region (s := 10) (by norm_num) (by omega) (by omega) (by omega) G hclaw hnot hcf

end Erdos628TihanyClawFreeRegion
