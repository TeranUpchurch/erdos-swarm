import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany `(3, 5)` at `ω = 4`: COMPLETE for ALL graphs

**Main theorem (`tihany_3_5_omega4`, Stiebitz 1988, ALL `n`)**: every graph `G` on `Fin n` with
`¬ G.Colorable 6` that contains a `K_4` but no `K_5` has vertex-disjoint induced subgraphs of
chromatic number `≥ 3` and `≥ 5`.

This is a self-contained formalization of Stiebitz's argument, following Z.-X. Song's survey §3.
* `complete_witness` (Theorem 2.2(i)): for a triangle `K` and a `4`-colouring of `G - K`, every
  colour class contains a vertex complete to `K`.
* Stiebitz sequences (`Good`): every prefix is uniquely `4`-colourable, and every vertex from the
  third on closes a triangle with two earlier vertices. Take one of maximal length, and among
  those one whose outside has the shortest odd closed walk.
* The last vertex `x_r` lies in a triangle `K = {x_ℓ, x_j, x_r}` with `(j, ℓ)` lexicographically
  maximal. So every vertex of `X` complete to `K` precedes `x_ℓ`, and these vertices are
  monochromatic in any `4`-colouring of `G - K`. This gives three vertices `u₁, u₂, u₃ ∉ X`
  complete to `K`. By maximality and `uniq_extend`, each `G - X - uᵢ` is bipartite.
* `descent`: a shortest odd closed walk outside `X` meets every `uᵢ`. Rerouting it through
  `x_r` gives a strictly shorter one outside `X - x_r + u_c`, which is again a maximal Stiebitz
  sequence. This contradicts the minimal choice.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35Omega4

variable {n : ℕ}

/-! ## Part 1 — colourings on vertex sets -/

/-- `c` is a proper colouring of `G[S]`. -/
def PropOn (G : SimpleGraph (Fin n)) {k : ℕ} (S : Finset (Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `G[S]` is `k`-colourable. -/
def ColOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, PropOn G S c

/-- `G[S]` is uniquely `4`-colourable (all proper `4`-colourings induce the same partition). -/
def UniqOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ColOn G S 4 ∧ ∀ c1 c2 : Fin n → Fin 4, PropOn G S c1 → PropOn G S c2 →
    ∀ a ∈ S, ∀ b ∈ S, (c1 a = c1 b ↔ c2 a = c2 b)

/-- The prefix `{f 0, …, f (i - 1)}`. -/
def Pre (f : ℕ → Fin n) (i : ℕ) : Finset (Fin n) := (Finset.range i).image f

/-- Stiebitz's sequences: injective, every prefix uniquely `4`-colourable, and every vertex
from the third on lies in a triangle with two earlier vertices. -/
def Good (G : SimpleGraph (Fin n)) (r : ℕ) (f : ℕ → Fin n) : Prop :=
  (∀ i < r, ∀ j < r, f i = f j → i = j) ∧
  (∀ i ≤ r, UniqOn G (Pre f i)) ∧
  (∀ i < r, 2 ≤ i → ∃ j1 < i, ∃ j2 < i,
    G.Adj (f i) (f j1) ∧ G.Adj (f i) (f j2) ∧ G.Adj (f j1) (f j2))

/-- `G[S]` has an odd closed walk of length `L`. -/
def OddIn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (L : ℕ) : Prop :=
  ∃ v : Fin n, ∃ w : G.Walk v v, w.length = L ∧ Odd L ∧ ∀ x ∈ w.support, x ∈ S

lemma PropOn.mono {G : SimpleGraph (Fin n)} {k : ℕ} {S T : Finset (Fin n)} {c : Fin n → Fin k}
    (h : PropOn G T c) (hST : S ⊆ T) : PropOn G S c :=
  fun a ha b hb hab => h a (hST ha) b (hST hb) hab

lemma fin4_cover (x y z w a : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : a = x ∨ a = y ∨ a = z ∨ a = w := by
  have := x.isLt; have := y.isLt; have := z.isLt; have := w.isLt; have := a.isLt
  simp only [Fin.ext_iff, ne_eq] at *
  omega

lemma fin4_eq (x y z p q : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) :
    p = q := by
  have := x.isLt; have := y.isLt; have := z.isLt; have := p.isLt; have := q.isLt
  simp only [Fin.ext_iff, ne_eq] at *
  omega

lemma fin4_avoid (x y z : Fin 4) : ∃ col : Fin 4, col ≠ x ∧ col ≠ y ∧ col ≠ z := by
  revert x y z; decide

lemma fin4_shift (x : Fin 4) : x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 3 ≠ x ∧ x + 1 ≠ x + 2 ∧
    x + 1 ≠ x + 3 ∧ x + 2 ≠ x + 3 := by
  revert x; decide

lemma colOn_of_induce (G : SimpleGraph (Fin n)) {T : Set (Fin n)} {S : Finset (Fin n)}
    (hST : ∀ x ∈ S, x ∈ T) {k : ℕ} (hk : 0 < k) (h : (G.induce T).Colorable k) :
    ColOn G S k := by
  obtain ⟨C⟩ := h
  refine ⟨fun v => if hv : v ∈ T then C ⟨v, hv⟩ else ⟨0, hk⟩, ?_⟩
  intro a ha b hb hab
  have ha' := hST a ha
  have hb' := hST b hb
  simp only [dif_pos ha', dif_pos hb']
  exact C.valid hab

lemma col6_of_split (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h4 : ColOn G S 4)
    (h2 : ColOn G Sᶜ 2) : G.Colorable 6 := by
  obtain ⟨c4, hc4⟩ := h4
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨Coloring.mk (fun v => if v ∈ S then ⟨(c4 v).val, by have := (c4 v).isLt; omega⟩
    else ⟨4 + (c2 v).val, by have := (c2 v).isLt; omega⟩) ?_⟩
  intro a b hab heq
  have := (c4 a).isLt; have := (c4 b).isLt
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [ha, hb, if_true, if_false, Fin.mk.injEq] at heq
  · exact hc4 a ha b hb hab (Fin.ext heq)
  · omega
  · omega
  · exact hc2 a (Finset.mem_compl.mpr ha) b (Finset.mem_compl.mpr hb) hab (Fin.ext (by omega))

lemma colorable6_of_nat (G : SimpleGraph (Fin n)) (g : Fin n → ℕ) (m : ℕ) (hm : m ≤ 6)
    (hlt : ∀ v, g v < 7) (hne : ∀ v, g v ≠ m) (hp : ∀ x y, G.Adj x y → g x ≠ g y) :
    G.Colorable 6 := by
  refine ⟨Coloring.mk (fun v => ⟨if g v < m then g v else g v - 1,
    by have := hlt v; have := hne v; split_ifs <;> omega⟩) ?_⟩
  intro x y hxy heq
  simp only [Fin.mk.injEq] at heq
  have h1 := hp x y hxy; have := hne x; have := hne y
  split_ifs at heq <;> omega

lemma no_K5 (G : SimpleGraph (Fin n)) (hcf : G.CliqueFree 5) (v0 v1 v2 v3 v4 : Fin n)
    (h01 : G.Adj v0 v1) (h02 : G.Adj v0 v2) (h03 : G.Adj v0 v3) (h04 : G.Adj v0 v4)
    (h12 : G.Adj v1 v2) (h13 : G.Adj v1 v3) (h14 : G.Adj v1 v4) (h23 : G.Adj v2 v3)
    (h24 : G.Adj v2 v4) (h34 : G.Adj v3 v4) : False := by
  let v : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have hv : ∀ i j : Fin 5, i ≠ j → G.Adj (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact h01.symm | exact h02.symm | exact h03.symm | exact h04.symm | exact h12.symm | exact h13.symm | exact h14.symm | exact h23.symm | exact h24.symm | exact h34.symm
  have hinj : Function.Injective v := fun i j hij => by
    by_contra hne
    have h := hv i j hne
    rw [hij] at h
    exact G.loopless.irrefl _ h
  apply hcf (Finset.univ.image v)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hv i j (fun e => hxy (e ▸ rfl))
  · rw [Finset.card_image_of_injective _ hinj]; simp

lemma uniq_of_clique (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) (hcol : ColOn G S 4) : UniqOn G S := by
  refine ⟨hcol, fun c1 c2 h1 h2 a ha b hb => ?_⟩
  by_cases hab : a = b
  · subst hab; simp
  · exact ⟨fun e => absurd e (h1 a ha b hb (hS a ha b hb hab)),
      fun e => absurd e (h2 a ha b hb (hS a ha b hb hab))⟩

/-- Adding a vertex `u` adjacent to three differently coloured vertices keeps unique
colourability. -/
lemma uniq_extend (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : UniqOn G S)
    {a b d u : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (c0 : Fin n → Fin 4)
    (hc0 : PropOn G S c0) (hab : c0 a ≠ c0 b) (had : c0 a ≠ c0 d) (hbd : c0 b ≠ c0 d)
    (_hu : u ∉ S) (hua : G.Adj u a) (hub : G.Adj u b) (hud : G.Adj u d)
    (hcol : ColOn G (insert u S) 4) : UniqOn G (insert u S) := by
  refine ⟨hcol, ?_⟩
  have key : ∀ c : Fin n → Fin 4, PropOn G (insert u S) c → ∀ x ∈ S,
      (c u = c x ↔ (c x ≠ c a ∧ c x ≠ c b ∧ c x ≠ c d)) := by
    intro c hc x hx
    have hcS : PropOn G S c := hc.mono (Finset.subset_insert u S)
    have e1 : c a ≠ c b := fun e => hab ((hS.2 c c0 hcS hc0 a ha b hb).mp e)
    have e2 : c a ≠ c d := fun e => had ((hS.2 c c0 hcS hc0 a ha d hd).mp e)
    have e3 : c b ≠ c d := fun e => hbd ((hS.2 c c0 hcS hc0 b hb d hd).mp e)
    have hmu := Finset.mem_insert_self u S
    have f1 : c u ≠ c a := hc u hmu a (Finset.mem_insert_of_mem ha) hua
    have f2 : c u ≠ c b := hc u hmu b (Finset.mem_insert_of_mem hb) hub
    have f3 : c u ≠ c d := hc u hmu d (Finset.mem_insert_of_mem hd) hud
    constructor
    · intro e; rw [← e]; exact ⟨f1, f2, f3⟩
    · rintro ⟨g1, g2, g3⟩
      rcases fin4_cover (c a) (c b) (c d) (c u) (c x) e1 e2 (Ne.symm f1) e3 (Ne.symm f2)
        (Ne.symm f3) with h | h | h | h
      · exact absurd h g1
      · exact absurd h g2
      · exact absurd h g3
      · exact h.symm
  intro c1 c2 h1 h2 x hx y hy
  have h1S := h1.mono (Finset.subset_insert u S)
  have h2S := h2.mono (Finset.subset_insert u S)
  have tr : ∀ z ∈ S, ∀ w ∈ S, (c1 z = c1 w ↔ c2 z = c2 w) :=
    fun z hz w hw => hS.2 c1 c2 h1S h2S z hz w hw
  have case2 : ∀ y ∈ S, (c1 u = c1 y ↔ c2 u = c2 y) := by
    intro y hyS
    simp only [key c1 h1 y hyS, key c2 h2 y hyS, ne_eq, tr y hyS a ha, tr y hyS b hb,
      tr y hyS d hd]
  rcases Finset.mem_insert.mp hx with hxu | hxS <;> rcases Finset.mem_insert.mp hy with hyu | hyS
  · simp [hxu, hyu]
  · rw [hxu]; exact case2 y hyS
  · rw [hyu, @eq_comm _ (c1 x), @eq_comm _ (c2 x)]; exact case2 x hxS
  · exact tr x hxS y hyS

/-- If `u` cannot be added to a `4`-coloured `S`, its neighbours in `S` see all `4` colours. -/
lemma nbr_all_colors (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S)
    (φ : Fin n → Fin 4) (hφ : PropOn G S φ) (hnc : ¬ ColOn G (insert u S) 4) (col : Fin 4) :
    ∃ w ∈ S, G.Adj u w ∧ φ w = col := by
  by_contra hno
  push Not at hno
  apply hnc
  refine ⟨Function.update φ u col, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with hau | haS <;> rcases Finset.mem_insert.mp hb with hbu | hbS
  · exact absurd (hau.trans hbu.symm) hab.ne
  · have hbu : b ≠ u := fun e => hu (e ▸ hbS)
    rw [hau, Function.update_self, Function.update_of_ne hbu]
    exact (hno b hbS (hau ▸ hab)).symm
  · have hau : a ≠ u := fun e => hu (e ▸ haS)
    rw [hbu, Function.update_self, Function.update_of_ne hau]
    exact hno a haS (hbu ▸ hab).symm
  · have hau : a ≠ u := fun e => hu (e ▸ haS)
    have hbu : b ≠ u := fun e => hu (e ▸ hbS)
    rw [Function.update_of_ne hau, Function.update_of_ne hbu]
    exact hφ a haS b hbS hab

/-- **Stiebitz, Theorem 2.2(i)** for `(s, t) = (3, 5)`: for a triangle `K` and a proper
`4`-colouring of `G - K`, every colour class has a vertex complete to `K`. -/
lemma complete_witness (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6) {a b d : Fin n}
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) (c : Fin n → Fin 4)
    (hc : PropOn G ({a, b, d} : Finset (Fin n))ᶜ c) (col : Fin 4) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧ c v = col ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v d := by
  by_contra hno
  push Not at hno
  apply hnot6
  have hK : ∀ v, v ≠ a → v ≠ b → v ≠ d → v ∈ ({a, b, d} : Finset (Fin n))ᶜ := by
    intro v h1 h2 h3
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h2, h3⟩
  have hab' := hab.ne
  have had' := had.ne
  have hbd' := hbd.ne
  let inK : Fin n → Prop := fun v => v = a ∨ v = b ∨ v = d
  let mv : Fin n → Prop := fun v => inK v ∨ c v = col
  let tgt : Fin n → Fin n := fun v =>
    if inK v then v else if ¬ G.Adj v a then a else if ¬ G.Adj v b then b else d
  let idx : Fin n → ℕ := fun v => if v = a then 4 else if v = b then 5 else 6
  let g : Fin n → ℕ := fun v => if mv v then idx (tgt v) else (c v).val
  have hg : ∀ v, g v = if mv v then idx (tgt v) else (c v).val := fun v => rfl
  have htgt : ∀ v, tgt v = if inK v then v else if ¬ G.Adj v a then a else
      if ¬ G.Adj v b then b else d := fun v => rfl
  have hidx : ∀ v, idx v = if v = a then 4 else if v = b then 5 else 6 := fun v => rfl
  have htgtK : ∀ v, inK (tgt v) := by
    intro v
    rw [htgt v]
    split_ifs with h1 <;>
      first | exact h1 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have htgt_self : ∀ v, inK v → tgt v = v := fun v hv => by rw [htgt v, if_pos hv]
  have htgt_nadj : ∀ v, ¬ inK v → c v = col → ¬ G.Adj v (tgt v) := by
    intro v hv hcv
    have hva : v ≠ a := fun e => hv (Or.inl e)
    have hvb : v ≠ b := fun e => hv (Or.inr (Or.inl e))
    have hvd : v ≠ d := fun e => hv (Or.inr (Or.inr e))
    rw [htgt v, if_neg hv]
    by_cases h1 : G.Adj v a
    · by_cases h2 : G.Adj v b
      · rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
        exact hno v hva hvb hvd hcv h1 h2
      · rw [if_neg (not_not.mpr h1), if_pos h2]
        exact h2
    · rw [if_pos h1]
      exact h1
  have hidx_ge : ∀ v, 4 ≤ idx v ∧ idx v ≤ 6 := by
    intro v; rw [hidx v]; split_ifs <;> omega
  have hidx_inj : ∀ x y, inK x → inK y → idx x = idx y → x = y := by
    intro x y hx hy he
    rw [hidx x, hidx y] at he
    have hba' := Ne.symm hab'
    have hda' := Ne.symm had'
    have hdb' := Ne.symm hbd'
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at he ⊢ <;>
      simp [hba', hda', hdb'] at he ⊢
  have hcc : ∀ x y, ¬ inK x → ¬ inK y → G.Adj x y → c x ≠ c y := by
    intro x y hx hy hxy
    exact hc x (hK x (fun e => hx (Or.inl e)) (fun e => hx (Or.inr (Or.inl e)))
      (fun e => hx (Or.inr (Or.inr e)))) y (hK y (fun e => hy (Or.inl e))
      (fun e => hy (Or.inr (Or.inl e))) (fun e => hy (Or.inr (Or.inr e)))) hxy
  apply colorable6_of_nat G g col.val (by have := col.isLt; omega)
  · intro v
    rw [hg v]
    have := (c v).isLt
    have := hidx_ge (tgt v)
    split_ifs <;> omega
  · intro v
    rw [hg v]
    have := (c v).isLt
    have := col.isLt
    have := hidx_ge (tgt v)
    split_ifs with hv
    · omega
    · intro e
      exact hv (Or.inr (Fin.ext e))
  · intro x y hxy heq
    rw [hg x, hg y] at heq
    by_cases hx : mv x <;> by_cases hy : mv y
    · rw [if_pos hx, if_pos hy] at heq
      have ht := hidx_inj _ _ (htgtK x) (htgtK y) heq
      by_cases hxK : inK x <;> by_cases hyK : inK y
      · rw [htgt_self x hxK, htgt_self y hyK] at ht
        exact hxy.ne ht
      · have hcy : c y = col := hy.resolve_left hyK
        rw [htgt_self x hxK] at ht
        exact htgt_nadj y hyK hcy (by rw [← ht]; exact hxy.symm)
      · have hcx : c x = col := hx.resolve_left hxK
        rw [htgt_self y hyK] at ht
        exact htgt_nadj x hxK hcx (by rw [ht]; exact hxy)
      · exact hcc x y hxK hyK hxy ((hx.resolve_left hxK).trans (hy.resolve_left hyK).symm)
    · rw [if_pos hx, if_neg hy] at heq
      have := hidx_ge (tgt x); have := (c y).isLt; omega
    · rw [if_neg hx, if_pos hy] at heq
      have := hidx_ge (tgt y); have := (c x).isLt; omega
    · rw [if_neg hx, if_neg hy] at heq
      exact hcc x y (fun h => hx (Or.inl h)) (fun h => hy (Or.inl h)) hxy (Fin.ext heq)

/-! ## Part 2 — walks and parity -/

lemma even_iff_col2 (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (c : Fin n → Fin 2)
    (hc : PropOn G S c) : ∀ {a b : Fin n} (w : G.Walk a b), (∀ x ∈ w.support, x ∈ S) →
      (Even w.length ↔ c a = c b) := by
  intro a b w
  induction w with
  | nil => intro _; simp
  | @cons u v w h p ih =>
    intro hs
    have hu : u ∈ S := hs u (by simp)
    have hv : v ∈ S := hs v (by simp)
    have hp : ∀ x ∈ p.support, x ∈ S := fun x hx => hs x (by simp [hx])
    rw [Walk.length_cons, Nat.even_add_one, ih hp]
    have huv : c u ≠ c v := hc u hu v hv h
    revert huv
    generalize c u = x
    generalize c v = y
    generalize c w = z
    revert x y z
    decide

lemma visits_of_col2 (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} {u : Fin n}
    (hT : ∀ x ∈ S, x ≠ u → x ∈ T) (h2 : ColOn G T 2) {v : Fin n} (w : G.Walk v v)
    (hw : ∀ x ∈ w.support, x ∈ S) (hodd : Odd w.length) : u ∈ w.support := by
  by_contra hu
  obtain ⟨c, hc⟩ := h2
  have hs : ∀ x ∈ w.support, x ∈ T := fun x hx => hT x (hw x hx) (fun e => hu (e ▸ hx))
  have := (even_iff_col2 G c hc w hs).mpr rfl
  exact (Nat.not_even_iff_odd.mpr hodd) this

lemma not_col2_of_odd (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (w : G.Walk v v) (hw : ∀ x ∈ w.support, x ∈ S) (hodd : Odd w.length) : ¬ ColOn G S 2 := by
  rintro ⟨c, hc⟩
  exact (Nat.not_even_iff_odd.mpr hodd) ((even_iff_col2 G c hc w hw).mpr rfl)

lemma exists_oddIn (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (h : ¬ ColOn G S 2) :
    ∃ L, OddIn G S L := by
  have h' : ¬ (G.induce (S : Set (Fin n))).Colorable 2 :=
    fun hc => h (colOn_of_induce G (fun x hx => hx) (by norm_num) hc)
  rw [two_colorable_iff_forall_loop_even] at h'
  push Not at h'
  obtain ⟨u, w, hw⟩ := h'
  refine ⟨w.length, _, w.map (Embedding.induce (S : Set (Fin n))).toHom, Walk.length_map _ _,
    Nat.not_even_iff_odd.mp hw, ?_⟩
  intro x hx
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

lemma two_le_length (G : SimpleGraph (Fin n)) {a b : Fin n} (w : G.Walk a b) (hab : a ≠ b)
    (hadj : ¬ G.Adj a b) : 2 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h p =>
    cases p with
    | nil => exact absurd h hadj
    | cons h' p' => simp only [Walk.length_cons]; omega

/-- One of three named vertices. -/
def IsU (u1 u2 u3 x : Fin n) : Prop := x = u1 ∨ x = u2 ∨ x = u3

lemma third (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) {s t : Fin n}
    (_hst : s ≠ t) : ∃ c, IsU u1 u2 u3 c ∧ c ≠ s ∧ c ≠ t := by
  by_cases h1 : s ≠ u1 ∧ t ≠ u1
  · exact ⟨u1, Or.inl rfl, fun e => h1.1 e.symm, fun e => h1.2 e.symm⟩
  by_cases h2 : s ≠ u2 ∧ t ≠ u2
  · exact ⟨u2, Or.inr (Or.inl rfl), fun e => h2.1 e.symm, fun e => h2.2 e.symm⟩
  push Not at h1 h2
  refine ⟨u3, Or.inr (Or.inr rfl), ?_, ?_⟩
  · intro e
    have ht1 : t = u1 := h1 (fun hs1 => h13 (e.trans hs1).symm)
    have ht2 : t = u2 := h2 (fun hs2 => h23 (e.trans hs2).symm)
    exact h12 (ht1.symm.trans ht2)
  · intro e
    have hs1 : s = u1 := by
      by_contra hne
      exact h13 (e.trans (h1 hne)).symm
    have hs2 : s = u2 := by
      by_contra hne
      exact h23 (e.trans (h2 hne)).symm
    exact h12 (hs1.symm.trans hs2)

/-- Shorten an odd walk between two of the three vertices until it misses the third. -/
lemma refine_walk (G : SimpleGraph (Fin n)) (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3)
    (h23 : u2 ≠ u3) : ∀ (m : ℕ) {s t : Fin n} (P : G.Walk s t), P.length ≤ m →
    IsU u1 u2 u3 s → IsU u1 u2 u3 t → s ≠ t → Odd P.length →
    ∃ s' t' : Fin n, ∃ P' : G.Walk s' t', ∃ c : Fin n, IsU u1 u2 u3 s' ∧ IsU u1 u2 u3 t' ∧
      Odd P'.length ∧ P'.length ≤ P.length ∧ (∀ x ∈ P'.support, x ∈ P.support) ∧
      c ≠ s' ∧ c ≠ t' ∧ IsU u1 u2 u3 c ∧ c ∉ P'.support := by
  intro m
  induction m with
  | zero =>
    intro s t P hP _ _ _ hodd
    rw [Nat.odd_iff] at hodd
    omega
  | succ m ih =>
    intro s t P hP hs ht hst hodd
    obtain ⟨c, hc, hcs, hct⟩ := third u1 u2 u3 h12 h13 h23 hst
    by_cases hcP : c ∈ P.support
    · have hsplit := congrArg Walk.length (P.take_spec hcP)
      rw [Walk.length_append] at hsplit
      have hl1 : 1 ≤ (P.takeUntil c hcP).length := by
        rcases Nat.eq_zero_or_pos (P.takeUntil c hcP).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) (Ne.symm hcs)
        · exact h0
      have hl2 : 1 ≤ (P.dropUntil c hcP).length := by
        rcases Nat.eq_zero_or_pos (P.dropUntil c hcP).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) hct
        · exact h0
      rw [Nat.odd_iff] at hodd
      rcases Nat.even_or_odd (P.takeUntil c hcP).length with he | ho
      · have ho2 : Odd (P.dropUntil c hcP).length := by
          rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
        obtain ⟨s', t', P', c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih (P.dropUntil c hcP) (by omega) hc ht hct ho2
        exact ⟨s', t', P', c', h1, h2, h3, by omega,
          fun x hx => P.support_dropUntil_subset_support hcP (h5 x hx), h6, h7, h8, h9⟩
      · obtain ⟨s', t', P', c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih (P.takeUntil c hcP) (by omega) hs hc (Ne.symm hcs) ho
        exact ⟨s', t', P', c', h1, h2, h3, by omega,
          fun x hx => P.support_takeUntil_subset_support hcP (h5 x hx), h6, h7, h8, h9⟩
    · exact ⟨s, t, P, c, hs, ht, hodd, le_rfl, fun x hx => hx, hcs, hct, hc, hcP⟩

/-- An odd closed walk through three pairwise non-adjacent vertices has an odd segment between
two of them of length at most `L - 4`. -/
lemma three_seg (G : SimpleGraph (Fin n)) (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3)
    (h23 : u2 ≠ u3) (n12 : ¬ G.Adj u1 u2) (n13 : ¬ G.Adj u1 u3) (n23 : ¬ G.Adj u2 u3)
    (W : G.Walk u1 u1) (hodd : Odd W.length) (h2 : u2 ∈ W.support) (h3 : u3 ∈ W.support) :
    ∃ s t : Fin n, ∃ P : G.Walk s t, IsU u1 u2 u3 s ∧ IsU u1 u2 u3 t ∧ s ≠ t ∧
      Odd P.length ∧ P.length + 4 ≤ W.length ∧ ∀ x ∈ P.support, x ∈ W.support := by
  have hsp := congrArg Walk.length (W.take_spec h2)
  rw [Walk.length_append] at hsp
  have hPsub := W.support_takeUntil_subset_support h2
  have hQsub := W.support_dropUntil_subset_support h2
  have hlP := two_le_length G (W.takeUntil u2 h2) h12 n12
  have hlQ := two_le_length G (W.dropUntil u2 h2) h12.symm (fun h => n12 h.symm)
  have h3' : u3 ∈ (W.takeUntil u2 h2).support ∨ u3 ∈ (W.dropUntil u2 h2).support := by
    rw [← Walk.mem_support_append_iff, W.take_spec h2]; exact h3
  rw [Nat.odd_iff] at hodd
  rcases h3' with h3P | h3Q
  · have hsp2 := congrArg Walk.length ((W.takeUntil u2 h2).take_spec h3P)
    rw [Walk.length_append] at hsp2
    have hl1 := two_le_length G ((W.takeUntil u2 h2).takeUntil u3 h3P) h13 n13
    have hl2 := two_le_length G ((W.takeUntil u2 h2).dropUntil u3 h3P) h23.symm
      (fun h => n23 h.symm)
    have s1 := (W.takeUntil u2 h2).support_takeUntil_subset_support h3P
    have s2 := (W.takeUntil u2 h2).support_dropUntil_subset_support h3P
    rcases Nat.even_or_odd ((W.takeUntil u2 h2).takeUntil u3 h3P).length with e1 | o1
    · rcases Nat.even_or_odd ((W.takeUntil u2 h2).dropUntil u3 h3P).length with e2 | o2
      · refine ⟨u2, u1, W.dropUntil u2 h2, Or.inr (Or.inl rfl), Or.inl rfl, h12.symm, ?_,
          by omega, fun x hx => hQsub hx⟩
        rw [Nat.even_iff] at e1 e2; rw [Nat.odd_iff]; omega
      · exact ⟨u3, u2, (W.takeUntil u2 h2).dropUntil u3 h3P, Or.inr (Or.inr rfl),
          Or.inr (Or.inl rfl), h23.symm, o2, by omega, fun x hx => hPsub (s2 hx)⟩
    · exact ⟨u1, u3, (W.takeUntil u2 h2).takeUntil u3 h3P, Or.inl rfl, Or.inr (Or.inr rfl),
        h13, o1, by omega, fun x hx => hPsub (s1 hx)⟩
  · have hsp2 := congrArg Walk.length ((W.dropUntil u2 h2).take_spec h3Q)
    rw [Walk.length_append] at hsp2
    have hl1 := two_le_length G ((W.dropUntil u2 h2).takeUntil u3 h3Q) h23 n23
    have hl2 := two_le_length G ((W.dropUntil u2 h2).dropUntil u3 h3Q) h13.symm
      (fun h => n13 h.symm)
    have s1 := (W.dropUntil u2 h2).support_takeUntil_subset_support h3Q
    have s2 := (W.dropUntil u2 h2).support_dropUntil_subset_support h3Q
    rcases Nat.even_or_odd ((W.dropUntil u2 h2).takeUntil u3 h3Q).length with e1 | o1
    · rcases Nat.even_or_odd ((W.dropUntil u2 h2).dropUntil u3 h3Q).length with e2 | o2
      · refine ⟨u1, u2, W.takeUntil u2 h2, Or.inl rfl, Or.inr (Or.inl rfl), h12, ?_,
          by omega, fun x hx => hPsub hx⟩
        rw [Nat.even_iff] at e1 e2; rw [Nat.odd_iff]; omega
      · exact ⟨u3, u1, (W.dropUntil u2 h2).dropUntil u3 h3Q, Or.inr (Or.inr rfl),
          Or.inl rfl, h13.symm, o2, by omega, fun x hx => hQsub (s2 hx)⟩
    · exact ⟨u2, u3, (W.dropUntil u2 h2).takeUntil u3 h3Q, Or.inr (Or.inl rfl),
        Or.inr (Or.inr rfl), h23, o1, by omega, fun x hx => hQsub (s1 hx)⟩


/-! ## Part 3 — Stiebitz sequences -/

lemma mem_pre {f : ℕ → Fin n} {i : ℕ} {x : Fin n} : x ∈ Pre f i ↔ ∃ m < i, f m = x := by
  simp [Pre, Finset.mem_image, Finset.mem_range]

lemma mem_pre_of_lt (f : ℕ → Fin n) {m i : ℕ} (h : m < i) : f m ∈ Pre f i :=
  mem_pre.mpr ⟨m, h, rfl⟩

lemma pre_mono (f : ℕ → Fin n) {i j : ℕ} (h : i ≤ j) : Pre f i ⊆ Pre f j := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := mem_pre.mp hx
  exact mem_pre_of_lt f (by omega)

lemma pre_succ (f : ℕ → Fin n) (k : ℕ) : Pre f (k + 1) = insert (f k) (Pre f k) := by
  ext x
  simp only [Finset.mem_insert, mem_pre]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
    · exact Or.inr ⟨m, h, rfl⟩
    · exact Or.inl (by rw [h])
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨m, by omega, rfl⟩

lemma pre_update_of_le (f : ℕ → Fin n) (k : ℕ) (v : Fin n) {i : ℕ} (hi : i ≤ k) :
    Pre (Function.update f k v) i = Pre f i := by
  ext x
  simp only [mem_pre]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, (Function.update_of_ne (show m ≠ k by omega) v f).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, Function.update_of_ne (show m ≠ k by omega) v f⟩

lemma pre_update_succ (f : ℕ → Fin n) (k : ℕ) (v : Fin n) :
    Pre (Function.update f k v) (k + 1) = insert v (Pre f k) := by
  rw [pre_succ, Function.update_self, pre_update_of_le f k v le_rfl]

lemma good_prefix (G : SimpleGraph (Fin n)) {k : ℕ} {f : ℕ → Fin n} (hf : Good G (k + 1) f) :
    Good G k f :=
  ⟨fun i _ j _ h => hf.1 i (by omega) j (by omega) h, fun i _ => hf.2.1 i (by omega),
    fun i _ h2 => hf.2.2 i (by omega) h2⟩

lemma good_step (G : SimpleGraph (Fin n)) {k : ℕ} {f : ℕ → Fin n} (hf : Good G k f) {v : Fin n}
    (hv : v ∉ Pre f k) (hU : UniqOn G (insert v (Pre f k)))
    (htri : 2 ≤ k → ∃ j1 < k, ∃ j2 < k,
      G.Adj v (f j1) ∧ G.Adj v (f j2) ∧ G.Adj (f j1) (f j2)) :
    Good G (k + 1) (Function.update f k v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi' <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h
      exact hf.1 i hi' j hj' h
    · rw [Function.update_of_ne (by omega), hj', Function.update_self] at h
      exact absurd (h ▸ mem_pre_of_lt f hi') hv
    · rw [hi', Function.update_self, Function.update_of_ne (by omega)] at h
      exact absurd (h.symm ▸ mem_pre_of_lt f hj') hv
    · omega
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hi' | hi'
    · rw [pre_update_of_le f k v (by omega)]; exact hf.2.1 i (by omega)
    · rw [hi', pre_update_succ]; exact hU
  · intro i hi h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := hf.2.2 i hi' h2
      refine ⟨j1, hj1, j2, hj2, ?_⟩
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨a1, a2, a12⟩
    · rw [hi'] at h2 ⊢
      obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := htri h2
      refine ⟨j1, hj1, j2, hj2, ?_⟩
      rw [Function.update_self, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨a1, a2, a12⟩

lemma good_le (G : SimpleGraph (Fin n)) {r : ℕ} {f : ℕ → Fin n} (hf : Good G r f) : r ≤ n := by
  have hinj : Set.InjOn f ↑(Finset.range r) := by
    intro i hi j hj h
    exact hf.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have h1 : (Pre f r).card = r := by
    rw [Pre, Finset.card_image_of_injOn hinj, Finset.card_range]
  have h2 := Finset.card_le_univ (Pre f r)
  rw [Fintype.card_fin] at h2
  omega

lemma good_four (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n)
    (hq : ∀ i j, i ≠ j → G.Adj (q i) (q j)) : ∃ f, Good G 4 f := by
  let f : ℕ → Fin n := fun i => if h : i < 4 then q ⟨i, h⟩ else q 0
  have hf : ∀ i (h : i < 4), f i = q ⟨i, h⟩ := fun i h => by simp [f, h]
  have hqinj : ∀ i j, q i = q j → i = j := fun i j h => by
    by_contra hne
    have := hq i j hne
    rw [h] at this
    exact G.loopless.irrefl _ this
  have hsub : ∀ i, Pre f i ⊆ Finset.univ.image q := by
    intro i x hx
    obtain ⟨m, _, rfl⟩ := mem_pre.mp hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hm : m < 4
    · exact ⟨⟨m, hm⟩, (hf m hm).symm⟩
    · exact ⟨0, by simp [f, hm]⟩
  have hcl : ∀ a ∈ Finset.univ.image q, ∀ b ∈ Finset.univ.image q, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact hq i j (fun e => hab (e ▸ rfl))
  have hcol : ColOn G (Finset.univ.image q) 4 := by
    refine ⟨fun v => if h : ∃ i, q i = v then h.choose else 0, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    dsimp only
    rw [dif_pos ha, dif_pos hb]
    intro e
    apply hab.ne
    calc a = q ha.choose := ha.choose_spec.symm
      _ = q hb.choose := by rw [e]
      _ = b := hb.choose_spec
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hf i hi, hf j hj] at h
    have := hqinj _ _ h
    simpa using this
  · intro i _
    obtain ⟨c, hc⟩ := hcol
    exact uniq_of_clique G (fun a ha b hb hab => hcl a (hsub i ha) b (hsub i hb) hab)
      ⟨c, hc.mono (hsub i)⟩
  · intro i hi h2
    refine ⟨0, by omega, 1, by omega, ?_⟩
    rw [hf i hi, hf 0 (by omega), hf 1 (by omega)]
    refine ⟨hq _ _ ?_, hq _ _ ?_, hq _ _ ?_⟩ <;> simp [Fin.ext_iff] <;> omega

/-! ## Part 4 — the odd-walk descent -/

lemma descent (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (xr u1 u2 u3 : Fin n)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (n12 : ¬ G.Adj u1 u2) (n13 : ¬ G.Adj u1 u3) (n23 : ¬ G.Adj u2 u3)
    (a1 : G.Adj xr u1) (a2 : G.Adj xr u2) (a3 : G.Adj xr u3)
    (c1 : ColOn G (insert u1 X)ᶜ 2) (c2 : ColOn G (insert u2 X)ᶜ 2)
    (c3 : ColOn G (insert u3 X)ᶜ 2)
    {v : Fin n} (W : G.Walk v v) (hodd : Odd W.length) (hW : ∀ x ∈ W.support, x ∈ Xᶜ) :
    ∃ cc, IsU u1 u2 u3 cc ∧ ∃ w : Fin n, ∃ Z : G.Walk w w, Z.length < W.length ∧
      Odd Z.length ∧ ∀ x ∈ Z.support, x = xr ∨ (x ∉ X ∧ x ≠ cc) := by
  have hT : ∀ u, ∀ x ∈ Xᶜ, x ≠ u → x ∈ (insert u X)ᶜ := by
    intro u x hx hxu
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hx ⊢
    exact ⟨hxu, hx⟩
  have hu1 : u1 ∈ W.support := visits_of_col2 G (hT u1) c1 W hW hodd
  let W' : G.Walk u1 u1 := (W.dropUntil u1 hu1).append (W.takeUntil u1 hu1)
  have hW'len : W'.length = W.length := by
    have := congrArg Walk.length (W.take_spec hu1)
    rw [Walk.length_append] at this
    simp only [W', Walk.length_append]
    omega
  have hW'sub : ∀ x ∈ W'.support, x ∈ W.support := by
    intro x hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · exact W.support_dropUntil_subset_support hu1 h
    · exact W.support_takeUntil_subset_support hu1 h
  have hW'out : ∀ x ∈ W'.support, x ∈ Xᶜ := fun x hx => hW x (hW'sub x hx)
  have hodd' : Odd W'.length := by rw [hW'len]; exact hodd
  have hu2 := visits_of_col2 G (hT u2) c2 W' hW'out hodd'
  have hu3 := visits_of_col2 G (hT u3) c3 W' hW'out hodd'
  obtain ⟨s, t, P, hs, ht, hst, hPodd, hPlen, hPsub⟩ :=
    three_seg G u1 u2 u3 h12 h13 h23 n12 n13 n23 W' hodd' hu2 hu3
  obtain ⟨s', t', P', cc, hs', ht', hP'odd, hP'len, hP'sub, -, -, hcc, hccP⟩ :=
    refine_walk G u1 u2 u3 h12 h13 h23 P.length P le_rfl hs ht hst hPodd
  have adj_of_U : ∀ x, IsU u1 u2 u3 x → G.Adj xr x := by
    intro x hx
    rcases hx with hx | hx | hx <;> rw [hx] <;> assumption
  refine ⟨cc, hcc, xr, Walk.cons (adj_of_U s' hs') (P'.concat (adj_of_U t' ht').symm), ?_, ?_, ?_⟩
  · simp only [Walk.length_cons, Walk.length_concat]
    omega
  · simp only [Walk.length_cons, Walk.length_concat]
    rw [Nat.odd_iff] at hP'odd ⊢
    omega
  · intro x hx
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with h | h | h
    · exact Or.inl h
    · right
      have hxW : x ∈ W.support := hW'sub x (hPsub x (hP'sub x h))
      exact ⟨Finset.mem_compl.mp (hW x hxW), fun e => hccP (e ▸ h)⟩
    · exact Or.inl h

/-! ## Part 5 — Stiebitz's theorem at `ω = 4` -/

theorem no_35_omega4 (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6)
    (hcf5 : G.CliqueFree 5) (q : Fin 4 → Fin n) (hq : ∀ i j, i ≠ j → G.Adj (q i) (q j))
    (hns : ∀ S : Finset (Fin n), ColOn G S 2 ∨ ColOn G Sᶜ 4) : False := by
  obtain ⟨f4, hf4⟩ := good_four G q hq
  obtain ⟨R, hRspec, hRmax, hR4⟩ : ∃ R, (∃ f, Good G R f) ∧ (∀ f, ¬ Good G (R + 1) f) ∧
      4 ≤ R := by
    refine ⟨Nat.findGreatest (fun r => ∃ f, Good G r f) n,
      Nat.findGreatest_spec (P := fun r => ∃ f, Good G r f) (good_le G hf4) ⟨f4, hf4⟩,
      fun f hf => ?_,
      Nat.le_findGreatest (P := fun r => ∃ f, Good G r f) (good_le G hf4) ⟨f4, hf4⟩⟩
    have := Nat.le_findGreatest (P := fun r => ∃ f, Good G r f) (good_le G hf) ⟨f, hf⟩
    omega
  have hex : ∃ L, ∃ f, Good G R f ∧ OddIn G (Pre f R)ᶜ L := by
    obtain ⟨f, hf⟩ := hRspec
    obtain ⟨L, hL⟩ := exists_oddIn G
      (fun h2 => hnot6 (col6_of_split G _ (hf.2.1 R le_rfl).1 h2))
    exact ⟨L, f, hf, hL⟩
  obtain ⟨f, hf, v0, W, hWlen, hWodd, hWsup⟩ := Nat.find_spec hex
  have hmin : ∀ L < Nat.find hex, ¬ ∃ f, Good G R f ∧ OddIn G (Pre f R)ᶜ L :=
    fun L hL => Nat.find_min hex hL
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hinj := hf.1
  have memX : ∀ m < k + 1, f m ∈ Pre f (k + 1) := fun m hm => mem_pre_of_lt f hm
  -- the triangle at `f k` with lexicographically maximal earlier indices `Lam < J`
  obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := hf.2.2 k (by omega) hk2
  let T : ℕ → ℕ → Prop := fun l j =>
    l < j ∧ G.Adj (f l) (f j) ∧ G.Adj (f l) (f k) ∧ G.Adj (f j) (f k)
  have hTex : ∃ j ≤ k - 1, ∃ l, T l j := by
    have hne : j1 ≠ j2 := fun e => by rw [e] at a12; exact G.loopless.irrefl _ a12
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j2, by omega, j1, h, a12, a1.symm, a2.symm⟩
    · exact ⟨j1, by omega, j2, h, a12.symm, a2.symm, a1.symm⟩
  obtain ⟨J, hJk, hJex, hJmax⟩ : ∃ J, J ≤ k - 1 ∧ (∃ l, T l J) ∧
      ∀ j, j ≤ k - 1 → (∃ l, T l j) → j ≤ J := by
    obtain ⟨j, hj, hjT⟩ := hTex
    exact ⟨Nat.findGreatest (fun j => ∃ l, T l j) (k - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun j => ∃ l, T l j) hj hjT,
      fun j' hj' hT' => Nat.le_findGreatest (P := fun j => ∃ l, T l j) hj' hT'⟩
  obtain ⟨Lam, hLT, hLmax⟩ : ∃ Lam, T Lam J ∧ ∀ l, T l J → l ≤ Lam := by
    obtain ⟨l, hl⟩ := hJex
    exact ⟨Nat.findGreatest (fun l => T l J) J,
      Nat.findGreatest_spec (P := fun l => T l J) hl.1.le hl,
      fun l' hl' => Nat.le_findGreatest (P := fun l => T l J) hl'.1.le hl'⟩
  obtain ⟨hLJ, hab, haxr, hbxr⟩ := hLT
  have hL0 : Lam < k := by omega
  have hJ0 : J < k := by omega
  have hL1 : Lam < k + 1 := by omega
  have hJ1 : J < k + 1 := by omega
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  have hkle : k ≤ k + 1 := Nat.le_succ k
  -- vertices of `X` complete to `K = {f Lam, f J, f k}` come before `Lam`
  have hUX : ∀ m < k + 1, G.Adj (f m) (f Lam) → G.Adj (f m) (f J) → G.Adj (f m) (f k) →
      m < Lam := by
    intro m hm h1 h2 h3
    have hmJ : m ≠ J := fun e => by rw [e] at h2; exact G.loopless.irrefl _ h2
    have hmk : m ≠ k := fun e => by rw [e] at h3; exact G.loopless.irrefl _ h3
    have hmL : m ≠ Lam := fun e => by rw [e] at h1; exact G.loopless.irrefl _ h1
    by_contra hcon
    rcases lt_or_gt_of_ne hmJ with h | h
    · have := hLmax m ⟨h, h2, h3, hbxr⟩
      omega
    · have := hJmax m (by omega) ⟨Lam, by omega, h1.symm, haxr, h3⟩
      omega
  obtain ⟨φ, hφ⟩ := (hf.2.1 (k + 1) le_rfl).1
  have hφab := hφ _ (memX Lam hL1) _ (memX J hJ1) hab
  have hφak := hφ _ (memX Lam hL1) _ (memX k hk1) haxr
  have hφbk := hφ _ (memX J hJ1) _ (memX k hk1) hbxr
  have hφK : ∀ x ∈ Pre f (k + 1), G.Adj x (f Lam) → G.Adj x (f J) → G.Adj x (f k) →
      (φ x ≠ φ (f Lam) ∧ φ x ≠ φ (f J) ∧ φ x ≠ φ (f k)) := fun x hx h1 h2 h3 =>
    ⟨hφ x hx _ (memX Lam hL1) h1, hφ x hx _ (memX J hJ1) h2,
      hφ x hx _ (memX k hk1) h3⟩
  have hK2 : ¬ ColOn G ({f Lam, f J, f k} : Finset (Fin n)) 2 := by
    rintro ⟨c, hc⟩
    have e1 := hc (f Lam) (by simp) (f J) (by simp) hab
    have e2 := hc (f Lam) (by simp) (f k) (by simp) haxr
    have e3 := hc (f J) (by simp) (f k) (by simp) hbxr
    revert e1 e2 e3
    generalize c (f Lam) = x
    generalize c (f J) = y
    generalize c (f k) = z
    revert x y z
    decide
  obtain ⟨c, hc⟩ := (hns _).resolve_left hK2
  -- `c` is constant on the vertices of `X` complete to `K`
  have hmono : ∀ x ∈ Pre f (k + 1), ∀ y ∈ Pre f (k + 1),
      (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k)) →
      (G.Adj y (f Lam) ∧ G.Adj y (f J) ∧ G.Adj y (f k)) → c x = c y := by
    intro x hx y hy hxU hyU
    obtain ⟨p1, p2, p3⟩ := hφK _ hx hxU.1 hxU.2.1 hxU.2.2
    obtain ⟨q1, q2, q3⟩ := hφK _ hy hyU.1 hyU.2.1 hyU.2.2
    obtain ⟨mx, hmx, rfl⟩ := mem_pre.mp hx
    obtain ⟨my, hmy, rfl⟩ := mem_pre.mp hy
    have hmxL := hUX mx hmx hxU.1 hxU.2.1 hxU.2.2
    have hmyL := hUX my hmy hyU.1 hyU.2.1 hyU.2.2
    have hsubK : Pre f Lam ⊆ ({f Lam, f J, f k} : Finset (Fin n))ᶜ := by
      intro z hz
      obtain ⟨mz, hmz, rfl⟩ := mem_pre.mp hz
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := hinj mz (by omega) Lam (by omega) e; omega
      · have := hinj mz (by omega) J (by omega) e; omega
      · have := hinj mz (by omega) k (by omega) e; omega
    have hU := hf.2.1 Lam (by omega)
    rw [hU.2 c φ (hc.mono hsubK) (hφ.mono (pre_mono f (by omega))) (f mx)
      (mem_pre_of_lt f hmxL) (f my) (mem_pre_of_lt f hmyL)]
    exact fin4_eq _ _ _ _ _ hφab hφak hφbk p1 p2 p3 q1 q2 q3
  obtain ⟨cs, hcs⟩ : ∃ cs : Fin 4, ∀ x ∈ Pre f (k + 1),
      (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k)) → c x = cs := by
    by_cases hE : ∃ x ∈ Pre f (k + 1), (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k))
    · obtain ⟨x0, hx0, hx0U⟩ := hE
      exact ⟨c x0, fun x hx hxU => hmono x hx x0 hx0 hxU hx0U⟩
    · exact ⟨0, fun x hx hxU => (hE ⟨x, hx, hxU⟩).elim⟩
  obtain ⟨s1, s2, s3, s12, s13, s23⟩ := fin4_shift cs
  -- three vertices outside `X`, complete to `K`, of three new colours (Theorem 2.2(i))
  obtain ⟨v1, -, -, -, cv1, v1a, v1b, v1k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 1)
  obtain ⟨v2, -, -, -, cv2, v2a, v2b, v2k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 2)
  obtain ⟨v3, -, -, -, cv3, v3a, v3b, v3k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 3)
  have hvX : ∀ v, c v ≠ cs → G.Adj v (f Lam) → G.Adj v (f J) → G.Adj v (f k) →
      v ∉ Pre f (k + 1) := fun v hcv h1 h2 h3 hv => hcv (hcs v hv ⟨h1, h2, h3⟩)
  have v1X := hvX v1 (by rw [cv1]; exact s1) v1a v1b v1k
  have v2X := hvX v2 (by rw [cv2]; exact s2) v2a v2b v2k
  have v3X := hvX v3 (by rw [cv3]; exact s3) v3a v3b v3k
  have d12 : v1 ≠ v2 := fun e => s12 (by rw [← cv1, ← cv2, e])
  have d13 : v1 ≠ v3 := fun e => s13 (by rw [← cv1, ← cv3, e])
  have d23 : v2 ≠ v3 := fun e => s23 (by rw [← cv2, ← cv3, e])
  have nadj : ∀ u w, G.Adj u (f Lam) → G.Adj u (f J) → G.Adj u (f k) → G.Adj w (f Lam) →
      G.Adj w (f J) → G.Adj w (f k) → ¬ G.Adj u w := by
    intro u w u1 u2 u3 w1 w2 w3 huw
    exact no_K5 G hcf5 (f Lam) (f J) (f k) u w hab haxr u1.symm w1.symm hbxr u2.symm w2.symm
      u3.symm w3.symm huw
  have n12 := nadj v1 v2 v1a v1b v1k v2a v2b v2k
  have n13 := nadj v1 v3 v1a v1b v1k v3a v3b v3k
  have n23 := nadj v2 v3 v2a v2b v2k v3a v3b v3k
  -- maximality of `R`: none of them extends the sequence, so `G - (X + uᵢ)` is bipartite
  have hext : ∀ u, u ∉ Pre f (k + 1) → G.Adj u (f Lam) → G.Adj u (f J) → G.Adj u (f k) →
      ¬ ColOn G (insert u (Pre f (k + 1))) 4 ∧ ColOn G (insert u (Pre f (k + 1)))ᶜ 2 := by
    intro u huX huA huB huK
    have hnu : ¬ UniqOn G (insert u (Pre f (k + 1))) := by
      intro hU
      exact hRmax _ (good_step G hf huX hU (fun _ => ⟨Lam, hL1, J, hJ1, huA, huB, hab⟩))
    have hnc : ¬ ColOn G (insert u (Pre f (k + 1))) 4 := fun hcol =>
      hnu (uniq_extend G (hf.2.1 (k + 1) le_rfl) (memX Lam hL1) (memX J hJ1)
        (memX k hk1) φ hφ hφab hφak hφbk huX huA huB huK hcol)
    refine ⟨hnc, ?_⟩
    rcases hns (insert u (Pre f (k + 1)))ᶜ with h | h
    · exact h
    · rw [compl_compl] at h; exact absurd h hnc
  obtain ⟨nc1, c1⟩ := hext v1 v1X v1a v1b v1k
  obtain ⟨nc2, c2⟩ := hext v2 v2X v2a v2b v2k
  obtain ⟨nc3, c3⟩ := hext v3 v3X v3a v3b v3k
  -- the odd-walk descent through `f k`
  have hWodd' : Odd W.length := by rw [hWlen]; exact hWodd
  obtain ⟨cc, hcc, w, Z, hZlen, hZodd, hZsup⟩ := descent G (Pre f (k + 1)) (f k) v1 v2 v3
    d12 d13 d23 n12 n13 n23 v1k.symm v2k.symm v3k.symm c1 c2 c3 W hWodd' hWsup
  obtain ⟨ccX, ccA, ccB, ccnc⟩ : cc ∉ Pre f (k + 1) ∧ G.Adj cc (f Lam) ∧ G.Adj cc (f J) ∧
      ¬ ColOn G (insert cc (Pre f (k + 1))) 4 := by
    rcases hcc with h | h | h <;> rw [h]
    · exact ⟨v1X, v1a, v1b, nc1⟩
    · exact ⟨v2X, v2a, v2b, nc2⟩
    · exact ⟨v3X, v3a, v3b, nc3⟩
  -- replace `f k` by `cc`: the new prefix is again uniquely `4`-colourable
  obtain ⟨col4, hc4a, hc4b, hc4k⟩ := fin4_avoid (φ (f Lam)) (φ (f J)) (φ (f k))
  obtain ⟨w4, hw4X, hccw4, hφw4⟩ := nbr_all_colors G ccX φ hφ ccnc col4
  have hw4k : w4 ∈ Pre f k := by
    obtain ⟨m, hm, rfl⟩ := mem_pre.mp hw4X
    have : m ≠ k := fun e => by rw [e] at hφw4; exact hc4k hφw4.symm
    exact mem_pre_of_lt f (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) this)
  have hccK : cc ∉ Pre f k := fun h => ccX (pre_mono f hkle h)
  have hZout : ∀ x ∈ Z.support, x ∈ (insert cc (Pre f k))ᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    rcases hZsup x hx with h | ⟨h1, h2⟩
    · rw [h]
      refine ⟨fun e => ccX (e ▸ memX k hk1), fun hk => ?_⟩
      obtain ⟨m, hm, hfm⟩ := mem_pre.mp hk
      have := hinj m (Nat.lt_succ_of_lt hm) k hk1 hfm
      exact Nat.lt_irrefl k (this ▸ hm)
    · exact ⟨h2, fun h => h1 (pre_mono f hkle h)⟩
  have hcolcc : ColOn G (insert cc (Pre f k)) 4 := by
    rcases hns (insert cc (Pre f k))ᶜ with h | h
    · exact absurd h (not_col2_of_odd G Z hZout hZodd)
    · rwa [compl_compl] at h
  have hUcc : UniqOn G (insert cc (Pre f k)) :=
    uniq_extend G (hf.2.1 k hkle) (mem_pre_of_lt f hL0)
      (mem_pre_of_lt f hJ0) hw4k φ (hφ.mono (pre_mono f hkle))
      hφab (by rw [hφw4]; exact Ne.symm hc4a) (by rw [hφw4]; exact Ne.symm hc4b) hccK ccA ccB
      hccw4 hcolcc
  have hgood : Good G (k + 1) (Function.update f k cc) :=
    good_step G (good_prefix G hf) hccK hUcc
      (fun _ => ⟨Lam, hL0, J, hJ0, ccA, ccB, hab⟩)
  apply hmin Z.length (lt_of_lt_of_eq hZlen hWlen) ⟨Function.update f k cc, hgood, w, Z, rfl, hZodd, ?_⟩
  rw [pre_update_succ]
  exact hZout

/-- **Stiebitz (1988), the `(3, 5)` case at `ω = 4`, ALL `n`**: every `6`-chromatic graph
(`¬ G.Colorable 6`) that contains a `K_4` but no `K_5` has vertex-disjoint `3`-chromatic and
`5`-chromatic induced subgraphs. -/
theorem tihany_3_5_omega4 (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6)
    (hcf5 : G.CliqueFree 5) (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n)))
    (hQcard : Q.card = 4) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 4 := by
  by_contra hno
  push Not at hno
  have hns : ∀ S : Finset (Fin n), ColOn G S 2 ∨ ColOn G Sᶜ 4 := by
    intro S
    by_cases hS : ColOn G S 2
    · exact Or.inl hS
    · right
      have h1 : ¬ (G.induce (S : Set (Fin n))).Colorable 2 :=
        fun hc => hS (colOn_of_induce G (fun x hx => hx) (by norm_num) hc)
      have h2 := hno (S : Set (Fin n)) (S : Set (Fin n))ᶜ disjoint_compl_right h1
      exact colOn_of_induce G (fun x hx => by simpa using hx) (by norm_num) h2
  let e := Q.equivFin
  let q : Fin 4 → Fin n := fun i => (e.symm (Fin.cast hQcard.symm i)).1
  have hq : ∀ i j, i ≠ j → G.Adj (q i) (q j) := by
    intro i j hij
    apply hQcl (e.symm _).2 (e.symm _).2
    intro heq
    apply hij
    have h1 := e.symm.injective (Subtype.ext heq)
    have h2 := congrArg (Fin.cast hQcard) h1
    simpa using h2
  exact no_35_omega4 G hnot6 hcf5 q hq hns

end Erdos628Tihany35Omega4
