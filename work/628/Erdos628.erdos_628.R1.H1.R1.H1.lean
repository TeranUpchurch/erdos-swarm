import OMAReductions.R_Erdos628_erdos_628_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card

/-!
Proof of `Erdos628.erdos_628.R1.H1.R1.H1` (the `(2, 3)` case of the Erdős–Lovász Tihany
conjecture, `k = 4`):

Every `K₄`-free graph `G` with `χ(G) = 4` admits a vertex subset `s` with `χ(G[s]) ≥ 2` and
`χ(G[sᶜ]) ≥ 3` (vertex-criticality is not needed).

Proof outline:
1. Since `¬ G.Colorable 2`, `G` contains an odd closed walk, hence a shortest odd closed sequence
   `f : ℕ → Fin n` of length `m` (`Odd m`, `3 ≤ m`).
2. Minimality of `m` forces `f` to be injective on `Fin m` (and chordless).
3. If `G` has an edge `{u, v}` disjoint from `C = {f i | i < m}`, take `s = {u, v}`:
   `χ(G[s]) ≥ 2` (contains an edge) and `χ(G[sᶜ]) ≥ 3` (contains the odd cycle `C`).
4. Otherwise `I = Cᶜ` is an independent set, and we construct a proper `3`-coloring of `G`,
   contradicting `χ(G) = 4`:
   * If `m = 3`, `C` is a triangle; since `G` is `K₄`-free, every `x ∈ I` misses some `f i`
     (`i < 3`) and receives color `i`.
   * If `m ≥ 5`, every `x ∈ I` has at most `2` neighbors in `C` (otherwise `3` neighbors split `C`
     into `3` arcs of positive lengths summing to `m`, forcing either a triangle or an odd cycle
     strictly shorter than `m`). Color `C` properly with `3` colors and assign each `x ∈ I` a
     color unused by its `≤ 2` neighbors in `C`.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4Proof

/-- An odd closed sequence of length `m` in `G`. -/
private def IsOddClosed {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (f : ℕ → Fin n) : Prop :=
  Odd m ∧ 3 ≤ m ∧ ∀ i, i < m → G.Adj (f i) (f ((i + 1) % m))

private lemma mod_succ_mod {a m : ℕ} (hm : 0 < m) : ((a % m) + 1) % m = (a + 1) % m := by
  rw [Nat.mod_add_mod]

private lemma odd_walk_length_of_not_colorable_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hnc : ¬ G.Colorable 2) : ∃ (u : Fin n) (p : G.Walk u u), Odd p.length := by
  by_contra hno
  push Not at hno
  have hall_even : ∀ (u : Fin n) (p : G.Walk u u), Even p.length := fun u p =>
    Nat.not_odd_iff_even.mp (hno u p)
  have hcomp_rep : ∀ c : G.ConnectedComponent, ∃ r : Fin n, G.connectedComponentMk r = c :=
    fun c => c.exists_rep
  let rep : Fin n → Fin n := fun v => (hcomp_rep (G.connectedComponentMk v)).choose
  have hrep_eq : ∀ u v, G.Adj u v → rep u = rep v := by
    intro u v huv
    dsimp [rep]
    have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    rw [hc]
  have hreach : ∀ v : Fin n, G.Reachable (rep v) v := by
    intro v
    exact ConnectedComponent.exact (hcomp_rep (G.connectedComponentMk v)).choose_spec
  let col : Fin n → Fin 2 := fun v =>
    if ∃ p : G.Walk (rep v) v, Even p.length then 0 else 1
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    have hru : rep u = rep v := hrep_eq u v huv
    set r := rep u with hr_def
    have hv_reach : G.Reachable r v := hru ▸ hreach v
    have hu_reach : G.Reachable r u := hreach u
    dsimp [col] at heq
    rw [← hr_def, ← hru] at heq
    by_cases huE : ∃ p : G.Walk r u, Even p.length
    · by_cases hvE : ∃ q : G.Walk r v, Even q.length
      · obtain ⟨p, hp⟩ := huE
        obtain ⟨q, hq⟩ := hvE
        let w : G.Walk r r := p.append (Walk.cons huv q.reverse)
        have hlen : w.length = p.length + (q.length + 1) := by
          simp [w, Walk.length_append, Walk.length_reverse]
        have hev : Even w.length := hall_even r w
        rw [hlen] at hev
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb⟩ := hq
        obtain ⟨c, hc⟩ := hev
        omega
      · simp [huE, hvE] at heq
    · by_cases hvE : ∃ q : G.Walk r v, Even q.length
      · simp [huE, hvE] at heq
      · obtain ⟨p⟩ := hu_reach
        obtain ⟨q⟩ := hv_reach
        have hpO : Odd p.length := Nat.not_even_iff_odd.mp fun hp => huE ⟨p, hp⟩
        have hqO : Odd q.length := Nat.not_even_iff_odd.mp fun hq => hvE ⟨q, hq⟩
        let w : G.Walk r r := p.append (Walk.cons huv q.reverse)
        have hlen : w.length = p.length + (q.length + 1) := by
          simp [w, Walk.length_append, Walk.length_reverse]
        have hev : Even w.length := hall_even r w
        rw [hlen] at hev
        obtain ⟨a, ha⟩ := hpO
        obtain ⟨b, hb⟩ := hqO
        obtain ⟨c, hc⟩ := hev
        omega
  exact hnc ⟨Coloring.mk col (fun {u v} h => hvalid h)⟩

private lemma exists_odd_closed_of_not_colorable_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hnc : ¬ G.Colorable 2) : ∃ m : ℕ, ∃ f : ℕ → Fin n, IsOddClosed G m f := by
  obtain ⟨u, p, hodd⟩ := odd_walk_length_of_not_colorable_two G hnc
  have hm3 : 3 ≤ p.length := by
    obtain ⟨k, hk⟩ := hodd
    have hne1 : p.length ≠ 1 := by
      intro h1
      have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have h0 : p.getVert 0 = u := p.getVert_zero
      have h1v : p.getVert 1 = u := by rw [← h1]; exact p.getVert_length
      rw [h0, h1v] at hadj
      exact G.ne_of_adj hadj rfl
    omega
  refine ⟨p.length, fun i => p.getVert i, hodd, hm3, ?_⟩
  intro i hi
  have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
  dsimp only
  by_cases hlast : i + 1 = p.length
  · rw [hlast, Nat.mod_self, p.getVert_zero]
    rwa [hlast, p.getVert_length] at hadj
  · have hlt : i + 1 < p.length := lt_of_le_of_ne hi hlast
    rw [Nat.mod_eq_of_lt hlt]
    exact hadj

private lemma min_odd_closed_inj {n m : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → Fin n)
    (hf : IsOddClosed G m f)
    (hmin : ∀ m' < m, ¬ ∃ g : ℕ → Fin n, IsOddClosed G m' g) :
    ∀ a b, a < m → b < m → f a = f b → a = b := by
  intro a b ha hb heq
  obtain ⟨hm_odd, hm3, hadj⟩ := hf
  have hm_pos : 0 < m := by omega
  by_contra hne
  have harc : ∀ x y, x < m → y < m → x ≠ y → f x = f y →
      Odd ((y + m - x) % m) → False := by
    intro x y hx hy hxy hfxy hd_odd
    set d := (y + m - x) % m with hd_def
    have hd_lt : d < m := Nat.mod_lt _ hm_pos
    have hd_pos : 0 < d := by
      rw [hd_def]
      by_contra h0
      have h0' : (y + m - x) % m = 0 := by omega
      have : x = y := by
        by_cases hle : x ≤ y
        · have : y + m - x = m + (y - x) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0'
          omega
        · have : (y + m - x) % m = y + m - x := Nat.mod_eq_of_lt (by omega)
          rw [this] at h0'
          omega
      exact hxy this
    have hxd : (x + d) % m = y := by
      rw [hd_def, Nat.add_mod_mod]
      have : x + (y + m - x) = y + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    have hd_ge3 : 3 ≤ d := by
      obtain ⟨k, hk⟩ := hd_odd
      have hne1 : d ≠ 1 := by
        intro h1
        have hsucc : (x + 1) % m = y := by rwa [← h1]
        have h := hadj x hx
        rw [hsucc, hfxy] at h
        exact G.ne_of_adj h rfl
      omega
    let g : ℕ → Fin n := fun t => f ((x + t) % m)
    have hg : IsOddClosed G d g := by
      refine ⟨hd_odd, hd_ge3, ?_⟩
      intro i hi
      dsimp [g]
      by_cases hlast : i + 1 = d
      · rw [hlast, Nat.mod_self, Nat.add_zero]
        have hstep := hadj ((x + i) % m) (Nat.mod_lt _ hm_pos)
        rw [mod_succ_mod hm_pos] at hstep
        have heq_end : (x + i + 1) % m = y := by
          rw [show x + i + 1 = x + d by omega]; exact hxd
        rw [heq_end, ← hfxy] at hstep
        simpa [Nat.mod_eq_of_lt hx] using hstep
      · have hlt : i + 1 < d := lt_of_le_of_ne hi hlast
        rw [Nat.mod_eq_of_lt hlt]
        have hstep := hadj ((x + i) % m) (Nat.mod_lt _ hm_pos)
        rw [mod_succ_mod hm_pos] at hstep
        simpa [Nat.add_assoc] using hstep
    exact hmin d hd_lt ⟨g, hg⟩
  have hsum : (b + m - a) % m + (a + m - b) % m = m := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (b + m - a) % m = b - a := by
        rw [show b + m - a = m + (b - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a + m - b) % m = a + m - b := Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
      have h2 : (a + m - b) % m = a - b := by
        rw [show a + m - b = m + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨k, hk⟩ := hm_odd
  by_cases h1 : Odd ((b + m - a) % m)
  · exact harc a b ha hb hne heq h1
  · have h2 : Odd ((a + m - b) % m) := by
      have he1 : Even ((b + m - a) % m) := Nat.not_odd_iff_even.mp h1
      obtain ⟨r, hr⟩ := he1
      exact ⟨k - r, by omega⟩
    exact harc b a hb ha (Ne.symm hne) heq.symm h2

private lemma shorter_odd_closed_of_odd_arc {n m : ℕ} (G : SimpleGraph (Fin n))
    (f : ℕ → Fin n) (hf : IsOddClosed G m f)
    (hmin : ∀ m' < m, ¬ ∃ g : ℕ → Fin n, IsOddClosed G m' g)
    {x : Fin n} {a d : ℕ} (hxa : G.Adj x (f (a % m))) (hxb : G.Adj x (f ((a + d) % m)))
    (hd_odd : Odd d) (hd_ge1 : 1 ≤ d) (hd_lt : d + 2 < m) : False := by
  obtain ⟨_, hm3, hadj⟩ := hf
  have hm_pos : 0 < m := by omega
  let g : ℕ → Fin n := fun t => if t = 0 then x else f ((a + (t - 1)) % m)
  have hg : IsOddClosed G (d + 2) g := by
    refine ⟨?_, by omega, ?_⟩
    · obtain ⟨k, hk⟩ := hd_odd; exact ⟨k + 1, by omega⟩
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : (0 + 1) % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        simpa [g] using hxa
      · by_cases hilast : i = d + 1
        · subst hilast
          rw [show (d + 1 + 1) % (d + 2) = 0 by simp]
          have : g (d + 1) = f ((a + d) % m) := by simp [g]
          rw [this]
          simpa [g] using hxb.symm
        · have hlt : i + 1 < d + 2 := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hgi : g i = f ((a + (i - 1)) % m) := by simp [g, hi0]
          have hgi1 : g (i + 1) = f ((a + i) % m) := by simp [g]
          rw [hgi, hgi1]
          have hstep := hadj ((a + (i - 1)) % m) (Nat.mod_lt _ hm_pos)
          rw [mod_succ_mod hm_pos] at hstep
          simpa [show a + (i - 1) + 1 = a + i by omega] using hstep
  exact hmin (d + 2) hd_lt ⟨g, hg⟩

private lemma card_neighbors_on_cycle_le_two {n m : ℕ} (G : SimpleGraph (Fin n))
    (f : ℕ → Fin n) (hf : IsOddClosed G m f)
    (hmin : ∀ m' < m, ¬ ∃ g : ℕ → Fin n, IsOddClosed G m' g)
    (hm5 : 5 ≤ m) (x : Fin n) :
    ((Finset.range m).filter (fun i => G.Adj x (f i))).card ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  let S := (Finset.range m).filter (fun i => G.Adj x (f i))
  have hS3 : 3 ≤ S.card := hgt
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁⟩ := hne1
  have hS2 : 2 ≤ (S.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u₁).card)
  have hS1 : 1 ≤ ((S.erase u₁).erase u₂).card := by rw [Finset.card_erase_of_mem hu₂]; omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase u₁).erase u₂).card)
  have hu₂S : u₂ ∈ S := (Finset.mem_erase.mp hu₂).2
  have hu₂₁ : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
  have hu₃S : u₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2
  have hu₃₂ : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃).1
  have hu₃₁ : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
  have htriple : ∃ a b c, a < b ∧ b < c ∧ c < m ∧
      G.Adj x (f a) ∧ G.Adj x (f b) ∧ G.Adj x (f c) := by
    have p1 := Finset.mem_filter.mp hu₁
    have p2 := Finset.mem_filter.mp hu₂S
    have p3 := Finset.mem_filter.mp hu₃S
    have h1m : u₁ < m := Finset.mem_range.mp p1.1
    have h2m : u₂ < m := Finset.mem_range.mp p2.1
    have h3m : u₃ < m := Finset.mem_range.mp p3.1
    by_cases h12 : u₁ < u₂
    · by_cases h23 : u₂ < u₃
      · exact ⟨u₁, u₂, u₃, h12, h23, h3m, p1.2, p2.2, p3.2⟩
      · by_cases h13 : u₁ < u₃
        · exact ⟨u₁, u₃, u₂, h13, by omega, h2m, p1.2, p3.2, p2.2⟩
        · exact ⟨u₃, u₁, u₂, by omega, h12, h2m, p3.2, p1.2, p2.2⟩
    · by_cases h13 : u₁ < u₃
      · exact ⟨u₂, u₁, u₃, by omega, h13, h3m, p2.2, p1.2, p3.2⟩
      · by_cases h23 : u₂ < u₃
        · exact ⟨u₂, u₃, u₁, h23, by omega, h1m, p2.2, p3.2, p1.2⟩
        · exact ⟨u₃, u₂, u₁, by omega, by omega, h1m, p3.2, p2.2, p1.2⟩
  obtain ⟨a, b, c, hab, hbc, hcm, hxa, hxb, hxc⟩ := htriple
  have hm_pos : 0 < m := by omega
  set d₁ := b - a
  set d₂ := c - b
  set d₃ := m - (c - a)
  have hsum : d₁ + d₂ + d₃ = m := by omega
  have ha_mod : a % m = a := Nat.mod_eq_of_lt (by omega)
  have hb_mod : b % m = b := Nat.mod_eq_of_lt (by omega)
  have hc_mod : c % m = c := Nat.mod_eq_of_lt (by omega)
  have hbad : ∀ (s d : ℕ), s < m → 1 ≤ d → d < m →
      G.Adj x (f s) → G.Adj x (f ((s + d) % m)) → d = 1 ∨ (Odd d ∧ d + 2 < m) → False := by
    intro s d hsm hd1 hdlt hxs hxsd hcase
    have hs_mod : s % m = s := Nat.mod_eq_of_lt hsm
    rcases hcase with rfl | ⟨hodd, hlt⟩
    · exact shorter_odd_closed_of_odd_arc G f hf hmin (a := s) (d := 1)
        (by rwa [hs_mod]) hxsd ⟨0, by omega⟩ (by omega) (by omega)
    · exact shorter_odd_closed_of_odd_arc G f hf hmin (a := s) (d := d)
        (by rwa [hs_mod]) hxsd hodd hd1 hlt
  have h1_end : (a + d₁) % m = b := by rw [show a + d₁ = b by omega, hb_mod]
  have h2_end : (b + d₂) % m = c := by rw [show b + d₂ = c by omega, hc_mod]
  have h3_end : (c + d₃) % m = a := by
    rw [show c + d₃ = m + a by omega, Nat.add_mod_left, ha_mod]
  by_cases hd1 : d₁ = 1
  · exact hbad a d₁ (by omega) (by omega) (by omega) hxa (h1_end ▸ hxb) (Or.inl hd1)
  by_cases hd2 : d₂ = 1
  · exact hbad b d₂ (by omega) (by omega) (by omega) hxb (h2_end ▸ hxc) (Or.inl hd2)
  by_cases hd3 : d₃ = 1
  · exact hbad c d₃ (by omega) (by omega) (by omega) hxc (h3_end ▸ hxa) (Or.inl hd3)
  have hd1_ge2 : 2 ≤ d₁ := by omega
  have hd2_ge2 : 2 ≤ d₂ := by omega
  have hd3_ge2 : 2 ≤ d₃ := by omega
  obtain ⟨k, hk⟩ := hf.1
  by_cases ho1 : Odd d₁
  · exact hbad a d₁ (by omega) (by omega) (by omega) hxa (h1_end ▸ hxb)
      (Or.inr ⟨ho1, by omega⟩)
  by_cases ho2 : Odd d₂
  · exact hbad b d₂ (by omega) (by omega) (by omega) hxb (h2_end ▸ hxc)
      (Or.inr ⟨ho2, by omega⟩)
  have ho3 : Odd d₃ := by
    obtain ⟨r₁, hr₁⟩ := Nat.not_odd_iff_even.mp ho1
    obtain ⟨r₂, hr₂⟩ := Nat.not_odd_iff_even.mp ho2
    exact ⟨k - r₁ - r₂, by omega⟩
  exact hbad c d₃ (by omega) (by omega) (by omega) hxc (h3_end ▸ hxa)
    (Or.inr ⟨ho3, by omega⟩)

private lemma not_colorable_two_of_odd_closed_subset {n m : ℕ} (G : SimpleGraph (Fin n))
    (f : ℕ → Fin n) (hf : IsOddClosed G m f) {t : Set (Fin n)}
    (hsub : ∀ i < m, f i ∈ t) : ¬ (G.induce t).Colorable 2 := by
  intro ⟨col⟩
  obtain ⟨hm_odd, hm3, hadj⟩ := hf
  have hpar : ∀ i (hi : i < m),
      (col ⟨f i, hsub i hi⟩).val =
        ((col ⟨f 0, hsub 0 (by omega)⟩).val + i) % 2 := by
    intro i
    induction i with
    | zero =>
      intro _
      have := (col ⟨f 0, hsub 0 (by omega)⟩).isLt
      simp only [Nat.add_zero]
      exact (Nat.mod_eq_of_lt this).symm
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hadj_i : G.Adj (f i) (f (i + 1)) := by
        have h := hadj i (by omega)
        rwa [Nat.mod_eq_of_lt hi] at h
      have h2 : col ⟨f (i + 1), hsub (i + 1) hi⟩ ≠ col ⟨f i, hsub i (by omega)⟩ :=
        (col.valid (show (G.induce t).Adj ⟨f i, hsub i (by omega)⟩ ⟨f (i + 1), hsub (i + 1) hi⟩ from hadj_i)).symm
      have hne : (col ⟨f (i + 1), hsub (i + 1) hi⟩).val ≠ (col ⟨f i, hsub i (by omega)⟩).val :=
        fun h => h2 (Fin.ext h)
      have ha := (col ⟨f (i + 1), hsub (i + 1) hi⟩).isLt
      have hb := (col ⟨f i, hsub i (by omega)⟩).isLt
      omega
  have hwrap : ((m - 1) + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hadj_last : G.Adj (f (m - 1)) (f 0) := by
    have h := hadj (m - 1) (by omega)
    rwa [hwrap] at h
  have hlast : col ⟨f 0, hsub 0 (by omega)⟩ ≠ col ⟨f (m - 1), hsub (m - 1) (by omega)⟩ :=
    (col.valid (show (G.induce t).Adj ⟨f (m - 1), hsub (m - 1) (by omega)⟩ ⟨f 0, hsub 0 (by omega)⟩ from hadj_last)).symm
  have hval := hpar (m - 1) (by omega)
  obtain ⟨k, hk⟩ := hm_odd
  have h0lt := (col ⟨f 0, hsub 0 (by omega)⟩).isLt
  have hmlt := (col ⟨f (m - 1), hsub (m - 1) (by omega)⟩).isLt
  have hneq : (col ⟨f 0, hsub 0 (by omega)⟩).val ≠ (col ⟨f (m - 1), hsub (m - 1) (by omega)⟩).val :=
    fun h => hlast (Fin.ext h)
  omega

private lemma chrom_ge_of_not_colorable {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hnc : ¬ G.Colorable (k - 1)) : (k : ℕ∞) ≤ G.chromaticNumber := by
  by_contra hlt
  push_neg at hlt
  have hcast : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by norm_cast; omega
  rw [hcast] at hlt
  exact hnc (chromaticNumber_le_iff_colorable.mp (ENat.lt_natCast_add_one_iff.mp hlt))

end Erdos628K4Proof

theorem OMA.solution : OMA.R_Erdos628_erdos_628_R1_H1_R1.H1 := by
  intro n k G hχ hkfree _hcrit hk4
  subst hk4
  have hnc3 : ¬ G.Colorable 3 := fun hc => by
    have hle := hc.chromaticNumber_le
    rw [hχ] at hle
    have : (4 : ℕ) ≤ 3 := by exact_mod_cast hle
    omega
  have hnc2 : ¬ G.Colorable 2 := fun hc => hnc3 (hc.mono (by omega))
  obtain ⟨m₀, f₀, hf₀⟩ := Erdos628K4Proof.exists_odd_closed_of_not_colorable_two G hnc2
  have hex : ∃ m : ℕ, ∃ f : ℕ → Fin n, Erdos628K4Proof.IsOddClosed G m f := ⟨m₀, f₀, hf₀⟩
  let m := Nat.find hex
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ ∃ g : ℕ → Fin n, Erdos628K4Proof.IsOddClosed G m' g :=
    fun m' hm' => Nat.find_min hex hm'
  have hfinj := Erdos628K4Proof.min_odd_closed_inj G f hf hmin
  have hm_odd : Odd m := hf.1
  have hm3 : 3 ≤ m := hf.2.1
  have hadj : ∀ i, i < m → G.Adj (f i) (f ((i + 1) % m)) := hf.2.2
  let C : Finset (Fin n) := (Finset.range m).image f
  -- Case 1: there is an edge completely outside C.
  by_cases hedge : ∃ u v : Fin n, u ∉ C ∧ v ∉ C ∧ G.Adj u v
  · obtain ⟨u, v, huC, hvC, huv⟩ := hedge
    let s : Set (Fin n) := {u, v}
    refine ⟨s, ?_, ?_⟩
    · apply Erdos628K4Proof.chrom_ge_of_not_colorable (G.induce s) (k := 2) (by omega)
      intro ⟨col⟩
      have hvalid := col.valid (v := ⟨u, by simp [s]⟩) (w := ⟨v, by simp [s]⟩) huv
      exact hvalid (Fin.ext (by omega))
    · apply Erdos628K4Proof.chrom_ge_of_not_colorable (G.induce sᶜ) (k := 3) (by omega)
      refine Erdos628K4Proof.not_colorable_two_of_odd_closed_subset G f hf ?_
      intro i hi
      have hmem : f i ∈ C := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      simp only [s, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => huC (h ▸ hmem), fun h => hvC (h ▸ hmem)⟩
  -- Case 2: Cᶜ is an independent set; construct a proper 3-coloring of G.
  push_neg at hedge
  exfalso
  apply hnc3
  -- Helper: unique index of a vertex in C.
  have hidx : ∀ v ∈ C, ∃ i, i < m ∧ f i = v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  by_cases hm_eq3 : m = 3
  · -- Subcase m = 3: C is a triangle; every x ∉ C misses a vertex of C since G is K₄-free.
    have hmiss : ∀ x : Fin n, x ∉ C → ∃ i, i < 3 ∧ ¬ G.Adj x (f i) := by
      intro x hxC
      by_contra hall
      push_neg at hall
      let Q : Finset (Fin n) := insert x C
      have hCcard : C.card = 3 := by
        rw [Finset.card_image_of_injOn]
        · simp [hm_eq3]
        · intro a ha b hb hab
          exact hfinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
      have hQcard : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem hxC, hCcard]
      have hQcl : G.IsClique (Q : Set (Fin n)) := by
        intro u hu v hv huv
        simp only [Q, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | huC <;> rcases hv with rfl | hvC
        · exact absurd rfl huv
        · obtain ⟨j, hj, rfl⟩ := hidx v hvC
          exact hall j (by omega)
        · obtain ⟨i, hi, rfl⟩ := hidx u huC
          exact (hall i (by omega)).symm
        · obtain ⟨i, hi, rfl⟩ := hidx u huC
          obtain ⟨j, hj, rfl⟩ := hidx v hvC
          have hij : i ≠ j := fun h => huv (congrArg f h)
          have h01 : G.Adj (f 0) (f 1) := by
            have h := hadj 0 (by omega)
            rwa [show 1 % m = 1 by rw [show m = 3 from hm_eq3]] at h
          have h12 : G.Adj (f 1) (f 2) := by
            have h := hadj 1 (by omega)
            rwa [show 2 % m = 2 by rw [show m = 3 from hm_eq3]] at h
          have h20 : G.Adj (f 2) (f 0) := by
            have h := hadj 2 (by omega)
            rwa [show 3 % m = 0 by rw [show m = 3 from hm_eq3]] at h
          have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
          · exact absurd rfl hij
          · exact h01
          · exact h20.symm
          · exact h01.symm
          · exact absurd rfl hij
          · exact h12
          · exact h20
          · exact h12.symm
          · exact absurd rfl hij
      exact hkfree Q ⟨hQcl, hQcard⟩
    let col : Fin n → Fin 3 := fun v =>
      if hv : v ∈ C then
        ⟨(hidx v hv).choose, by have := (hidx v hv).choose_spec.1; omega⟩
      else
        ⟨(hmiss v hv).choose, (hmiss v hv).choose_spec.1⟩
    refine ⟨Coloring.mk col ?_⟩
    intro u v huv heq
    by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
    · have hi := (hidx u huC).choose_spec
      have hj := (hidx v hvC).choose_spec
      have hcij : (hidx u huC).choose = (hidx v hvC).choose := by
        simpa [col, huC, hvC] using congrArg Fin.val heq
      have hveq : u = v := by rw [← hi.2, hcij, hj.2]
      exact G.ne_of_adj huv hveq
    · have hi := (hidx u huC).choose_spec
      have hj := (hmiss v hvC).choose_spec
      have hcij : (hidx u huC).choose = (hmiss v hvC).choose := by
        simpa [col, huC, hvC] using congrArg Fin.val heq
      exact hj.2 (by rw [← hcij, hi.2]; exact huv.symm)
    · have hi := (hmiss u huC).choose_spec
      have hj := (hidx v hvC).choose_spec
      have hcij : (hmiss u huC).choose = (hidx v hvC).choose := by
        simpa [col, huC, hvC] using congrArg Fin.val heq
      exact hi.2 (by rw [hcij, hj.2]; exact huv)
    · exact hedge u v huC hvC huv
  · -- Subcase m ≥ 5: color C properly with 3 colors; every x ∉ C has ≤ 2 neighbors in C.
    have hm5 : 5 ≤ m := by
      obtain ⟨r, hr⟩ := hm_odd
      omega
    let c₀ : ℕ → Fin 3 := fun i =>
      if i = m - 1 then 2 else if i % 2 = 0 then 0 else 1
    have hc₀_adj : ∀ i j, i < m → j < m → G.Adj (f i) (f j) → c₀ i ≠ c₀ j := by
      intro i j hi hj hij
      -- First show (j + m - i) % m = 1 ∨ (j + m - i) % m = m - 1 by minimality of m.
      have hm_pos : 0 < m := by omega
      have hne : i ≠ j := fun h => G.ne_of_adj (h ▸ hij) rfl
      have hstep_arc : ∀ x y, x < m → y < m → x ≠ y → G.Adj (f x) (f y) →
          Odd ((y + m - x) % m + 1) → (y + m - x) % m + 1 = m := by
        intro x y hx hy hxy hxy_adj hd_odd
        set d := (y + m - x) % m with hd_def
        have hd_lt : d < m := Nat.mod_lt _ hm_pos
        have hd_pos : 0 < d := by
          rw [hd_def]
          by_contra h0
          have h0' : (y + m - x) % m = 0 := by omega
          have : x = y := by
            by_cases hle : x ≤ y
            · rw [show y + m - x = m + (y - x) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)] at h0'
              omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0'
              omega
          exact hxy this
        have hd_ge2 : 2 ≤ d := by
          obtain ⟨r, hr⟩ := hd_odd
          omega
        have hxd : (x + d) % m = y := by
          rw [hd_def, Nat.add_mod_mod, show x + (y + m - x) = y + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        by_contra hne_m
        have hlt_m : d + 1 < m := by omega
        let g : ℕ → Fin n := fun t => f ((x + t) % m)
        have hg : Erdos628K4Proof.IsOddClosed G (d + 1) g := by
          refine ⟨hd_odd, by omega, ?_⟩
          intro t ht
          dsimp [g]
          by_cases hlast : t = d
          · subst hlast
            rw [show (d + 1) % (d + 1) = 0 by simp, Nat.add_zero, hxd, Nat.mod_eq_of_lt hx]
            exact hxy_adj.symm
          · have hlt : t + 1 < d + 1 := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have hst := hadj ((x + t) % m) (Nat.mod_lt _ hm_pos)
            rw [Erdos628K4Proof.mod_succ_mod hm_pos] at hst
            simpa [Nat.add_assoc] using hst
        exact hmin (d + 1) hlt_m ⟨g, hg⟩
      have hsum : (j + m - i) % m + (i + m - j) % m = m := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [show j + m - i = m + (j - i) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega),
              show i + m - j = m + (i - j) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨r, hr⟩ := hm_odd
      have hconsec : j = (i + 1) % m ∨ i = (j + 1) % m := by
        by_cases h1 : Odd ((j + m - i) % m + 1)
        · have heq := hstep_arc i j hi hj hne hij h1
          right
          have hd : (i + m - j) % m = 1 := by omega
          have h := (show (j + (i + m - j) % m) % m = i by
            rw [Nat.add_mod_mod, show j + (i + m - j) = i + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi])
          rw [hd] at h
          exact h.symm
        · have h2 : Odd ((i + m - j) % m + 1) := by
            obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp h1
            have hlt_m : (j + m - i) % m < m := Nat.mod_lt _ (by omega)
            have hq_le : q ≤ r := by omega
            exact ⟨r - q + 1, by omega⟩
          have heq := hstep_arc j i hj hi (Ne.symm hne) hij.symm h2
          left
          have hd : (j + m - i) % m = 1 := by omega
          have h := (show (i + (j + m - i) % m) % m = j by
            rw [Nat.add_mod_mod, show i + (j + m - i) = j + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj])
          rw [hd] at h
          exact h.symm
      have hstep_col : ∀ t, t < m → c₀ t ≠ c₀ ((t + 1) % m) := by
        intro t ht
        by_cases hlast : t = m - 1
        · subst hlast
          rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          simp only [c₀, ↓reduceIte, show 0 ≠ m - 1 by omega, Nat.zero_mod]
          decide
        · have hlt : t + 1 < m := by omega
          rw [Nat.mod_eq_of_lt hlt]
          by_cases hprev : t = m - 2
          · subst hprev
            simp only [c₀, show m - 2 ≠ m - 1 by omega, show m - 2 + 1 = m - 1 by omega, ↓reduceIte]
            split_ifs <;> decide
          · simp only [c₀, hlast, show t + 1 ≠ m - 1 by omega, ↓reduceIte]
            by_cases hp : t % 2 = 0
            · have hp1 : (t + 1) % 2 ≠ 0 := by omega
              simp [hp, hp1]
            · have hp1 : (t + 1) % 2 = 0 := by omega
              simp [hp, hp1]
      rcases hconsec with rfl | rfl
      · exact hstep_col i hi
      · exact (hstep_col j hj).symm
    have hfree_col : ∀ x : Fin n, ∃ c : Fin 3, ∀ i < m, G.Adj x (f i) → c₀ i ≠ c := by
      intro x
      let S := (Finset.range m).filter (fun i => G.Adj x (f i))
      have hcard : (S.image c₀).card ≤ 2 :=
        (Finset.card_image_le).trans (Erdos628K4Proof.card_neighbors_on_cycle_le_two G f hf hmin hm5 x)
      have hpos : 0 < ((Finset.univ : Finset (Fin 3)) \ S.image c₀).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        have : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      refine ⟨c, ?_⟩
      intro i hi hxi heq
      apply (Finset.mem_sdiff.mp hc).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hxi⟩, heq⟩
    let col : Fin n → Fin 3 := fun v =>
      if hv : v ∈ C then c₀ (hidx v hv).choose else (hfree_col v).choose
    refine ⟨Coloring.mk col ?_⟩
    intro u v huv heq
    by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
    · have hi := (hidx u huC).choose_spec
      have hj := (hidx v hvC).choose_spec
      have hcij : c₀ (hidx u huC).choose = c₀ (hidx v hvC).choose := by
        simpa [col, huC, hvC] using heq
      exact hc₀_adj _ _ hi.1 hj.1 (by rwa [hi.2, hj.2]) hcij
    · have hi := (hidx u huC).choose_spec
      have hspec := (hfree_col v).choose_spec
      have hceq : c₀ (hidx u huC).choose = (hfree_col v).choose := by
        simpa [col, huC, hvC] using heq
      exact hspec _ hi.1 (by rw [hi.2]; exact huv.symm) hceq
    · have hj := (hidx v hvC).choose_spec
      have hspec := (hfree_col u).choose_spec
      have hceq : c₀ (hidx v hvC).choose = (hfree_col u).choose := by
        simpa [col, huC, hvC] using heq.symm
      exact hspec _ hj.1 (by rw [hj.2]; exact huv) hceq
    · exact hedge u v huC hvC huv
