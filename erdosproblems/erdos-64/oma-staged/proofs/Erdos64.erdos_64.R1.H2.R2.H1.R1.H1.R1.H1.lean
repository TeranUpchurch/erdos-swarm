import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @TeranUpchurch
/-!
At most ten vertices. Let `v` have degree at least four. With no 4-cycle, every
neighbour of `v` has at most one neighbour inside `N(v)` and its own private
neighbours outside `N[v]`. Counting these against the at most `9 - deg v` outside
vertices gives two triangles `v a a'` and `v b b'`, outside neighbours
`xa, xa', xb, xb'`, and at most one further outside vertex. Degree three at the
`x`'s forces that vertex `z` to see both sides (otherwise the `x`'s of one side
span a square), and `v a' a xa z xb b b'` is an 8-cycle. The walk and odd-cycle
hypotheses are not used.
-/

namespace OMA.Erdos64SmallTen

open SimpleGraph Finset

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle.
(Copied from `Erdos64HighVertices.cycle_of_ring` in `reductions/Erdos64.erdos_64.R5.lean`.) -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

/-- Eight vertices: `v` and four of its neighbours `p' p q q'` (in `W`), and three
outside vertices `x z y` (in `X`), joined in the cyclic order `v p' p x z y q q'`. -/
theorem close8 {V : Type*} {G : SimpleGraph V} (W X : Finset V) {v p p' x z y q q' : V}
    (hW : ∀ w ∈ W, w ≠ v) (hX : ∀ t ∈ X, t ≠ v ∧ t ∉ W)
    (hp : p ∈ W) (hp' : p' ∈ W) (hq : q ∈ W) (hq' : q' ∈ W)
    (n1 : p ≠ p') (n2 : p ≠ q) (n3 : p ≠ q') (n4 : p' ≠ q) (n5 : p' ≠ q') (n6 : q ≠ q')
    (hx : x ∈ X) (hz : z ∈ X) (hy : y ∈ X) (n7 : x ≠ z) (n8 : x ≠ y) (n9 : z ≠ y)
    (e1 : G.Adj v p') (e2 : G.Adj p' p) (e3 : G.Adj p x) (e4 : G.Adj x z) (e5 : G.Adj z y)
    (e6 : G.Adj y q) (e7 : G.Adj q q') (e8 : G.Adj q' v) : cycleGraph 8 ⊑ G := by
  have out : ∀ t ∈ X, ∀ w ∈ W, t ≠ w := fun t ht w hw h => (hX t ht).2 (h ▸ hw)
  have a1 : v ≠ p' := (hW p' hp').symm
  have a2 : v ≠ p := (hW p hp).symm
  have a3 : v ≠ x := ((hX x hx).1).symm
  have a4 : v ≠ z := ((hX z hz).1).symm
  have a5 : v ≠ y := ((hX y hy).1).symm
  have a6 : v ≠ q := (hW q hq).symm
  have a7 : v ≠ q' := (hW q' hq').symm
  have b1 : p' ≠ p := n1.symm
  have b2 : p' ≠ x := (out x hx p' hp').symm
  have b3 : p' ≠ z := (out z hz p' hp').symm
  have b4 : p' ≠ y := (out y hy p' hp').symm
  have c1 : p ≠ x := (out x hx p hp).symm
  have c2 : p ≠ z := (out z hz p hp).symm
  have c3 : p ≠ y := (out y hy p hp).symm
  have d1 : x ≠ q := out x hx q hq
  have d2 : x ≠ q' := out x hx q' hq'
  have f1 : z ≠ q := out z hz q hq
  have f2 : z ≠ q' := out z hz q' hq'
  have g1 : y ≠ q := out y hy q hq
  have g2 : y ≠ q' := out y hy q' hq'
  have cut := cycle_of_ring G [v, p', p, x, z, y, q, q'] (by simp)
    (by simp [a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, n4, n5, c1, c2, c3, n2, n3,
      n7, n8, d1, d2, n9, f1, f2, g1, g2, n6])
    (by simp [e1, e2, e3, e4, e5, e6, e7]) (by simpa using e8)
  exact cut

/-- A set inside `{e, p, p'}` with at least three elements contains `p` and `p'`. -/
theorem two_of_three {V : Type*} [DecidableEq V] {S : Finset V} {e p p' : V}
    (hS : S ⊆ {e, p, p'}) (h3 : 3 ≤ S.card) : p ∈ S ∧ p' ∈ S := by
  constructor
  · by_contra hp
    have : S ⊆ {e, p'} := by
      intro s hs
      have := hS hs
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hs) hp
      · exact Or.inr h
    have := (card_le_card this).trans card_le_two
    omega
  · by_contra hp
    have : S ⊆ {e, p} := by
      intro s hs
      have := hS hs
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hs) hp
    have := (card_le_card this).trans card_le_two
    omega

end OMA.Erdos64SmallTen

open SimpleGraph Finset OMA.Erdos64SmallTen in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro V _ G _ hcard hdeg hbig _ _ hsq
  intros
  classical
  obtain ⟨v, hv⟩ := hbig
  have memN : ∀ {x y : V}, y ∈ G.neighborFinset x ↔ G.Adj x y := by intro x y; simp
  -- no two distinct vertices have two common neighbours
  have nc : ∀ {a b x y : V}, a ≠ b → x ≠ y → G.Adj a x → G.Adj x b → G.Adj a y → G.Adj y b → False :=
    fun hab hxy ax xb ay yb => hsq (square_of_four ax xb yb.symm ay.symm hab hxy)
  -- the outside of the closed neighbourhood of v, private outside neighbours, inside neighbours
  obtain ⟨Xs, hXs⟩ : ∃ X : Finset V, ∀ t, t ∈ X ↔ t ≠ v ∧ ¬ G.Adj v t :=
    ⟨univ.filter (fun t => t ≠ v ∧ ¬ G.Adj v t), by intro t; simp⟩
  obtain ⟨out, hout⟩ : ∃ f : V → Finset V, ∀ w t, t ∈ f w ↔ G.Adj w t ∧ t ≠ v ∧ ¬ G.Adj v t :=
    ⟨fun w => (G.neighborFinset w).filter (fun t => t ≠ v ∧ ¬ G.Adj v t), by
      intro w t; simp [memN]⟩
  obtain ⟨I, hI⟩ : ∃ f : V → Finset V, ∀ w t, t ∈ f w ↔ G.Adj w t ∧ G.Adj v t :=
    ⟨fun w => (G.neighborFinset w).filter (fun t => G.Adj v t), by intro w t; simp [memN]⟩
  have hI1 : ∀ w ∈ G.neighborFinset v, (I w).card ≤ 1 := by
    intro w hw
    rw [card_le_one]
    intro s hs t ht
    by_contra hst
    rw [hI] at hs ht
    exact nc (memN.1 hw).ne hst hs.2 hs.1.symm ht.2 ht.1.symm
  have hdeg_le : ∀ w ∈ G.neighborFinset v, G.degree w ≤ (out w).card + 1 + (I w).card := by
    intro w hw
    rw [← card_neighborFinset_eq_degree]
    calc (G.neighborFinset w).card ≤ (out w ∪ insert v (I w)).card := by
          apply card_le_card
          intro s hs
          rw [memN] at hs
          rw [mem_union, mem_insert, hout, hI]
          by_cases h1 : s = v
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : G.Adj v s
            · exact Or.inr (Or.inr ⟨hs, h2⟩)
            · exact Or.inl ⟨hs, h1, h2⟩
      _ ≤ (out w).card + (insert v (I w)).card := card_union_le _ _
      _ ≤ (out w).card + ((I w).card + 1) := Nat.add_le_add_left (card_insert_le _ _) _
      _ = (out w).card + 1 + (I w).card := by omega
  have hdisj : ∀ w ∈ G.neighborFinset v, ∀ w' ∈ G.neighborFinset v, w ≠ w' →
      Disjoint (out w) (out w') := by
    intro w hw w' hw' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [hout] at hs hs'
    exact nc hne (Ne.symm hs.2.1) (memN.1 hw).symm (memN.1 hw') hs.1 hs'.1.symm
  have hsum_out : ∑ w ∈ G.neighborFinset v, (out w).card ≤ Xs.card := by
    have hpd : ((G.neighborFinset v : Finset V) : Set V).PairwiseDisjoint out := by
      intro w hw w' hw' hne
      exact hdisj w (Finset.mem_coe.1 hw) w' (Finset.mem_coe.1 hw') hne
    rw [← card_biUnion hpd]
    apply card_le_card
    rw [biUnion_subset]
    intro w _ t ht
    rw [hout] at ht
    exact (hXs t).2 ht.2
  have hXcard : Xs.card + (G.neighborFinset v).card + 1 = Fintype.card V := by
    have hset : Xs = univ \ insert v (G.neighborFinset v) := by
      ext t
      rw [hXs, mem_sdiff, mem_insert, memN]
      simp
    have h1 := card_sdiff_add_card_eq_card (subset_univ (insert v (G.neighborFinset v)))
    rw [card_insert_of_notMem (by rw [memN]; exact G.irrefl), card_univ, ← hset] at h1
    omega
  have hdv : G.degree v = (G.neighborFinset v).card := rfl
  -- summing the degree bound over N(v)
  have hsum : 3 * (G.neighborFinset v).card ≤
      ∑ w ∈ G.neighborFinset v, (out w).card + (G.neighborFinset v).card +
        ∑ w ∈ G.neighborFinset v, (I w).card := by
    have h1 : ∑ _w ∈ G.neighborFinset v, 3 ≤ ∑ w ∈ G.neighborFinset v, G.degree w :=
      sum_le_sum (fun w _ => hdeg w)
    have h2 : ∑ w ∈ G.neighborFinset v, G.degree w ≤
        ∑ w ∈ G.neighborFinset v, ((out w).card + 1 + (I w).card) := sum_le_sum hdeg_le
    rw [sum_add_distrib, sum_add_distrib] at h2
    simp only [sum_const, smul_eq_mul, mul_one] at h1 h2
    omega
  have hsumI : 3 ≤ ∑ w ∈ G.neighborFinset v, (I w).card := by omega
  -- a first triangle v a a'
  obtain ⟨a, ha, haI⟩ : ∃ a ∈ G.neighborFinset v, (I a).Nonempty := by
    by_contra h
    have : ∑ w ∈ G.neighborFinset v, (I w).card = 0 := sum_eq_zero (fun w hw => by
      by_contra hne
      exact h ⟨w, hw, card_pos.1 (Nat.pos_of_ne_zero hne)⟩)
    omega
  obtain ⟨a', ha'I⟩ := haI
  have ha' : a' ∈ G.neighborFinset v := memN.2 ((hI a a').1 ha'I).2
  have aa' : G.Adj a a' := ((hI a a').1 ha'I).1
  have haa' : a ≠ a' := aa'.ne
  have ha'aI : a ∈ I a' := (hI a' a).2 ⟨aa'.symm, memN.1 ha⟩
  -- a second triangle v b b'
  have hsplit : (I a).card + ∑ w ∈ (G.neighborFinset v).erase a, (I w).card =
      ∑ w ∈ G.neighborFinset v, (I w).card := add_sum_erase _ (fun w => (I w).card) ha
  have hsplit' : (I a').card + ∑ w ∈ ((G.neighborFinset v).erase a).erase a', (I w).card =
      ∑ w ∈ (G.neighborFinset v).erase a, (I w).card :=
    add_sum_erase _ (fun w => (I w).card) (mem_erase.2 ⟨haa'.symm, ha'⟩)
  have hIa := hI1 a ha
  have hIa' := hI1 a' ha'
  obtain ⟨b, hb, hbI⟩ : ∃ b ∈ ((G.neighborFinset v).erase a).erase a', (I b).Nonempty := by
    by_contra h
    have : ∑ w ∈ ((G.neighborFinset v).erase a).erase a', (I w).card = 0 :=
      sum_eq_zero (fun w hw => by
        by_contra hne
        exact h ⟨w, hw, card_pos.1 (Nat.pos_of_ne_zero hne)⟩)
    omega
  obtain ⟨b', hb'I⟩ := hbI
  have hba' : b ≠ a' := (mem_erase.1 hb).1
  have hba : b ≠ a := (mem_erase.1 (mem_erase.1 hb).2).1
  have hbN : b ∈ G.neighborFinset v := (mem_erase.1 (mem_erase.1 hb).2).2
  have hb' : b' ∈ G.neighborFinset v := memN.2 ((hI b b').1 hb'I).2
  have bb' : G.Adj b b' := ((hI b b').1 hb'I).1
  have hbb' : b ≠ b' := bb'.ne
  have hb'a : b' ≠ a := by
    intro h
    have hbI : b ∈ I a := (hI a b).2 ⟨h ▸ bb'.symm, memN.1 hbN⟩
    exact hba' ((card_le_one.1 hIa) b hbI a' ha'I)
  have hb'a' : b' ≠ a' := by
    intro h
    have hbI : b ∈ I a' := (hI a' b).2 ⟨h ▸ bb'.symm, memN.1 hbN⟩
    exact hba ((card_le_one.1 hIa') b hbI a ha'aI)
  -- private outside neighbours
  have outpos : ∀ w ∈ G.neighborFinset v, (out w).Nonempty := by
    intro w hw
    have h1 := hdeg_le w hw
    have h2 := hI1 w hw
    have h3 := hdeg w
    exact card_pos.1 (by omega)
  obtain ⟨xa, hxa⟩ := outpos a ha
  obtain ⟨xa', hxa'⟩ := outpos a' ha'
  obtain ⟨xb, hxb⟩ := outpos b hbN
  obtain ⟨xb', hxb'⟩ := outpos b' hb'
  have inX : ∀ {w t}, t ∈ out w → t ∈ Xs := fun {w t} h => (hXs t).2 ((hout w t).1 h).2
  have dis : ∀ {w w' t t'}, w ∈ G.neighborFinset v → w' ∈ G.neighborFinset v → w ≠ w' →
      t ∈ out w → t' ∈ out w' → t ≠ t' := by
    intro w w' t t' hw hw' hne ht ht' h
    subst h
    exact Finset.disjoint_left.1 (hdisj w hw w' hw' hne) ht ht'
  have x1 : xa ≠ xa' := dis ha ha' haa' hxa hxa'
  have x2 : xa ≠ xb := dis ha hbN hba.symm hxa hxb
  have x3 : xa ≠ xb' := dis ha hb' hb'a.symm hxa hxb'
  have x4 : xa' ≠ xb := dis ha' hbN hba'.symm hxa' hxb
  have x5 : xa' ≠ xb' := dis ha' hb' hb'a'.symm hxa' hxb'
  have x6 : xb ≠ xb' := dis hbN hb' hbb' hxb hxb'
  -- at most one outside vertex besides the four x's
  have hXle : Xs.card ≤ 5 := by
    omega
  obtain ⟨R, hR⟩ : ∃ R : Finset V, ∀ t, t ∈ R ↔ t ∈ Xs ∧ t ≠ xa ∧ t ≠ xa' ∧ t ≠ xb ∧ t ≠ xb' :=
    ⟨Xs.filter (fun t => t ≠ xa ∧ t ≠ xa' ∧ t ≠ xb ∧ t ≠ xb'), by intro t; simp⟩
  have hRle : R.card ≤ 1 := by
    have hsub : R ⊆ Xs \ {xa, xa', xb, xb'} := by
      intro t ht
      rw [hR] at ht
      rw [mem_sdiff]
      refine ⟨ht.1, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ht.2
    have hF : ({xa, xa', xb, xb'} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [x1, x2, x3]), card_insert_of_notMem (by simp [x4, x5]),
        card_insert_of_notMem (by simp [x6]), card_singleton]
    have hFX : ({xa, xa', xb, xb'} : Finset V) ∩ Xs = {xa, xa', xb, xb'} := by
      rw [inter_eq_left]
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [inX hxa, inX hxa', inX hxb, inX hxb']
    have := card_le_card hsub
    rw [card_sdiff, hFX, hF] at this
    omega
  -- one side: some extra vertex sees one of the two x's, else they span a square
  have side : ∀ {e e' c c' p p' : V}, e ∈ G.neighborFinset v → e' ∈ G.neighborFinset v →
      G.Adj e e' → c ∈ out e → c' ∈ out e' → p ∈ Xs → p' ∈ Xs → p ≠ p' → c ≠ c' →
      c ≠ p → c ≠ p' → c' ≠ p → c' ≠ p' →
      ∃ z ∈ Xs, z ≠ p ∧ z ≠ p' ∧ z ≠ c ∧ z ≠ c' ∧ (G.Adj z c ∨ G.Adj z c') := by
    intro e e' c c' p p' he he' ee' hc hc' hp hp' pp' cc' cp cp' c'p c'p'
    by_contra hno
    push_neg at hno
    -- the neighbours of an x lie in {its anchor, p, p'}
    have nbrs : ∀ {f f' d d' : V}, f ∈ G.neighborFinset v → f' ∈ G.neighborFinset v →
        G.Adj f f' → d ∈ out f → d' ∈ out f' → d ≠ p → d ≠ p' → d' ≠ p → d' ≠ p' →
        (d = c ∧ d' = c' ∨ d = c' ∧ d' = c) → G.neighborFinset d ⊆ {f, p, p'} := by
      intro f f' d d' hf hf' ff' hd hd' dp dp' d'p d'p' hdd s hs
      rw [memN] at hs
      have hd0 := (hout f d).1 hd
      have hd0' := (hout f' d').1 hd'
      simp only [mem_insert, mem_singleton]
      by_cases sv : s = v
      · rw [sv] at hs; exact absurd hs.symm hd0.2.2
      by_cases sN : G.Adj v s
      · by_cases sf : s = f
        · exact Or.inl sf
        · exact (nc (Ne.symm sf) (Ne.symm hd0.2.1) (memN.1 hf).symm sN hd0.1 hs).elim
      · by_cases s1 : s = p
        · exact Or.inr (Or.inl s1)
        by_cases s2 : s = p'
        · exact Or.inr (Or.inr s2)
        exfalso
        have sX : s ∈ Xs := (hXs s).2 ⟨sv, sN⟩
        by_cases s3 : s = d'
        · rw [s3] at hs
          have fne : f ≠ d' := fun h => hd0'.2.2 (by rw [← h]; exact memN.1 hf)
          have dne : d ≠ f' := fun h => hd0.2.2 (by rw [h]; exact memN.1 hf')
          exact nc fne dne hd0.1 hs ff' hd0'.1
        by_cases s4 : s = d
        · rw [s4] at hs; exact G.irrefl hs
        rcases hdd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hno s sX s1 s2 s4 s3).1 hs.symm
        · exact (hno s sX s1 s2 s3 s4).2 hs.symm
    have nc1 := nbrs he he' ee' hc hc' cp cp' c'p c'p' (Or.inl ⟨rfl, rfl⟩)
    have nc2 := nbrs he' he ee'.symm hc' hc c'p c'p' cp cp' (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨h1, h2⟩ := two_of_three nc1 (hdeg c)
    obtain ⟨h3, h4⟩ := two_of_three nc2 (hdeg c')
    rw [memN] at h1 h2 h3 h4
    exact nc pp' cc' h1.symm h2 h3.symm h4
  obtain ⟨z, hzX, hz1, hz2, hz3, hz4, hzB⟩ :=
    side hbN hb' bb' hxb hxb' (inX hxa) (inX hxa') x1 x6 x2.symm x4.symm x3.symm x5.symm
  obtain ⟨z', hzX', hz1', hz2', hz3', hz4', hzA⟩ :=
    side ha ha' aa' hxa hxa' (inX hxb) (inX hxb') x6 x1 x2 x3 x4 x5
  have hzz : z = z' := card_le_one.1 hRle z ((hR z).2 ⟨hzX, hz1, hz2, hz3, hz4⟩)
    z' ((hR z').2 ⟨hzX', hz3', hz4', hz1', hz2'⟩)
  subst hzz
  -- close an 8-cycle through the two triangles at v
  refine ⟨3, by norm_num, ?_⟩
  rw [show (2:ℕ) ^ 3 = 8 by norm_num]
  have hW : ∀ w ∈ G.neighborFinset v, w ≠ v := fun w hw => (memN.1 hw).ne.symm
  have hX : ∀ t ∈ Xs, t ≠ v ∧ t ∉ G.neighborFinset v := by
    intro t ht
    have := (hXs t).1 ht
    exact ⟨this.1, fun h => this.2 (memN.1 h)⟩
  have av : G.Adj a xa := ((hout a xa).1 hxa).1
  have av' : G.Adj a' xa' := ((hout a' xa').1 hxa').1
  have bv : G.Adj b xb := ((hout b xb).1 hxb).1
  have bv' : G.Adj b' xb' := ((hout b' xb').1 hxb').1
  have va := memN.1 ha
  have va' := memN.1 ha'
  have vb := memN.1 hbN
  have vb' := memN.1 hb'
  rcases hzA with hA | hA <;> rcases hzB with hB | hB
  · exact close8 (G.neighborFinset v) Xs hW hX (p := a) (p' := a') (q := b) (q' := b')
      ha ha' hbN hb' haa' hba.symm hb'a.symm hba'.symm hb'a'.symm hbb'
      (inX hxa) hzX (inX hxb) (Ne.symm hz3') x2 hz3
      va' aa'.symm av hA.symm hB bv.symm bb' vb'.symm
  · exact close8 (G.neighborFinset v) Xs hW hX (p := a) (p' := a') (q := b') (q' := b)
      ha ha' hb' hbN haa' hb'a.symm hba.symm hb'a'.symm hba'.symm hbb'.symm
      (inX hxa) hzX (inX hxb') (Ne.symm hz3') x3 hz4
      va' aa'.symm av hA.symm hB bv'.symm bb'.symm vb.symm
  · exact close8 (G.neighborFinset v) Xs hW hX (p := a') (p' := a) (q := b) (q' := b')
      ha' ha hbN hb' haa'.symm hba'.symm hb'a'.symm hba.symm hb'a.symm hbb'
      (inX hxa') hzX (inX hxb) (Ne.symm hz4') x4 hz3
      va aa' av' hA.symm hB bv.symm bb' vb'.symm
  · exact close8 (G.neighborFinset v) Xs hW hX (p := a') (p' := a) (q := b') (q' := b)
      ha' ha hb' hbN haa'.symm hb'a'.symm hba'.symm hb'a.symm hba.symm hbb'.symm
      (inX hxa') hzX (inX hxb') (Ne.symm hz4') x5 hz4
      va aa' av' hA.symm hB bv'.symm bb'.symm vb.symm
