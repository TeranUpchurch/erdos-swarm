import Mathlib

/-!
# Property B: m(5) ≤ 51 (Abbott–Hanson 1969)

A 5-uniform hypergraph with 17 vertices and 51 edges that admits no proper 2-colouring.

Vertices: Fano points `0..6`, `a_1..a_5 = 7..11`, `b_1..b_5 = 12..16`.
Edges:
* `L ∪ {a_j, b_j}` for each of the 7 Fano lines `L` and `j = 1..5` (35 edges);
* for each `K ⊆ {1..5}` with `|K| ≤ 2`: if `|K|` is odd, `{a_k : k ∈ K} ∪ {b_j : j ∉ K}`;
  if `|K|` is even, `{a_j : j ∉ K} ∪ {b_k : k ∈ K}` (16 edges).

The definitions follow `google-deepmind/formal-conjectures` (Property B).
-/

namespace Erdos901M5

/-- A family of finite sets has Property B if it admits a proper 2-colouring. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- `A` is an `n`-uniform family without Property B. -/
def IsCounterexample {m v : ℕ} (n : ℕ) (A : Fin m → Finset (Fin v)) : Prop :=
  (∀ i, (A i).card = n) ∧ ¬ HasPropertyB (Finset.univ.image A)

/-- The sizes of `n`-uniform families without Property B. -/
def counterexampleSizes (n : ℕ) : Set ℕ :=
  {m | ∃ (v : ℕ) (A : Fin m → Finset (Fin v)), IsCounterexample n A}

/-- The Property B number `m(n)`. -/
noncomputable def propertyBNumber (n : ℕ) : ℕ := sInf (counterexampleSizes n)

/-- The 51 edges as bitmasks over the 17 vertices. -/
def edgeMasks : List ℕ :=
  [4235, 8459, 16907, 33803, 67595, 4246, 8470, 16918, 33814, 67606,
   4268, 8492, 16940, 33836, 67628, 4312, 8536, 16984, 33880, 67672,
   4273, 8497, 16945, 33841, 67633, 4322, 8546, 16994, 33890, 67682,
   4293, 8517, 16965, 33861, 67653, 3968, 123008, 119040, 111104, 95232,
   63488, 15872, 23808, 39680, 71424, 27776, 43648, 75392, 51584, 83328,
   99200]

theorem edgeMasks_length : edgeMasks.length = 51 := rfl

/-- The colouring encoded by the bitmask `m` makes some edge monochromatic. -/
def leafOK (m : ℕ) : Bool :=
  edgeMasks.any (fun e => (m &&& e == e) || (m &&& e == 0))

/-- The edges grouped by their smallest vertex `k = 0, ..., 16`. -/
def byMin : List (List ℕ) :=
  [[4235, 8459, 16907, 33803, 67595, 4273, 8497, 16945, 33841, 67633, 4293, 8517, 16965, 33861, 67653],
   [4246, 8470, 16918, 33814, 67606, 4322, 8546, 16994, 33890, 67682],
   [4268, 8492, 16940, 33836, 67628],
   [4312, 8536, 16984, 33880, 67672],
   [],
   [],
   [],
   [3968, 123008, 27776, 43648, 75392, 51584, 83328, 99200],
   [119040, 23808, 39680, 71424],
   [111104, 15872],
   [95232],
   [63488],
   [],
   [],
   [],
   [],
   []]

theorem byMin_sub : ∀ l ∈ byMin, ∀ e ∈ l, e ∈ edgeMasks := by decide +kernel

/-- Some edge with smallest vertex `k` avoids the bits below `k` and is monochromatic in `m`. -/
def good (k m : ℕ) : Bool :=
  (byMin.getD k []).any (fun e =>
    (e &&& ((1 <<< k) - 1) == 0) && ((m &&& e == e) || (m &&& e == 0)))

/-- Backtracking search: the bits `≥ k` of `m` are fixed and the bits `< k` are free.
A branch is closed as soon as an edge inside the fixed bits is monochromatic. -/
def go : ℕ → ℕ → Bool
  | 0, m => good 0 m
  | k + 1, m => good (k + 1) m || (go k m && go k (m ||| (1 <<< k)))

theorem go_prune (k m : ℕ) (h : good k m = true) : go k m = true := by
  cases k with
  | zero => exact h
  | succ k => rw [go, h, Bool.true_or]

theorem go_node (k m m' : ℕ) (e : m ||| (1 <<< k) = m') (h₀ : go k m = true)
    (h₁ : go k m' = true) : go (k + 1) m = true := by
  rw [go, e, h₀, h₁, Bool.and_self, Bool.or_true]

/-! The search tree is cut at depth `11` into separate declarations, which keeps
the memory used by the kernel small. -/

set_option maxRecDepth 100000 in
theorem go_chunk_2048 : go 11 2048 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_4096 : go 11 4096 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_6144 : go 11 6144 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_8192 : go 11 8192 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_10240 : go 11 10240 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_12288 : go 11 12288 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_14336 : go 11 14336 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_16384 : go 11 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_18432 : go 11 18432 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_20480 : go 11 20480 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_22528 : go 11 22528 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_24576 : go 11 24576 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_26624 : go 11 26624 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_28672 : go 11 28672 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_30720 : go 11 30720 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_32768 : go 11 32768 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_34816 : go 11 34816 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_36864 : go 11 36864 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_38912 : go 11 38912 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_40960 : go 11 40960 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_43008 : go 11 43008 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_45056 : go 11 45056 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_47104 : go 11 47104 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_49152 : go 11 49152 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_51200 : go 11 51200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_53248 : go 11 53248 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_55296 : go 11 55296 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_57344 : go 11 57344 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_59392 : go 11 59392 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_61440 : go 11 61440 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_67584 : go 11 67584 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_69632 : go 11 69632 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_71680 : go 11 71680 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_73728 : go 11 73728 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_75776 : go 11 75776 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_77824 : go 11 77824 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_79872 : go 11 79872 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_81920 : go 11 81920 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_83968 : go 11 83968 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_86016 : go 11 86016 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_88064 : go 11 88064 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_90112 : go 11 90112 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_92160 : go 11 92160 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_94208 : go 11 94208 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_96256 : go 11 96256 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_98304 : go 11 98304 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_100352 : go 11 100352 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_102400 : go 11 102400 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_104448 : go 11 104448 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_106496 : go 11 106496 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_108544 : go 11 108544 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_110592 : go 11 110592 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_112640 : go 11 112640 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_114688 : go 11 114688 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_116736 : go 11 116736 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_118784 : go 11 118784 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_120832 : go 11 120832 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_122880 : go 11 122880 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_124928 : go 11 124928 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem go_chunk_126976 : go 11 126976 = true := by decide +kernel

/-- All `2 ^ 17` colourings have a monochromatic edge. -/
theorem go_ok : go 17 0 = true :=
  (go_node 16 0 65536 rfl
  (go_node 15 0 32768 rfl
  (go_node 14 0 16384 rfl
  (go_node 13 0 8192 rfl
  (go_node 12 0 4096 rfl
  (go_node 11 0 2048 rfl
  (go_prune 11 0 (by decide +kernel))
  go_chunk_2048)
  (go_node 11 4096 6144 rfl
  go_chunk_4096
  go_chunk_6144))
  (go_node 12 8192 12288 rfl
  (go_node 11 8192 10240 rfl
  go_chunk_8192
  go_chunk_10240)
  (go_node 11 12288 14336 rfl
  go_chunk_12288
  go_chunk_14336)))
  (go_node 13 16384 24576 rfl
  (go_node 12 16384 20480 rfl
  (go_node 11 16384 18432 rfl
  go_chunk_16384
  go_chunk_18432)
  (go_node 11 20480 22528 rfl
  go_chunk_20480
  go_chunk_22528))
  (go_node 12 24576 28672 rfl
  (go_node 11 24576 26624 rfl
  go_chunk_24576
  go_chunk_26624)
  (go_node 11 28672 30720 rfl
  go_chunk_28672
  go_chunk_30720))))
  (go_node 14 32768 49152 rfl
  (go_node 13 32768 40960 rfl
  (go_node 12 32768 36864 rfl
  (go_node 11 32768 34816 rfl
  go_chunk_32768
  go_chunk_34816)
  (go_node 11 36864 38912 rfl
  go_chunk_36864
  go_chunk_38912))
  (go_node 12 40960 45056 rfl
  (go_node 11 40960 43008 rfl
  go_chunk_40960
  go_chunk_43008)
  (go_node 11 45056 47104 rfl
  go_chunk_45056
  go_chunk_47104)))
  (go_node 13 49152 57344 rfl
  (go_node 12 49152 53248 rfl
  (go_node 11 49152 51200 rfl
  go_chunk_49152
  go_chunk_51200)
  (go_node 11 53248 55296 rfl
  go_chunk_53248
  go_chunk_55296))
  (go_node 12 57344 61440 rfl
  (go_node 11 57344 59392 rfl
  go_chunk_57344
  go_chunk_59392)
  (go_node 11 61440 63488 rfl
  go_chunk_61440
  (go_prune 11 63488 (by decide +kernel)))))))
  (go_node 15 65536 98304 rfl
  (go_node 14 65536 81920 rfl
  (go_node 13 65536 73728 rfl
  (go_node 12 65536 69632 rfl
  (go_node 11 65536 67584 rfl
  (go_prune 11 65536 (by decide +kernel))
  go_chunk_67584)
  (go_node 11 69632 71680 rfl
  go_chunk_69632
  go_chunk_71680))
  (go_node 12 73728 77824 rfl
  (go_node 11 73728 75776 rfl
  go_chunk_73728
  go_chunk_75776)
  (go_node 11 77824 79872 rfl
  go_chunk_77824
  go_chunk_79872)))
  (go_node 13 81920 90112 rfl
  (go_node 12 81920 86016 rfl
  (go_node 11 81920 83968 rfl
  go_chunk_81920
  go_chunk_83968)
  (go_node 11 86016 88064 rfl
  go_chunk_86016
  go_chunk_88064))
  (go_node 12 90112 94208 rfl
  (go_node 11 90112 92160 rfl
  go_chunk_90112
  go_chunk_92160)
  (go_node 11 94208 96256 rfl
  go_chunk_94208
  go_chunk_96256))))
  (go_node 14 98304 114688 rfl
  (go_node 13 98304 106496 rfl
  (go_node 12 98304 102400 rfl
  (go_node 11 98304 100352 rfl
  go_chunk_98304
  go_chunk_100352)
  (go_node 11 102400 104448 rfl
  go_chunk_102400
  go_chunk_104448))
  (go_node 12 106496 110592 rfl
  (go_node 11 106496 108544 rfl
  go_chunk_106496
  go_chunk_108544)
  (go_node 11 110592 112640 rfl
  go_chunk_110592
  go_chunk_112640)))
  (go_node 13 114688 122880 rfl
  (go_node 12 114688 118784 rfl
  (go_node 11 114688 116736 rfl
  go_chunk_114688
  go_chunk_116736)
  (go_node 11 118784 120832 rfl
  go_chunk_118784
  go_chunk_120832))
  (go_node 12 122880 126976 rfl
  (go_node 11 122880 124928 rfl
  go_chunk_122880
  go_chunk_124928)
  (go_node 11 126976 129024 rfl
  go_chunk_126976
  (go_prune 11 129024 (by decide +kernel))))))))

/-- The bitmask of the set `{i < k | p i}`. -/
def bitsOf (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitsOf p k ||| (if p k then 1 <<< k else 0)

theorem testBit_bitsOf (p : ℕ → Bool) (k i : ℕ) :
    Nat.testBit (bitsOf p k) i = (decide (i < k) && p i) := by
  induction k with
  | zero => simp [bitsOf]
  | succ k ih =>
    have hstep : Nat.testBit (if p k then 1 <<< k else 0) i = (decide (k = i) && p k) := by
      cases hk : p k <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow]
    rw [bitsOf, Nat.testBit_or, ih, hstep]
    by_cases h : k = i
    · subst h
      simp
    · have hiff : (i < k + 1) ↔ (i < k) := by omega
      simp [h, hiff]

theorem good_sound (p : ℕ → Bool) (k m : ℕ) (h : good k m = true) :
    leafOK (m ||| bitsOf p k) = true := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hc⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hlow, hmono⟩ := hc
  have hmem : e ∈ edgeMasks := by
    rw [List.getD_eq_getElem?_getD] at he
    cases hl : byMin[k]? with
    | none => simp [hl] at he
    | some l =>
      rw [hl, Option.getD_some] at he
      exact byMin_sub l (List.mem_of_getElem? hl) e he
  have heq : (m ||| bitsOf p k) &&& e = m &&& e := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hz := congrArg (fun n => Nat.testBit n i) hlow
    simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.zero_testBit] at hz
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, testBit_bitsOf]
    by_cases hi : i < k
    · have he0 : Nat.testBit e i = false := by simpa [hi] using hz
      simp [he0]
    · simp [hi]
  unfold leafOK
  rw [List.any_eq_true]
  refine ⟨e, hmem, ?_⟩
  rw [heq]
  exact hmono

theorem go_sound (p : ℕ → Bool) (k : ℕ) :
    ∀ m, go k m = true → leafOK (m ||| bitsOf p k) = true := by
  induction k with
  | zero =>
    intro m h
    exact good_sound p 0 m h
  | succ k ih =>
    intro m h
    rw [go, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact good_sound p (k + 1) m h
    rw [bitsOf]
    cases hk : p k
    · simp only [Bool.false_eq_true, if_false, Nat.or_zero]
      exact ih m h.1
    · simp only [if_true]
      rw [Nat.or_comm (bitsOf p k), ← Nat.or_assoc]
      exact ih _ h.2

/-- The `i`-th edge. -/
def A (i : Fin 51) : Finset (Fin 17) :=
  Finset.univ.filter (fun x =>
    Nat.testBit (edgeMasks[i.val]'(by rw [edgeMasks_length]; exact i.isLt)) x.val = true)

theorem card_A : ∀ i : Fin 51, (A i).card = 5 := by decide +kernel

theorem not_propertyB : ¬ HasPropertyB (Finset.univ.image A) := by
  rintro ⟨f, hf⟩
  let p : ℕ → Bool := fun i => if h : i < 17 then decide (f ⟨i, h⟩ = 0) else false
  have hleaf : leafOK (bitsOf p 17) = true := by
    have h := go_sound p 17 0 go_ok
    rwa [Nat.zero_or] at h
  have hbit : ∀ x : Fin 17, Nat.testBit (bitsOf p 17) x.val = decide (f x = 0) := by
    intro x
    rw [testBit_bitsOf]
    simp [p, x.isLt]
  unfold leafOK at hleaf
  rw [List.any_eq_true] at hleaf
  obtain ⟨e, he, hmono⟩ := hleaf
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  have hi' : i < 51 := by rwa [edgeMasks_length] at hi
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hf (A ⟨i, hi'⟩) (Finset.mem_image_of_mem A (Finset.mem_univ _))
  have hmem : ∀ z ∈ A ⟨i, hi'⟩, Nat.testBit e z.val = true := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    rw [← hie]
    exact hz'
  have hex := hmem x hx
  have hey := hmem y hy
  apply hxy
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hmono
  rcases hmono with h | h
  · have key : ∀ z : Fin 17, Nat.testBit e z.val = true → f z = 0 := by
      intro z hz
      have := congrArg (fun n => Nat.testBit n z.val) h
      simp only [Nat.testBit_and, hz, Bool.and_true, hbit] at this
      exact of_decide_eq_true this
    rw [key x hex, key y hey]
  · have key : ∀ z : Fin 17, Nat.testBit e z.val = true → f z = 1 := by
      intro z hz
      have := congrArg (fun n => Nat.testBit n z.val) h
      simp only [Nat.testBit_and, hz, Bool.and_true, hbit, Nat.zero_testBit] at this
      have h0 : f z ≠ 0 := of_decide_eq_false this
      omega
    rw [key x hex, key y hey]

theorem m5_counterexample : 51 ∈ counterexampleSizes 5 :=
  ⟨17, A, card_A, not_propertyB⟩

theorem propertyBNumber_five_le_51 : propertyBNumber 5 ≤ 51 :=
  Nat.sInf_le m5_counterexample

end Erdos901M5

#print axioms Erdos901M5.propertyBNumber_five_le_51
