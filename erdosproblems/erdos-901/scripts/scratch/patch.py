exec(open('ah.py').read().split('for swap')[0])
M=[sum(1<<x for x in e) for e in build(False)]
tab=[[m for m in M if (m&-m)==(1<<k)] for k in range(17)]
assert sum(map(len,tab))==51
p='C:/Users/teran/erdos-swarm-901-lean/work/901/Erdos901_m5_le_51.lean'
s=open(p,encoding='utf-8').read()
a=s.index('/-- Check `leafOK` on every way')
b=s.index('/-- The bitmask of the set')
tl=',\n   '.join('['+', '.join(map(str,l))+']' for l in tab)
s=s[:a]+'''/-- The edges grouped by their smallest vertex `k = 0, ..., 16`. -/
def byMin : List (List ℕ) :=
  ['''+tl+''']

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

set_option profiler true in
set_option maxRecDepth 100000 in
/-- All `2 ^ 17` colourings have a monochromatic edge (kernel computation). -/
theorem go_ok : go 17 0 = true := by decide +kernel

'''+s[b:]
a=s.index('theorem go_sound')
b=s.index('/-- The `i`-th edge. -/')
s=s[:a]+'''theorem good_sound (p : ℕ → Bool) (k m : ℕ) (h : good k m = true) :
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

'''+s[b:]
open(p,'w',encoding='utf-8',newline='\n').write(s)
