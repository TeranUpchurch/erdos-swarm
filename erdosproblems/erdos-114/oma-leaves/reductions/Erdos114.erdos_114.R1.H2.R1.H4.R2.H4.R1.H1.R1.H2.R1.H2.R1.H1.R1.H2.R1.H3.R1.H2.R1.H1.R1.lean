import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 14 → F.coeff (14-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(14:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^14)) (R^14)))).toReal) ≤ 33/40 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 9 →
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
        ((14-k:ℕ):ℝ≥0∞) - (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤
      ENNReal.ofReal (33/40:ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 9 →
    let sample : Array ℚ := #[0, 0, 280951195824479/50000000000000, 53877913640793/25000000000000, 53997235410193/50000000000000, 12326614138003/20000000000000, 757123554941/2000000000000, 12131744222157/50000000000000, 15892144209013/100000000000000, 10450124619293/100000000000000]
    let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000, 251273763/250000000]
    ∀ G : ℂ[X], G.Monic → G.natDegree = 14-k → G.coeff (14-k-1) = 0 →
    ∀ ξ : Fin G.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = G.roots →
    ∀ R : ℝ, 0 ≤ R → (∀ j, ‖ξ j‖ ≤ R) → ∀ ψ : ℝ,
      ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) * ((ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))) ≤
      (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, ((14-k:ℕ):ℝ≥0∞) - (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) * G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) +
      ENNReal.ofReal (R * ((sample[k]?.getD 0:ℚ):ℝ))

def H3 : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), 2 ≤ m → (∑ j, ξ j)=0 → ∀ i,
    ENNReal.ofReal ((913/500:ℝ)*‖ξ i‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3
  dsimp only [OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1]
  intro F hF hd hc w u hu hl k hk hkn
  let sample : Array ℚ := #[0, 0, 280951195824479/50000000000000, 53877913640793/25000000000000, 53997235410193/50000000000000, 12326614138003/20000000000000, 757123554941/2000000000000, 12131744222157/50000000000000, 15892144209013/100000000000000, 10450124619293/100000000000000]
  let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000, 251273763/250000000]
  let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
  have hD := h1 F hF hd hc w u hu hl k hk hkn
  have hk' : k < F.natDegree := by omega
  have hdf : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk'.le).ne'
  have htop : (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk'.le, hF.coeff_natDegree, nsmul_eq_mul, mul_one]
  have hd' : G.natDegree = 14-k := by
    dsimp only [G]
    rw [natDegree_C_mul (inv_ne_zero hdf), ← hd]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
    rwa [htop]
  have hG : G.Monic := by
    change G.leadingCoeff = 1
    rw [←coeff_natDegree, hd', ←hd]
    simp only [G, coeff_C_mul, htop, inv_mul_cancel₀ hdf]
  have hcen : G.coeff (14-k-1) = 0 := by
    simp only [G, coeff_C_mul, coeff_iterate_derivative]
    rw [show 14-k-1+k = 14-1 by omega, hc, smul_zero, mul_zero]
  have hcard : G.roots.card = G.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let eFin : Fin G.natDegree ≃ Fin G.roots.toList.length := finCongr (by rw [Multiset.length_toList, hcard])
  let ξ : Fin G.natDegree → ℂ := fun j => G.roots.toList.get (eFin j)
  have hξ : (List.ofFn ξ : Multiset ℂ) = G.roots := by
    have hl' : List.ofFn ξ = G.roots.toList := by
      apply List.ext_getElem
      · simp [Multiset.length_toList, hcard]
      · intro idx h1 h2; simp [ξ, eFin]
    rw [hl', Multiset.coe_toList]
  have hsum0 : (∑ j, ξ j) = 0 := by
    have hpos : 0 < G.natDegree := by omega
    have hnc : G.nextCoeff = 0 := by rw [nextCoeff_of_natDegree_pos hpos, hd']; exact hcen
    rw [(IsAlgClosed.splits G).nextCoeff_eq_neg_sum_roots_of_monic hG, neg_eq_zero] at hnc
    have hs : G.roots.sum = ∑ j, ξ j := by rw [← hξ]; simp [List.sum_ofFn]
    exact hs.symm.trans hnc
  have hne : (Finset.univ : Finset (Fin G.natDegree)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hne
  have hsam : 0 ≤ ((sample[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [sample]
  have hgain : 0 < ((gain[k]?.getD 0:ℚ):ℝ) := by interval_cases k <;> norm_num [gain]
  have hsc := h2 k hk hkn G hG hd' hcen ξ hξ ‖ξ i‖ (norm_nonneg _) (fun j => hi_max j (Finset.mem_univ _)) u.arg
  let E0 := (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))
  have hEbd : ENNReal.ofReal ((gain[k]?.getD 0:ℚ):ℝ) * E0 ≤ ENNReal.ofReal ((33/40:ℝ) + ‖ξ i‖*((sample[k]?.getD 0:ℚ):ℝ)) := by
    refine hsc.trans ((add_le_add hD le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 33/40) (mul_nonneg (norm_nonneg _) hsam)]
  have hEfin : E0 ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hgain))] at hEbd
    exact not_le_of_gt ENNReal.ofReal_lt_top hEbd
  have hEreal : ((gain[k]?.getD 0:ℚ):ℝ) * E0.toReal ≤ (33/40:ℝ) + ((sample[k]?.getD 0:ℚ):ℝ)*‖ξ i‖ := by
    rw [← ENNReal.ofReal_toReal hEfin, ← ENNReal.ofReal_mul hgain.le] at hEbd
    have h := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by norm_num : (0:ℝ) ≤ 33/40) (mul_nonneg (norm_nonneg _) hsam))).mp hEbd
    linarith
  refine ⟨ξ, hξ, i, ?_⟩
  by_cases hz : E0.toReal = 0
  · let A := min ((33/40:ℝ)/((913/500:ℝ)*((gain[k]?.getD 0:ℚ):ℝ))) 1
    have hApos : 0 < A := by dsimp only [A]; exact lt_min (div_pos (by norm_num) (mul_pos (by norm_num) hgain)) one_pos
    have hE0 : E0 ≤ ENNReal.ofReal ((913/500:ℝ)*A) := by
      rw [← ENNReal.ofReal_toReal hEfin, hz, ENNReal.ofReal_zero]; exact zero_le
    have hrad : ‖ξ i‖ ≤ A := by
      have h := (h3 G.natDegree ξ (by rw [hd']; omega) hsum0 i).trans hE0
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp h
      linarith
    refine ⟨A, hApos, hrad, fun j => hi_max j (Finset.mem_univ _), hE0, ?_⟩
    have hAle : A ≤ (33/40:ℝ)/((913/500:ℝ)*((gain[k]?.getD 0:ℚ):ℝ)) := min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left hAle (mul_pos (by norm_num : (0:ℝ) < 913/500) hgain).le
    rw [mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ) < 913/500) hgain).ne'] at hm
    nlinarith [norm_nonneg (ξ i), hsam]
  · let A := E0.toReal / (913/500:ℝ)
    have hEpos : 0 < E0.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    have hApos : 0 < A := div_pos hEpos (by norm_num)
    have hEA : (913/500:ℝ)*A = E0.toReal := mul_div_cancel₀ _ (by norm_num)
    have hE0 : E0 ≤ ENNReal.ofReal ((913/500:ℝ)*A) := by rw [hEA, ENNReal.ofReal_toReal hEfin]
    have hrad : ‖ξ i‖ ≤ A := by
      have h := (h3 G.natDegree ξ (by rw [hd']; omega) hsum0 i).trans hE0
      have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp h
      linarith
    refine ⟨A, hApos, hrad, fun j => hi_max j (Finset.mem_univ _), hE0, ?_⟩
    rw [mul_comm (913/500:ℝ), mul_assoc, hEA]; exact hEreal

end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
