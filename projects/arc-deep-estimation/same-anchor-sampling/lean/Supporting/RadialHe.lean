import Supporting.RadialUnit

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

def scaleWeights {n : ℕ} (c : ℝ) (w : Weights n) : Weights n :=
  fun i j => c*w i j

theorem std_matrix_push_he {n : ℕ} :
    MeasurePreserving (scaleWeights (Real.sqrt (2/(n:ℝ)))) (StdMatrix n) (heLaw n) := by
  let c := Real.sqrt (2/(n:ℝ))
  let rowScale (w : Fin n → ℝ) : Fin n → ℝ := fun j => c*w j
  have hrow : Measurable rowScale := by unfold rowScale; fun_prop
  have h : (StdRow n).map rowScale = Measure.pi (fun _ : Fin n => gaussianReal 0 (2/(n:ℝ)).toNNReal) := by
    change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun (w : Fin n → ℝ) j => c*w j) = _
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (c*·)).aemeasurable)]
    have hc : c^2=2/(n:ℝ) := Real.sq_sqrt (by positivity)
    simp [gaussianReal_map_const_mul, hc, Real.toNNReal_of_nonneg (by positivity : 0 ≤ 2/(n:ℝ))]
  refine ⟨by unfold scaleWeights; fun_prop, ?_⟩
  change (Measure.pi (fun _ : Fin n => StdRow n)).map (fun w i => rowScale (w i)) = _
  rw [Measure.pi_map_pi (fun _ => hrow.aemeasurable), h]
  rfl

theorem std_length_matches_he {n : ℕ} (u : Vec n) (w : Weights n) :
    ‖fresh (scaleWeights (Real.sqrt (2/(n:ℝ))) w) u‖ = stdLength u w := by
  let c := Real.sqrt (2/(n:ℝ))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2=2/(n:ℝ) := Real.sq_sqrt (by positivity)
  have hh (i : Fin n) : (∑ j, scaleWeights c w i j * u j) = c * rowDot u (w i) := by
    unfold scaleWeights rowDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsq : ‖fresh (scaleWeights c w) u‖^2 = blockQ Finset.univ u w := by
    rw [fresh_sq]
    have hmax (i : Fin n) : max (∑ j, scaleWeights c w i j * u j) 0 =
        c * max (rowDot u (w i)) 0 := by
      rw [hh, mul_max_of_nonneg _ _ hc, mul_zero]
    simp_rw [hmax]
    simp_rw [mul_pow, hc2, ← Finset.mul_sum]
    unfold blockQ reluEnergy
    rw [← Finset.mul_sum]
    ring
  unfold stdLength
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem he_radial_unit_bound {n : ℕ} (hn : 2 ≤ n) (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ w, (‖fresh w u‖-‖fresh w v‖)^2 ∂heLaw n) ≤ 1360*(1-⟪u,v⟫)/(n:ℝ) := by
  have hP := std_matrix_push_he (n := n)
  have hm : Measurable (fun w => (‖fresh w u‖-‖fresh w v‖)^2) := by unfold fresh; fun_prop
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [std_length_matches_he]
  exact standardized_radial_bound hn u v hu hv

theorem he_fresh_radial_upper {n : ℕ} (hn : 2 ≤ n) (u v : Vec n) :
    (∫ w, radialDist (fresh w u) (fresh w v) ∂heLaw n) - radialDist u v ≤
      (1360/(n:ℝ))*gap u v := by
  rw [he_fresh_radial_multiplier (by omega : 0 < n) u v]
  by_cases hu : u=0
  · simp [hu,gap_zero_l]
  by_cases hv : v=0
  · simp [hv,gap_zero_r]
  let x := normedInput u
  let y := normedInput v
  have hx := normedInput_unit u hu
  have hy := normedInput_unit v hv
  have h := he_radial_unit_bound hn x y hx hy
  have hgap : gap u v = (‖u‖*‖v‖)*(1-⟪x,y⟫) := by
    calc
      _ = gap (‖u‖ • x) (‖v‖ • y) := by
        rw [show ‖u‖ • x = u from norm_smul_normedInput u,
            show ‖v‖ • y = v from norm_smul_normedInput v]
      _ = _ := by
        rw [gap_smul _ _ _ _ (norm_nonneg _) (norm_nonneg _)]
        simp [gap,x,y,hx,hy]
  rw [hgap]
  calc
    _ ≤ (‖u‖*‖v‖)*(1360*(1-⟪x,y⟫)/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

#print axioms he_fresh_radial_upper
#print axioms std_matrix_push_he
#print axioms he_radial_unit_bound

end
end AnchorSampling
