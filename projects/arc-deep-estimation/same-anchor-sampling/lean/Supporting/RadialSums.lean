import Supporting.RowEnergy
import Supporting.RadialBlock

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

noncomputable section

theorem product_block_sum_mean {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (A : Finset ι)
    (g : E → ℝ) (hg : Integrable g μ) :
    (∫ w : ι → E, ∑ i ∈ A, g (w i) ∂(Measure.pi (fun _ => μ))) =
      (A.card : ℝ) * (∫ x, g x ∂μ) := by
  rw [integral_finsetSum]
  · have hh (i : ι) : (∫ w : ι → E, g (w i) ∂(Measure.pi (fun _ => μ))) = ∫ x, g x ∂μ := by
      have hp := measurePreserving_eval (fun _ : ι => μ) i
      have ha : AEStronglyMeasurable g ((Measure.pi (fun _ : ι => μ)).map (Function.eval i)) :=
        hp.map_eq.symm ▸ hg.aestronglyMeasurable
      rw [← integral_map hp.measurable.aemeasurable ha, hp.map_eq]
    simp_rw [hh]
    simp
  · intro i _
    exact (measurePreserving_eval (fun _ : ι => μ) i).integrable_comp_of_integrable hg

theorem product_block_centered_second {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (A : Finset ι)
    (g : E → ℝ) (hg : MemLp g 2 μ) (hm : ∫ x, g x ∂μ = 0) (c : ℝ) :
    (∫ w : ι → E, (c*∑ i ∈ A, g (w i))^2 ∂(Measure.pi (fun _ => μ))) =
      c^2 * (A.card : ℝ) * (∫ x, (g x)^2 ∂μ) := by
  let P := Measure.pi (fun _ : ι => μ)
  let X (i : ι) (w : ι → E) := g (w i)
  have hX (i : ι) : MemLp (X i) 2 P := hg.comp_measurePreserving (measurePreserving_eval _ i)
  have hid : iIndepFun X P :=
    iIndepFun_pi (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hsum : MemLp (∑ i ∈ A, X i) 2 P := by
    rw [show (∑ i ∈ A, X i) = (fun w => ∑ i ∈ A, X i w) by funext w; simp [Finset.sum_apply]]
    exact memLp_finsetSum A (fun i _ => hX i)
  have hZ : AEMeasurable (fun w => c * (∑ i ∈ A, X i) w) P :=
    aemeasurable_const.mul hsum.aemeasurable
  have hmZ : (∫ w, c * (∑ i ∈ A, X i) w ∂P) = 0 := by
    rw [integral_const_mul]
    simp only [Finset.sum_apply, X]
    rw [product_block_sum_mean μ A g (hg.integrable (by norm_num)), hm]
    simp
  have hZeq (w : ι → E) : (∑ i ∈ A, X i) w = ∑ i ∈ A, g (w i) := by
    simp [Finset.sum_apply, X]
  simp_rw [← hZeq]
  change (∫ w, (c*(∑ i ∈ A, X i) w)^2 ∂P) = _
  have hvar := variance_eq_integral hZ
  rw [hmZ] at hvar
  simp only [sub_zero] at hvar
  rw [← hvar, variance_const_mul, IndepFun.variance_sum (fun i _ => hX i)
    (fun i _ j _ hij => hid.indepFun hij)]
  have hv (i : ι) : variance (X i) P = ∫ x, (g x)^2 ∂μ := by
    have hp := measurePreserving_eval (fun _ : ι => μ) i
    change variance (g ∘ Function.eval i) P = _
    rw [← variance_map, hp.map_eq, variance_eq_integral hg.aemeasurable, hm]
    · simp
    · rw [hp.map_eq]; exact hg.aemeasurable
    · exact hp.measurable.aemeasurable
  simp_rw [hv]
  simp
  ring

#print axioms product_block_sum_mean
#print axioms product_block_centered_second

end
end AnchorSampling
