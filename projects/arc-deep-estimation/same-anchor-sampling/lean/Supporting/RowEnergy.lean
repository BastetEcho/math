import Supporting.RadialDrift
import Supporting.PairedMoments

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

def reluEnergy (x : ℝ) : ℝ := 2 * max x 0 ^ 2

theorem std_relu_energy_mean :
    (∫ x, reluEnergy x ∂gaussianReal 0 1) = 1 := by
  unfold reluEnergy
  have m₂ : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by simpa using gaussian_centered_moment_2 1
  have h₂ := std_relu_even_half 2 (by decide) (by decide) (std_moment_integrable 2 (by rw [m₂]; norm_num))
  rw [integral_const_mul, h₂, m₂]
  norm_num

theorem std_relu_energy_memLp : MemLp reluEnergy 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by unfold reluEnergy; fun_prop)).2
  have i₄ : Integrable (fun x : ℝ => max x 0^4) (gaussianReal 0 1) := by
    apply Integrable.of_integral_ne_zero
    have m₄ : (∫ x, x^4 ∂gaussianReal 0 1) = 3 := by simpa using gaussian_centered_moment_4 1
    rw [std_relu_even_half 4 (by decide) (by decide) (std_moment_integrable 4 (by rw [m₄]; norm_num)), m₄]
    norm_num
  convert i₄.const_mul 4 using 1
  funext x
  unfold reluEnergy
  ring

theorem row_energy_mean {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    (∫ w, reluEnergy (rowDot u w) ∂StdRow n) = 1 := by
  have hp := std_row_dot u hu
  rw [← integral_map hp.measurable.aemeasurable
      (by unfold reluEnergy; fun_prop : AEStronglyMeasurable reluEnergy ((StdRow n).map _)),
      hp.map_eq, std_relu_energy_mean]

theorem row_energy_memLp {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    MemLp (fun w => reluEnergy (rowDot u w)) 2 (StdRow n) :=
  std_relu_energy_memLp.comp_measurePreserving (std_row_dot u hu)

theorem row_energy_centered_sq {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    (∫ w, (reluEnergy (rowDot u w) - 1)^2 ∂StdRow n) = 5 := by
  have hp := std_row_dot u hu
  have hm : Measurable (fun x : ℝ => (reluEnergy x - 1)^2) := by unfold reluEnergy; fun_prop
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
  exact std_relu_energy_variance

theorem abs_add_fourth_bound (u v : ℝ) : (|u|+|v|)^4 ≤ 8*(u^4+v^4) := by
  have h : (|u|+|v|)^2 ≤ 2*(u^2+v^2) := by
    rw [add_sq, sq_abs, sq_abs]
    have hh := sq_nonneg (|u|-|v|)
    rw [sub_sq, sq_abs, sq_abs] at hh
    linarith
  have h' := pow_le_pow_left₀ (sq_nonneg (|u|+|v|)) h 2
  nlinarith only [h', sq_nonneg (u^2-v^2)]

theorem relu_energy_fourth_majorant (u v δ : ℝ) (hδ : 0 < δ) :
    (reluEnergy u - reluEnergy v)^2 ≤ (4/δ)*(u-v)^4+8*δ*(u^4+v^4) := by
  have h := relu_energy_diff u v
  have hb := abs_add_fourth_bound u v
  have hc : 4*((u-v)^2*(|u|+|v|)^2) ≤ (4/δ)*(u-v)^4+δ*(|u|+|v|)^4 := by
    apply (le_of_mul_le_mul_right ?_ hδ)
    have h1 : (4/δ*(u-v)^4+δ*(|u|+|v|)^4)*δ =
        4*(u-v)^4+δ^2*(|u|+|v|)^4 := by field_simp
    rw [h1]
    nlinarith only [sq_nonneg (2*(u-v)^2-δ*(|u|+|v|)^2)]
  have hu : (reluEnergy u-reluEnergy v)^2 =
      4*(max u 0^2 - max v 0^2)^2 := by unfold reluEnergy; ring
  rw [hu]
  have hm := mul_le_mul_of_nonneg_left hb hδ.le
  linarith

theorem std_unit_row_fourth {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    (∫ w, (rowDot u w)^4 ∂StdRow n) = 3 := by
  have hp := std_row_dot u hu
  rw [← integral_map hp.measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^4) ((StdRow n).map _)), hp.map_eq]
  simpa using gaussian_centered_moment_4 1

theorem row_energy_diff_sq {n : ℕ} (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ w, (reluEnergy (rowDot u w)-reluEnergy (rowDot v w))^2 ∂StdRow n) ≤
      96*(1-⟪u,v⟫) := by
  let δ := 1-⟪u,v⟫
  have hδ : 0 ≤ δ := by
    have hh : ⟪u,v⟫ ≤ 1 := by simpa [hu,hv] using real_inner_le_norm u v
    dsimp [δ]; linarith
  by_cases hz : δ = 0
  · have huv : u = v := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hs : ‖u-v‖^2 = 0 := by
        rw [norm_sub_sq_real, hu, hv]
        dsimp [δ] at hz
        linarith
      nlinarith only [hs, norm_nonneg (u-v)]
    subst v
    simp [hu]
  have hp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
  have iu : Integrable (fun w => (rowDot u w)^4) (StdRow n) :=
    .of_integral_ne_zero (by rw [std_unit_row_fourth u hu]; norm_num)
  have iv : Integrable (fun w => (rowDot v w)^4) (StdRow n) :=
    .of_integral_ne_zero (by rw [std_unit_row_fourth v hv]; norm_num)
  have id : Integrable (fun w => (rowDot u w-rowDot v w)^4) (StdRow n) := by
    apply Integrable.of_integral_ne_zero
    rw [std_row_diff_fourth u v hu hv]
    change 12*δ^2 ≠ 0
    positivity
  have ix := ((row_energy_memLp u hu).sub (row_energy_memLp v hv)).integrable_sq
  have ia := id.const_mul (4/δ)
  have ib := (iu.add iv).const_mul (8*δ)
  have h := integral_mono ix (ia.add ib)
    (fun w => by simpa only [Pi.add_apply, Pi.sub_apply] using relu_energy_fourth_majorant (rowDot u w) (rowDot v w) δ hp)
  have hab := integral_add ia ib
  simp only [Pi.add_apply, Pi.sub_apply] at h hab
  rw [hab, integral_const_mul, integral_const_mul, integral_add iu iv,
    std_unit_row_fourth u hu, std_unit_row_fourth v hv, std_row_diff_fourth u v hu hv] at h
  change _ ≤ 96*δ
  apply h.trans_eq
  change (4/δ)*(12*δ^2)+8*δ*(3+3) = _
  field_simp
  ring

#print axioms row_energy_mean
#print axioms row_energy_centered_sq
#print axioms row_energy_diff_sq

end
end AnchorSampling
