import Supporting.TrajectoryDrift
import Supporting.GaussianMoments

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
noncomputable section

def readoutLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)

def readout {n : ℕ} (w : Fin n → ℝ) (u : Vec n) : ℝ := ∑ i, w i * u i

theorem readout_sq_mean {n : ℕ} (hn : 0 < n) (u : Vec n) :
    (∫ w, (readout w u)^2 ∂readoutLaw n) = 2 / (n : ℝ) * ‖u‖^2 := by
  by_cases hu : u = 0
  · simp [hu, readout]
  let c := ‖u‖
  have hc : 0 < c := norm_pos_iff.mpr hu
  let a := c⁻¹ • u
  have ha : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le)]
    exact inv_mul_cancel₀ hc.ne'
  have hua : c • a = u := by
    dsimp [a]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h (w : Fin n → ℝ) : readout w u = c * readout w a := by
    rw [← hua]
    unfold readout
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [PiLp.smul_apply, mul_left_comm]
  have hh : (Real.sqrt (2 / (n : ℝ)))^2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have mp := gaussian_dot_unit a ha (Real.sqrt (2 / (n : ℝ)))
  rw [hh] at mp
  simp_rw [h, mul_pow]
  rw [integral_const_mul]
  change c^2 * (∫ w, (fun t : ℝ => t^2) (∑ j, w j * a j) ∂readoutLaw n) = _
  have hmap := integral_map (μ := readoutLaw n) (f := fun t : ℝ => t^2) mp.measurable.aemeasurable (by fun_prop)
  change _ = (∫ w, (fun t : ℝ => t^2) (∑ j, w j * a j) ∂readoutLaw n) at hmap
  rw [← hmap]
  change c^2 * (∫ t, t^2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal).map _) = _
  rw [mp.map_eq]
  rw [gaussian_centered_moment_2]
  rw [Real.toNNReal_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ))]
  exact mul_comm _ _

theorem readout_sub {n : ℕ} (w : Fin n → ℝ) (u v : Vec n) :
    readout w u - readout w v = readout w (u-v) := by
  unfold readout
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [PiLp.sub_apply, mul_sub]

theorem readout_dist_sq_mean {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    (∫ w, (readout w u - readout w v)^2 ∂readoutLaw n) =
      2 / (n : ℝ) * ‖u-v‖^2 := by
  simp_rw [readout_sub]
  exact readout_sq_mean hn _


theorem readout_sq_integrable {n : ℕ} (hn : 0 < n) (u : Vec n) :
    Integrable (fun w => (readout w u)^2) (readoutLaw n) := by
  by_cases hu : u = 0
  · simp [hu, readout]
  by_contra h
  have hh := readout_sq_mean hn u
  rw [integral_undef h] at hh
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (mul_pos (div_pos (by norm_num) hnp) (pow_pos (norm_pos_iff.mpr hu) _)).ne' hh.symm

set_option maxHeartbeats 1600000 in
theorem readout_sq_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n : ℕ} (hn : 0 < n) (u : Ω → Vec n) (hu : Measurable u)
    (hi : Integrable (fun s => ‖u s‖^2) μ) :
    (∫ z : Ω × (Fin n → ℝ), (readout z.2 (u z.1))^2 ∂μ.prod (readoutLaw n)) =
      2 / (n : ℝ) * ∫ s, ‖u s‖^2 ∂μ := by
  let f (z : Ω × (Fin n → ℝ)) := (readout z.2 (u z.1))^2
  have hfm : Measurable f := by dsimp [f,readout]; fun_prop
  haveI : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  have hfi : Integrable f (μ.prod (readoutLaw n)) := by
    apply (integrable_prod_iff hfm.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · apply ae_of_all
      intro s
      change Integrable (fun w => (readout w (u s))^2) (readoutLaw n)
      exact readout_sq_integrable hn (u s)
    · simp_rw [show ∀ (s : Ω) (w : Fin n → ℝ), ‖f (s,w)‖ = (readout w (u s))^2 from
        fun _ _ => Real.norm_of_nonneg (sq_nonneg _), readout_sq_mean hn]
      exact hi.const_mul _
  change (∫ z, f z ∂μ.prod (readoutLaw n)) = _
  rw [integral_prod _ hfi]
  simp only [f]
  simp_rw [readout_sq_mean hn]
  rw [integral_const_mul]

#print axioms readout_dist_sq_mean
#print axioms readout_sq_prod
end
end AnchorSampling
