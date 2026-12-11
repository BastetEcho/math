import Supporting.ThirdMoment
import Supporting.RadialBenchmark

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def rawInputLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def inputEnergy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

theorem gaussian_square_memLp_three : MemLp (fun x : ℝ => x^2) 3 (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 6).norm_rpow_div 2
  change MemLp (fun x : ℝ => ‖x‖ ^ (2 : ENNReal).toReal) ((6 : ENNReal) / 2) (gaussianReal 0 1) at h
  have he : (6 : ENNReal) / 2 = 3 := by
    rw [show (6 : ENNReal) = 3 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  rw [he] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem centered_square_moments :
    let G := gaussianReal 0 1
    (∫ x, x^2 - 1 ∂G) = 0 ∧ (∫ x, (x^2 - 1)^2 ∂G) = 2 ∧
    (∫ x, (x^2 - 1)^3 ∂G) = 8 := by
  let G := gaussianReal 0 1
  have h2 := std_moment_integrable 2 (by rw [gaussian_centered_moment_2]; norm_num)
  have h4 := std_moment_integrable 4 (by rw [gaussian_centered_moment_4]; norm_num)
  have h6 := std_moment_integrable 6 (by rw [gaussian_centered_moment_6]; norm_num)
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) G := integrable_const 1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub h2 h1, gaussian_centered_moment_2]
    norm_num
  · simp_rw [show ∀ x : ℝ, (x^2-1)^2 = x^4 - 2*x^2 + 1 from fun _ => by ring]
    have h := integral_add (h4.sub (h2.const_mul 2)) h1
    simp only [Pi.add_apply, Pi.sub_apply] at h
    rw [h, integral_sub h4 (h2.const_mul 2), integral_const_mul,
      gaussian_centered_moment_4, gaussian_centered_moment_2]
    norm_num [G]
  · simp_rw [show ∀ x : ℝ, (x^2-1)^3 = x^6 - 3*x^4 + 3*x^2 - 1 from fun _ => by ring]
    have h := integral_sub ((h6.sub (h4.const_mul 3)).add (h2.const_mul 3)) h1
    have h' := integral_add (h6.sub (h4.const_mul 3)) (h2.const_mul 3)
    simp only [Pi.add_apply, Pi.sub_apply] at h h'
    rw [h, h', integral_sub h6 (h4.const_mul 3), integral_const_mul, integral_const_mul,
      gaussian_centered_moment_6, gaussian_centered_moment_4, gaussian_centered_moment_2]
    norm_num [G]

theorem inputEnergy_memLp_three (n : ℕ) :
    MemLp (inputEnergy (n := n)) 3 (rawInputLaw n) := by
  unfold inputEnergy
  exact memLp_finsetSum _ fun i _ =>
    gaussian_square_memLp_three.comp_measurePreserving (measurePreserving_eval _ i)

theorem inputEnergy_centered_moments (n : ℕ) :
    let P := rawInputLaw n
    (∫ x, inputEnergy x - n ∂P) = 0 ∧
    (∫ x, (inputEnergy x - n)^2 ∂P) = 2 * (n : ℝ) ∧
    (∫ x, (inputEnergy x - n)^3 ∂P) = 8 * (n : ℝ) := by
  let G := gaussianReal 0 1
  let P := rawInputLaw n
  let g (x : ℝ) := x^2 - 1
  have hg : MemLp g 3 G := gaussian_square_memLp_three.sub (memLp_const 1)
  obtain ⟨hm,hs,hc⟩ := centered_square_moments
  have he (x : Fin n → ℝ) : inputEnergy x - n = ∑ i, g (x i) := by
    simp [g, inputEnergy, Finset.sum_sub_distrib]
  change (∫ x, inputEnergy x - n ∂P) = 0 ∧
    (∫ x, (inputEnergy x - n)^2 ∂P) = 2 * (n : ℝ) ∧
    (∫ x, (inputEnergy x - n)^3 ∂P) = 8 * (n : ℝ)
  simp_rw [he]
  refine ⟨?_, ?_, ?_⟩
  · exact (product_block_sum_mean G Finset.univ g (hg.integrable (by norm_num))).trans
      (by change _ * (∫ x, x^2-1 ∂G) = _; rw [hm, mul_zero])
  · have h := product_block_centered_second (ι := Fin n) G Finset.univ g
      (hg.mono_exponent (by norm_num)) hm 1
    simpa [G, g, P, rawInputLaw, show (∫ x, (x^2-1)^2 ∂G) = 2 from hs, mul_comm] using h
  · let X (i : Fin n) (x : Fin n → ℝ) := g (x i)
    have hgm : Measurable g := by dsimp [g]; fun_prop
    have hp (i : Fin n) : MeasurePreserving (Function.eval i) P G :=
      measurePreserving_eval _ i
    have hm' (i : Fin n) : (∫ x, X i x ∂P) = 0 := by
      change (∫ x, g (x i) ∂P) = _
      rw [← integral_map (hp i).measurable.aemeasurable hgm.aestronglyMeasurable, (hp i).map_eq]
      exact hm
    have hc' (i : Fin n) : (∫ x, (X i x)^3 ∂P) = 8 := by
      change (∫ x, (fun x => (g x)^3) (x i) ∂P) = _
      have e := integral_map (μ := P) (f := fun x => (g x)^3) (hp i).measurable.aemeasurable
        (hgm.pow_const 3).aestronglyMeasurable
      rw [← e, (hp i).map_eq]
      exact hc
    change (∫ x, (∑ i, X i x)^3 ∂P) = _
    haveI : IsProbabilityMeasure P := by unfold P rawInputLaw; infer_instance
    rw [independent_centered_cube_sum X
      (fun i => hgm.comp (measurable_pi_apply i))
      (fun i => hg.comp_measurePreserving (hp i)) hm'
      (iIndepFun_pi (X := fun _ => g) (fun _ => hgm.aemeasurable)) Finset.univ]
    simp [hc', mul_comm]

#print axioms inputEnergy_centered_moments
end
end AnchorSampling
