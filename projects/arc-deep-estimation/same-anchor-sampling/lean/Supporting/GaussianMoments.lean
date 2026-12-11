import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory

namespace AnchorSampling

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

def centeredNormalExp (v t : ℝ) : ℝ := Real.exp (v*t^2/2)

theorem centeredNormalExp_deriv (v t : ℝ) :
    deriv (centeredNormalExp v) t = v*t*centeredNormalExp v t := by
  unfold centeredNormalExp
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

theorem centeredNormalExp_D1 (v : ℝ) :
    iteratedDeriv 1 (centeredNormalExp v) = fun t => (v*t)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  exact centeredNormalExp_deriv v t

theorem centeredNormalExp_D2 (v : ℝ) :
    iteratedDeriv 2 (centeredNormalExp v) = fun t => (v + v^2*t^2)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, centeredNormalExp_D1]
  rw [deriv_fun_mul (by fun_prop) (by unfold centeredNormalExp; fun_prop), centeredNormalExp_deriv]
  have h : deriv (fun t : ℝ => v*t) t = v := by
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_id'', deriv_const', differentiableAt_fun_id, DifferentiableAt.fun_pow, DifferentiableAt.fun_mul]
    <;> ring
  rw [h]
  ring

theorem centeredNormalExp_D3 (v : ℝ) :
    iteratedDeriv 3 (centeredNormalExp v) = fun t => (3*v^2*t+v^3*t^3)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, centeredNormalExp_D2]
  rw [deriv_fun_mul (by fun_prop) (by unfold centeredNormalExp; fun_prop), centeredNormalExp_deriv]
  have h : deriv (fun t : ℝ => v + v^2*t^2) t = 2*v^2*t := by
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_id'', deriv_const', differentiableAt_fun_id, DifferentiableAt.fun_pow, DifferentiableAt.fun_mul]
    <;> ring
  rw [h]
  ring

theorem centeredNormalExp_D4 (v : ℝ) :
    iteratedDeriv 4 (centeredNormalExp v) = fun t => (3*v^2+6*v^3*t^2+v^4*t^4)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, centeredNormalExp_D3]
  rw [deriv_fun_mul (by fun_prop) (by unfold centeredNormalExp; fun_prop), centeredNormalExp_deriv]
  have h : deriv (fun t : ℝ => 3*v^2*t+v^3*t^3) t = 3*v^2+3*v^3*t^2 := by
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_id'', deriv_const', differentiableAt_fun_id, DifferentiableAt.fun_pow, DifferentiableAt.fun_mul]
    <;> ring
  rw [h]
  ring

theorem centeredNormalExp_D5 (v : ℝ) :
    iteratedDeriv 5 (centeredNormalExp v) = fun t => (15*v^3*t+10*v^4*t^3+v^5*t^5)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, centeredNormalExp_D4]
  rw [deriv_fun_mul (by fun_prop) (by unfold centeredNormalExp; fun_prop), centeredNormalExp_deriv]
  have h : deriv (fun t : ℝ => 3*v^2+6*v^3*t^2+v^4*t^4) t = 12*v^3*t+4*v^4*t^3 := by
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_id'', deriv_const', differentiableAt_fun_id, DifferentiableAt.fun_pow, DifferentiableAt.fun_mul]
    <;> ring
  rw [h]
  ring

theorem centeredNormalExp_D6 (v : ℝ) :
    iteratedDeriv 6 (centeredNormalExp v) = fun t => (15*v^3+45*v^4*t^2+15*v^5*t^4+v^6*t^6)*centeredNormalExp v t := by
  funext t
  rw [iteratedDeriv_succ, centeredNormalExp_D5]
  rw [deriv_fun_mul (by fun_prop) (by unfold centeredNormalExp; fun_prop), centeredNormalExp_deriv]
  have h : deriv (fun t : ℝ => 15*v^3*t+10*v^4*t^3+v^5*t^5) t = 15*v^3+30*v^4*t^2+5*v^5*t^4 := by
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_pow, deriv_id'', deriv_const', differentiableAt_fun_id, DifferentiableAt.fun_pow, DifferentiableAt.fun_mul]
    <;> ring
  rw [h]
  ring

theorem gaussian_centered_moment_4 (v : NNReal) :
    (∫ x, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  change _ = (∫ x, x^4 ∂gaussianReal 0 v) at h
  rw [← h, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 4 (centeredNormalExp v) 0 = _
  rw [centeredNormalExp_D4]
  simp [centeredNormalExp]

#print axioms gaussian_centered_moment_4

theorem gaussian_centered_moment_6 (v : NNReal) :
    (∫ x, x^6 ∂gaussianReal 0 v) = 15*(v:ℝ)^3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 6
  change _ = (∫ x, x^6 ∂gaussianReal 0 v) at h
  rw [← h, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 6 (centeredNormalExp v) 0 = _
  rw [centeredNormalExp_D6]
  simp [centeredNormalExp]

#print axioms gaussian_centered_moment_6

theorem gaussian_centered_moment_2 (v : NNReal) :
    (∫ x, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 2
  change _ = (∫ x, x^2 ∂gaussianReal 0 v) at h
  rw [← h, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  change iteratedDeriv 2 (centeredNormalExp v) 0 = _
  rw [centeredNormalExp_D2]
  simp [centeredNormalExp]

theorem std_moment_integrable (k : ℕ)
    (h : (∫ x, x^k ∂gaussianReal 0 1) ≠ 0) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  by_contra hn
  exact h (integral_undef hn)

theorem std_relu_even_half (k : ℕ) (he : Even k) (hk : 0 < k)
    (hi : Integrable (fun x : ℝ => x^k) (gaussianReal 0 1)) :
    (∫ x, max x 0 ^ k ∂gaussianReal 0 1) =
      (∫ x, x^k ∂gaussianReal 0 1) / 2 := by
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hf : Measurable (fun x : ℝ => max x 0 ^ k) := by fun_prop
  have hsym : (∫ x, max (-x) 0 ^ k ∂gaussianReal 0 1) =
      (∫ x, max x 0 ^ k ∂gaussianReal 0 1) := by
    rw [← integral_map (by fun_prop : Measurable (fun x : ℝ => -x)).aemeasurable
      hf.aestronglyMeasurable, hm]
  have hi' : Integrable (fun x : ℝ => max x 0 ^ k) (gaussianReal 0 1) := by
    refine hi.mono hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
    rcases le_total 0 x with h | h
    · simp [max_eq_left h]
    · simp [max_eq_right h, zero_pow hk.ne']
  have hi'' : Integrable (fun x : ℝ => max (-x) 0 ^ k) (gaussianReal 0 1) := by
    refine hi.mono (by fun_prop) (Filter.Eventually.of_forall (fun x => ?_))
    rcases le_total x 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), he.neg_pow x]
    · simp [max_eq_right (neg_nonpos.mpr h), zero_pow hk.ne']
  have ha := integral_add hi' hi''
  have heq (x : ℝ) : max x 0^k + max (-x) 0^k = x^k := by
    rcases le_total 0 x with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow hk.ne']
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_pow hk.ne', he.neg_pow]
  simp_rw [heq, hsym] at ha
  linarith

theorem std_relu_energy_variance :
    (∫ x, (2 * max x 0 ^ 2 - 1)^2 ∂gaussianReal 0 1) = 5 := by
  have m₂ : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by simpa using gaussian_centered_moment_2 1
  have m₄ : (∫ x, x^4 ∂gaussianReal 0 1) = 3 := by simpa using gaussian_centered_moment_4 1
  have h₂ := std_relu_even_half 2 (by decide) (by decide) (std_moment_integrable 2 (by rw [m₂]; norm_num))
  have h₄ := std_relu_even_half 4 (by decide) (by decide) (std_moment_integrable 4 (by rw [m₄]; norm_num))
  rw [m₂] at h₂
  rw [m₄] at h₄
  have i₂ : Integrable (fun x : ℝ => max x 0^2) (gaussianReal 0 1) := by
    by_contra h; rw [integral_undef h] at h₂; norm_num at h₂
  have i₄ : Integrable (fun x : ℝ => max x 0^4) (gaussianReal 0 1) := by
    by_contra h; rw [integral_undef h] at h₄; norm_num at h₄
  have heq (x : ℝ) : (2*max x 0^2-1)^2 = (4*max x 0^4-4*max x 0^2)+1 := by ring
  simp_rw [heq]
  have ic : Integrable (fun _ : ℝ => (1:ℝ)) (gaussianReal 0 1) := integrable_const _
  have ha := integral_add ((i₄.const_mul 4).sub (i₂.const_mul 4)) ic
  have hb := integral_sub (i₄.const_mul 4) (i₂.const_mul 4)
  simp only [Pi.sub_apply] at ha
  rw [ha, hb, integral_const_mul, integral_const_mul, h₂, h₄]
  norm_num

#print axioms gaussian_centered_moment_2
#print axioms std_relu_even_half
#print axioms std_relu_energy_variance

end
end AnchorSampling
