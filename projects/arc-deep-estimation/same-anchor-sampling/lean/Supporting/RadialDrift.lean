import Supporting.TrajectoryDrift

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
noncomputable section

def radialDist {n : ℕ} (u v : Vec n) : ℝ := (‖u‖ - ‖v‖)^2

theorem he_fresh_radial_integrable {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    Integrable (fun W => radialDist (fresh W u) (fresh W v)) (heLaw n) := by
  have h := (he_fresh_norm_sq_integrable hn u).add (he_fresh_norm_sq_integrable hn v)
  apply h.mono' (by unfold radialDist fresh; fun_prop)
  filter_upwards with W
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (‖fresh W u‖ - ‖fresh W v‖)^2 ≤ ‖fresh W u‖^2 + ‖fresh W v‖^2
  nlinarith [mul_nonneg (norm_nonneg (fresh W u)) (norm_nonneg (fresh W v))]

theorem he_fresh_radial_exact {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    (∫ W, radialDist (fresh W u) (fresh W v) ∂heLaw n) - radialDist u v =
    2 * (‖u‖ * ‖v‖ - ∫ W, ‖fresh W u‖ * ‖fresh W v‖ ∂heLaw n) := by
  have hU := he_fresh_norm_sq_integrable hn u
  have hV := he_fresh_norm_sq_integrable hn v
  have hP := he_fresh_norm_product_integrable hn u v
  have hAdd : Integrable (fun W => ‖fresh W u‖^2 + ‖fresh W v‖^2) (heLaw n) := hU.add hV
  have he : (fun W => radialDist (fresh W u) (fresh W v)) =
      fun W => (‖fresh W u‖^2 + ‖fresh W v‖^2) - 2 * (‖fresh W u‖ * ‖fresh W v‖) := by
    funext W
    unfold radialDist
    ring
  rw [he, integral_sub hAdd (hP.const_mul _), integral_add hU hV, integral_const_mul,
    he_fresh_norm_mean hn u, he_fresh_norm_mean hn v]
  unfold radialDist
  ring

def normedInput {n : ℕ} (u : Vec n) : Vec n := ‖u‖⁻¹ • u

theorem normedInput_unit {n : ℕ} (u : Vec n) (h : u ≠ 0) : ‖normedInput u‖ = 1 := by
  unfold normedInput
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

theorem norm_smul_normedInput {n : ℕ} (u : Vec n) : ‖u‖ • normedInput u = u := by
  by_cases hu : u = 0
  · simp [hu]
  · unfold normedInput
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

/-- The radial increment is exactly the input norm product times the
expected squared distance between the two unit-input norm multipliers. -/
theorem he_fresh_radial_multiplier {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    (∫ W, radialDist (fresh W u) (fresh W v) ∂heLaw n) - radialDist u v =
    (‖u‖ * ‖v‖) * (∫ W, radialDist (fresh W (normedInput u)) (fresh W (normedInput v))
      ∂heLaw n) := by
  rw [he_fresh_radial_exact hn u v]
  by_cases hu : u = 0
  · simp [hu, fresh_zero]
  by_cases hv : v = 0
  · simp [hv, fresh_zero]
  let x := normedInput u
  let y := normedInput v
  have hx : ‖x‖ = 1 := normedInput_unit _ hu
  have hy : ‖y‖ = 1 := normedInput_unit _ hv
  have H := he_fresh_radial_exact hn x y
  rw [show radialDist x y = 0 by simp [radialDist, hx, hy], sub_zero, hx, hy, one_mul] at H
  have hf (W : Weights n) (z : Vec n) :
      ‖fresh W z‖ = ‖z‖ * ‖fresh W (normedInput z)‖ := by
    calc
      _ = ‖fresh W (‖z‖ • normedInput z)‖ := by rw [norm_smul_normedInput]
      _ = _ := by rw [fresh_smul _ _ _ (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
  have hp (W : Weights n) : ‖fresh W u‖ * ‖fresh W v‖ =
     (‖u‖ * ‖v‖) * (‖fresh W x‖ * ‖fresh W y‖) := by
    rw [hf W u, hf W v]
    dsimp [x, y]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  change _ = (‖u‖ * ‖v‖) * (∫ W, radialDist (fresh W x) (fresh W y) ∂heLaw n)
  rw [H]
  ring

theorem he_fresh_radial_monotone {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    radialDist u v ≤ ∫ W, radialDist (fresh W u) (fresh W v) ∂heLaw n := by
  apply sub_nonneg.mp
  rw [he_fresh_radial_multiplier hn u v]
  exact mul_nonneg (by positivity) (integral_nonneg fun W => sq_nonneg _)

/-- Where the sum of lengths is bounded away from zero, bound the squared
radial discrepancy by the squared discrepancy of energies. -/
theorem sq_radial_ratio (r s h : ℝ) (hh : 0 ≤ h) (hs : h ≤ r+s) :
    h^2 * (r-s)^2 ≤ (r^2-s^2)^2 := by
  have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hs 2) (sq_nonneg (r-s))
  calc
    _ ≤ (r+s)^2 * (r-s)^2 := H
    _ = _ := by ring

theorem relu_lipschitz (u v : ℝ) : |max u 0 - max v 0| ≤ |u-v| := by
  by_cases hU : 0 ≤ u <;> by_cases hV : 0 ≤ v
  · simp [max_eq_left hU, max_eq_left hV]
  · rw [max_eq_left hU, max_eq_right (le_of_not_ge hV), sub_zero,
      abs_of_nonneg hU, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right (le_of_not_ge hU), max_eq_left hV,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_right (le_of_not_ge hU), max_eq_right (le_of_not_ge hV)]

theorem relu_energy_diff (u v : ℝ) :
    (max u 0 ^ 2 - max v 0 ^ 2)^2 ≤ (u-v)^2 * (|u|+|v|)^2 := by
  have hD := relu_lipschitz u v
  have hS : max u 0 + max v 0 ≤ |u| + |v| :=
    add_le_add (max_le (le_abs_self _) (abs_nonneg _)) (max_le (le_abs_self _) (abs_nonneg _))
  have hu : 0 ≤ max u 0 + max v 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD 2)
    (pow_le_pow_left₀ hu hS 2) (sq_nonneg _) (sq_nonneg _)
  rw [sq_abs, sq_abs] at hh
  calc
    _ = (max u 0 - max v 0)^2 * (max u 0 + max v 0)^2 := by ring
    _ ≤ _ := hh

/-- Young's inequality with a chosen scale bounds the exceptional contribution
by the second moment and event probability, without a square-root lemma. -/
theorem radial_bad_young (x scale : ℝ) (hs : 0 < scale) :
    x ≤ (scale*x^2 + scale⁻¹) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  have hh := mul_nonneg (sq_nonneg (scale * x - 1)) (inv_nonneg.mpr hs.le)
  have h1 : (scale * x - 1)^2 * scale⁻¹ =
      scale * x^2 - 2*x + scale⁻¹ := by
    field_simp
    ring
  rw [h1] at hh
  linarith

#print axioms relu_energy_diff
#print axioms radial_bad_young

#print axioms he_fresh_radial_exact
#print axioms he_fresh_radial_multiplier
#print axioms he_fresh_radial_monotone
#print axioms sq_radial_ratio

end
end AnchorSampling
