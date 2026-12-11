import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace AnchorSampling
open MeasureTheory ProbabilityTheory Set

theorem log_one_add_le_quad {u : ℝ} (hu : -(1/2 : ℝ) ≤ u) :
    u - 2*u^2 ≤ Real.log (1+u) ∧ Real.log (1+u) ≤ u := by
  have hp : 0 < (1+u : ℝ) := by linarith
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [show 1-(1+u)⁻¹ = u/(1+u) by field_simp; ring]
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg (show 0 ≤ 1+2*u by linarith) (sq_nonneg u)]
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem norm_product_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, -(1/2 : ℝ) ≤ u i) :
    Real.exp (∑ i ∈ s, (u i - 2 * (u i)^2)) ≤ (∏ i ∈ s, (1+u i)) ∧
      (∏ i ∈ s, (1+u i)) ≤ Real.exp (∑ i ∈ s, u i) := by
  simp_rw [Real.exp_sum]
  exact ⟨Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) (fun i hi => by
      rw [← Real.exp_log (show 0 < 1+u i by linarith [hu i hi])] at *
      exact Real.exp_le_exp.mpr (log_one_add_le_quad (hu i hi)).1),
    Finset.prod_le_prod (fun i hi => by linarith [hu i hi]) (fun i hi => by
      calc
        1+u i = Real.exp (Real.log (1+u i)) := (Real.exp_log (by linarith [hu i hi])).symm
        _ ≤ _ := Real.exp_le_exp.mpr (log_one_add_le_quad (hu i hi)).2)⟩

theorem rectangle_positive_parts (a b z t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hz : |z| ≤ b/2) (ht : 1 ≤ t) :
    (b/2)^2 ≤ max (a*z+b*t) 0 * max (-a*z+b*t) 0 := by
  have h₁ : -b/2 ≤ a*z := by
    obtain ⟨hl, hr⟩ := abs_le.mp hz
    have h := mul_le_mul_of_nonneg_left hl ha
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hb]
  have h₂ : a*z ≤ b/2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp hz
    have h := mul_le_mul_of_nonneg_left hr ha
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hb]
  have h₃ : b ≤ b*t := by simpa using mul_le_mul_of_nonneg_left ht hb
  rw [sq]
  exact mul_le_mul ((by linarith : b/2 ≤ a*z+b*t).trans (le_max_left _ _))
    ((by linarith : b/2 ≤ -a*z+b*t).trans (le_max_left _ _)) (by positivity) (by positivity)

theorem normal_square_exp (t : ℝ) :
    (∫ x, Real.exp (t * x^2) ∂(gaussianReal 0 1)) =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/2-t)) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have he (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (t*x^2) =
        (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2-t)*x^2) := by
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    push_cast
    simp only [sub_zero, mul_one]
    congr 2
    ring
  simp_rw [he, integral_const_mul, integral_gaussian]

/-- Exact square-exponential expectation of twice the squared positive part. -/
theorem relu_square_exp (t : ℝ) (ht : t < 1/4) :
    (∫ x, Real.exp (t * (2 * (max x 0)^2)) ∂(gaussianReal 0 1)) =
      (Real.sqrt (2*Real.pi))⁻¹ *
        (Real.sqrt (Real.pi / (1/2-2*t))/2 + Real.sqrt (Real.pi / (1/2))/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  let c := (Real.sqrt (2*Real.pi))⁻¹
  let F := fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * (2*(max x 0)^2))
  let A := fun x : ℝ => c * Real.exp (-(1/2-2*t)*x^2)
  let B := fun x : ℝ => c * Real.exp (-(1/2)*x^2)
  have hA : EqOn F A (Ioi 0) := by
    intro x hx
    have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
    simp only [F, A, c, max_eq_left hx', gaussianPDFReal_def, smul_eq_mul,
      NNReal.coe_one, sub_zero, mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hB : EqOn F B (Iic 0) := by
    intro x hx
    have hx' : x ≤ 0 := mem_Iic.mp hx
    simp only [F, B, c, max_eq_right hx', gaussianPDFReal_def, smul_eq_mul,
      NNReal.coe_one, sub_zero, mul_one, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, Real.exp_zero]
    congr 2
    ring
  have hia : Integrable A := (integrable_exp_neg_mul_sq (by linarith : 0 < 1/2-2*t)).const_mul c
  have hib : Integrable B := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul c
  have hi : Integrable F := by
    rw [← integrableOn_univ, ← compl_union_self (Ioi (0:ℝ)), compl_Ioi, integrableOn_union]
    exact ⟨hib.integrableOn.congr_fun hB.symm measurableSet_Iic,
      hia.integrableOn.congr_fun hA.symm measurableSet_Ioi⟩
  change (∫ x, F x) = _
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hA, setIntegral_congr_fun measurableSet_Iic hB]
  have heven : (∫ x in Iic (0:ℝ), B x) = ∫ x in Ioi (0:ℝ), B x := by
    simpa [B] using (integral_comp_neg_Ioi 0 B).symm
  rw [heven]
  simp only [A, B, integral_const_mul, integral_gaussian_Ioi]
  ring


/-- A bounded standard-normal interval has mass bounded below by length
times the minimum of the density on [-2,2]. -/
theorem normal_interval_lower {a b : ℝ} (ha : -2 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) :
    ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2)) * (b-a) ≤
      (gaussianReal 0 1).real (Icc a b) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi := (integrable_gaussianPDFReal 0 1).integrableOn (s := Icc a b)
  have hconst : IntegrableOn (fun _ : ℝ => c) (Icc a b) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hle : (∫ _ in Icc a b, c) ≤ ∫ x in Icc a b, gaussianPDFReal 0 1 x :=
    setIntegral_mono_on hconst hi measurableSet_Icc (fun x hx => by
      simp only [c, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      gcongr
      have hx' : -2 ≤ x := ha.trans hx.1
      have hx'' : x ≤ 2 := hx.2.trans hb
      nlinarith [mul_nonneg (show 0 ≤ x+2 by linarith) (show 0 ≤ 2-x by linarith)])
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm] at hle
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0),
    ENNReal.toReal_ofReal (le_trans (mul_nonneg hc (sub_nonneg.mpr hab)) hle)]
  exact hle


/-- Cubic lower bound on the opposite-sign ReLU product of the two
linear combinations of independent standard normals. -/
theorem normal_rectangle_gap (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hi : Integrable (fun p : ℝ × ℝ =>
      max (a*p.1+b*p.2) 0 * max (-a*p.1+b*p.2) 0)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4) * b^3 ≤
    ∫ p : ℝ × ℝ, max (a*p.1+b*p.2) 0 * max (-a*p.1+b*p.2) 0
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2)
  let f := fun p : ℝ × ℝ => max (a*p.1+b*p.2) 0 * max (-a*p.1+b*p.2) 0
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let s := Icc (-b/2) (b/2) ×ˢ Icc (1:ℝ) 2
  change c^2 / 4 * b^3 ≤ ∫ p, f p ∂μ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h₁ : c*b ≤ (gaussianReal 0 1).real (Icc (-b/2) (b/2)) := by
    simpa only [show b/2 - (-b/2) = b by ring] using
      (normal_interval_lower (a := -b/2) (b := b/2) (by linarith) (by linarith) (by linarith))
  have h₂ : c ≤ (gaussianReal 0 1).real (Icc (1:ℝ) 2) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num, mul_one] using (normal_interval_lower (a := 1) (b := 2) (by norm_num) le_rfl (by norm_num))
  have hp : c*b*c ≤ μ.real s := by
    dsimp [μ, s]
    rw [measureReal_prod_prod]
    exact mul_le_mul h₁ h₂ hc (by positivity)
  have hp' : (b/2)^2 * (c*b*c) ≤ (b/2)^2 * μ.real s :=
    mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  calc
    _ = (b/2)^2 * (c*b*c) := by ring
    _ ≤ (b/2)^2 * μ.real s := hp'
    _ ≤ ∫ p in s, f p ∂μ := by
      apply setIntegral_ge_of_const_le_real (measurableSet_Icc.prod measurableSet_Icc)
        (measure_ne_top μ s) _ hi.integrableOn
      intro p hp
      exact rectangle_positive_parts a b p.1 p.2 ha ha' hb
        (abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩) hp.2.1
    _ ≤ ∫ p, f p ∂μ := setIntegral_le_integral hi (ae_of_all _ fun p => by
      dsimp [f]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _))

#print axioms log_one_add_le_quad
#print axioms norm_product_bounds
#print axioms rectangle_positive_parts
#print axioms normal_square_exp
#print axioms relu_square_exp
#print axioms normal_interval_lower
#print axioms normal_rectangle_gap
end AnchorSampling

