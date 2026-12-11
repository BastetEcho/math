import Mathlib.Tactic
import Mathlib.Probability.Independence.Integration

namespace AnchorSampling

/-- Pointwise majorant for the contribution of one row block. -/
theorem radial_block_majorant (d L H q m : ℝ)
    (hm : 0 < m) (hH : 0 ≤ H) (hq : q ≤ L^2)
    (hlocal : d^2 / L^2 ≤ H) :
    d^2 / L^2 ≤ 2*d^2/m + (4/m^2)*H*(q-m)^2 := by
  by_cases h : m/2 ≤ q
  · have hL : 0 < L^2 := by linarith
    have hd : d^2/L^2 ≤ 2*d^2/m := by
      apply (div_le_iff₀ hL).2
      have hh := mul_le_mul_of_nonneg_left
        (show m ≤ 2*L^2 by linarith) (sq_nonneg d)
      calc
        d^2 = (m*d^2)/m := by field_simp
        _ ≤ (2*d^2*L^2)/m := div_le_div_of_nonneg_right (by nlinarith only [hh]) hm.le
        _ = (2*d^2/m)*L^2 := by ring
    exact hd.trans (le_add_of_nonneg_right (by positivity))
  · have h' : m ≤ 2*(m-q) := by linarith
    have hh := pow_le_pow_left₀ hm.le h' 2
    have hs : 1 ≤ 4*(q-m)^2/m^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hm)).2
      nlinarith only [hh]
    have Hs := mul_le_mul_of_nonneg_left hs hH
    have hd : H ≤ (4/m^2)*H*(q-m)^2 := by
      calc
        H = H*1 := by ring
        _ ≤ H*(4*(q-m)^2/m^2) := Hs
        _ = _ := by ring
    exact hlocal.trans (hd.trans (le_add_of_nonneg_left (by positivity)))

/-- Summing the two integrated block bounds, in normalized block-mass units. -/
theorem radial_block_bound_constant (a b n δ u v : ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ)
    (hab : a+b=1) (ha : 1/3 ≤ a) (hb : 1/3 ≤ b)
    (hu : u ≤ 272*a*δ/(n*b)) (hv : v ≤ 272*b*δ/(n*a)) :
    2*(u+v) ≤ 1360*δ/n := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hlow := mul_nonneg (show 0 ≤ a-1/3 by linarith) (show 0 ≤ b-1/3 by linarith)
  have hprod : 2/9 ≤ a*b := by nlinarith only [hlow, hab]
  have hab2 : 2*(a^2+b^2) ≤ 5*a*b := by
    nlinarith only [hprod, congrArg (fun x : ℝ => x^2) hab]
  have hnab : 0 < n*a*b := mul_pos (mul_pos hn ha') hb'
  calc
    2*(u+v) ≤ 2*(272*a*δ/(n*b)+272*b*δ/(n*a)) := by linarith
    _ = (544*δ*(a^2+b^2))/(n*a*b) := by field_simp; ring
    _ ≤ 1360*δ/n := by
      apply (div_le_iff₀ hnab).2
      have hmul := mul_le_mul_of_nonneg_left hab2 (show 0 ≤ 272*δ by positivity)
      calc
        _ ≤ 1360*δ*a*b := by nlinarith only [hmul]
        _ = _ := by field_simp
/-- Squared block energies can be divided by the full, rather than local, norm sum. -/
theorem radial_local_div_sq (r s L : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hL : r+s ≤ L) :
    (r^2-s^2)^2/L^2 ≤ (r-s)^2 := by
  by_cases hz : L = 0
  · simp [hz, sq_nonneg]
  · have hp : 0 < L^2 := sq_pos_of_ne_zero hz
    apply (div_le_iff₀ hp).2
    have hh := pow_le_pow_left₀ (add_nonneg hr hs) hL 2
    calc
      _ = (r-s)^2*(r+s)^2 := by ring
      _ ≤ (r-s)^2*L^2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)

/-- After the block majorants are integrated, an elementary square bound assembles them. -/
theorem radial_pair_div_sq (r s d e : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r^2-s^2 = d+e) : (r-s)^2 ≤ 2*(d^2/(r+s)^2+e^2/(r+s)^2) := by
  by_cases hz : r+s=0
  · have h' : r-s = 0 := by linarith
    simp [hz, h']
  · have hp : 0 < (r+s)^2 := sq_pos_of_ne_zero hz
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ hp]
    calc
      _ = (r^2-s^2)^2 := by ring
      _ = (d+e)^2 := by rw [h]
      _ ≤ _ := by nlinarith only [sq_nonneg (d-e)]
theorem radial_block_moment_coeff (a b n δ : ℝ) (hn : 0 < n) (hb : 0 < b) :
    (2/b)*(96*a*δ/n)+(4/b^2)*(4*a*δ)*(5*b/n) = 272*a*δ/(n*b) := by
  field_simp
  ring
open MeasureTheory ProbabilityTheory

/-- Measurable summaries of disjoint blocks of independent product rows are independent. -/
theorem radial_pi_block_indep {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (A B : Finset ι) (hAB : Disjoint A B)
    (f : (A → E) → ℝ) (g : (B → E) → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun x : ι → E => f (fun i : A => x i))
      (fun x : ι → E => g (fun i : B => x i)) (Measure.pi (fun _ => μ)) := by
  have h : iIndepFun (fun i (x : ι → E) => x i) (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  exact (iIndepFun.indepFun_finset A B hAB h (fun i => measurable_pi_apply i)).comp hf hg

#print axioms radial_pi_block_indep
/-- Actual integration and independence step, separated from installing the row law. -/
theorem radial_block_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d L H q : Ω → ℝ) (m : ℝ) (hm : 0 < m)
    (hd : Integrable (fun x => d x ^ 2) μ) (hH : Integrable H μ)
    (hq : Integrable (fun x => (q x - m)^2) μ)
    (hI : IndepFun H (fun x => (q x-m)^2) μ)
    (hM : AEStronglyMeasurable (fun x => d x ^ 2 / L x ^ 2) μ)
    (hp : ∀ x, 0 ≤ H x ∧ q x ≤ L x ^ 2 ∧ d x ^ 2 / L x ^ 2 ≤ H x) :
    (∫ x, d x ^ 2 / L x ^ 2 ∂μ) ≤
      (2/m)*(∫ x, d x ^ 2 ∂μ) +
      (4/m^2)*(∫ x, H x ∂μ)*(∫ x, (q x-m)^2 ∂μ) := by
  have hi : Integrable (fun x => d x ^ 2 / L x ^ 2) μ := by
    apply hH.mono' hM
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hp x).2.2
  have hprod : Integrable (fun x => H x * (q x-m)^2) μ := hI.integrable_mul hH hq
  have h1 := hd.const_mul (2/m)
  have h2 := hprod.const_mul (4/m^2)
  have h := integral_mono hi (h1.add h2) (fun x => by
    have h' := radial_block_majorant (d x) (L x) (H x) (q x) m hm
      (hp x).1 (hp x).2.1 (hp x).2.2
    simpa only [Pi.add_apply, mul_assoc, div_mul_eq_mul_div] using h')
  have ha := integral_add h1 h2
  simp only [Pi.add_apply] at ha h
  rw [ha, integral_const_mul, integral_const_mul,
    hI.integral_fun_mul_eq_mul_integral hH.aestronglyMeasurable hq.aestronglyMeasurable] at h
  simpa only [mul_assoc] using h

#print axioms radial_block_integral
#print axioms radial_block_moment_coeff
#print axioms radial_local_div_sq
#print axioms radial_pair_div_sq
#print axioms radial_block_majorant
#print axioms radial_block_bound_constant

end AnchorSampling
