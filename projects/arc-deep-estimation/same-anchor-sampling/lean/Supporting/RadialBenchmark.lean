import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

namespace AnchorSampling

open MeasureTheory

/-- Elementary upper bound for the third-moment integrand in the radial benchmark. -/
theorem radial_mixed_integrand_bound (r s : ℝ) :
    ((r^2 - s^2) * (r + s))^2 ≤ 2 * ((r^2 - s^2)^2 * (r^2 + s^2)) := by
  nlinarith [mul_nonneg (sq_nonneg (r^2 - s^2)) (sq_nonneg (r - s))]

/-- The benchmark's Cauchy–Schwarz step, with the squared-norm moments
recorded as hypotheses; this does not assert the Gaussian moment identities. -/
theorem radial_lower_from_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℝ) (hn : 0 < n) (R S : Ω → ℝ)
    (hd : Integrable (fun x => (R x - S x)^2) μ)
    (hz : Integrable (fun x => (R x ^ 2 - S x ^ 2)^2) μ)
    (hq : Integrable (fun x => ((R x ^ 2 - S x ^ 2) * (R x + S x))^2) μ)
    (hm : (∫ x, (R x ^ 2 - S x ^ 2)^2 ∂μ) = 4 / n)
    (hupper : (∫ x, ((R x ^ 2 - S x ^ 2) * (R x + S x))^2 ∂μ) ≤
       16 / n + 32 / n^2) :
    1 / (n + 2) ≤ ∫ x, (R x - S x)^2 ∂μ := by
  let c : ℝ := n / (4 * (n + 2))
  let d : Ω → ℝ := fun x => (R x - S x)^2
  let z : Ω → ℝ := fun x => (R x ^ 2 - S x ^ 2)^2
  let q : Ω → ℝ := fun x => ((R x ^ 2 - S x ^ 2) * (R x + S x))^2
  have he : (fun x => (R x - S x - c * ((R x ^ 2 - S x ^ 2) * (R x + S x)))^2) =
      fun x => d x - (2*c) * z x + c^2 * q x := by
    funext x
    dsimp [d, z, q]
    ring
  have hInt : Integrable (fun x => d x - (2*c) * z x) μ :=
    hd.sub (hz.const_mul _)
  have hnonneg : 0 ≤ ∫ x, d x - (2*c) * z x + c^2 * q x ∂μ := by
    rw [← he]
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  rw [integral_add hInt (hq.const_mul _), integral_sub hd (hz.const_mul _),
    integral_const_mul, integral_const_mul] at hnonneg
  change 0 ≤ (∫ x, (R x - S x)^2 ∂μ) -
    2 * c * (∫ x, (R x ^ 2 - S x ^ 2)^2 ∂μ) +
    c^2 * (∫ x, ((R x ^ 2 - S x ^ 2) * (R x + S x))^2 ∂μ) at hnonneg
  rw [hm] at hnonneg
  have h := mul_le_mul_of_nonneg_left hupper (sq_nonneg c)
  have hc : 2 * c * (4 / n) - c^2 * (16 / n + 32 / n^2) = 1 / (n + 2) := by
    dsimp [c]
    field_simp
    <;> ring
  linarith

#print axioms radial_mixed_integrand_bound
#print axioms radial_lower_from_moments

end AnchorSampling
