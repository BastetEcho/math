import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

/-- The variance of a sample average of identically distributed pairwise
independent observations, with the common variance stated explicitly. -/
theorem average_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j)
    (v : ℝ) (hv : ∀ i, variance (X i) μ = v) :
    variance (fun ω => (1 / (m : ℝ)) * (∑ i, X i ω)) μ = v / (m : ℝ) := by
  have hcast : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (fun ω => (1 / (m : ℝ)) * (∑ i, X i ω)) =
      (fun ω => (1 / (m : ℝ)) * (∑ i, X i) ω) := by
    ext ω
    simp [Finset.sum_apply]
  rw [he, variance_const_mul, IndepFun.variance_sum (fun i _ => hX i)
    (fun i _ j _ hij => hind hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- At fixed weights, independent level estimates add their variances. -/
theorem level_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => X i ⟂ᵢ[μ] X j) :
    variance (fun ω => ∑ i, X i ω) μ = ∑ i, variance (X i) μ := by
  have he : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    ext ω
    simp [Finset.sum_apply]
  rw [he]
  exact IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind hij)


/-- The expectation telescope, including the residual after the final prefix. -/
theorem mean_telescope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (g : ℕ → Ω → ℝ) (hf : Integrable f μ)
    (hg : ∀ i, Integrable (g i) μ) (k : ℕ) :
    (∫ x, g 0 x ∂μ) + (∑ i ∈ Finset.range k, ∫ x, (g (i + 1) x - g i x) ∂μ) +
      (∫ x, (f x - g k x) ∂μ) = ∫ x, f x ∂μ := by
  have ht : ∀ j : ℕ, (∫ x, g 0 x ∂μ) +
      (∑ i ∈ Finset.range j, ∫ x, (g (i+1) x - g i x) ∂μ) = ∫ x, g j x ∂μ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, integral_sub (hg _) (hg _), ← add_assoc, ih]
      ring
  rw [ht k, integral_sub hf (hg k)]
  ring

#print axioms average_variance
#print axioms level_variance
#print axioms mean_telescope

end AnchorSampling
