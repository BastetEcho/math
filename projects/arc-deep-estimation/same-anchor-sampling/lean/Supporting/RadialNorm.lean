import Supporting.RadialDrift
import Supporting.RadialBlock

namespace AnchorSampling

open scoped BigOperators

theorem scaled_sum_reverse_triangle {ι : Type*} (A : Finset ι) (u v : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (Real.sqrt (c*∑ i ∈ A, (u i)^2)-Real.sqrt (c*∑ i ∈ A, (v i)^2))^2 ≤
      c*∑ i ∈ A, (u i-v i)^2 := by
  let U := ∑ i ∈ A, (u i)^2
  let V := ∑ i ∈ A, (v i)^2
  let W := ∑ i ∈ A, u i*v i
  have hU : 0 ≤ c*U := mul_nonneg hc (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hV : 0 ≤ c*V := mul_nonneg hc (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hcs : W^2 ≤ U*V := Finset.sum_mul_sq_le_sq_mul_sq A u v
  have hcs' := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
  have hp : c*W ≤ Real.sqrt (c*U)*Real.sqrt (c*V) := by
    rw [← Real.sqrt_mul hU]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hcs']
  have hs : (∑ i ∈ A, (u i-v i)^2) = U+V-2*W := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, U,V,W]
    ring
  rw [hs]
  change (Real.sqrt (c*U)-Real.sqrt (c*V))^2 ≤ c*(U+V-2*W)
  rw [sub_sq, Real.sq_sqrt hU, Real.sq_sqrt hV]
  nlinarith only [hp]

theorem scaled_relu_reverse_triangle {ι : Type*} (A : Finset ι) (u v : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (Real.sqrt (c*∑ i ∈ A, (max (u i) 0)^2)-Real.sqrt (c*∑ i ∈ A, (max (v i) 0)^2))^2 ≤
      c*∑ i ∈ A, (u i-v i)^2 := by
  refine (scaled_sum_reverse_triangle A (fun i => max (u i) 0)
    (fun i => max (v i) 0) c hc).trans (mul_le_mul_of_nonneg_left ?_ hc)
  apply Finset.sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (relu_lipschitz (u i) (v i)) 2
  simpa only [sq_abs] using hh

#print axioms scaled_relu_reverse_triangle

end AnchorSampling
