import Supporting.PrefixPath
import Supporting.ProxyGain
import Supporting.BenchmarkPair
import Supporting.TelescopePools

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

/-- At fixed weights use the same complete anchor evaluation at every level. -/
def cachedProxy {n D : ℕ} (w : Paths n D × (Fin n → ℝ)) (y x : Vec n) (d : ℕ) : ℝ :=
  if hd : d ≤ D then
    let p := prefixPath d D w.1 hd
    (‖runPath x d p‖ / ‖runPath y d p‖) * pathOutput w.1 w.2 y
  else 0

theorem cachedProxy_append {n d j : ℕ} (p : Paths n d) (q : Paths n j) (v : Fin n → ℝ)
    (y x : Vec n) :
    cachedProxy (appendPath d p j q,v) y x d =
      stateProxy q v (runPath x d p,runPath y d p) := by
  unfold cachedProxy
  rw [dif_pos (by omega)]
  simp only [prefixPath_at_append]
  unfold stateProxy pathOutput
  rw [runPath_append]

theorem cachedProxy_memLp {n D : ℕ} (w : Paths n D × (Fin n → ℝ)) (y : Vec n)
    (d : ℕ) (μ : Measure (Vec n)) (hi : Integrable (fun x : Vec n => ‖x‖^2) μ) :
    MemLp (fun x => cachedProxy w y x d) 2 μ := by
  by_cases hd : d ≤ D
  · let p := prefixPath d D w.1 hd
    let c := (‖runPath y d p‖)⁻¹ * pathOutput w.1 w.2 y
    have hm : Measurable (fun x : Vec n => runPath x d p) :=
      (runPath_measurable d).comp (measurable_id.prodMk measurable_const)
    have hI : Integrable (fun x : Vec n => ‖runPath x d p‖^2) μ := by
      apply (hi.const_mul (pathEnergy d p)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact runPath_sq_le d p x
    have hL : MemLp (fun x : Vec n => ‖runPath x d p‖) 2 μ :=
      (memLp_two_iff_integrable_sq hm.norm.aestronglyMeasurable).2 hI
    have e (x : Vec n) : cachedProxy w y x d = ‖runPath x d p‖ * c := by
      unfold cachedProxy
      rw [dif_pos hd]
      dsimp [p,c]
      rw [div_eq_mul_inv,mul_assoc]
    simp_rw [e]
    exact hL.mul_const c
  · simp [cachedProxy, hd]

theorem cached_conditional_statistics (n K M : ℕ) (hM : 0 < M) (y : Vec n)
    (w : Paths n n × (Fin n → ℝ)) :
    let ν := stdInputLaw n
    let f := pathOutput w.1 w.2
    let g (j : ℕ) (x : Vec n) := cachedProxy w y x (2^j)
    let P := poolLaw ν (dyadicCount M K)
    (∫ x, dyadicEstimator M K f g x ∂P) = ∫ y, f y ∂ν ∧
    (∫ x, (dyadicEstimator M K f g x - ∫ y, f y ∂ν)^2 ∂P) =
      variance (g 0) ν / (dyadicBase M K : ℝ) +
      (∑ j ∈ Finset.range K, variance (fun x => g (j+1) x - g j x) ν /
        (dyadicPool M K j : ℝ)) +
      variance (fun x => f x - g K x) ν / (dyadicTerminal M K : ℝ) := by
  exact dyadic_conditional_statistics _ M K hM _ _
    (pathOutput_memLp _ _ _ (stdInput_energy n).1)
    (fun _ => cachedProxy_memLp _ _ _ _ (stdInput_energy n).1)


theorem cachedProxy_two_blocks {n d k j : ℕ} (p : Paths n d) (q : Paths n k) (s : Paths n j)
    (v : Fin n → ℝ) (y x : Vec n) :
    cachedProxy (appendPath (d+k) (appendPath d p k q) j s,v) y x d =
      stateProxy (appendPath k q j s) v (runPath x d p,runPath y d p) := by
  unfold cachedProxy
  rw [dif_pos (by omega), prefixPath_append _ _ (show d ≤ d+k by omega),
    prefixPath_at_append]
  unfold stateProxy pathOutput
  simp_rw [runPath_append]

#print axioms cachedProxy_append
#print axioms cached_conditional_statistics
#print axioms cachedProxy_two_blocks
end
end AnchorSampling
