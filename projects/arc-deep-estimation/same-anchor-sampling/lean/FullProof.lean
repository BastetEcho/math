import Supporting.SamplerBounds
import Supporting.BenchmarkTheta

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def estimate {n : ℕ} (M : ℕ) (y : Vec n) (w : Paths n n × (Fin n → ℝ))
    (x : (i : PoolIndex (lastLevel n)) → Fin (dyadicCount M (lastLevel n) i) → Vec n) : ℝ :=
  dyadicEstimator M (lastLevel n) (pathOutput w.1 w.2)
    (fun j x => cachedProxy w y x (2^j)) x

def realizationMean {n : ℕ} (w : Paths n n × (Fin n → ℝ)) : ℝ :=
  ∫ x, pathOutput w.1 w.2 x ∂stdInputLaw n

def samplerRisk {n : ℕ} (M : ℕ) (y : Vec n) : ℝ :=
  ∫ w, ∫ x, (estimate M y w x-realizationMean w)^2
    ∂poolLaw (stdInputLaw n) (dyadicCount M (lastLevel n)) ∂networkLaw n n

theorem estimator_unbiased {n M : ℕ} (hM : 0 < M) (y : Vec n) (w : Paths n n × (Fin n → ℝ)) :
    (∫ x, estimate M y w x ∂poolLaw (stdInputLaw n) (dyadicCount M (lastLevel n))) =
      realizationMean w :=
  (cached_conditional_statistics n (lastLevel n) M hM y w).1

theorem ordinary_is_unbiased_and_actual_risk {n m : ℕ} (hm : 0 < m) :
    (∀ w : Paths n n × (Fin n → ℝ),
      (∫ x : Fin m → Vec n, sampleMean (pathOutput w.1 w.2) x
        ∂(Measure.pi fun _ : Fin m => stdInputLaw n)) = realizationMean w) ∧
    ordinaryRisk n n m =
      ∫ w, ∫ x : Fin m → Vec n, (sampleMean (pathOutput w.1 w.2) x-realizationMean w)^2
        ∂(Measure.pi fun _ : Fin m => stdInputLaw n) ∂networkLaw n n := by
  have hv (w : Paths n n × (Fin n → ℝ)) :
      MemLp (pathOutput w.1 w.2) 2 (stdInputLaw n) :=
    pathOutput_memLp _ _ _ (stdInput_energy n).1
  have he (w : Paths n n × (Fin n → ℝ)) := sampleMean_expectation (stdInputLaw n)
    hm (pathOutput w.1 w.2) ((hv w).integrable (by norm_num))
  refine ⟨he,?_⟩
  unfold ordinaryRisk
  apply integral_congr_ae
  apply ae_of_all
  intro w
  have H := variance_eq_integral (sampleMean_memLp (m := m) (stdInputLaw n)
    (pathOutput w.1 w.2) (hv w)).aemeasurable
  rw [he w] at H
  exact H

set_option maxHeartbeats 900000 in
theorem actual_sampler_bound {n M : ℕ} (hn : 16 ≤ n) (hM : 0 < M) (y : Vec n)
    (hy : y ≠ 0) (hyN : ‖y‖^2 ≤ n) :
    samplerRisk M y ≤ 2*levelConstant/((M:ℝ)*(n:ℝ)^3) := by
  let ν := stdInputLaw n
  let W := networkLaw n n
  haveI : IsProbabilityMeasure W := networkLaw_probability n n
  let K := lastLevel n
  have hn' : 0 < n := by omega
  have h2 : 2 ≤ n := by omega
  have hD : 2*2^K ≤ n := (lastLevel_bounds n h2).1
  have hND : n ≤ 4*2^K := (lastLevel_bounds n h2).2.le
  let g (j : ℕ) (w : Paths n n × (Fin n → ℝ)) (x : Vec n) := cachedProxy w y x (2^j)
  let V₀ (w : Paths n n × (Fin n → ℝ)) := variance (g 0 w) ν
  let V (j : ℕ) (w : Paths n n × (Fin n → ℝ)) :=
    variance (fun x => g (j+1) w x - g j w x) ν
  let VT (w : Paths n n × (Fin n → ℝ)) :=
    variance (fun x => pathOutput w.1 w.2 x - g K w x) ν
  have h₀ : Integrable V₀ W ∧ (∫ w,V₀ w ∂W) ≤ levelConstant/(n:ℝ) :=
    level_base_bound h2 y
  have hT : Integrable VT W ∧ (∫ w,VT w ∂W) ≤ levelConstant/((n:ℝ)*2^K) := by
    have h := level_terminal_bound hn y hy hyN (2^K) (by positivity) hD
    simpa using h
  have hm (j : ℕ) (hj : j < K) : Integrable (V j) W ∧
      (∫ w,V j w ∂W) ≤ levelConstant/((n:ℝ)*2^j) := by
    have hd : 2*2^j ≤ n := by
      apply le_trans _ hD
      gcongr <;> norm_num
    have h := level_mid_bound h2 y hy hyN (2^j) (by positivity) hd
    simpa [V,g,pow_succ',Nat.cast_pow] using h
  have H (w : Paths n n × (Fin n → ℝ)) :
      (∫ x, (estimate M y w x-realizationMean w)^2 ∂poolLaw ν (dyadicCount M K)) =
        V₀ w/(dyadicBase M K:ℝ) +
        (∑ j ∈ Finset.range K,V j w/(dyadicPool M K j:ℝ)) +
        VT w/(dyadicTerminal M K:ℝ) :=
    (cached_conditional_statistics n K M hM y w).2
  have I₀ := h₀.1.div_const (dyadicBase M K:ℝ)
  have IT := hT.1.div_const (dyadicTerminal M K:ℝ)
  have Im : Integrable (fun w => ∑ j ∈ Finset.range K,V j w/(dyadicPool M K j:ℝ)) W :=
    integrable_finsetSum _ (fun j hj => (hm j (Finset.mem_range.mp hj)).1.div_const _)
  have e₁ := integral_add I₀ Im
  have e₂ := integral_add (I₀.add Im) IT
  simp only [Pi.add_apply] at e₁ e₂
  change (∫ w, ∫ x, (estimate M y w x-realizationMean w)^2 ∂poolLaw ν (dyadicCount M K) ∂W) ≤ _
  simp_rw [H]
  rw [e₂,e₁,integral_finsetSum _ (fun j hj => (hm j (Finset.mem_range.mp hj)).1.div_const _)]
  simp_rw [integral_div]
  exact dyadic_rare_budget M K n hM hn' hND levelConstant levelConstant_pos.le
    (∫ w,V₀ w ∂W) (∫ w,VT w ∂W) (fun j => ∫ w,V j w ∂W)
    h₀.2 hT.2 (fun j hj => (hm j hj).2)

theorem ordinaryRisk_lower_square (n : ℕ) (hn : 2 ≤ n) :
    1 / (3*(n:ℝ)^3) ≤ ordinaryRisk n n (n^2) := by
  have h : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h
  refine le_trans ?_ (ordinaryRisk_lower n hn n (n^2) (pow_pos h 2))
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast h
  nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]

/-- Main theorem: a single deterministic anchor, exact independent dyadic
sample pools at fixed weights, and the actual Gaussian-input mean. -/
theorem same_anchor_sampler :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 16 ≤ n → ∀ y : Vec n, ‖y‖^2 = (n:ℝ) →
      (∀ w : Paths n n × (Fin n → ℝ),
        (∫ x, estimate M y w x ∂poolLaw (stdInputLaw n) (dyadicCount M (lastLevel n))) =
          realizationMean w) ∧
      samplerRisk M y ≤ ordinaryRisk n n (n^2) ∧
      1/(3*(n:ℝ)^3) ≤ ordinaryRisk n n (n^2) ∧
      ordinaryRisk n n (n^2) ≤ ordinaryUpperConstant/(n:ℝ)^3 ∧
      fullCalls M (lastLevel n) ≤ 1+8*M*n ∧
      scalarBudget n M (lastLevel n) ≤ 340*M*n^4*(lastLevel n+1)^2 := by
  obtain ⟨M,hM⟩ := exists_nat_ge (6*levelConstant)
  have hMp : 0 < (M:ℝ) := (mul_pos (by norm_num) levelConstant_pos).trans_le hM
  have hMp' : 0 < M := by exact_mod_cast hMp
  refine ⟨M,hMp',?_⟩
  intro n hn y hy
  have h2 : 2 ≤ n := by omega
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hy' : y ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hy
    exact hnR.ne' hy.symm
  have hL := ordinaryRisk_lower_square n h2
  have hC : 2*levelConstant/((M:ℝ)*(n:ℝ)^3) ≤ 1/(3*(n:ℝ)^3) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ (n:ℝ)^3 by positivity)]
  exact ⟨estimator_unbiased hMp' y,
    (actual_sampler_bound hn hMp' y hy' hy.le).trans (hC.trans hL),
    hL,ordinaryRisk_upper_square n h2,
    dyadic_full_calls M (lastLevel n) n (lastLevel_bounds n h2).1,
    scalarBudget_bound n M (lastLevel n) hn' hMp' (lastLevel_bounds n h2).1⟩

theorem deterministic_anchor_exists (n : ℕ) (hn : 0 < n) :
    ∃ y : Vec n, ‖y‖^2 = (n:ℝ) := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨EuclideanSpace.single i (Real.sqrt (n:ℝ)),?_⟩
  rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

#print axioms same_anchor_sampler
#print axioms deterministic_anchor_exists
#print axioms ordinary_is_unbiased_and_actual_risk
end
end AnchorSampling
