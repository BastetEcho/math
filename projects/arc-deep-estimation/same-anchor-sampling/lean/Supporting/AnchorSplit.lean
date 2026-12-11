import Supporting.OneSidedTrajectory
import Supporting.RadialTrajectory

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

def matchPair {n : ℕ} (z : StatePair n) : StatePair n :=
  if z.2 = 0 then (0,0) else (z.1, (‖z.1‖/‖z.2‖) • z.2)

theorem matchPair_measurable (n : ℕ) : Measurable (matchPair (n := n)) := by
  unfold matchPair
  apply Measurable.ite
  · exact (measurableSet_singleton (0 : Vec n)).preimage measurable_snd
  · exact measurable_const
  · fun_prop

theorem matchPair_eq_lengths {n : ℕ} (z : StatePair n) :
    ‖(matchPair z).1‖ = ‖(matchPair z).2‖ := by
  by_cases h : z.2 = 0
  · simp [matchPair,h]
  · simp only [matchPair,h,if_false,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem matchPair_fst_le {n : ℕ} (z : StatePair n) : ‖(matchPair z).1‖ ≤ ‖z.1‖ := by
  by_cases h : z.2=0 <;> simp [matchPair,h]

theorem matchPair_radial {n : ℕ} (z : StatePair n) : radialDist (matchPair z).1 (matchPair z).2 = 0 := by
  simp [radialDist, matchPair_eq_lengths z]

theorem matchPair_gap {n : ℕ} (z : StatePair n) : gap (matchPair z).1 (matchPair z).2 = oneGap z.1 z.2 := by
  by_cases hv : z.2 = 0
  · simp [matchPair, hv, gap_zero_l, oneGap, relGap, gap_zero_r]
  by_cases hu : z.1 = 0
  · simp [matchPair, hu, hv, gap_zero_l, oneGap]
  simp only [matchPair, hv, if_false]
  rw [show z.1 = (1:ℝ) • z.1 from (one_smul ℝ z.1).symm] at ⊢
  -- Only the first scaling matters; the norm of 1 • z.1 simplifies.
  simp only [norm_smul, Real.norm_eq_abs, abs_one, one_mul]
  rw [gap_smul _ _ _ _ (by norm_num) (by positivity)]
  unfold oneGap relGap
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
  <;> simp only [one_smul]

theorem split_initial_radial {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) :
    depthRadial ((pairLaw μ d).map matchPair) 0 = 0 := by
  have hm : Measurable (fun z : StatePair n => radialDist z.1 z.2 / (n:ℝ)) := by
    unfold radialDist
    fun_prop
  unfold depthRadial
  change (∫ z : StatePair n, radialDist z.1 z.2 / (n:ℝ) ∂(pairLaw μ d).map matchPair) = 0
  rw [integral_map (matchPair_measurable n).aemeasurable hm.aestronglyMeasurable]
  simp [matchPair_radial]

theorem split_initial_gap {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) :
    depthDeficit ((pairLaw μ d).map matchPair) 0 = depthOneGap μ d := by
  have hm : Measurable (fun z : StatePair n => gap z.1 z.2 / (n:ℝ)) := by
    unfold gap
    fun_prop
  unfold depthDeficit depthOneGap
  change (∫ z : StatePair n, gap z.1 z.2 / (n:ℝ) ∂(pairLaw μ d).map matchPair) = _
  rw [integral_map (matchPair_measurable n).aemeasurable hm.aestronglyMeasurable]
  simp only [matchPair_gap]

theorem split_moment_control {n : ℕ} (P : Measure (StatePair n))
    (hI : Integrable (fun x : StatePair n => ‖x.1‖^2) P) :
    Integrable (fun x : StatePair n => ‖x.1‖^2) (P.map matchPair) ∧
    Integrable (fun x : StatePair n => ‖x.2‖^2) (P.map matchPair) ∧
    (∫ x : StatePair n, ‖x.1‖^2 ∂P.map matchPair) ≤ (∫ x : StatePair n, ‖x.1‖^2 ∂P) ∧
    (∫ x : StatePair n, ‖x.2‖^2 ∂P.map matchPair) ≤ (∫ x : StatePair n, ‖x.1‖^2 ∂P) := by
  have hM := (matchPair_measurable n).aemeasurable (μ := P)
  have hL : Measurable (fun x : StatePair n => ‖x.1‖^2) := by fun_prop
  have hR : Measurable (fun x : StatePair n => ‖x.2‖^2) := by fun_prop
  have h1 (x : StatePair n) : ‖(matchPair x).1‖^2 ≤ ‖x.1‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (matchPair_fst_le x) 2
  have h2 (x : StatePair n) : ‖(matchPair x).2‖^2 ≤ ‖x.1‖^2 := by
    rw [← matchPair_eq_lengths x]; exact h1 x
  have i1 : Integrable (fun x => ‖(matchPair x).1‖^2) P := by
    apply hI.mono' (hL.comp (matchPair_measurable n)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1 x
  have i2 : Integrable (fun x => ‖(matchPair x).2‖^2) P := by
    apply hI.mono' (hR.comp (matchPair_measurable n)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2 x
  refine ⟨(integrable_map_measure hL.aestronglyMeasurable hM).2 i1,
    (integrable_map_measure hR.aestronglyMeasurable hM).2 i2, ?_, ?_⟩
  · rw [integral_map hM hL.aestronglyMeasurable]
    exact integral_mono i1 hI h1
  · rw [integral_map hM hR.aestronglyMeasurable]
    exact integral_mono i2 hI h2

theorem split_radial_control {n : ℕ} (hn : 2 ≤ n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d j : ℕ) (hd : 0 < d) :
    depthRadial ((pairLaw μ d).map matchPair) j ≤ 5440/((n:ℝ)*(d:ℝ)*angConst^2) := by
  have hn' : 0 < n := by omega
  obtain ⟨iL,_,mL,_⟩ := pairLaw_marginal_moments hn' μ d hu hv
  obtain ⟨i1,i2,m1,m2⟩ := split_moment_control (pairLaw μ d) iL
  have I : IsProbabilityMeasure ((pairLaw μ d).map matchPair) :=
    Measure.isProbabilityMeasure_map (matchPair_measurable n).aemeasurable
  have h := depthRadial_control hn ((pairLaw μ d).map matchPair) i1 i2
    (m1.trans (mL.trans_le huN)) (m2.trans (mL.trans_le huN)) j
  rw [split_initial_radial, zero_add, split_initial_gap] at h
  have hc := depthOneGap_quadratic hn' μ hu hv huN hvN d hd
  have hs := Real.sqrt_le_sqrt hc
  have hdp : 0 < (d:ℝ)*angConst := mul_pos (by exact_mod_cast hd) angConst_pos
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) hdp.le)] at hs
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity [angConst_pos])).trans_eq
  ring

#print axioms split_radial_control
#print axioms split_initial_radial
#print axioms split_initial_gap

end
end AnchorSampling
