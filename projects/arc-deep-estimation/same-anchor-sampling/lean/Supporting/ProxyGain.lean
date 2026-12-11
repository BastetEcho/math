import Supporting.TerminalError
import Supporting.PathSplit

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

set_option maxHeartbeats 600000 in
theorem pathOutput_sq_mean {n j : ℕ} (hn : 0 < n) (u : Vec n) :
    Integrable (fun w : Paths n j × (Fin n → ℝ) => (pathOutput w.1 w.2 u)^2)
        (networkLaw n j) ∧
    (∫ w : Paths n j × (Fin n → ℝ), (pathOutput w.1 w.2 u)^2
        ∂networkLaw n j) = (2 / (n : ℝ)) * ‖u‖^2 := by
  let P := Measure.dirac ((u,0) : StatePair n)
  have hg := discard_readout (n := n) (j := j) hn P (by
    unfold P
    exact integrable_dirac (by simp))
  have hW : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  haveI : IsProbabilityMeasure (readoutLaw n) := hW
  haveI : IsProbabilityMeasure (networkLaw n j) := by unfold networkLaw; infer_instance
  have hP : MeasurePreserving ((fun w => ((u,0),w)) :
      (Paths n j × (Fin n → ℝ)) → StatePair n × (Paths n j × (Fin n → ℝ)))
        (networkLaw n j) (P.prod (networkLaw n j)) := by
    refine ⟨by fun_prop,?_⟩
    exact (Measure.dirac_prod (ν := networkLaw n j) ((u,0) : StatePair n)).symm
  have Eprod := integral_prod _ hg.1
  change (∫ z, compareOutput (discardPair z.1) z.2 ^ 2 ∂P.prod (networkLaw n j)) =
    (∫ x, ∫ w, compareOutput (discardPair x) w ^ 2 ∂networkLaw n j ∂P) at Eprod
  change _ = (∫ x, ∫ w, compareOutput (discardPair x) w ^ 2 ∂networkLaw n j
    ∂Measure.dirac ((u,0) : StatePair n)) at Eprod
  rw [integral_dirac] at Eprod
  have h0 (w : Paths n j × (Fin n → ℝ)) :
      compareOutput (discardPair ((u,0) : StatePair n)) w ^ 2 = (pathOutput w.1 w.2 u)^2 := by
    simp [compareOutput, discardPair, pathOutput, runPath_zero, readout]
  refine ⟨?_,?_⟩
  · have H := hP.integrable_comp_of_integrable hg.1
    change Integrable (fun w => compareOutput (discardPair ((u,0) : StatePair n)) w ^ 2) _ at H
    simpa only [h0] using H
  · simp_rw [h0] at Eprod
    rw [← Eprod, hg.2]
    change _ * (∫ z, lostEnergy z ∂Measure.dirac ((u,0) : StatePair n)) = _
    rw [integral_dirac]
    simp [lostEnergy]

def unitAnchor {n : ℕ} (v : Vec n) : Vec n := ‖v‖⁻¹ • v

theorem unitAnchor_energy_le {n : ℕ} (v : Vec n) : ‖unitAnchor v‖^2 ≤ 1 := by
  by_cases h : v = 0
  · simp [unitAnchor,h]
  · rw [unitAnchor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow]

theorem gain_sq_le {n j : ℕ} (hn : 0 < n) (v : Vec n) :
    (∫ w : Paths n j × (Fin n → ℝ), (pathOutput w.1 w.2 (unitAnchor v))^2
      ∂networkLaw n j) ≤ 2 / (n : ℝ) := by
  rw [(pathOutput_sq_mean (j := j) hn (unitAnchor v)).2]
  exact mul_le_of_le_one_right (by positivity) (unitAnchor_energy_le v)

theorem pathOutput_unitAnchor {n j : ℕ} (w : Paths n j × (Fin n → ℝ)) (v : Vec n) :
    pathOutput w.1 w.2 (unitAnchor v) = pathOutput w.1 w.2 v / ‖v‖ := by
  rw [pathOutput, unitAnchor, runPath_smul _ _ _ _ (by positivity), readout_smul]
  exact (div_eq_mul_inv _ _).symm.trans (mul_comm _ _) |>.symm


theorem pathOutput_scaled_gain {n j : ℕ} (w : Paths n j × (Fin n → ℝ)) (v : Vec n)
    (c : ℝ) (hc : 0 ≤ c) :
    pathOutput w.1 w.2 (c • v) = pathOutput w.1 w.2 (unitAnchor v) * ‖c • v‖ := by
  rw [pathOutput_unitAnchor, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  by_cases h : v = 0
  · simp [h, pathOutput, runPath_zero, readout]
  · rw [show pathOutput w.1 w.2 (c • v) = c * pathOutput w.1 w.2 v by
      unfold pathOutput; rw [runPath_smul _ _ _ _ hc, readout_smul]]
    field_simp [norm_ne_zero_iff.mpr h]

/-- At a middle block, compare the true test length and the length of the
rescaled anchor. The final shared tail contributes exactly one readout gain. -/
theorem proxy_block_difference {n k j : ℕ} (z : StatePair n) (p : Paths n k)
    (w : Paths n j × (Fin n → ℝ)) :
    let u := runPath z.1 k p
    let v := runPath z.2 k p
    let b := runPath (matchPair z).2 k p
    stateProxy w.1 w.2 (u,v) -
        stateProxy (appendPath k p j w.1) w.2 z =
      pathOutput w.1 w.2 (unitAnchor v) * (‖u‖ - ‖b‖) := by
  dsimp only
  rw [stateProxy_matched, stateProxy_matched]
  change pathOutput w.1 w.2 (matchPair (runPath z.1 k p, runPath z.2 k p)).2 -
    readout w.2 (runPath (matchPair z).2 (k+j) (appendPath k p j w.1)) = _
  rw [runPath_append]
  let u := runPath z.1 k p
  let v := runPath z.2 k p
  let b := runPath (matchPair z).2 k p
  change pathOutput w.1 w.2 (matchPair (u,v)).2 - pathOutput w.1 w.2 b = _
  have hb : b = (‖z.1‖/‖z.2‖) • v := by
    by_cases h : z.2 = 0
    · simp [b,matchPair,h,runPath_zero]
    · simp only [b,matchPair,h,if_false]
      exact runPath_smul _ _ _ _ (by positivity)
  have hp : pathOutput w.1 w.2 b = pathOutput w.1 w.2 (unitAnchor v) * ‖b‖ := by
    rw [hb]
    exact pathOutput_scaled_gain w v _ (by positivity)
  rw [hp]
  suffices h : pathOutput w.1 w.2 (matchPair (u,v)).2 =
      pathOutput w.1 w.2 (unitAnchor v) * ‖u‖ by
    rw [h]; ring
  by_cases h : v = 0
  · simp [matchPair,h,unitAnchor,pathOutput,runPath_zero,readout]
  · simp only [matchPair,h,if_false]
    rw [pathOutput_scaled_gain w v _ (by positivity),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖u‖/‖v‖),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]


theorem weighted_gain_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n j : ℕ} (hn : 0 < n) (v : Ω → Vec n) (r : Ω → ℝ)
    (hv : Measurable v) (hr : Measurable r) (hi : Integrable (fun x => (r x)^2) μ) :
    Integrable (fun z : Ω × (Paths n j × (Fin n → ℝ)) =>
      (pathOutput z.2.1 z.2.2 (unitAnchor (v z.1)) * r z.1)^2)
      (μ.prod (networkLaw n j)) ∧
    (∫ z : Ω × (Paths n j × (Fin n → ℝ)),
        (pathOutput z.2.1 z.2.2 (unitAnchor (v z.1)) * r z.1)^2
        ∂μ.prod (networkLaw n j)) ≤ (2 / (n : ℝ)) * ∫ x, (r x)^2 ∂μ := by
  let ν := networkLaw n j
  haveI : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  haveI : IsProbabilityMeasure ν := by unfold ν networkLaw; infer_instance
  let F (z : Ω × (Paths n j × (Fin n → ℝ))) :=
    (r z.1)^2 * (pathOutput z.2.1 z.2.2 (unitAnchor (v z.1)))^2
  have hU : Measurable (unitAnchor (n := n)) := by unfold unitAnchor; fun_prop
  let H (z : Ω × (Paths n j × (Fin n → ℝ))) : Vec n :=
    runPath (unitAnchor (v z.1)) j z.2.1
  have hH : Measurable H :=
    (runPath_measurable j).comp (((hU.comp hv).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have hF : Measurable F := by
    have h : Measurable (fun z : Ω × (Paths n j × (Fin n → ℝ)) =>
        readout z.2.2 (H z)) := by unfold readout; fun_prop
    exact ((hr.comp measurable_fst).pow_const 2).mul (h.pow_const 2)
  have ha (x : Ω) := pathOutput_sq_mean (n := n) (j := j) hn (unitAnchor (v x))
  have hI : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x => (ha x).1.const_mul ((r x)^2),?_⟩
    have eq (x : Ω) (w : Paths n j × (Fin n → ℝ)) : ‖F (x,w)‖ = F (x,w) :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [eq]
    have hval (x : Ω) : (∫ w, F (x,w) ∂ν) =
        (r x)^2 * ((2 / (n : ℝ)) * ‖unitAnchor (v x)‖^2) := by
      change (∫ w : Paths n j × (Fin n → ℝ), (r x)^2 * (pathOutput w.1 w.2 (unitAnchor (v x)))^2 ∂ν) = _
      rw [integral_const_mul]
      congr 1
      exact (ha x).2
    simp_rw [hval]
    apply (hi.const_mul (2 / (n : ℝ))).mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (unitAnchor_energy_le (v x))
      (show 0 ≤ 2/(n:ℝ) by positivity)
    rw [mul_one] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (r x))]
  have hpoint (z : Ω × (Paths n j × (Fin n → ℝ))) :
      (pathOutput z.2.1 z.2.2 (unitAnchor (v z.1)) * r z.1)^2 = F z := by
    unfold F; ring
  simp_rw [hpoint]
  refine ⟨hI,?_⟩
  change (∫ z, F z ∂μ.prod ν) ≤ _
  rw [integral_prod _ hI, ← integral_const_mul]
  refine integral_mono hI.integral_prod_left (hi.const_mul _) ?_
  intro x
  change (∫ w : Paths n j × (Fin n → ℝ), (r x)^2 * (pathOutput w.1 w.2 (unitAnchor (v x)))^2 ∂ν) ≤ (2 / (n : ℝ)) * (r x)^2
  rw [integral_const_mul]
  rw [mul_comm (2 / (n : ℝ))]
  exact mul_le_mul_of_nonneg_left (gain_sq_le (j := j) hn _) (sq_nonneg _)

#print axioms pathOutput_sq_mean
#print axioms gain_sq_le
#print axioms proxy_block_difference
#print axioms weighted_gain_sq_le
end
end AnchorSampling
