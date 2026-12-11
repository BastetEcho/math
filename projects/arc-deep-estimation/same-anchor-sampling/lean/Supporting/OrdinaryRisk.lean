import Supporting.FixedPath
import Supporting.BenchmarkPair
import Supporting.ActualPools

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem double_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ z : Ω × Ω, (f z.1 - f z.2)^2 ∂μ.prod μ) = 2 * variance f μ := by
  have hI := hf.integrable (by norm_num)
  have hz : (∫ z : Ω × Ω, f z.1 - f z.2 ∂μ.prod μ) = 0 := by
    rw [integral_sub (hI.comp_fst μ) (hI.comp_snd μ), integral_fun_fst, integral_fun_snd]
    simp
  have hv := variance_eq_integral (X := fun z : Ω × Ω => f z.1 - f z.2)
    (((hf.comp_fst μ).sub (hf.comp_snd μ)).aemeasurable)
  rw [hz] at hv
  simp only [sub_zero] at hv
  rw [← hv]
  simp_rw [sub_eq_add_neg]
  change variance (fun z : Ω × Ω => f z.1 + (-f) z.2) (μ.prod μ) = _
  rw [variance_add_prod hf hf.neg]
  simp [variance_neg, two_mul]

def networkLaw (n d : ℕ) : Measure (Paths n d × (Fin n → ℝ)) :=
  (pathLaw n d).prod (readoutLaw n)

def ordinaryRisk (n d m : ℕ) : ℝ :=
  ∫ w, variance (sampleMean (m := m) (pathOutput w.1 w.2))
    (Measure.pi fun _ : Fin m => stdInputLaw n) ∂networkLaw n d

theorem outside_readout_integrable {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [SFinite μ] (hl : Integrable (fun z : StatePair n => ‖z.1‖^2) μ)
    (hr : Integrable (fun z : StatePair n => ‖z.2‖^2) μ) :
    Integrable (fun z : StatePair n × (Fin n → ℝ) =>
        (readout z.2 z.1.1 - readout z.2 z.1.2)^2) (μ.prod (readoutLaw n)) := by
  simp_rw [readout_sub]
  let f (z : StatePair n × (Fin n → ℝ)) := (readout z.2 (z.1.1-z.1.2))^2
  have hfm : Measurable f := by dsimp [f,readout]; fun_prop
  have hdist : Integrable (fun z : StatePair n => ‖z.1-z.2‖^2) μ := by
    simp_rw [dist_sq_radial_gap]
    exact (radial_integrable_of_sq μ Prod.fst Prod.snd measurable_fst measurable_snd hl hr).add
      ((gap_integrable_of_sq μ Prod.fst Prod.snd measurable_fst measurable_snd hl hr).const_mul _)
  haveI : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  apply (integrable_prod_iff hfm.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · apply ae_of_all
    intro z
    change Integrable (fun w => (readout w (z.1-z.2))^2) (readoutLaw n)
    exact readout_sq_integrable hn _
  · simp_rw [show ∀ (z : StatePair n) (w : Fin n → ℝ), ‖f (z,w)‖ = (readout w (z.1-z.2))^2 from
        fun _ _ => Real.norm_of_nonneg (sq_nonneg _), readout_sq_mean hn]
    exact hdist.const_mul _

theorem ordinaryRisk_lower (n : ℕ) (hn : 2 ≤ n) (d m : ℕ) (hm : 0 < m) :
    1 / (((n : ℝ)+2)*(m:ℝ)) ≤ ordinaryRisk n d m := by
  have hn' : 0 < n := by omega
  let ν := stdInputLaw n
  let P := ν.prod ν
  let W := readoutLaw n
  let T := pathLaw n d
  let f (z : StatePair n × (Fin n → ℝ)) := (readout z.2 z.1.1 - readout z.2 z.1.2)^2
  have hf : Measurable f := by dsimp [f,readout]; fun_prop
  have hpair := path_pushforward P d
  haveI : IsProbabilityMeasure W := by unfold W readoutLaw; infer_instance
  have hy (x : Paths n d × (Fin n → ℝ)) : MemLp (pathOutput x.1 x.2) 2 ν :=
    pathOutput_memLp x.1 x.2 ν (stdInput_energy n).1
  let G (z : StatePair n × (Paths n d × (Fin n → ℝ))) :=
    f (runPathPair d (z.1,z.2.1),z.2.2)
  let E : ((StatePair n × Paths n d) × (Fin n → ℝ)) ≃ᵐ
      StatePair n × (Paths n d × (Fin n → ℝ)) := MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving E ((P.prod T).prod W) (P.prod (T.prod W)) :=
    measurePreserving_prodAssoc P T W
  let L (z : (StatePair n × Paths n d) × (Fin n → ℝ)) := (runPathPair d z.1,z.2)
  have hL : Measurable L := ((runPathPair_measurable d).comp measurable_fst).prodMk measurable_snd
  have hp : MeasurePreserving L ((P.prod T).prod W) ((pairLaw P d).prod W) := by
    refine ⟨hL,?_⟩
    have h := Measure.map_prod_map (P.prod T) W (runPathPair_measurable (n := n) d)
      (measurable_id (α := Fin n → ℝ))
    rw [Measure.map_id,hpair] at h
    exact h.symm
  obtain ⟨hl,hr,_,_⟩ := pairLaw_marginal_moments hn' P d
    ((stdInput_energy n).1.comp_fst ν) ((stdInput_energy n).1.comp_snd ν)
  have hi : Integrable f ((pairLaw P d).prod W) := outside_readout_integrable hn' (pairLaw P d) hl hr
  have hGP : Integrable G (P.prod (T.prod W)) := by
    have ht := hE.symm.integrable_comp_of_integrable (hp.integrable_comp_of_integrable hi)
    exact ht
  have hTransport : (∫ z, G z ∂P.prod (T.prod W)) = ∫ z, f z ∂(pairLaw P d).prod W := by
    rw [← hE.integral_comp' G]
    change (∫ z, f (L z) ∂(P.prod T).prod W) = _
    rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]
  have hfub := integral_prod_symm G hGP
  have hcond (w : Paths n d × (Fin n → ℝ)) :
      (∫ x, G (x,w) ∂P) = 2 * variance (pathOutput w.1 w.2) ν :=
    double_variance (hy w)
  simp_rw [hcond] at hfub
  rw [integral_const_mul] at hfub
  have hlower := ordinary_pair_readout_lower n hn d
  change 2 / ((n : ℝ)+2) ≤ (∫ z, f z ∂(pairLaw P d).prod W) at hlower
  rw [← hTransport, hfub] at hlower
  unfold ordinaryRisk
  have hvar (w : Paths n d × (Fin n → ℝ)) :
      variance (sampleMean (m := m) (pathOutput w.1 w.2))
        (Measure.pi fun _ : Fin m => stdInputLaw n) =
        variance (pathOutput w.1 w.2) ν / (m : ℝ) :=
    sampleMean_variance ν hm _ (hy w)
  simp_rw [hvar]
  rw [integral_div]
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show 1 / (((n:ℝ)+2)*(m:ℝ)) = (1 / ((n:ℝ)+2))/(m:ℝ) by simp [div_eq_mul_inv, mul_comm]]
  apply div_le_div_of_nonneg_right _ hmp.le
  change 1 / ((n : ℝ)+2) ≤ ∫ w, variance (pathOutput w.1 w.2) ν ∂T.prod W
  linarith only [hlower, show 2 * (1 / ((n:ℝ)+2)) = 2 / ((n:ℝ)+2) by ring]

#print axioms double_variance
#print axioms ordinaryRisk_lower
end
end AnchorSampling
