import Supporting.OrdinaryRisk
import Supporting.AnchorExtinction

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def discardPair {n : ℕ} (z : StatePair n) : StatePair n :=
  (if z.2 = 0 then z.1 else 0, 0)

theorem discardPair_measurable (n : ℕ) : Measurable (discardPair (n := n)) :=
  (Measurable.ite ((measurableSet_singleton (0 : Vec n)).preimage measurable_snd)
    measurable_fst measurable_const).prodMk measurable_const

def compareOutput {n j : ℕ} (z : StatePair n) (w : Paths n j × (Fin n → ℝ)) : ℝ :=
  pathOutput w.1 w.2 z.1 - pathOutput w.1 w.2 z.2

theorem path_pair_readout_map {n j : ℕ} (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (a : StatePair n → StatePair n) (ha : Measurable a) :
    MeasurePreserving
      (fun z : StatePair n × (Paths n j × (Fin n → ℝ)) => (runPathPair j (a z.1,z.2.1),z.2.2))
      (μ.prod (networkLaw n j))
      ((pairLaw (μ.map a) j).prod (readoutLaw n)) := by
  let W := readoutLaw n
  let T := pathLaw n j
  haveI : IsProbabilityMeasure W := by unfold W readoutLaw; infer_instance
  let E : (StatePair n × (Paths n j × (Fin n → ℝ))) ≃ᵐ
      ((StatePair n × Paths n j) × (Fin n → ℝ)) := MeasurableEquiv.prodAssoc.symm
  have hE : MeasurePreserving E (μ.prod (T.prod W)) ((μ.prod T).prod W) :=
    (measurePreserving_prodAssoc μ T W).symm
  have hA : MeasurePreserving a μ (μ.map a) := ⟨ha,rfl⟩
  haveI : IsProbabilityMeasure (μ.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hP : MeasurePreserving (runPathPair (n := n) j) ((μ.map a).prod T) (pairLaw (μ.map a) j) :=
    ⟨runPathPair_measurable j,path_pushforward (μ.map a) j⟩
  exact ((hP.comp (hA.prod (MeasurePreserving.id T))).prod (MeasurePreserving.id W)).comp hE

theorem compareOutput_integral {n j : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ] (a : StatePair n → StatePair n) (ha : Measurable a)
    (hl : Integrable (fun z : StatePair n => ‖z.1‖^2) (μ.map a))
    (hr : Integrable (fun z : StatePair n => ‖z.2‖^2) (μ.map a)) :
    Integrable (fun z : StatePair n × (Paths n j × (Fin n → ℝ)) => compareOutput (a z.1) z.2 ^ 2)
      (μ.prod (networkLaw n j)) ∧
    (∫ z : StatePair n × (Paths n j × (Fin n → ℝ)), compareOutput (a z.1) z.2 ^ 2
      ∂μ.prod (networkLaw n j)) =
    ∫ z : StatePair n × (Fin n → ℝ), (readout z.2 z.1.1 - readout z.2 z.1.2)^2
      ∂(pairLaw (μ.map a) j).prod (readoutLaw n) := by
  let f (z : StatePair n × (Fin n → ℝ)) := (readout z.2 z.1.1 - readout z.2 z.1.2)^2
  have hf : Measurable f := by dsimp [f,readout]; fun_prop
  haveI : IsProbabilityMeasure (μ.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  obtain ⟨hP,hQ,_,_⟩ := pairLaw_marginal_moments hn (μ.map a) j hl hr
  have hi := outside_readout_integrable hn (pairLaw (μ.map a) j) hP hQ
  have H := path_pair_readout_map (j := j) μ a ha
  refine ⟨H.integrable_comp_of_integrable hi,?_⟩
  have e := integral_map (f := f) (μ := μ.prod (networkLaw n j)) H.measurable.aemeasurable hf.aestronglyMeasurable
  rw [H.map_eq] at e
  exact e.symm

theorem terminal_sq_decomposition {n j : ℕ} (z : StatePair n)
    (w : Paths n j × (Fin n → ℝ)) :
    (pathOutput w.1 w.2 z.1 - stateProxy w.1 w.2 z)^2 =
    compareOutput (matchPair z) w ^ 2 + compareOutput (discardPair z) w ^ 2 := by
  rw [stateProxy_matched]
  by_cases h : z.2 = 0
  · simp [compareOutput, matchPair, discardPair, h, pathOutput, runPath_zero, readout]
  · simp [compareOutput, matchPair, discardPair, h, pathOutput, runPath_zero, readout]

theorem discard_fst_sq {n : ℕ} (z : StatePair n) : ‖(discardPair z).1‖^2 = lostEnergy z := by
  by_cases h : z.2 = 0 <;> simp [discardPair,lostEnergy,h]

theorem discard_readout {n j : ℕ} (hn : 0 < n) (P : Measure (StatePair n))
    [IsProbabilityMeasure P] (hi : Integrable (fun z : StatePair n => ‖z.1‖^2) P) :
    Integrable (fun z : StatePair n × (Paths n j × (Fin n → ℝ)) =>
      compareOutput (discardPair z.1) z.2 ^ 2) (P.prod (networkLaw n j)) ∧
    (∫ z : StatePair n × (Paths n j × (Fin n → ℝ)), compareOutput (discardPair z.1) z.2 ^ 2
      ∂P.prod (networkLaw n j)) = (2 / (n : ℝ)) * ∫ z, lostEnergy z ∂P := by
  let a := discardPair (n := n)
  have ha := discardPair_measurable n
  haveI : IsProbabilityMeasure (P.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hI : Integrable (lostEnergy (n := n)) P := by
    apply hi.mono' (lostEnergy_measurable n).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lostEnergy_nonneg _)]
      exact lostEnergy_le _
  have hl : Integrable (fun z : StatePair n => ‖z.1‖^2) (P.map a) := by
    apply (integrable_map_measure (by fun_prop) ha.aemeasurable).2
    simpa [Function.comp_def, a, discard_fst_sq] using hI
  have hr : Integrable (fun z : StatePair n => ‖z.2‖^2) (P.map a) := by
    apply (integrable_map_measure (by fun_prop) ha.aemeasurable).2
    simp [Function.comp_def, a, discardPair]
  obtain ⟨I, h⟩ := compareOutput_integral (j := j) hn P a ha hl hr
  refine ⟨I,?_⟩
  rw [h]
  have hz : ∀ᵐ z : StatePair n ∂pairLaw (P.map a) j, z.2 = 0 := by
    have hmap := Measure.map_prod_map P (pathLaw n j) (f := a) ha (measurable_id (α := Paths n j))
    rw [Measure.map_id] at hmap
    rw [← path_pushforward (P.map a) j, hmap,
      Measure.map_map (runPathPair_measurable j) (ha.prodMap measurable_id)]
    apply (ae_map_iff ((runPathPair_measurable j).comp (ha.prodMap measurable_id)).aemeasurable
      ((measurableSet_singleton (0 : Vec n)).preimage measurable_snd)).2
    exact ae_of_all _ fun z => by
      change runPath (0 : Vec n) j z.2 = 0
      exact runPath_zero _ _
  have hW : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  haveI : IsProbabilityMeasure (readoutLaw n) := hW
  have hza : ∀ᵐ z : StatePair n × (Fin n → ℝ) ∂(pairLaw (P.map a) j).prod (readoutLaw n), z.1.2 = 0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0 : Vec n)).preimage
      (measurable_snd.comp measurable_fst))).2 (hz.mono fun _ hx => ae_of_all _ fun _ => hx)
  rw [integral_congr_ae (show (fun z : StatePair n × (Fin n → ℝ) =>
      (readout z.2 z.1.1 - readout z.2 z.1.2)^2) =ᵐ[(pairLaw (P.map a) j).prod (readoutLaw n)]
        (fun z => (readout z.2 z.1.1)^2) from by
          filter_upwards [hza] with z hz'
          simp [hz',readout])]
  obtain ⟨hF,_,hmean,_⟩ := pairLaw_marginal_moments hn (P.map a) j hl hr
  rw [readout_sq_prod _ hn Prod.fst measurable_fst hF,hmean,
    integral_map ha.aemeasurable (by fun_prop)]
  simp [a, discard_fst_sq]


theorem terminal_error_bound {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun z : StatePair n => ‖z.1‖^2) μ)
    (hv : Integrable (fun z : StatePair n => ‖z.2‖^2) μ)
    (huN : (∫ z : StatePair n, ‖z.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ z : StatePair n, ‖z.2‖^2 ∂μ) ≤ n)
    (hlive : ∀ᵐ z : StatePair n ∂μ, z.2 ≠ 0) (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    Integrable (fun z : StatePair n × (Paths n j × (Fin n → ℝ)) =>
      (pathOutput z.2.1 z.2.2 z.1.1 - stateProxy z.2.1 z.2.2 z.1)^2)
      ((pairLaw μ d).prod (networkLaw n j)) ∧
    (∫ z : StatePair n × (Paths n j × (Fin n → ℝ)),
        (pathOutput z.2.1 z.2.2 z.1.1 - stateProxy z.2.1 z.2.2 z.1)^2
        ∂(pairLaw μ d).prod (networkLaw n j)) ≤
      10880 / ((n:ℝ)*(d:ℝ)*angConst^2) + 4 * (2 / ((j : ℝ) * angConst))^2 +
      2 * (d:ℝ) * (1/2:ℝ)^(n-1) := by
  have hn' : 0 < n := by omega
  let P := pairLaw μ d
  have ⟨hi,_,_,_⟩ := pairLaw_marginal_moments hn' μ d hu hv
  have ⟨il,ir,_,_⟩ := split_moment_control P hi
  have ⟨iM,hM⟩ := compareOutput_integral (j := j) hn' P matchPair (matchPair_measurable n) il ir
  have ⟨iD,hD⟩ := discard_readout (j := j) hn' P hi
  simp_rw [terminal_sq_decomposition]
  refine ⟨iM.add iD,?_⟩
  rw [integral_add iM iD,hM,hD]
  have h₁ := matched_readout_error hn μ hu hv huN hvN d j hd hj
  have hl := depth_lostEnergy hn' μ d hu hv hlive
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have h₂ : 2 / (n:ℝ) * (∫ z, lostEnergy z ∂P) ≤ 2*(d:ℝ)*(1/2:ℝ)^(n-1) := by
    calc
      _ ≤ 2 / (n:ℝ) * ((d:ℝ)*(1/2:ℝ)^(n-1)*(n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hl.trans (mul_le_mul_of_nonneg_left huN (by positivity))
      _ = _ := by field_simp
  exact add_le_add h₁ h₂

#print axioms compareOutput_integral
#print axioms terminal_sq_decomposition
#print axioms discard_readout
#print axioms terminal_error_bound
end
end AnchorSampling
