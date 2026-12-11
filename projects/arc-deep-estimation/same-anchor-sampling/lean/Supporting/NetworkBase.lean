import Supporting.RiskTransport

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem annealed_pair_variance {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) (ν : Measure W) [IsProbabilityMeasure μ] [SFinite ν]
    (F : Ω × W → ℝ) (hf : ∀ w, MemLp (fun x => F (x,w)) 2 μ)
    (hi : Integrable (fun z : (Ω × Ω) × W => (F (z.1.1,z.2)-F (z.1.2,z.2))^2)
      ((μ.prod μ).prod ν)) :
    Integrable (fun w => variance (fun x => F (x,w)) μ) ν ∧
    (∫ z : (Ω × Ω) × W, (F (z.1.1,z.2)-F (z.1.2,z.2))^2 ∂(μ.prod μ).prod ν) =
      2 * ∫ w, variance (fun x => F (x,w)) μ ∂ν := by
  let G (z : (Ω × Ω) × W) := (F (z.1.1,z.2)-F (z.1.2,z.2))^2
  have e (w : W) : (∫ z, G (z,w) ∂μ.prod μ) = 2 * variance (fun x => F (x,w)) μ :=
    double_variance (hf w)
  have iV := hi.integral_prod_right
  change Integrable (fun w => ∫ z, G (z,w) ∂μ.prod μ) ν at iV
  simp_rw [e] at iV
  refine ⟨?_,?_⟩
  · have h := iV.const_mul ((1:ℝ)/2)
    exact h.congr (ae_of_all _ fun w => by dsimp; ring)
  · rw [integral_prod_symm _ hi]
    change (∫ w, ∫ z, G (z,w) ∂μ.prod μ ∂ν) = _
    simp_rw [e]
    rw [integral_const_mul]

theorem actual_base_variance {n : ℕ} (hn : 2 ≤ n) (y : Vec n) (j : ℕ) :
    let ν := stdInputLaw n
    let R (w : Paths n (1+j) × (Fin n → ℝ)) (x : Vec n) := cachedProxy w y x 1
    Integrable (fun w => variance (R w) ν) (networkLaw n (1+j)) ∧
    (∫ w, variance (R w) ν ∂networkLaw n (1+j)) ≤ 2728 / (n:ℝ) := by
  let ν := stdInputLaw n
  let P := ν.prod ν
  let T := pathLaw n 1
  let W := networkLaw n j
  haveI : IsProbabilityMeasure W := networkLaw_probability n j
  haveI : IsProbabilityMeasure (networkLaw n (1+j)) := networkLaw_probability n (1+j)
  let D (z : StatePair n × Paths n 1) : StatePair n × Vec n :=
    (runPathPair 1 z, runPath y 1 z.2)
  have hD : Measurable D := (runPathPair_measurable 1).prodMk
    ((runPath_measurable 1).comp ((measurable_const (a := y)).prodMk measurable_snd))
  let U := (P.prod T).map D
  haveI : IsProbabilityMeasure U := Measure.isProbabilityMeasure_map hD.aemeasurable
  have hDU : MeasurePreserving D (P.prod T) U := ⟨hD,rfl⟩
  have hU : U.map Prod.fst = pairLaw P 1 := by
    unfold U
    rw [Measure.map_map measurable_fst hD]
    exact path_pushforward P 1
  let F (z : Vec n × (Paths n (1+j) × (Fin n → ℝ))) := cachedProxy z.2 y z.1 1
  have hFM : Measurable F := cachedProxy_measurable y 1
  let H (z : StatePair n × (Paths n (1+j) × (Fin n → ℝ))) :=
    (F (z.1.1,z.2)-F (z.1.2,z.2))^2
  have hHM : Measurable H := ((hFM.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
    (hFM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  obtain ⟨iT,bT⟩ := base_two_input_comparison (j := j) hn U hU
  let a (z : (StatePair n × Paths n 1) × (Paths n j × (Fin n → ℝ))) := (D z.1,z.2)
  have ha : MeasurePreserving a ((P.prod T).prod W) (U.prod W) :=
    hDU.prod (MeasurePreserving.id _)
  let b (z : (StatePair n × Paths n 1) × (Paths n j × (Fin n → ℝ))) :=
    (z.1.1,(appendPath 1 z.1.2 j z.2.1,z.2.2))
  have hb : MeasurePreserving b ((P.prod T).prod W) (P.prod (networkLaw n (1+j))) :=
    ((MeasurePreserving.id _).prod (joinNetwork_preserving (n := n) (d := 1) (j := j))).comp
      (measurePreserving_prodAssoc P T W)
  let G (z : (StatePair n × Vec n) × (Paths n j × (Fin n → ℝ))) :=
    (stateProxy z.2.1 z.2.2 (z.1.1.1,z.1.2) - stateProxy z.2.1 z.2.2 (z.1.1.2,z.1.2))^2
  have hEq (z : (StatePair n × Paths n 1) × (Paths n j × (Fin n → ℝ))) :
      H (b z) = G (a z) := by
    dsimp [H,F,b,G,a,D,runPathPair]
    simp only [cachedProxy_append]
  have hIa : Integrable (G ∘ a) ((P.prod T).prod W) := ha.integrable_comp_of_integrable iT
  have hIb : Integrable (H ∘ b) ((P.prod T).prod W) := by
    simpa only [Function.comp_def,hEq] using hIa
  obtain ⟨hi,he⟩ := risk_transport _ _ b hb H hHM hIb
  rw [integral_congr_ae (ae_of_all _ hEq)] at he
  have hInt := integral_map (f := G) (μ := (P.prod T).prod W) ha.measurable.aemeasurable
    (ha.map_eq.symm ▸ iT.aestronglyMeasurable)
  rw [ha.map_eq] at hInt
  have hh (w : Paths n (1+j) × (Fin n → ℝ)) : MemLp (fun x => F (x,w)) 2 ν :=
    cachedProxy_memLp _ _ _ _ (stdInput_energy n).1
  obtain ⟨hV,eV⟩ := annealed_pair_variance ν (networkLaw n (1+j)) F hh hi
  refine ⟨hV,?_⟩
  change (∫ z, H z ∂P.prod (networkLaw n (1+j))) = _ at eV
  rw [he,← hInt] at eV
  change (∫ z, G z ∂U.prod W) ≤ _ at bT
  linarith only [eV,bT,show 5456/(n:ℝ) = 2*(2728/(n:ℝ)) by ring]

#print axioms actual_base_variance
end
end AnchorSampling
