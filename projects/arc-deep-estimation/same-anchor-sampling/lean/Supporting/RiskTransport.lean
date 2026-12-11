import Supporting.CachedProxy
import Supporting.TerminalError
import Supporting.MiddleError
import Supporting.BaseError

namespace AnchorSampling
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory
noncomputable section

def anchorPairLaw {n : ℕ} (y : Vec n) : Measure (StatePair n) :=
  (stdInputLaw n).map (fun x => (x,y))

instance anchorPair_probability {n : ℕ} (y : Vec n) : IsProbabilityMeasure (anchorPairLaw y) :=
  Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

theorem anchorPair_laws {n : ℕ} (y : Vec n) (hy : y ≠ 0) :
    Integrable (fun x : StatePair n => ‖x.1‖^2) (anchorPairLaw y) ∧
    Integrable (fun x : StatePair n => ‖x.2‖^2) (anchorPairLaw y) ∧
    (∫ x : StatePair n, ‖x.1‖^2 ∂anchorPairLaw y) = (n:ℝ) ∧
    (∫ x : StatePair n, ‖x.2‖^2 ∂anchorPairLaw y) = ‖y‖^2 ∧
    (∀ᵐ x : StatePair n ∂anchorPairLaw y, x.2 ≠ 0) := by
  let f : Vec n → StatePair n := fun x => (x,y)
  have hm : Measurable f := measurable_id.prodMk measurable_const
  have hl : Measurable (fun x : StatePair n => ‖x.1‖^2) := by fun_prop
  have hr : Measurable (fun x : StatePair n => ‖x.2‖^2) := by fun_prop
  change Integrable _ ((stdInputLaw n).map f) ∧ Integrable _ ((stdInputLaw n).map f) ∧
    (∫ x : StatePair n, ‖x.1‖^2 ∂(stdInputLaw n).map f) = _ ∧
    (∫ x : StatePair n, ‖x.2‖^2 ∂(stdInputLaw n).map f) = _ ∧ _
  refine ⟨(integrable_map_measure hl.aestronglyMeasurable hm.aemeasurable).2 (stdInput_energy n).1,
    (integrable_map_measure hr.aestronglyMeasurable hm.aemeasurable).2 (show Integrable (fun _ : Vec n => ‖y‖^2) (stdInputLaw n) from integrable_const _),?_,?_,?_⟩
  · rw [integral_map hm.aemeasurable hl.aestronglyMeasurable]
    exact (stdInput_energy n).2
  · rw [integral_map hm.aemeasurable hr.aestronglyMeasurable]
    simp [f]
  · apply (ae_map_iff hm.aemeasurable ((measurableSet_singleton (0 : Vec n)).preimage measurable_snd).compl).2
    exact ae_of_all _ fun _ => hy

theorem anchoredPrefix_preserving {n : ℕ} (y : Vec n) (d : ℕ) :
    MeasurePreserving
      (fun z : Vec n × Paths n d => (runPath z.1 d z.2,runPath y d z.2))
      ((stdInputLaw n).prod (pathLaw n d)) (pairLaw (anchorPairLaw y) d) := by
  let f : Vec n → StatePair n := fun x => (x,y)
  have h : MeasurePreserving f (stdInputLaw n) (anchorPairLaw y) :=
    ⟨measurable_id.prodMk measurable_const,rfl⟩
  have e : MeasurePreserving (runPathPair d)
    ((anchorPairLaw y).prod (pathLaw n d)) (pairLaw (anchorPairLaw y) d) :=
    ⟨runPathPair_measurable d,path_pushforward (anchorPairLaw y) d⟩
  exact e.comp (h.prod (MeasurePreserving.id _))

theorem joinNetwork_preserving {n d j : ℕ} :
    MeasurePreserving
      (fun z : Paths n d × (Paths n j × (Fin n → ℝ)) => (appendPath d z.1 j z.2.1,z.2.2))
      ((pathLaw n d).prod (networkLaw n j)) (networkLaw n (d+j)) := by
  haveI : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  let e : (Paths n d × (Paths n j × (Fin n → ℝ))) ≃ᵐ
      ((Paths n d × Paths n j) × (Fin n → ℝ)) := MeasurableEquiv.prodAssoc.symm
  have hE : MeasurePreserving e ((pathLaw n d).prod (networkLaw n j))
      (((pathLaw n d).prod (pathLaw n j)).prod (readoutLaw n)) :=
    (measurePreserving_prodAssoc (pathLaw n d) (pathLaw n j) (readoutLaw n)).symm
  exact ((appendPath_preserving d j).prod (MeasurePreserving.id _)).comp hE

theorem cachedProxy_measurable {n D : ℕ} (y : Vec n) (d : ℕ) :
    Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => cachedProxy z.2 y z.1 d) := by
  by_cases hd : d ≤ D
  · simp only [cachedProxy, dif_pos hd]
    let p (z : Vec n × (Paths n D × (Fin n → ℝ))) := prefixPath d D z.2.1 hd
    have hp : Measurable p := (prefixPath_measurable d D hd).comp (measurable_fst.comp measurable_snd)
    have hx : Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => runPath z.1 d (p z)) :=
      (runPath_measurable (n := n) d).comp (measurable_fst.prodMk hp)
    have ha : Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => runPath y d (p z)) :=
      (runPath_measurable (n := n) d).comp (measurable_const (a := y) |>.prodMk hp)
    have hw : Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => runPath y D z.2.1) :=
      (runPath_measurable (n := n) D).comp
      ((measurable_const (a := y)).prodMk (measurable_fst.comp measurable_snd))
    have hc : Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => pathOutput z.2.1 z.2.2 y) := by
      unfold pathOutput readout
      exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hw))
    exact (hx.norm.div ha.norm).mul hc
  · simp [cachedProxy, hd]

theorem cachedOutput_measurable {n D : ℕ} :
    Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => pathOutput z.2.1 z.2.2 z.1) := by
  have hs : Measurable (fun z : Vec n × (Paths n D × (Fin n → ℝ)) => runPath z.1 D z.2.1) :=
    (runPath_measurable (n := n) D).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold pathOutput readout
  exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp
    (measurable_snd.comp measurable_snd)).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hs))

theorem risk_transport {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (f : Ω → Ω') (hp : MeasurePreserving f P Q)
    (g : Ω' → ℝ) (hg : Measurable g) (hI : Integrable (g ∘ f) P) :
    Integrable g Q ∧ (∫ z, g z ∂Q) = ∫ z, g (f z) ∂P := by
  rw [← hp.map_eq]
  exact ⟨(integrable_map_measure hg.aestronglyMeasurable hp.measurable.aemeasurable).2 hI,
    integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable⟩

theorem annealed_var_le_second {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) (ν : Measure W) [IsProbabilityMeasure μ] [SFinite ν]
    (F : Ω × W → ℝ) (hfm : Measurable F) (hf : ∀ w, MemLp (fun x => F (x,w)) 2 μ)
    (hi : Integrable (fun z => (F z)^2) (μ.prod ν)) :
    Integrable (fun w => variance (fun x => F (x,w)) μ) ν ∧
    (∫ w, variance (fun x => F (x,w)) μ ∂ν) ≤ ∫ z, (F z)^2 ∂μ.prod ν := by
  let u (w : W) := ∫ x, (F (x,w))^2 ∂μ
  let m (w : W) := ∫ x, F (x,w) ∂μ
  let v (w : W) := variance (fun x => F (x,w)) μ
  have hu : Integrable u ν := hi.integral_prod_right
  have hv (w : W) : v w = u w - (m w)^2 := variance_eq_sub (hf w)
  have hm : AEStronglyMeasurable m ν := hfm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hvm : AEStronglyMeasurable v ν := by
    rw [show v = fun w => u w-(m w)^2 from funext hv]
    exact hu.aestronglyMeasurable.sub (hm.fun_pow 2)
  have hle (w : W) : v w ≤ u w := by rw [hv]; exact sub_le_self _ (sq_nonneg _)
  have hIv : Integrable v ν := hu.mono' hvm (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]; exact hle w)
  refine ⟨hIv,?_⟩
  rw [integral_prod_symm _ hi]
  exact integral_mono hIv hu hle

theorem networkLaw_probability (n j : ℕ) : IsProbabilityMeasure (networkLaw n j) := by
  haveI : IsProbabilityMeasure (readoutLaw n) := by unfold readoutLaw; infer_instance
  unfold networkLaw
  infer_instance

#print axioms anchoredPrefix_preserving
#print axioms annealed_var_le_second
end
end AnchorSampling
