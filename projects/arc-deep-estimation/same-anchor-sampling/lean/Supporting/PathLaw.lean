import Supporting.MatchedReadout

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def Paths (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => Paths n d × Weights n

instance pathsMeasurable (n d : ℕ) : MeasurableSpace (Paths n d) := by
  induction d with
  | zero => change MeasurableSpace Unit; infer_instance
  | succ d hd => change MeasurableSpace (Paths n d × Weights n); infer_instance

def pathLaw (n : ℕ) : (d : ℕ) → Measure (Paths n d)
  | 0 => Measure.dirac ()
  | d+1 => (pathLaw n d).prod (heLaw n)

instance pathLaw_probability (n d : ℕ) : IsProbabilityMeasure (pathLaw n d) := by
  induction d with
  | zero => change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  | succ d hd => change IsProbabilityMeasure ((pathLaw n d).prod (heLaw n)); infer_instance

def runPath {n : ℕ} (u : Vec n) : (d : ℕ) → Paths n d → Vec n
  | 0, _ => u
  | d+1, w => fresh w.2 (runPath u d w.1)

theorem runPath_measurable {n : ℕ} (d : ℕ) :
    Measurable (fun x : Vec n × Paths n d => runPath x.1 d x.2) := by
  induction d with
  | zero => exact measurable_fst
  | succ d ih =>
    let f (x : Vec n × (Paths n d × Weights n)) : Vec n := runPath x.1 d x.2.1
    have hf : Measurable f := ih.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h : Measurable (fun x : Vec n × (Paths n d × Weights n) => fresh x.2.2 (f x)) := by
      unfold fresh
      fun_prop
    exact h

def runPathPair {n : ℕ} (d : ℕ) (w : StatePair n × Paths n d) : StatePair n :=
  (runPath w.1.1 d w.2, runPath w.1.2 d w.2)

theorem runPathPair_measurable {n : ℕ} (d : ℕ) : Measurable (runPathPair (n := n) d) := by
  unfold runPathPair
  exact ((runPath_measurable d).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((runPath_measurable d).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem path_pushforward {n : ℕ} (μ : Measure (StatePair n)) [IsProbabilityMeasure μ] (d : ℕ) :
    ((μ.prod (pathLaw n d)).map (runPathPair d)) = pairLaw μ d := by
  induction d with
  | zero =>
    have he : runPathPair (n := n) 0 = Prod.fst := by
      funext x
      rfl
    rw [he]
    exact (measurePreserving_fst (μ := μ) (ν := pathLaw n 0)).map_eq
  | succ d ih =>
    let e : ((StatePair n × Paths n d) × Weights n) ≃ᵐ (StatePair n × (Paths n d × Weights n)) := MeasurableEquiv.prodAssoc
    have h := (measurePreserving_prodAssoc μ (pathLaw n d) (heLaw n)).map_eq
    change (μ.prod ((pathLaw n d).prod (heLaw n))).map (runPathPair (d+1)) =
      ((pairLaw μ d).prod (heLaw n)).map stepPair
    let f : (StatePair n × (Paths n d × Weights n)) → StatePair n := runPathPair (d+1)
    have hf : Measurable f := runPathPair_measurable (d+1)
    change (μ.prod ((pathLaw n d).prod (heLaw n))).map f = _
    have heq : ((μ.prod (pathLaw n d)).prod (heLaw n)).map e = _ := h
    rw [← heq, Measure.map_map hf e.measurable]
    rw [← ih]
    have hmap := Measure.map_prod_map (μ.prod (pathLaw n d)) (heLaw n) (runPathPair_measurable d) (measurable_id (α := Weights n))
    rw [Measure.map_id] at hmap
    rw [hmap]
    rw [Measure.map_map (stepPair_measurable n) ((runPathPair_measurable d).prodMap measurable_id)]
    congr 1

theorem runPath_zero {n : ℕ} (d : ℕ) (w : Paths n d) :
    runPath (0 : Vec n) d w = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change fresh w.2 (runPath 0 d w.1) = 0
    rw [ih, fresh_zero]

theorem runPath_smul {n : ℕ} (d : ℕ) (w : Paths n d) (u : Vec n) (c : ℝ) (hc : 0 ≤ c) :
    runPath (c • u) d w = c • runPath u d w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change fresh w.2 (runPath (c • u) d w.1) = c • fresh w.2 (runPath u d w.1)
    rw [ih, fresh_smul _ _ _ hc]

#print axioms path_pushforward
end
end AnchorSampling
