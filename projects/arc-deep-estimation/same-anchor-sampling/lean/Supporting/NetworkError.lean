import Supporting.RiskTransport

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

set_option maxHeartbeats 800000 in
theorem actual_terminal_variance {n : ℕ} (hn : 2 ≤ n) (y : Vec n) (hy : y ≠ 0)
    (hyN : ‖y‖^2 ≤ n) (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    let ν := stdInputLaw n
    let R (w : Paths n (d+j) × (Fin n → ℝ)) (x : Vec n) :=
      pathOutput w.1 w.2 x - cachedProxy w y x d
    Integrable (fun w => variance (R w) ν) (networkLaw n (d+j)) ∧
    (∫ w, variance (R w) ν ∂networkLaw n (d+j)) ≤
      10880 / ((n:ℝ)*(d:ℝ)*angConst^2) + 4 * (2 / ((j : ℝ) * angConst))^2 +
      2 * (d:ℝ) * (1/2:ℝ)^(n-1) := by
  let ν := stdInputLaw n
  let U := pairLaw (anchorPairLaw y) d
  let T := pathLaw n d
  let W := networkLaw n j
  haveI : IsProbabilityMeasure W := networkLaw_probability n j
  haveI : IsProbabilityMeasure (networkLaw n (d+j)) := networkLaw_probability n (d+j)
  let F (z : Vec n × (Paths n (d+j) × (Fin n → ℝ))) :=
    pathOutput z.2.1 z.2.2 z.1 - cachedProxy z.2 y z.1 d
  have hFM : Measurable F := cachedOutput_measurable.sub (cachedProxy_measurable y d)
  obtain ⟨iX,iY,mX,mY,hlive⟩ := anchorPair_laws y hy
  obtain ⟨iT,bT⟩ := terminal_error_bound hn (anchorPairLaw y) iX iY mX.le (mY.trans_le hyN) hlive d j hd hj
  let a (z : (Vec n × Paths n d) × (Paths n j × (Fin n → ℝ))) :=
    ((runPath z.1.1 d z.1.2,runPath y d z.1.2),z.2)
  have ha : MeasurePreserving a ((ν.prod T).prod W) (U.prod W) :=
    (anchoredPrefix_preserving y d).prod (MeasurePreserving.id _)
  let b (z : (Vec n × Paths n d) × (Paths n j × (Fin n → ℝ))) :
      Vec n × (Paths n (d+j) × (Fin n → ℝ)) :=
    (z.1.1,(appendPath d z.1.2 j z.2.1,z.2.2))
  have hb : MeasurePreserving b ((ν.prod T).prod W) (ν.prod (networkLaw n (d+j))) :=
    ((MeasurePreserving.id _).prod (joinNetwork_preserving (n := n) (d := d) (j := j))).comp
      (measurePreserving_prodAssoc ν T W)
  let G (z : StatePair n × (Paths n j × (Fin n → ℝ))) :=
    (pathOutput z.2.1 z.2.2 z.1.1 - stateProxy z.2.1 z.2.2 z.1)^2
  have hEq (z : (Vec n × Paths n d) × (Paths n j × (Fin n → ℝ))) :
      (F (b z))^2 = G (a z) := by
    dsimp [F,b,G,a]
    rw [cachedProxy_append]
    simp only [pathOutput,runPath_append]
  have hIa : Integrable (G ∘ a) ((ν.prod T).prod W) := ha.integrable_comp_of_integrable iT
  have hIb : Integrable ((fun z => (F z)^2) ∘ b) ((ν.prod T).prod W) := by
    simpa only [Function.comp_def,hEq] using hIa
  obtain ⟨hi,he⟩ := risk_transport _ _ b hb _ (hFM.pow_const 2) hIb
  rw [show (∫ z, (F (b z))^2 ∂(ν.prod T).prod W) = ∫ z, G (a z) ∂(ν.prod T).prod W
    from integral_congr_ae (ae_of_all _ hEq)] at he
  have hInt := integral_map (f := G) (μ := (ν.prod T).prod W) ha.measurable.aemeasurable
    (ha.map_eq.symm ▸ iT.aestronglyMeasurable)
  rw [ha.map_eq] at hInt
  have hh (w : Paths n (d+j) × (Fin n → ℝ)) : MemLp (fun x => F (x,w)) 2 ν := by
    have hpath : MemLp (pathOutput w.1 w.2) 2 ν :=
      pathOutput_memLp w.1 w.2 ν (stdInput_energy n).1
    have hproxy : MemLp (fun x => cachedProxy w y x d) 2 ν :=
      cachedProxy_memLp w y d ν (stdInput_energy n).1
    exact hpath.sub hproxy
  obtain ⟨hV,bV⟩ := annealed_var_le_second ν (networkLaw n (d+j)) F hFM hh hi
  refine ⟨hV, bV.trans ?_⟩
  rw [he,← hInt]
  exact bT

theorem actual_middle_variance {n : ℕ} (hn : 2 ≤ n) (y : Vec n) (hy : y ≠ 0)
    (hyN : ‖y‖^2 ≤ n) (d k j : ℕ) (hd : 0 < d) :
    let ν := stdInputLaw n
    let R (w : Paths n (d+k+j) × (Fin n → ℝ)) (x : Vec n) :=
      cachedProxy w y x (d+k) - cachedProxy w y x d
    Integrable (fun w => variance (R w) ν) (networkLaw n (d+k+j)) ∧
    (∫ w, variance (R w) ν ∂networkLaw n (d+k+j)) ≤ 10880 / ((n:ℝ)*(d:ℝ)*angConst^2) := by
  let ν := stdInputLaw n
  let U := pairLaw (anchorPairLaw y) d
  let T := pathLaw n d
  let S := pathLaw n k
  let W := networkLaw n j
  haveI : IsProbabilityMeasure W := networkLaw_probability n j
  haveI : IsProbabilityMeasure (networkLaw n (d+k+j)) := networkLaw_probability n (d+k+j)
  let F (z : Vec n × (Paths n (d+k+j) × (Fin n → ℝ))) :=
    cachedProxy z.2 y z.1 (d+k) - cachedProxy z.2 y z.1 d
  have hFM : Measurable F := (cachedProxy_measurable y (d+k)).sub (cachedProxy_measurable y d)
  obtain ⟨iX,iY,mX,mY,_⟩ := anchorPair_laws y hy
  obtain ⟨iT,bT⟩ := middle_error_bound hn (anchorPairLaw y) iX iY mX.le (mY.trans_le hyN) d k j hd
  let A := (Vec n × Paths n d) × Paths n k
  let a (z : A × (Paths n j × (Fin n → ℝ))) :=
    (((runPath z.1.1.1 d z.1.1.2,runPath y d z.1.1.2),z.1.2),z.2)
  have ha : MeasurePreserving a (((ν.prod T).prod S).prod W) ((U.prod S).prod W) :=
    ((anchoredPrefix_preserving y d).prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _)
  let c (z : A) : Vec n × Paths n (d+k) := (z.1.1,appendPath d z.1.2 k z.2)
  have hc : MeasurePreserving c ((ν.prod T).prod S) (ν.prod (pathLaw n (d+k))) :=
    ((MeasurePreserving.id _).prod (appendPath_preserving d k)).comp
      (measurePreserving_prodAssoc ν T S)
  let b (z : A × (Paths n j × (Fin n → ℝ))) :=
    (z.1.1.1,(appendPath (d+k) (appendPath d z.1.1.2 k z.1.2) j z.2.1,z.2.2))
  have hb : MeasurePreserving b (((ν.prod T).prod S).prod W) (ν.prod (networkLaw n (d+k+j))) :=
    (((MeasurePreserving.id _).prod (joinNetwork_preserving (n := n) (d := d+k) (j := j))).comp
      (measurePreserving_prodAssoc ν (pathLaw n (d+k)) W)).comp
      (hc.prod (MeasurePreserving.id _))
  let G (z : (StatePair n × Paths n k) × (Paths n j × (Fin n → ℝ))) :=
    (stateProxy z.2.1 z.2.2 (runPath z.1.1.1 k z.1.2,runPath z.1.1.2 k z.1.2) -
      stateProxy (appendPath k z.1.2 j z.2.1) z.2.2 z.1.1)^2
  have hEq (z : A × (Paths n j × (Fin n → ℝ))) : (F (b z))^2 = G (a z) := by
    dsimp [F,b,G,a]
    rw [cachedProxy_append, cachedProxy_two_blocks]
    simp only [runPath_append]
  have hIa : Integrable (G ∘ a) (((ν.prod T).prod S).prod W) := ha.integrable_comp_of_integrable iT
  have hIb : Integrable ((fun z => (F z)^2) ∘ b) (((ν.prod T).prod S).prod W) := by
    simpa only [Function.comp_def,hEq] using hIa
  obtain ⟨hi,he⟩ := risk_transport _ _ b hb _ (hFM.pow_const 2) hIb
  rw [show (∫ z, (F (b z))^2 ∂((ν.prod T).prod S).prod W) = ∫ z, G (a z) ∂((ν.prod T).prod S).prod W
    from integral_congr_ae (ae_of_all _ hEq)] at he
  have hInt := integral_map (f := G) (μ := ((ν.prod T).prod S).prod W) ha.measurable.aemeasurable
    (ha.map_eq.symm ▸ iT.aestronglyMeasurable)
  rw [ha.map_eq] at hInt
  have hh (w : Paths n (d+k+j) × (Fin n → ℝ)) : MemLp (fun x => F (x,w)) 2 ν :=
    (cachedProxy_memLp _ _ _ _ (stdInput_energy n).1).sub
      (cachedProxy_memLp _ _ _ _ (stdInput_energy n).1)
  obtain ⟨hV,bV⟩ := annealed_var_le_second ν (networkLaw n (d+k+j)) F hFM hh hi
  refine ⟨hV,bV.trans ?_⟩
  rw [he,← hInt]
  exact bT

#print axioms actual_terminal_variance
#print axioms actual_middle_variance
end
end AnchorSampling
