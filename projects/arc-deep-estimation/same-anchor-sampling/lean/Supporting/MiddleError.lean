import Supporting.ProxyGain

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem proxy_block_difference_matched {n k j : ℕ} (z : StatePair n) (p : Paths n k)
    (w : Paths n j × (Fin n → ℝ)) :
    stateProxy w.1 w.2 (runPath z.1 k p,runPath z.2 k p) -
        stateProxy (appendPath k p j w.1) w.2 z =
      pathOutput w.1 w.2 (unitAnchor (runPath z.2 k p)) *
        (‖runPath (matchPair z).1 k p‖ - ‖runPath (matchPair z).2 k p‖) := by
  rw [proxy_block_difference]
  by_cases h : z.2 = 0
  · simp [matchPair,h,runPath_zero,unitAnchor,pathOutput,readout]
  · simp [matchPair,h]

theorem middle_error_bound {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun z : StatePair n => ‖z.1‖^2) μ)
    (hv : Integrable (fun z : StatePair n => ‖z.2‖^2) μ)
    (huN : (∫ z : StatePair n, ‖z.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ z : StatePair n, ‖z.2‖^2 ∂μ) ≤ n)
    (d k j : ℕ) (hd : 0 < d) :
    Integrable (fun z : (StatePair n × Paths n k) × (Paths n j × (Fin n → ℝ)) =>
      (stateProxy z.2.1 z.2.2 (runPath z.1.1.1 k z.1.2,runPath z.1.1.2 k z.1.2) -
        stateProxy (appendPath k z.1.2 j z.2.1) z.2.2 z.1.1)^2)
      (((pairLaw μ d).prod (pathLaw n k)).prod (networkLaw n j)) ∧
    (∫ z : (StatePair n × Paths n k) × (Paths n j × (Fin n → ℝ)),
      (stateProxy z.2.1 z.2.2 (runPath z.1.1.1 k z.1.2,runPath z.1.1.2 k z.1.2) -
        stateProxy (appendPath k z.1.2 j z.2.1) z.2.2 z.1.1)^2
        ∂((pairLaw μ d).prod (pathLaw n k)).prod (networkLaw n j)) ≤
      10880 / ((n:ℝ)*(d:ℝ)*angConst^2) := by
  have hn' : 0 < n := by omega
  let P := pairLaw μ d
  let T := pathLaw n k
  let v (z : StatePair n × Paths n k) := runPath z.1.2 k z.2
  let H (z : StatePair n × Paths n k) := runPathPair k (matchPair z.1,z.2)
  let r (z : StatePair n × Paths n k) := ‖(H z).1‖ - ‖(H z).2‖
  have hm : Measurable v :=
    (runPath_measurable k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let Q := P.map (matchPair (n := n))
  have hmap : MeasurePreserving (matchPair (n := n)) P Q := ⟨matchPair_measurable n,rfl⟩
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map (matchPair_measurable n).aemeasurable
  have hP : MeasurePreserving (runPathPair (n := n) k) (Q.prod T) (pairLaw Q k) :=
    ⟨runPathPair_measurable k,path_pushforward Q k⟩
  have hH : MeasurePreserving H (P.prod T) (pairLaw Q k) :=
    hP.comp (hmap.prod (MeasurePreserving.id T))
  have hr : Measurable r :=
    ((measurable_fst.comp hH.measurable).norm).sub ((measurable_snd.comp hH.measurable).norm)
  obtain ⟨i1,_,_,_⟩ := pairLaw_marginal_moments hn' μ d hu hv
  obtain ⟨iL,iR,_,_⟩ := split_moment_control P i1
  obtain ⟨hL,hR,_,_⟩ := pairLaw_marginal_moments hn' Q k iL iR
  have hi := radial_integrable_of_sq (pairLaw Q k) Prod.fst Prod.snd measurable_fst measurable_snd hL hR
  have hir : Integrable (fun z => (r z)^2) (P.prod T) :=
    hH.integrable_comp_of_integrable hi
  simp_rw [proxy_block_difference_matched]
  obtain ⟨hIg,hG⟩ := weighted_gain_sq_le (j := j) (P.prod T) hn' v r hm hr hir
  refine ⟨hIg,?_⟩
  change (∫ z, (pathOutput z.2.1 z.2.2 (unitAnchor (v z.1)) * r z.1)^2
    ∂(P.prod T).prod (networkLaw n j)) ≤ _
  apply hG.trans
  let R (z : StatePair n) := radialDist z.1 z.2
  have hmR : Measurable R := by unfold R radialDist; fun_prop
  have he := integral_map (f := R) (μ := P.prod T) hH.measurable.aemeasurable hmR.aestronglyMeasurable
  rw [hH.map_eq] at he
  change (∫ x, radialDist x.1 x.2 ∂pairLaw Q k) = (∫ z, (r z)^2 ∂P.prod T) at he
  rw [← he]
  have h := split_radial_control hn μ hu hv huN hvN d k hd
  change depthRadial Q k ≤ _ at h
  have hEq : 2 / (n:ℝ) * (∫ z, radialDist z.1 z.2 ∂pairLaw Q k) = 2 * depthRadial Q k := by
    rw [depthRadial, integral_div]
    ring
  rw [hEq]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  ring

#print axioms proxy_block_difference_matched
#print axioms middle_error_bound
end
end AnchorSampling
