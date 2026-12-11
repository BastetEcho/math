import Supporting.AnchorSplit
import Supporting.Readout

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem dist_sq_radial_gap {n : ℕ} (u v : Vec n) :
    ‖u-v‖^2 = radialDist u v + 2*gap u v := by
  rw [norm_sub_sq_real]
  unfold radialDist gap
  ring

theorem independent_readout_pair_error {n : ℕ} (hn : 0 < n) (P : Measure (StatePair n)) [SFinite P]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) P)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) P) :
    (∫ z : StatePair n × (Fin n → ℝ), (readout z.2 z.1.1 - readout z.2 z.1.2)^2
      ∂P.prod (readoutLaw n)) =
    2 * ((∫ z : StatePair n, radialDist z.1 z.2 / (n : ℝ) ∂P) +
      2 * (∫ z : StatePair n, gap z.1 z.2 / (n : ℝ) ∂P)) := by
  have hir := radial_integrable_of_sq P Prod.fst Prod.snd measurable_fst measurable_snd hu hv
  have hig := gap_integrable_of_sq P Prod.fst Prod.snd measurable_fst measurable_snd hu hv
  have hi : Integrable (fun z : StatePair n => ‖z.1-z.2‖^2) P := by
    simp_rw [dist_sq_radial_gap]
    exact hir.add (hig.const_mul _)
  simp_rw [readout_sub]
  rw [readout_sq_prod P hn (fun z : StatePair n => z.1-z.2) (by fun_prop) hi]
  simp_rw [dist_sq_radial_gap]
  rw [integral_add hir (hig.const_mul 2), integral_const_mul, integral_div, integral_div]
  ring

theorem matched_readout_error {n : ℕ} (hn : 2 ≤ n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    (∫ z : StatePair n × (Fin n → ℝ), (readout z.2 z.1.1 - readout z.2 z.1.2)^2
      ∂(pairLaw ((pairLaw μ d).map matchPair) j).prod (readoutLaw n)) ≤
      10880 / ((n:ℝ)*(d:ℝ)*angConst^2) + 4 * (2 / ((j : ℝ) * angConst))^2 := by
  have hn' : 0 < n := by omega
  let P := (pairLaw μ d).map matchPair
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map (matchPair_measurable n).aemeasurable
  obtain ⟨iL,_,mL,_⟩ := pairLaw_marginal_moments hn' μ d hu hv
  obtain ⟨i1,i2,m1,m2⟩ := split_moment_control (pairLaw μ d) iL
  obtain ⟨il,ir,_,_⟩ := pairLaw_marginal_moments hn' P j i1 i2
  rw [independent_readout_pair_error hn' (pairLaw P j) il ir]
  change 2 * (depthRadial P j + 2 * depthDeficit P j) ≤ _
  have hr := split_radial_control hn μ hu hv huN hvN d j hd
  have hg := depthDeficit_quadratic hn' P i1 i2 (m1.trans (mL.trans_le huN))
    (m2.trans (mL.trans_le huN)) j hj
  change depthRadial P j ≤ _ at hr
  calc
    _ ≤ 2 * (5440 / ((n:ℝ)*(d:ℝ)*angConst^2) + 2 * (2 / ((j : ℝ) * angConst))^2) := by gcongr
    _ = _ := by ring

#print axioms independent_readout_pair_error
#print axioms matched_readout_error
end
end AnchorSampling
