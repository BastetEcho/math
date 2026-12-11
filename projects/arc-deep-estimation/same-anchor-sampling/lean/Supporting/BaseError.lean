import Supporting.BaseRadial
import Supporting.ProxyGain

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem stateProxy_gain {n j : ℕ} (z : StatePair n) (w : Paths n j × (Fin n → ℝ)) :
    stateProxy w.1 w.2 z = pathOutput w.1 w.2 (unitAnchor z.2) * ‖z.1‖ := by
  rw [pathOutput_unitAnchor]
  unfold stateProxy pathOutput
  ring

theorem base_two_input_comparison {n j : ℕ} (hn : 2 ≤ n)
    (μ : Measure (StatePair n × Vec n)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = pairLaw ((stdInputLaw n).prod (stdInputLaw n)) 1) :
    Integrable (fun z : (StatePair n × Vec n) × (Paths n j × (Fin n → ℝ)) =>
      (stateProxy z.2.1 z.2.2 (z.1.1.1,z.1.2) -
        stateProxy z.2.1 z.2.2 (z.1.1.2,z.1.2))^2) (μ.prod (networkLaw n j)) ∧
    (∫ z : (StatePair n × Vec n) × (Paths n j × (Fin n → ℝ)),
      (stateProxy z.2.1 z.2.2 (z.1.1.1,z.1.2) -
        stateProxy z.2.1 z.2.2 (z.1.1.2,z.1.2))^2 ∂μ.prod (networkLaw n j)) ≤
      5456 / (n : ℝ) := by
  have hn' : 0 < n := by omega
  let Q := (stdInputLaw n).prod (stdInputLaw n)
  let r (z : StatePair n × Vec n) : ℝ := ‖z.1.1‖ - ‖z.1.2‖
  have hm : Measurable r := by unfold r; fun_prop
  have iL : Integrable (fun x : StatePair n => ‖x.1‖^2) Q :=
    (stdInput_energy n).1.comp_fst (stdInputLaw n)
  have iR : Integrable (fun x : StatePair n => ‖x.2‖^2) Q :=
    (stdInput_energy n).1.comp_snd (stdInputLaw n)
  obtain ⟨il,ir,_,_⟩ := pairLaw_marginal_moments hn' Q 1 iL iR
  let R (z : StatePair n) := radialDist z.1 z.2
  have hi := radial_integrable_of_sq (pairLaw Q 1) Prod.fst Prod.snd measurable_fst measurable_snd il ir
  have hR : Measurable R := by unfold R radialDist; fun_prop
  have he : MeasurePreserving Prod.fst μ (pairLaw Q 1) := ⟨measurable_fst,hμ⟩
  have hir : Integrable (fun z => (r z)^2) μ := he.integrable_comp_of_integrable hi
  have hP (z : (StatePair n × Vec n) × (Paths n j × (Fin n → ℝ))) :
      stateProxy z.2.1 z.2.2 (z.1.1.1,z.1.2) - stateProxy z.2.1 z.2.2 (z.1.1.2,z.1.2) =
        pathOutput z.2.1 z.2.2 (unitAnchor z.1.2) * r z.1 := by
    rw [stateProxy_gain (z.1.1.1,z.1.2) z.2,stateProxy_gain (z.1.1.2,z.1.2) z.2]
    unfold r
    ring
  simp_rw [hP]
  obtain ⟨hIg,hG⟩ := weighted_gain_sq_le (j := j) μ hn' Prod.snd r measurable_snd hm hir
  refine ⟨hIg,?_⟩
  apply hG.trans
  have hI := integral_map (f := R) (μ := μ) measurable_fst.aemeasurable hR.aestronglyMeasurable
  rw [hμ] at hI
  change (∫ x, radialDist x.1 x.2 ∂pairLaw Q 1) = ∫ z, (r z)^2 ∂μ at hI
  rw [← hI, show 2/(n:ℝ)*(∫ x, radialDist x.1 x.2 ∂pairLaw Q 1) = 2*depthRadial Q 1 by
    rw [depthRadial,integral_div]; ring]
  have hB := stdInput_radial_upper n hn'
  change depthRadial Q 0 ≤ _ at hB
  have hA : depthDeficit Q 0 ≤ 2 := by
    have hL := (stdInput_energy n).2
    have hL' : (∫ z : StatePair n, ‖z.1‖^2 ∂Q) = n := by
      unfold Q
      rw [integral_fun_fst (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul,hL]
    have hR' : (∫ z : StatePair n, ‖z.2‖^2 ∂Q) = n := by
      unfold Q
      rw [integral_fun_snd (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul,hL]
    have hN : 0 < (n:ℝ) := by exact_mod_cast hn'
    unfold depthDeficit
    rw [pairLaw]
    calc
      _ ≤ ∫ z : StatePair n, (‖z.1‖^2 + ‖z.2‖^2) / n ∂Q := by
        apply integral_mono
          ((gap_integrable_of_sq Q Prod.fst Prod.snd measurable_fst measurable_snd iL iR).div_const _)
          ((iL.add iR).div_const _)
        intro z
        apply div_le_div_of_nonneg_right _ hN.le
        apply (gap_le_double _ _).trans
        change 2*(‖z.1‖*‖z.2‖) ≤ ‖z.1‖^2+‖z.2‖^2
        nlinarith only [sq_nonneg (‖z.1‖ - ‖z.2‖)]
      _ = _ := by
        rw [integral_div, integral_add iL iR, hL', hR']
        field_simp
        norm_num
  have hR1 := (depthRadial_step hn Q iL iR 0).2
  calc
    _ ≤ 2*(depthRadial Q 0 + (1360/(n:ℝ))*depthDeficit Q 0) :=
      mul_le_mul_of_nonneg_left hR1 (by norm_num)
    _ ≤ 2*(8/(n:ℝ) + (1360/(n:ℝ))*2) := by gcongr
    _ = _ := by ring

#print axioms base_two_input_comparison
end
end AnchorSampling
