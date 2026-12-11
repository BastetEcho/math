import Supporting.RadialHe

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

def depthRadial {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) : ℝ :=
    ∫ z, radialDist z.1 z.2 / (n:ℝ) ∂pairLaw μ d

theorem radial_integrable_of_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (u v : Ω → Vec n) (hu : Measurable u) (hv : Measurable v)
    (iu : Integrable (fun x => ‖u x‖^2) μ) (iv : Integrable (fun x => ‖v x‖^2) μ) :
    Integrable (fun x => radialDist (u x) (v x)) μ := by
  have hm : Measurable (fun x => radialDist (u x) (v x)) := by unfold radialDist; fun_prop
  apply (iu.add iv).mono' hm.aestronglyMeasurable
  filter_upwards with x
  unfold radialDist
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (‖u x‖-‖v x‖)^2 ≤ ‖u x‖^2+‖v x‖^2
  nlinarith only [mul_nonneg (norm_nonneg (u x)) (norm_nonneg (v x))]

theorem gap_integrable_of_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (u v : Ω → Vec n) (hu : Measurable u) (hv : Measurable v)
    (iu : Integrable (fun x => ‖u x‖^2) μ) (iv : Integrable (fun x => ‖v x‖^2) μ) :
    Integrable (fun x => gap (u x) (v x)) μ := by
  have hm : Measurable (fun x => gap (u x) (v x)) := by unfold gap; fun_prop
  apply (iu.add iv).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_nonneg _ _)]
  change gap (u x) (v x) ≤ ‖u x‖^2+‖v x‖^2
  nlinarith only [gap_le_double (u x) (v x), sq_nonneg (‖u x‖-‖v x‖)]

theorem depthRadial_step {n : ℕ} (hn : 2 ≤ n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ) (d : ℕ) :
    depthRadial μ d ≤ depthRadial μ (d+1) ∧
    depthRadial μ (d+1) ≤ depthRadial μ d + (1360/(n:ℝ))*depthDeficit μ d := by
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨hl,hr,_,_⟩ := pairLaw_marginal_moments hn' μ d hu hv
  let P := pairLaw μ d
  let W := heLaw n
  let f (z : StatePair n × Weights n) := radialDist (fresh z.2 z.1.1) (fresh z.2 z.1.2)/(n:ℝ)
  let r (z : StatePair n) := radialDist z.1 z.2/(n:ℝ)
  let g (z : StatePair n) := gap z.1 z.2/(n:ℝ)
  have il := fresh_sq_prod_integrable P hn' Prod.fst measurable_fst hl
  have ir := fresh_sq_prod_integrable P hn' Prod.snd measurable_snd hr
  have uf : Measurable (fun z : StatePair n × Weights n => fresh z.2 z.1.1) := by unfold fresh; fun_prop
  have vf : Measurable (fun z : StatePair n × Weights n => fresh z.2 z.1.2) := by unfold fresh; fun_prop
  have iF : Integrable f (P.prod W) := (radial_integrable_of_sq _ _ _ uf vf il ir).div_const _
  have iR : Integrable r P := (radial_integrable_of_sq _ _ _ measurable_fst measurable_snd hl hr).div_const _
  have iG : Integrable g P := (gap_integrable_of_sq _ _ _ measurable_fst measurable_snd hl hr).div_const _
  have hhi (z : StatePair n) : (∫ w, f (z,w) ∂W) ≤ r z + (1360/(n:ℝ))*g z := by
    dsimp [f,r,g,W]
    rw [integral_div]
    have h := he_fresh_radial_upper hn z.1 z.2
    have h' := div_le_div_of_nonneg_right (sub_le_iff_le_add.mp h) hnR.le
    simpa only [add_div, mul_div_assoc, add_comm] using h'
  have hlo (z : StatePair n) : r z ≤ ∫ w, f (z,w) ∂W := by
    dsimp [f,r,W]; rw [integral_div]
    exact div_le_div_of_nonneg_right (he_fresh_radial_monotone hn' z.1 z.2) hnR.le
  have hf_eq : depthRadial μ (d+1) = ∫ z, (∫ w, f (z,w) ∂W) ∂P := by
    unfold depthRadial
    change (∫ z : StatePair n, radialDist z.1 z.2 / (n:ℝ) ∂(P.prod W).map stepPair) = _
    rw [integral_map (stepPair_measurable n).aemeasurable (by unfold radialDist; fun_prop)]
    exact integral_prod f iF
  rw [hf_eq]
  constructor
  · exact integral_mono iR iF.integral_prod_left hlo
  · have h := integral_mono iF.integral_prod_left (iR.add (iG.const_mul (1360/(n:ℝ)))) hhi
    simp only [Pi.add_apply] at h
    rw [integral_add iR (iG.const_mul (1360/(n:ℝ))), integral_const_mul] at h
    exact h

theorem depthRadial_growth {n : ℕ} (hn : 2 ≤ n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ) (d : ℕ) :
    depthRadial μ d ≤ depthRadial μ 0 +
      (1360/(n:ℝ))*(∑ j ∈ Finset.range d, depthDeficit μ j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h := (depthRadial_step hn μ hu hv d).2
    linarith only [ih,h]

theorem depthRadial_control {n : ℕ} (hn : 2 ≤ n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) :
    depthRadial μ d ≤ depthRadial μ 0 +
      (2720/((n:ℝ)*angConst))*Real.sqrt (depthDeficit μ 0) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := depthDeficit_sum (by omega : 0 < n) μ hu hv huN hvN d
  have hs' : (∑ j ∈ Finset.range d, depthDeficit μ j) ≤
      2*Real.sqrt (depthDeficit μ 0)/angConst := by
    apply (le_div_iff₀ angConst_pos).2
    linarith only [hs, Real.sqrt_nonneg (depthDeficit μ d)]
  apply (depthRadial_growth hn μ hu hv d).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 1360/(n:ℝ)))).trans_eq
  ring

#print axioms depthRadial_control
#print axioms depthRadial_step
#print axioms depthRadial_growth

end
end AnchorSampling
