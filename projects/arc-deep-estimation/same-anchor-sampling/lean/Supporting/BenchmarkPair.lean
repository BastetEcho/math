import Supporting.GaussianRadialLower
import Supporting.MatchedReadout

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def stdInputLaw (n : ℕ) : Measure (Vec n) :=
  (rawInputLaw n).map (WithLp.toLp 2)

instance stdInputLaw_probability (n : ℕ) : IsProbabilityMeasure (stdInputLaw n) := by
  haveI : IsProbabilityMeasure (rawInputLaw n) := by unfold rawInputLaw; infer_instance
  exact Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable

theorem stdInput_sq (n : ℕ) (x : Fin n → ℝ) : ‖WithLp.toLp 2 x‖^2 = inputEnergy x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem stdInput_energy (n : ℕ) :
    Integrable (fun x : Vec n => ‖x‖^2) (stdInputLaw n) ∧
      (∫ x : Vec n, ‖x‖^2 ∂stdInputLaw n) = n := by
  haveI : IsProbabilityMeasure (rawInputLaw n) := by unfold rawInputLaw; infer_instance
  have iE := (inputEnergy_memLp_three n).integrable (by norm_num)
  have h : Integrable (fun x : Fin n → ℝ => ‖WithLp.toLp 2 x‖^2) (rawInputLaw n) := by
    simp_rw [stdInput_sq]; exact iE
  have hi : Integrable (fun x : Vec n => ‖x‖^2) (stdInputLaw n) :=
    (integrable_map_measure (by fun_prop) (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).2 h
  refine ⟨hi, ?_⟩
  unfold stdInputLaw
  rw [integral_map (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable (by fun_prop)]
  simp_rw [stdInput_sq]
  have h0 := (inputEnergy_centered_moments n).1
  rw [integral_sub iE (integrable_const _), integral_const, probReal_univ, one_smul] at h0
  exact sub_eq_zero.mp h0

set_option maxHeartbeats 480000 in
theorem stdInputPair_radial_lower (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ)+2) ≤ depthRadial ((stdInputLaw n).prod (stdInputLaw n)) 0 := by
  let P := rawInputLaw n
  let f : (Fin n → ℝ) → Vec n := WithLp.toLp 2
  let Q (z : StatePair n) := radialDist z.1 z.2 / (n : ℝ)
  haveI : IsProbabilityMeasure P := by unfold P rawInputLaw; infer_instance
  have m : Measurable f := WithLp.measurable_toLp _ _
  have hm : Measurable Q := by dsimp [Q,radialDist]; fun_prop
  change _ ≤ ∫ z, Q z ∂(P.map f).prod (P.map f)
  rw [Measure.map_prod_map P P m m]
  have e := integral_map (μ := P.prod P) (f := Q) (m.prodMap m).aemeasurable hm.aestronglyMeasurable
  rw [e]
  have hcast : 0 < (n : ℝ) := by exact_mod_cast hn
  have hEq (x : Fin n → ℝ) :
      Real.sqrt (inputEnergy x / (n:ℝ)) = ‖f x‖ / Real.sqrt n := by
    rw [← stdInput_sq n x, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hpoint (z : (Fin n → ℝ) × (Fin n → ℝ)) :
      Q (Prod.map f f z) = (Real.sqrt (inputEnergy z.1 / (n : ℝ)) -
        Real.sqrt (inputEnergy z.2 / (n : ℝ)))^2 := by
    rw [hEq z.1, hEq z.2, ← sub_div, div_pow, Real.sq_sqrt hcast.le]
    rfl
  simp_rw [hpoint]
  exact gaussian_input_radial_lower n hn

theorem ordinary_pair_readout_lower (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    let P := (stdInputLaw n).prod (stdInputLaw n)
    2 / ((n : ℝ)+2) ≤
      ∫ z : StatePair n × (Fin n → ℝ), (readout z.2 z.1.1 - readout z.2 z.1.2)^2
        ∂(pairLaw P d).prod (readoutLaw n) := by
  let P := (stdInputLaw n).prod (stdInputLaw n)
  have hn' : 0 < n := by omega
  have ⟨hI,_⟩ := stdInput_energy n
  have hi : Integrable (fun x : StatePair n => ‖x.1‖^2) P := hI.comp_fst (stdInputLaw n)
  have hj : Integrable (fun x : StatePair n => ‖x.2‖^2) P := hI.comp_snd (stdInputLaw n)
  have hl : ∀ k : ℕ, 1 / ((n : ℝ)+2) ≤ depthRadial P k := by
    intro k
    induction k with
    | zero => exact stdInputPair_radial_lower n hn'
    | succ d ih => exact ih.trans (depthRadial_step hn P hi hj d).1
  obtain ⟨il,ir,_,_⟩ := pairLaw_marginal_moments hn' P d hi hj
  dsimp only
  rw [independent_readout_pair_error hn' (pairLaw P d) il ir]
  change _ ≤ 2 * (depthRadial P d + 2 * depthDeficit P d)
  have hg := depthDeficit_nonnegative P d
  linarith only [mul_le_mul_of_nonneg_left (hl d) (by norm_num : (0 : ℝ) ≤ 2), hg,
    show 2 * (1 / ((n : ℝ)+2)) = 2 / ((n : ℝ)+2) by ring]

#print axioms stdInputPair_radial_lower
#print axioms ordinary_pair_readout_lower
end
end AnchorSampling
