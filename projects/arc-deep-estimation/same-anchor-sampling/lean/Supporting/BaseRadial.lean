import Supporting.BenchmarkPair

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem sqrt_one_dist_le (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t - 1)^2 ≤ (t-1)^2 := by
  have h := Real.sq_sqrt ht
  calc
    _ ≤ (Real.sqrt t-1)^2 * (Real.sqrt t+1)^2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Real.sqrt_nonneg t, sq_nonneg (Real.sqrt t)])
    _ = _ := by rw [← mul_pow, show (Real.sqrt t-1)*(Real.sqrt t+1) = t-1 by nlinarith only [h]]

theorem stdInput_radial_single_upper (n : ℕ) (hn : 0 < n) :
    Integrable (fun x : Vec n => (‖x‖/Real.sqrt n - 1)^2) (stdInputLaw n) ∧
    (∫ x : Vec n, (‖x‖/Real.sqrt n - 1)^2 ∂stdInputLaw n) ≤ 2/(n:ℝ) := by
  let P := rawInputLaw n
  let f : (Fin n → ℝ) → Vec n := WithLp.toLp 2
  let F (x : Vec n) := (‖x‖/Real.sqrt n-1)^2
  let Q (x : Fin n → ℝ) := (inputEnergy x - (n:ℝ))^2
  have hP : IsProbabilityMeasure P := by unfold P rawInputLaw; infer_instance
  haveI : IsProbabilityMeasure P := hP
  have hf : Measurable f := WithLp.measurable_toLp _ _
  have hF : Measurable F := by unfold F; fun_prop
  have hQ : Integrable Q P := by
    have h : MemLp (fun x => inputEnergy x - (n:ℝ)) 3 P :=
      (inputEnergy_memLp_three n).sub (memLp_const _)
    exact (h.mono_exponent (show (2:ENNReal) ≤ 3 by norm_num)).integrable_sq
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hval (x : Fin n → ℝ) : F (f x) ≤ (1/(n:ℝ)^2) * Q x := by
    dsimp [F,Q]
    have h : Real.sqrt (inputEnergy x / (n:ℝ)) = ‖f x‖ / Real.sqrt n := by
      rw [← stdInput_sq n x, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [← h]
    apply (sqrt_one_dist_le _ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN.le)).trans_eq
    unfold inputEnergy
    field_simp
  have hI : Integrable (F ∘ f) P := by
    apply (hQ.const_mul (1/(n:ℝ)^2)).mono' (hF.comp hf).aestronglyMeasurable
    apply ae_of_all
    intro x
    change |F (f x)| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hval x
  change Integrable F (P.map f) ∧ (∫ x, F x ∂P.map f) ≤ _
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hf.aemeasurable).2 hI,?_⟩
  rw [integral_map hf.aemeasurable hF.aestronglyMeasurable]
  calc
    _ ≤ ∫ x, (1/(n:ℝ)^2) * Q x ∂P :=
      integral_mono hI (hQ.const_mul _) hval
    _ = _ := by
      rw [integral_const_mul, show (∫ x, Q x ∂P) = 2*(n:ℝ) from (inputEnergy_centered_moments n).2.1]
      field_simp

theorem stdInput_radial_upper (n : ℕ) (hn : 0 < n) :
    depthRadial ((stdInputLaw n).prod (stdInputLaw n)) 0 ≤ 8/(n:ℝ) := by
  let P := stdInputLaw n
  let F (x : Vec n) := (‖x‖/Real.sqrt n-1)^2
  haveI : IsProbabilityMeasure P := stdInputLaw_probability n
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hi,hm⟩ := stdInput_radial_single_upper n hn
  change Integrable F P at hi
  change (∫ x, F x ∂P) ≤ _ at hm
  have hpoint (z : StatePair n) :
      radialDist z.1 z.2 / (n:ℝ) ≤ 2*(F z.1 + F z.2) := by
    unfold radialDist F
    conv_lhs => rw [← Real.sq_sqrt hN.le, ← div_pow, sub_div]
    nlinarith [sq_nonneg (‖z.1‖/Real.sqrt n + ‖z.2‖/Real.sqrt n - 2)]
  have hrad := radial_integrable_of_sq (P.prod P) Prod.fst Prod.snd measurable_fst measurable_snd
    ((stdInput_energy n).1.comp_fst P) ((stdInput_energy n).1.comp_snd P)
  change (∫ z : StatePair n, radialDist z.1 z.2 / (n:ℝ) ∂P.prod P) ≤ _
  calc
    _ ≤ ∫ z : StatePair n, 2*(F z.1 + F z.2) ∂P.prod P :=
      integral_mono (hrad.div_const _) (((hi.comp_fst P).add (hi.comp_snd P)).const_mul _) hpoint
    _ = 4 * ∫ x, F x ∂P := by
      rw [integral_const_mul, integral_add (hi.comp_fst P) (hi.comp_snd P),
        integral_fun_fst, integral_fun_snd, probReal_univ, one_smul]
      ring
    _ ≤ _ := by linarith only [hm, show (4:ℝ)*(2/(n:ℝ)) = 8/(n:ℝ) by ring]

#print axioms stdInput_radial_upper
end
end AnchorSampling
