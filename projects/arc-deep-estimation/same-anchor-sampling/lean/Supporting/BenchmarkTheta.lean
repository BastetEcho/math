import Supporting.NetworkBase

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

set_option maxHeartbeats 900000 in
theorem ordinaryRisk_formula (n d m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    let P := (stdInputLaw n).prod (stdInputLaw n)
    ordinaryRisk n d m = (depthRadial P d + 2*depthDeficit P d)/(m:ℝ) := by
  let ν := stdInputLaw n
  let P := ν.prod ν
  haveI : IsProbabilityMeasure (networkLaw n d) := networkLaw_probability n d
  have iL : Integrable (fun x : StatePair n => ‖x.1‖^2) P := (stdInput_energy n).1.comp_fst ν
  have iR : Integrable (fun x : StatePair n => ‖x.2‖^2) P := (stdInput_energy n).1.comp_snd ν
  have h := compareOutput_integral (j := d) hn P id measurable_id
    (by simpa only [Measure.map_id] using iL) (by simpa only [Measure.map_id] using iR)
  simp only [Measure.map_id,id_eq] at h
  let F (z : Vec n × (Paths n d × (Fin n → ℝ))) := pathOutput z.2.1 z.2.2 z.1
  have hh (w : Paths n d × (Fin n → ℝ)) : MemLp (fun x => F (x,w)) 2 ν :=
    pathOutput_memLp w.1 w.2 ν (stdInput_energy n).1
  have he := (annealed_pair_variance ν (networkLaw n d) F hh h.1).2
  change (∫ z : StatePair n × (Paths n d × (Fin n → ℝ)), (compareOutput z.1 z.2)^2
    ∂P.prod (networkLaw n d)) = 2*(∫ w, variance (fun x => F (x,w)) ν ∂networkLaw n d) at he
  rw [h.2] at he
  obtain ⟨hL,hR,_,_⟩ := pairLaw_marginal_moments hn P d iL iR
  rw [independent_readout_pair_error hn _ hL hR] at he
  change 2*(depthRadial P d+2*depthDeficit P d) = _ at he
  have hs (w : Paths n d × (Fin n → ℝ)) :
    variance (sampleMean (m := m) (pathOutput w.1 w.2))
      (Measure.pi fun _ : Fin m => ν) = variance (fun x => F (x,w)) ν/(m:ℝ) :=
    sampleMean_variance ν hm _ (hh w)
  dsimp only
  change (∫ w : Paths n d × (Fin n → ℝ), variance (sampleMean (m := m) (pathOutput w.1 w.2))
    (Measure.pi fun _ : Fin m => ν) ∂networkLaw n d) = _
  simp_rw [hs]
  rw [integral_div]
  congr 1
  linarith only [he]

theorem stdInput_deficit_upper (n : ℕ) (hn : 0 < n) :
    depthDeficit ((stdInputLaw n).prod (stdInputLaw n)) 0 ≤ 2 := by
  let ν := stdInputLaw n
  let P := ν.prod ν
  have iL : Integrable (fun x : StatePair n => ‖x.1‖^2) P := (stdInput_energy n).1.comp_fst ν
  have iR : Integrable (fun x : StatePair n => ‖x.2‖^2) P := (stdInput_energy n).1.comp_snd ν
  have hL : (∫ x : StatePair n, ‖x.1‖^2 ∂P) = (n:ℝ) := by
    unfold P
    rw [integral_fun_fst (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul]
    exact (stdInput_energy n).2
  have hR : (∫ x : StatePair n, ‖x.2‖^2 ∂P) = (n:ℝ) := by
    unfold P
    rw [integral_fun_snd (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul]
    exact (stdInput_energy n).2
  change (∫ x : StatePair n, gap x.1 x.2/(n:ℝ) ∂P) ≤ _
  calc
    _ ≤ ∫ x : StatePair n, (‖x.1‖^2+‖x.2‖^2)/(n:ℝ) ∂P := by
      apply integral_mono
        ((gap_integrable_of_sq P Prod.fst Prod.snd measurable_fst measurable_snd iL iR).div_const _)
        ((iL.add iR).div_const _)
      intro x
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (gap_le_double _ _).trans
      change 2*(‖x.1‖*‖x.2‖) ≤ ‖x.1‖^2+‖x.2‖^2
      nlinarith only [sq_nonneg (‖x.1‖-‖x.2‖)]
    _ = _ := by
      rw [integral_div,integral_add iL iR,hL,hR]
      have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      norm_num

def ordinaryUpperConstant : ℝ := 8 + 2720*Real.sqrt 2/angConst + 8/angConst^2

theorem ordinaryRisk_upper_square (n : ℕ) (hn : 2 ≤ n) :
    ordinaryRisk n n (n^2) ≤ ordinaryUpperConstant / (n:ℝ)^3 := by
  have hn' : 0 < n := by omega
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn'
  let ν := stdInputLaw n
  let P := ν.prod ν
  have iL : Integrable (fun x : StatePair n => ‖x.1‖^2) P := (stdInput_energy n).1.comp_fst ν
  have iR : Integrable (fun x : StatePair n => ‖x.2‖^2) P := (stdInput_energy n).1.comp_snd ν
  have hL : (∫ x : StatePair n, ‖x.1‖^2 ∂P) = (n:ℝ) := by
    unfold P
    rw [integral_fun_fst (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul]
    exact (stdInput_energy n).2
  have hR : (∫ x : StatePair n, ‖x.2‖^2 ∂P) = (n:ℝ) := by
    unfold P
    rw [integral_fun_snd (f := fun x : Vec n => ‖x‖^2),probReal_univ,one_smul]
    exact (stdInput_energy n).2
  have hA := depthDeficit_quadratic hn' P iL iR hL.le hR.le n hn'
  have hB := depthRadial_control hn P iL iR hL.le hR.le n
  have hB0 := stdInput_radial_upper n hn'
  have hA0 := Real.sqrt_le_sqrt (stdInput_deficit_upper n hn')
  change depthRadial P 0 ≤ _ at hB0
  change Real.sqrt (depthDeficit P 0) ≤ _ at hA0
  rw [ordinaryRisk_formula n n (n^2) hn' (pow_pos hn' 2)]
  change (depthRadial P n+2*depthDeficit P n) / ((n^2:ℕ):ℝ) ≤ _
  push_cast
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hAn : depthDeficit P n ≤ 4/((n:ℝ)*angConst^2) := by
    apply hA.trans
    rw [div_pow,mul_pow]
    norm_num
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity [angConst_pos])
    gcongr
    nlinarith
  have hBn : depthRadial P n ≤ 8/(n:ℝ) + (2720/((n:ℝ)*angConst))*Real.sqrt 2 := by
    exact hB.trans (add_le_add hB0 (mul_le_mul_of_nonneg_left hA0 (by positivity [angConst_pos])))
  calc
    _ ≤ (8/(n:ℝ)+(2720/((n:ℝ)*angConst))*Real.sqrt 2 + 2*(4/((n:ℝ)*angConst^2)))/(n:ℝ)^2 := by
      gcongr
    _ = _ := by unfold ordinaryUpperConstant; ring

#print axioms ordinaryRisk_formula
#print axioms ordinaryRisk_upper_square
end
end AnchorSampling
