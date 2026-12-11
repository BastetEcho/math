import Supporting.InputMoments

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem gaussian_input_radial_lower (n : ℕ) (hn : 0 < n) :
    let P := rawInputLaw n
    1 / ((n : ℝ)+2) ≤
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (Real.sqrt (inputEnergy z.1 / (n : ℝ)) -
          Real.sqrt (inputEnergy z.2 / (n : ℝ)))^2 ∂P.prod P := by
  let P := rawInputLaw n
  haveI : IsProbabilityMeasure P := by unfold P rawInputLaw; infer_instance
  let a (x : Fin n → ℝ) := inputEnergy x - (n : ℝ)
  let N := (n : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hN' : N ≠ 0 := hN.ne'
  let Ω := (Fin n → ℝ) × (Fin n → ℝ)
  let A (z : Ω) := a z.1
  let B (z : Ω) := a z.2
  let R (z : Ω) := Real.sqrt (inputEnergy z.1 / N)
  let S (z : Ω) := Real.sqrt (inputEnergy z.2 / N)
  have hE (x : Fin n → ℝ) : 0 ≤ inputEnergy x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR (z : Ω) : (R z)^2 = (A z + N) / N := by
    dsimp [R,A,a]; rw [Real.sq_sqrt (div_nonneg (hE _) hN.le), sub_add_cancel]
  have hS (z : Ω) : (S z)^2 = (B z + N) / N := by
    dsimp [S,B,a]; rw [Real.sq_sqrt (div_nonneg (hE _) hN.le), sub_add_cancel]
  have ha : MemLp a 3 P := (inputEnergy_memLp_three n).sub (memLp_const _)
  have h1 : Integrable a P := ha.integrable (by norm_num)
  have h2 : Integrable (fun x => (a x)^2) P :=
    (ha.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
  have h3 := memLp_int_pow_three ha
  have ha0 : (∫ x, a x ∂P) = 0 := (inputEnergy_centered_moments n).1
  have ha2 : (∫ x, (a x)^2 ∂P) = 2*N := (inputEnergy_centered_moments n).2.1
  have ha3 : (∫ x, (a x)^3 ∂P) = 8*N := (inputEnergy_centered_moments n).2.2
  have c : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) P := integrable_const 1
  have pair_fst (f : (Fin n → ℝ) → ℝ) (hf : Integrable f P) :
      Integrable (fun z : Ω => f z.1) (P.prod P) :=
    (hf.mul_prod c).congr (ae_of_all _ fun z => mul_one (f z.1))
  have pair_snd (f : (Fin n → ℝ) → ℝ) (hf : Integrable f P) :
      Integrable (fun z : Ω => f z.2) (P.prod P) :=
    (c.mul_prod hf).congr (ae_of_all _ fun z => one_mul (f z.2))
  have fst_mean (f : (Fin n → ℝ) → ℝ) :
      (∫ z : Ω, f z.1 ∂P.prod P) = ∫ x, f x ∂P := by
    simpa using (integral_prod_mul (μ := P) (ν := P) f (fun _ => (1 : ℝ)))
  have snd_mean (f : (Fin n → ℝ) → ℝ) :
      (∫ z : Ω, f z.2 ∂P.prod P) = ∫ x, f x ∂P := by
    simpa using (integral_prod_mul (μ := P) (ν := P) (fun _ => (1 : ℝ)) f)
  have hf (z : Ω) : (A z - B z)^2 = (A z)^2 + (B z)^2 - 2*(A z * B z) := by ring
  have iA := pair_fst _ h2
  have iB := pair_snd _ h2
  have iAB : Integrable (fun z : Ω => A z * B z) (P.prod P) := h1.mul_prod h1
  have iZ : Integrable (fun z : Ω => (A z - B z)^2) (P.prod P) := by
    simp_rw [hf]
    exact (iA.add iB).sub (iAB.const_mul 2)
  have mZ : (∫ z : Ω, (A z - B z)^2 ∂P.prod P) = 4*N := by
    simp_rw [hf]
    have e := integral_sub (iA.add iB) (iAB.const_mul 2)
    have e' := integral_add iA iB
    simp only [Pi.add_apply, Pi.sub_apply] at e e'
    rw [e, e', integral_const_mul]
    change (∫ z : Ω, (fun x => (a x)^2) z.1 ∂P.prod P) +
      (∫ z : Ω, (fun x => (a x)^2) z.2 ∂P.prod P) -
      2*(∫ z : Ω, a z.1*a z.2 ∂P.prod P) = _
    rw [fst_mean (fun x => (a x)^2), snd_mean (fun x => (a x)^2), integral_prod_mul a a, ha0, ha2]
    ring
  have hg (z : Ω) : (A z - B z)^2 * (A z + B z + 2*N) =
      (A z)^3 + (B z)^3 - ((A z)^2 * B z) - (A z * (B z)^2) + 2*N*(A z-B z)^2 := by ring
  have iC := pair_fst _ h3
  have iD := pair_snd _ h3
  have iCB : Integrable (fun z : Ω => (A z)^2 * B z) (P.prod P) := h2.mul_prod h1
  have iAD : Integrable (fun z : Ω => A z * (B z)^2) (P.prod P) := h1.mul_prod h2
  have iH : Integrable (fun z : Ω => (A z - B z)^2 * (A z + B z + 2*N)) (P.prod P) := by
    simp_rw [hg]
    exact (((iC.add iD).sub iCB).sub iAD).add (iZ.const_mul (2*N))
  have mH : (∫ z : Ω, (A z - B z)^2 * (A z + B z + 2*N) ∂P.prod P) = 16*N+8*N^2 := by
    simp_rw [hg]
    have e1 := integral_add iC iD
    have e2 := integral_sub (iC.add iD) iCB
    have e3 := integral_sub ((iC.add iD).sub iCB) iAD
    have e4 := integral_add (((iC.add iD).sub iCB).sub iAD) (iZ.const_mul (2*N))
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4
    rw [e4, e3, e2, e1, integral_const_mul, mZ]
    change (∫ z : Ω, (fun x => (a x)^3) z.1 ∂P.prod P) +
      (∫ z : Ω, (fun x => (a x)^3) z.2 ∂P.prod P) -
      (∫ z : Ω, (fun x => (a x)^2) z.1*a z.2 ∂P.prod P) -
      (∫ z : Ω, a z.1*(fun x => (a x)^2) z.2 ∂P.prod P) + 2*N*(4*N) = _
    rw [fst_mean (fun x => (a x)^3), snd_mean (fun x => (a x)^3),
      integral_prod_mul (fun x => (a x)^2) a, integral_prod_mul a (fun x => (a x)^2), ha0, ha3]
    ring
  have ed (z : Ω) : (R z)^2 + (S z)^2 = (A z + B z + 2*N) / N := by
    rw [hR,hS]; ring
  have ez (z : Ω) : ((R z)^2 - (S z)^2)^2 = (1/N^2) * (A z - B z)^2 := by
    rw [hR,hS]; field_simp; ring
  have eh (z : Ω) : ((R z)^2 - (S z)^2)^2 * ((R z)^2 + (S z)^2) =
      (1/N^3) * ((A z - B z)^2 * (A z + B z + 2*N)) := by
    rw [ed,ez]; field_simp
  have iL : Integrable (fun z : Ω => (R z)^2 + (S z)^2) (P.prod P) := by
    simp_rw [ed]
    exact (((pair_fst _ h1).add (pair_snd _ h1)).add (integrable_const (2*N))).div_const N
  have hIE : Measurable (inputEnergy (n := n)) := by unfold inputEnergy; fun_prop
  have hRm : Measurable R := Real.continuous_sqrt.measurable.comp ((hIE.comp measurable_fst).div_const _)
  have hSm : Measurable S := Real.continuous_sqrt.measurable.comp ((hIE.comp measurable_snd).div_const _)
  have iΔ : Integrable (fun z : Ω => (R z - S z)^2) (P.prod P) := by
    apply iL.mono' (by fun_prop)
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hp : 0 ≤ R z * S z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hp]
  have iF : Integrable (fun z : Ω => ((R z)^2-(S z)^2)^2) (P.prod P) := by
    simp_rw [ez]; exact iZ.const_mul _
  have iG : Integrable (fun z : Ω => ((R z)^2-(S z)^2)^2*((R z)^2+(S z)^2)) (P.prod P) := by
    simp_rw [eh]; exact iH.const_mul _
  have iQ : Integrable (fun z : Ω => (((R z)^2-(S z)^2)*(R z+S z))^2) (P.prod P) := by
    apply (iG.const_mul 2).mono' (by fun_prop)
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact radial_mixed_integrand_bound (R z) (S z)
  apply radial_lower_from_moments N hN R S iΔ iF iQ
  · simp_rw [ez]
    rw [integral_const_mul,mZ]
    field_simp
  · calc
      _ ≤ ∫ z : Ω, 2*(((R z)^2-(S z)^2)^2*((R z)^2+(S z)^2)) ∂P.prod P :=
        integral_mono iQ (iG.const_mul 2) fun z => radial_mixed_integrand_bound (R z) (S z)
      _ = _ := by
        simp_rw [eh]
        rw [integral_const_mul,integral_const_mul,mH]
        field_simp
        ring

#print axioms gaussian_input_radial_lower
end
end AnchorSampling
