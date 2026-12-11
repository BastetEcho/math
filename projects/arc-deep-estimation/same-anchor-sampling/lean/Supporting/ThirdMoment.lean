import Supporting.RadialSums

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem memLp_int_pow_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (h : MemLp f 3 P) : Integrable (fun w => (f w)^3) P := by
  apply (h.integrable_norm_pow (p := 3) (by decide)).mono' (h.aestronglyMeasurable.fun_pow 3)
  apply ae_of_all
  intro w
  rw [norm_pow]

theorem independent_centered_cube_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, MemLp (X i) 3 P) (hz : ∀ i, (∫ w, X i w ∂P) = 0)
    (hi : iIndepFun X P) (A : Finset ι) :
    (∫ w, (∑ i ∈ A, X i w)^3 ∂P) = ∑ i ∈ A, ∫ w, (X i w)^3 ∂P := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    let S (w : Ω) : ℝ := ∑ i ∈ A, X i w
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hm i
    have hSX : (∑ i ∈ A, X i) = S := by funext w; simp [Finset.sum_apply, S]
    have hS : MemLp S 3 P := memLp_finsetSum A fun i _ => hl i
    have hS0 : (∫ w, S w ∂P) = 0 := by
      unfold S
      rw [integral_finsetSum _ (fun i _ => (hl i).integrable (by norm_num))]
      simp [hz]
    have hSi : Integrable S P := hS.integrable (by norm_num)
    have hai : Integrable (X a) P := (hl a).integrable (by norm_num)
    have hS2 := (hS.mono_exponent (show (2 : ENNReal) ≤ 3 by norm_num)).integrable_sq
    have ha2 := ((hl a).mono_exponent (show (2 : ENNReal) ≤ 3 by norm_num)).integrable_sq
    have hind : IndepFun S (X a) P := by
      rw [← hSX]
      exact hi.indepFun_finsetSum_of_notMem hm ha
    have hc1 : IndepFun (fun w => (X a w)^2) S P :=
      hind.symm.comp (measurable_id.pow_const 2) measurable_id
    have hc2 : IndepFun (X a) (fun w => (S w)^2) P :=
      hind.symm.comp measurable_id (measurable_id.pow_const 2)
    have h1 : Integrable (fun w => (X a w)^2 * S w) P := hc1.integrable_mul ha2 hSi
    have h2 : Integrable (fun w => X a w * (S w)^2) P := hc2.integrable_mul hai hS2
    have e1 : (∫ w, (X a w)^2 * S w ∂P) = 0 := by
      rw [hc1.integral_fun_mul_eq_mul_integral (by fun_prop) hSm.aestronglyMeasurable, hS0, mul_zero]
    have e2 : (∫ w, X a w * (S w)^2 ∂P) = 0 := by
      rw [hc2.integral_fun_mul_eq_mul_integral (hm a).aestronglyMeasurable (by fun_prop), hz, zero_mul]
    have eq (w : Ω) : (X a w + S w)^3 =
        (X a w)^3 + 3*((X a w)^2*S w) + 3*(X a w*(S w)^2) + (S w)^3 := by ring
    simp_rw [Finset.sum_insert ha]
    change (∫ w, (X a w + S w)^3 ∂P) = (∫ w, (X a w)^3 ∂P) + _
    simp_rw [eq]
    have A1 := (memLp_int_pow_three (hl a)).add (h1.const_mul 3)
    have A2 := A1.add (h2.const_mul 3)
    have E1 := integral_add (memLp_int_pow_three (hl a)) (h1.const_mul 3)
    have E2 := integral_add A1 (h2.const_mul 3)
    have E3 := integral_add A2 (memLp_int_pow_three hS)
    simp only [Pi.add_apply] at E1 E2 E3
    rw [E3, E2, E1, integral_const_mul, integral_const_mul, e1, e2]
    change (∫ w, (S w)^3 ∂P) = _ at ih
    simp [ih]

#print axioms independent_centered_cube_sum
end
end AnchorSampling
