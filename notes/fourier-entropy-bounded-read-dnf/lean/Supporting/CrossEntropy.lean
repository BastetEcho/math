import Supporting.FourierEntropy

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem entropyTerm_le_cross_entropy {ι : Type*} (S : Finset ι)
    (p q : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hq : ∀ i ∈ S, 0 ≤ q i) (hsupport : ∀ i ∈ S, 0 < p i → 0 < q i)
    (hMass : (∑ i ∈ S, q i) ≤ ∑ i ∈ S, p i) :
    (∑ i ∈ S, entropyTerm (p i)) ≤ ∑ i ∈ S, -(p i * Real.log (q i))/Real.log 2 := by
  have h (i : ι) (hi : i ∈ S) :
      p i * (Real.log (q i) - Real.log (p i)) ≤ q i - p i := by
    rcases (hp i hi).eq_or_lt with hz | hpos
    · rw [← hz]
      simp [hq i hi]
    · have hqi := hsupport i hi hpos
      rw [← Real.log_div hqi.ne' hpos.ne']
      calc
        _ ≤ p i * (q i / p i - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqi hpos)) hpos.le
        _ = _ := by field_simp [hpos.ne']
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib] at hsum
  have hh : (∑ i ∈ S, p i*(Real.log (q i)-Real.log (p i))) ≤ 0 :=
    hsum.trans (sub_nonpos.mpr hMass)
  simp only [mul_sub, Finset.sum_sub_distrib] at hh
  unfold entropyTerm
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  exact div_le_div_of_nonneg_right (by nlinarith) (Real.log_nonneg (by norm_num))

theorem neg_log_one_sub_exp_neg_le (L : ℝ) (hL : 0 < L) :
    -Real.log (1 - Real.exp (-L)) ≤ Real.log (1+1/L) := by
  have he := Real.add_one_le_exp L
  have hsmall : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hinv : Real.exp (-L) ≤ 1/(1+L) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have ht : (1+1/L)⁻¹ ≤ 1-Real.exp (-L) := by
    have hh : (1+1/L)⁻¹ = 1 - 1/(1+L) := by
      have hL' : (1+L) ≠ 0 := by linarith
      field_simp [hL.ne', hL']
      ring
    rw [hh]
    linarith
  have hp : 0 < 1+1/L := by positivity
  have hs := Real.log_le_log (inv_pos.mpr hp) ht
  rw [Real.log_inv] at hs
  linarith

/-- The empty-mask flag measured against a reference law of positive mass
`1-exp(-L)`. This avoids separate small-probability entropy estimates. -/
theorem binary_entropy_reference_bound (v L : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hL : 0 < L) :
    binaryEntropy v ≤ (L + v*Real.log (1+1/L))/Real.log 2 := by
  let p : Bool → ℝ := fun b => if b then v else 1-v
  let q : Bool → ℝ := fun b => if b then 1-Real.exp (-L) else Real.exp (-L)
  have hq₀ (b : Bool) : 0 < q b := by
    have he : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    cases b <;> simp [q] <;> linarith [Real.exp_pos (-L)]
  have he := entropyTerm_le_cross_entropy (Finset.univ : Finset Bool) p q
    (by intro i _; cases i <;> simp [p, hv₀, sub_nonneg.mpr hv₁])
    (fun i _ => (hq₀ i).le) (fun i _ _ => hq₀ i) (by simp [p, q])
  simp [p, q, binaryEntropy, Real.log_exp] at he ⊢
  refine he.trans ?_
  have hb : -Real.log (1-Real.exp (-L)) * v ≤ Real.log (1+1/L)*v :=
    mul_le_mul_of_nonneg_right (neg_log_one_sub_exp_neg_le L hL) hv₀
  have hLq : (1-v)*L ≤ L := by nlinarith
  rw [← add_div]
  rw [one_div] at hb
  exact div_le_div_of_nonneg_right (by nlinarith) (Real.log_nonneg (by norm_num))

#print axioms entropyTerm_le_cross_entropy
#print axioms binary_entropy_reference_bound
end
end BoundedReadFourier
