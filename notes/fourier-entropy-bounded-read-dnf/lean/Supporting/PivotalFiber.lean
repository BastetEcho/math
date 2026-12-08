import Supporting.RestrictionEntropy
import Supporting.CoverApprox
import Supporting.ClauseProbability

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def bitDerivative {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (x : Assignment n) : ℝ :=
  Real.sqrt (p i * (1-p i)) * (fixedBit f i true x - fixedBit f i false x)

theorem fourier_scale {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (a : ℝ) :
    fourier p (fun x => a*f x) s = a*fourier p f s := by
  unfold fourier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem bitMass_centeredBit {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bool) :
    bitMass p b * centeredBit p b =
      if b then Real.sqrt (p*(1-p)) else -Real.sqrt (p*(1-p)) := by
  have hpos : 0 < p*(1-p) := mul_pos hp (by linarith)
  have hs := Real.sq_sqrt hpos.le
  have h := (Real.sqrt_pos.2 hpos).ne'
  cases b <;> simp only [bitMass, centeredBit, Bool.false_eq_true, if_true, if_false] <;>
    rw [← mul_div_assoc] <;> apply (div_eq_iff h).2 <;> nlinarith

theorem fourier_derivative_away {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) (hp : 0 < p i) (hp' : p i < 1) :
    fourier p (bitDerivative p f i) s = fourier p f (insert i s) := by
  unfold bitDerivative
  rw [fourier_scale, fourier_sub, fourier_fixedBit_away p f i true s hi,
    fourier_fixedBit_away p f i false s hi, fourier_with_bit p f s i hi]
  simp only [bitMass_centeredBit hp hp', Fintype.sum_bool, Bool.false_eq_true, if_true, if_false]
  ring

theorem fourier_derivative_with {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (s : Finset (Fin n)) (hi : i ∈ s) :
    fourier p (bitDerivative p f i) s = 0 := by
  unfold bitDerivative
  rw [fourier_scale, fourier_sub, fourier_fixedBit_with p f i true s hi,
    fourier_fixedBit_with p f i false s hi]
  ring

theorem derivative_energy {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Assignment n → ℝ) (i : Fin n) :
    (∑ x : Assignment n, assignmentMass p x * bitDerivative p f i x ^ 2) =
      ∑ s : Finset (Fin n), if i ∈ s then fourier p f s ^ 2 else 0 := by
  rw [← parseval p hp, sum_mask_pairs i, sum_mask_pairs i]
  apply Finset.sum_congr rfl
  intro s hs
  have hi : i ∉ s := (mem_masksAway i s).1 hs
  have hI : i ∈ insert i s := Finset.mem_insert_self _ _
  rw [fourier_derivative_away p f i s hi (hp i).1 (hp i).2,
    fourier_derivative_with p f i _ hI, if_neg hi, if_pos hI]
  ring

/-- Total spectral influence is the sum of the exact biased derivative energies. -/
theorem influence_eq_derivative_energy {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Assignment n → ℝ) :
    influence p f = ∑ i, ∑ x : Assignment n, assignmentMass p x * bitDerivative p f i x ^ 2 := by
  simp_rw [derivative_energy p hp, influence]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  have hfin : (Finset.univ.filter (fun i => i ∈ s)) = s := by ext i; simp
  rw [hfin]
  simp [nsmul_eq_mul]

theorem joinBit_reconstruct {n : ℕ} (i : Fin n) (x : Assignment n) :
    joinBit i (x i) (fun j => x j) = x := by
  funext j
  by_cases e : j=i
  · subst j
    simp
  · exact joinBit_away i j e _ _

theorem joinBit_eq_update {n : ℕ} (i : Fin n) (b : Bool) (x : Assignment n) :
    joinBit i b (fun j => x j) = Function.update x i b := by
  funext j
  by_cases e : j=i
  · subst j
    simp
  · rw [joinBit_away i j e, Function.update_of_ne e]

theorem oriented_pivotal_pointwise {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (i : Fin n) (x : Assignment n) :
    (4*η^2)*(if Evaluates d x ∧ ¬Evaluates d (Function.update x i (!x i))
      then (1 : ℝ) else 0) ≤ bitDerivative p (signedDNF d) i x ^ 2 := by
  by_cases ht : Evaluates d x ∧ ¬Evaluates d (Function.update x i (!x i))
  · rw [if_pos ht, mul_one]
    have hp₁ : 0 ≤ p i := hη.le.trans (hp i).1
    have hp₂ : 0 ≤ 1-p i := by linarith [(hp i).2]
    have hsq := Real.sq_sqrt (mul_nonneg hp₁ hp₂)
    have hprod : η*η ≤ p i*(1-p i) :=
      mul_le_mul (hp i).1 (by linarith [(hp i).2]) hη.le hp₁
    have hx : joinBit i (x i) (fun j => x j) = x := joinBit_reconstruct i x
    have hf : joinBit i (!x i) (fun j => x j) = Function.update x i (!x i) := joinBit_eq_update _ _ _
    have hpos : signedDNF d x = 1 := by simp [signedDNF, ht.1]
    have hneg : signedDNF d (Function.update x i (!x i)) = -1 := by simp [signedDNF, ht.2]
    unfold bitDerivative fixedBit
    cases hxi : x i with
    | false =>
      simp only [hxi, Bool.not_false] at hx hf hneg
      rw [hx, hf, hpos, hneg, mul_pow, hsq]
      nlinarith
    | true =>
      simp only [hxi, Bool.not_true] at hx hf hneg
      rw [hx, hf, hpos, hneg, mul_pow, hsq]
      nlinarith
  · rw [if_neg ht, mul_zero]
    exact sq_nonneg _

/-- The Fourier influence controls the oriented true-to-false witness masses.
The constant (4η²) is uniform over all the biased product laws considered. -/
theorem oriented_pivotal_mass_le_influence {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    (4*η^2) * (∑ i, eventMass (fun l => bitMass (p l))
      (fun x => Evaluates d x ∧ ¬Evaluates d (Function.update x i (!x i)))) ≤
      influence p (signedDNF d) := by
  have hp' : ∀ i, 0 < p i ∧ p i < 1 :=
    fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  rw [influence_eq_derivative_energy p hp', Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold eventMass cubeMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  change _ * (assignmentMass p x * _) ≤ _
  rw [mul_left_comm]
  unfold assignmentMass
  apply mul_le_mul_of_nonneg_left
  · by_cases ht : Evaluates d x ∧ ¬Evaluates d (Function.update x i (!x i))
    · simpa only [if_pos ht] using oriented_pivotal_pointwise p d η hη hp i x
    · simp only [if_neg ht, mul_zero]
      exact sq_nonneg _
  · apply Finset.prod_nonneg
    intro j _
    exact bitMass_nonneg (p j) (x j) (hp' j).1.le (hp' j).2.le

#print axioms influence_eq_derivative_energy
#print axioms oriented_pivotal_mass_le_influence
end
end BoundedReadFourier
