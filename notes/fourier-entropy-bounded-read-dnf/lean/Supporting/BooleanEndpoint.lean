import Supporting.RestrictionEntropy

/-! The Boolean-output correction for the indicator entropy potential. -/
namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem binaryEntropy_four_variance_le (β : ℝ) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    binaryEntropy (4*β*(1-β)) ≤ 4*binaryEntropy β := by
  let a := β
  let b := 1-β
  let u := a*b
  let q := 2*u
  have ha : 0 ≤ a := h₀
  have hb : 0 ≤ b := sub_nonneg.mpr h₁
  have hu : 0 ≤ u := mul_nonneg ha hb
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 2*q ≤ 1 := by
    dsimp [q, u, a, b]
    nlinarith [sq_nonneg (2*β-1)]
  have hcontra := entropyTerm_concave.2 (show 1-2*q ∈ Set.Ici 0 from sub_nonneg.mpr hq₂)
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+(1/2)=1 by norm_num)
  have hOne : entropyTerm 1 = 0 := by simp [entropyTerm]
  simp only [smul_eq_mul, hOne, mul_zero, add_zero] at hcontra
  rw [show (1/2:ℝ)*(1-2*q)+(1/2)*1=1-q by ring] at hcontra
  have hsum := entropyTerm_add_le_split q q hq hq
  rw [← two_mul] at hsum
  have hdouble : binaryEntropy (2*q) ≤ 2*binaryEntropy q := by
    unfold binaryEntropy
    linarith
  have hpart := entropyTerm_add_le_split u u hu hu
  rw [← two_mul] at hpart
  change entropyTerm q ≤ _ at hpart
  have hparts := entropyTerm_add_le_split (a*a) (b*b) (mul_nonneg ha ha) (mul_nonneg hb hb)
  rw [show a*a+b*b=1-q by dsimp [q,u,a,b]; ring] at hparts
  rw [entropyTerm_mul a b ha hb]
    at hpart
  rw [entropyTerm_mul a a ha ha, entropyTerm_mul b b hb hb] at hparts
  have hbinary : binaryEntropy q ≤ 2*binaryEntropy β := by
    unfold binaryEntropy
    have hsum : a+b=1 := by dsimp [a,b]; ring
    change entropyTerm q + entropyTerm (1-q) ≤ 2*(entropyTerm a + entropyTerm b)
    calc
      _ ≤ 2*(a*entropyTerm b+b*entropyTerm a) +
          (a*entropyTerm a+a*entropyTerm a + (b*entropyTerm b+b*entropyTerm b)) :=
        add_le_add (by simpa only [two_mul] using hpart) hparts
      _ = _ := by rw [← one_mul (2 * (entropyTerm a + entropyTerm b)), ← hsum]; ring
  rw [show 4*β*(1-β)=2*q by dsimp [q,u,a,b]; ring]
  linarith

theorem indicator_entropy_potential_identity {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (g : Assignment n → ℝ)
    (hg : ∀ x, g x = 0 ∨ g x = 1) (β : ℝ) (hβ : spectralMass p g = β)
    (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    entropy p (fun x => 1-2*g x) =
      4*spectralPotential p g + binaryEntropy (4*β*(1-β)) - 4*β*binaryEntropy β := by
  have hhead : fourier p g ∅ = β := (indicator_spectral_mass p hp g hg).symm.trans hβ
  let t (s : Finset (Fin n)) : ℝ := if s = ∅ then 0 else fourier p g s ^ 2
  have ht (s) : 0 ≤ t s := by unfold t; split <;> positivity
  have htail : (∑ s, t s) = β*(1-β) := by
    have htotal := hβ
    unfold spectralMass at htotal
    rw [sum_split_empty, hhead] at htotal
    change β^2 + (∑ s, t s) = β at htotal
    linarith
  have hgEntropy : spectralPotential p g =
      entropyTerm (β^2) + (∑ s, entropyTerm (t s)) - entropyTerm β := by
    unfold spectralPotential unnormalizedEntropy
    rw [show (∑ s, fourier p g s ^ 2) = β from hβ]
    rw [sum_split_empty]
    dsimp only
    rw [hhead]
    congr 2
    apply Finset.sum_congr rfl
    intro s _
    unfold t
    split <;> simp [entropyTerm_zero]
  have hgBool : entropy p (fun x => 1-2*g x) =
      entropyTerm (1-4*β*(1-β)) + (∑ s, entropyTerm (4*t s)) := by
    unfold entropy
    rw [sum_split_empty]
    simp_rw [fourier_one_sub_double]
    simp only [if_true, hhead]
    congr 1
    · congr 1
      ring
    · apply Finset.sum_congr rfl
      intro s _
      unfold t
      split
      · simp [entropyTerm_zero]
      · congr 1
        ring
  have hs : (∑ s, entropyTerm (4 * t s)) =
      4 * (∑ s, entropyTerm (t s)) + (β*(1-β))*entropyTerm 4 := by
    simp_rw [entropyTerm_mul 4 _ (by norm_num) (ht _), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, htail]
  rw [hgBool, hgEntropy, hs]
  unfold binaryEntropy
  rw [show β^2 = β*β by ring, entropyTerm_mul β β h₀ h₀,
    show 4*β*(1-β)=4*(β*(1-β)) by ring,
    entropyTerm_mul 4 (β*(1-β)) (by norm_num) (mul_nonneg h₀ (sub_nonneg.mpr h₁)),
    entropyTerm_mul β (1-β) h₀ (sub_nonneg.mpr h₁)]
  ring

theorem signedDNF_entropy_le_indicator {n m : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (d : Fin m → Clause n) :
    let β := spectralMass p (falseDNF d)
    entropy p (signedDNF d) ≤
      4*spectralPotential p (falseDNF d) +
        4*(entropyTerm β + entropyTerm (1-β)) := by
  dsimp only
  let β := spectralMass p (falseDNF d)
  have h₀ : 0 ≤ β := spectralMass_nonnegative _ _
  have h₁ : β ≤ 1 := falseDNF_spectralMass_le_one p hp d
  have hH : 0 ≤ binaryEntropy β := add_nonneg
    (entropyTerm_nonnegative_unit h₀ h₁)
    (entropyTerm_nonnegative_unit (sub_nonneg.mpr h₁) (by linarith))
  rw [signedDNF_eq_one_sub_false, indicator_entropy_potential_identity p hp _ (falseDNF_indicator d)
    β rfl h₀ h₁]
  have hs := binaryEntropy_four_variance_le β h₀ h₁
  have hterm : 0 ≤ 4*β*binaryEntropy β := by positivity
  change _ ≤ 4*spectralPotential p (falseDNF d) + 4*binaryEntropy β
  linarith

#print axioms binaryEntropy_four_variance_le
#print axioms indicator_entropy_potential_identity
#print axioms signedDNF_entropy_le_indicator
end
end BoundedReadFourier
