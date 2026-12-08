import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fourier entropy of bounded-read DNF under product measures

Definitions for the exact paper target, and auxiliary lemmas.
The declaration `FullStatement` is a proposition, not a proof.
-/
namespace BoundedReadFourier
open scoped BigOperators
noncomputable section

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Clause (n : ℕ) := Fin n → Option Bool

def Clause.Matches {n : ℕ} (t : Clause n) (x : Assignment n) : Prop :=
  ∀ i b, t i = some b → x i = b

def Evaluates {n m : ℕ} (d : Fin m → Clause n) (x : Assignment n) : Prop :=
  ∃ j, Clause.Matches (d j) x

def ReadAtMost {n m : ℕ} (d : Fin m → Clause n) (r : ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun j => (d j i).isSome).card ≤ r

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def assignmentMass {n : ℕ} (p : Fin n → ℝ) (x : Assignment n) : ℝ :=
  ∏ i, bitMass (p i) (x i)

def centeredBit (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

def character {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) (x : Assignment n) : ℝ :=
  ∏ i ∈ s, centeredBit (p i) (x i)

def fourier {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) : ℝ :=
  ∑ x : Assignment n, assignmentMass p x * (f x * character p s x)

def signedDNF {n m : ℕ} (d : Fin m → Clause n) (x : Assignment n) : ℝ :=
  @ite ℝ (Evaluates d x) (Classical.propDecidable _) 1 (-1)

def entropyTerm (a : ℝ) : ℝ := -(a * Real.log a) / Real.log 2

def binaryEntropy (a : ℝ) : ℝ := entropyTerm a + entropyTerm (1 - a)

def entropy {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), entropyTerm (fourier p f s ^ 2)

def influence {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), (s.card : ℝ) * fourier p f s ^ 2

/-- The constant must be independent of the numbers of variables and clauses.
This is the exact paper target, not yet a theorem in this file. -/
def FullStatement : Prop :=
  ∀ (r : ℕ) (η : ℝ), 1 ≤ r → 0 < η → η ≤ 1 / 2 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
        (∀ i, η ≤ p i ∧ p i ≤ 1 - η) →
        ReadAtMost d r →
        entropy p (signedDNF d) ≤ C * influence p (signedDNF d)

theorem bitMass_sum (p : ℝ) : (∑ b : Bool, bitMass p b) = 1 := by
  simp [bitMass]

theorem bitMass_nonneg (p : ℝ) (b : Bool) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    0 ≤ bitMass p b := by
  cases b <;> simp [bitMass] <;> linarith

theorem centeredBit_mean (p : ℝ) :
    (∑ b : Bool, bitMass p b * centeredBit p b) = 0 := by
  simp [bitMass, centeredBit]
  ring

theorem centeredBit_second_moment (p : ℝ) (h₀ : 0 < p) (h₁ : p < 1) :
    (∑ b : Bool, bitMass p b * centeredBit p b ^ 2) = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos h₀ (by linarith)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have hn : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  simp [bitMass, centeredBit, div_pow, hs]
  field_simp [ne_of_gt h₀, show 1 - p ≠ 0 by linarith]
  ring

theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

theorem entropyTerm_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropyTerm (a*b) = a * entropyTerm b + b * entropyTerm a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [entropyTerm]
  rcases hb.eq_or_lt with rfl | hb
  · simp [entropyTerm]
  rw [show entropyTerm (a * b) = -(a * b * Real.log (a*b)) / Real.log 2 by rfl,
    Real.log_mul ha.ne' hb.ne']
  unfold entropyTerm
  ring

/-- Scaling a normalized finite law with mass `a` adds the entropy of that mass. -/
theorem entropy_scaled {ι : Type*} [Fintype ι] (a : ℝ) (q : ι → ℝ)
    (ha : 0 ≤ a) (hq : ∀ i, 0 ≤ q i) (hQ : ∑ i, q i = 1) :
    (∑ i, entropyTerm (a * q i)) = a * (∑ i, entropyTerm (q i)) + entropyTerm a := by
  simp_rw [entropyTerm_mul a _ ha (hq _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hQ, one_mul]

/-- Entropy of a distinguished atom of mass `1-a` and a scaled tail of mass `a`. -/
theorem entropy_atom_tail {ι : Type*} [Fintype ι] (a : ℝ) (q : ι → ℝ)
    (ha : 0 ≤ a) (hq : ∀ i, 0 ≤ q i) (hQ : ∑ i, q i = 1) :
    entropyTerm (1-a) + (∑ i, entropyTerm (a * q i)) =
      binaryEntropy a + a * (∑ i, entropyTerm (q i)) := by
  rw [entropy_scaled a q ha hq hQ, binaryEntropy]
  ring

/-- The entropy identity of Section 3 at the level of the two spectral laws:
their distinguished empty atom is allowed to differ, with the same conditional tail. -/
theorem reweight_spectral_tail {ι : Type*} [Fintype ι] (β : ℝ) (q : ι → ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hq : ∀ i, 0 ≤ q i) (hQ : ∑ i, q i = 1) :
    let V := 4 * β * (1-β)
    let HQ := entropyTerm β + ∑ i, entropyTerm ((1-β) * q i)
    entropyTerm (1-V) + (∑ i, entropyTerm (V * q i)) =
      4 * β * HQ + binaryEntropy V - 4 * β * binaryEntropy β := by
  dsimp only
  have h : 0 ≤ 1-β := sub_nonneg.mpr hβ₁
  have hV : 0 ≤ 4*β*(1-β) := mul_nonneg (mul_nonneg (by norm_num) hβ₀) h
  rw [entropy_atom_tail _ q hV hq hQ, entropy_scaled _ q h hq hQ]
  unfold binaryEntropy
  ring

theorem assignmentMass_sum {n : ℕ} (p : Fin n → ℝ) :
    (∑ x : Assignment n, assignmentMass p x) = 1 := by
  classical
  unfold assignmentMass
  rw [← Fintype.prod_sum]
  simp [bitMass]

/-- One biased coordinate preserves squared mass under the two-term Fourier change
of basis. This is the scalar identity used when projecting the spectrum. -/
theorem one_bit_parseval (p a b : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ((1-p) * a + p * b)^2 +
      ((1-p) * a * centeredBit p false + p * b * centeredBit p true)^2 =
      (1-p) * a^2 + p * b^2 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have hn : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  simp only [centeredBit, Bool.false_eq_true, if_false, if_true]
  rw [show (1-p)*a*((0-p)/Real.sqrt (p*(1-p))) +
      p*b*((1-p)/Real.sqrt (p*(1-p))) =
      (p*(1-p)*(b-a)) / Real.sqrt (p*(1-p)) by ring]
  rw [div_pow, hs]
  field_simp [ne_of_gt hp, show 1 - p ≠ 0 by linarith]
  ring

theorem bitMass_kernel (p : ℝ) (b c : Bool) (hp : 0 < p) (hp' : p < 1) :
    bitMass p b * (1 + centeredBit p b * centeredBit p c) =
      if b = c then 1 else 0 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have hs := Real.sq_sqrt hpos.le
  have hv : p * (1 - p) ≠ 0 := ne_of_gt hpos
  cases b <;> cases c <;>
    simp only [bitMass, centeredBit, Bool.false_eq_true, if_false, if_true,
      Bool.true_eq_false] <;>
    rw [div_mul_div_comm, ← pow_two (Real.sqrt (p*(1-p))), hs] <;>
    field_simp [hv, ne_of_gt hp, show 1 - p ≠ 0 by linarith] <;> ring

theorem weighted_character_kernel {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (x y : Assignment n) :
    assignmentMass p x * (∑ s : Finset (Fin n), character p s x * character p s y) =
      if x = y then 1 else 0 := by
  classical
  have hk : (∑ s : Finset (Fin n), character p s x * character p s y) =
      ∏ i, (1 + centeredBit (p i) (x i) * centeredBit (p i) (y i)) := by
    rw [show (∏ i, (1 + centeredBit (p i) (x i) * centeredBit (p i) (y i))) =
        ∏ i, (centeredBit (p i) (x i) * centeredBit (p i) (y i) + 1) by
      apply Finset.prod_congr rfl
      intro i _
      ring]
    rw [Fintype.prod_add]
    simp only [character, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  rw [hk, assignmentMass, ← Finset.prod_mul_distrib]
  simp_rw [bitMass_kernel _ _ _ (hp _).1 (hp _).2]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h]
    have he : ∃ i, x i ≠ y i := by
      by_contra! hxy
      exact h (funext hxy)
    obtain ⟨i, hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Parseval for all real-valued functions on the finite biased cube. -/
theorem parseval {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Assignment n → ℝ) :
    (∑ s : Finset (Fin n), fourier p f s ^ 2) =
      ∑ x : Assignment n, assignmentMass p x * f x ^ 2 := by
  classical
  calc
    _ = ∑ s : Finset (Fin n), ∑ x : Assignment n, ∑ y : Assignment n,
          (f x * (assignmentMass p y * f y)) *
            (assignmentMass p x * (character p s x * character p s y)) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [fourier, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Assignment n, ∑ y : Assignment n,
          (f x * (assignmentMass p y * f y)) *
            (assignmentMass p x * ∑ s : Finset (Fin n), character p s x * character p s y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [weighted_character_kernel p hp, mul_ite, mul_one, mul_zero]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl]
        ring
      · intro y _ hy
        rw [if_neg (Ne.symm hy)]
      · simp

theorem character_univ {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) (x : Assignment n) :
    character p s x = ∏ i, if i ∈ s then centeredBit (p i) (x i) else 1 := by
  classical
  unfold character
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

theorem fourier_one {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    fourier p (fun _ => 1) s = if s = ∅ then 1 else 0 := by
  classical
  unfold fourier
  simp only [one_mul, character_univ, assignmentMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    bitMass (p i) b * (if i ∈ s then centeredBit (p i) b else 1))]
  by_cases h : s = ∅
  · subst s
    simp [bitMass]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa only [if_pos hi] using centeredBit_mean (p i)

theorem fourier_empty {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) :
    fourier p f ∅ = ∑ x : Assignment n, assignmentMass p x * f x := by
  simp [fourier, character]

theorem fourier_one_sub_double {n : ℕ} (p : Fin n → ℝ) (g : Assignment n → ℝ)
    (s : Finset (Fin n)) :
    fourier p (fun x => 1 - 2 * g x) s =
      (if s = ∅ then 1 else 0) - 2 * fourier p g s := by
  rw [← fourier_one]
  simp only [fourier, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A zero-one indicator's Fourier law has total squared mass equal to its expectation. -/
theorem indicator_spectral_mass {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (g : Assignment n → ℝ) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    (∑ s : Finset (Fin n), fourier p g s ^ 2) = fourier p g ∅ := by
  rw [parseval p hp, fourier_empty]
  apply Finset.sum_congr rfl
  intro x _
  rcases hg x with h | h <;> simp [h]

theorem sum_split_empty {n : ℕ} (a : Finset (Fin n) → ℝ) :
    (∑ s, a s) = a ∅ + ∑ s, if s = ∅ then 0 else a s := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n))), add_comm]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [if_true, add_zero]
  apply Finset.sum_congr rfl
  intro s hs
  rw [if_neg (Finset.ne_of_mem_erase hs)]

/-- The full indicator-to-Boolean entropy identity used in Section 3. -/
theorem indicator_to_boolean_entropy {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (g : Assignment n → ℝ)
    (hg : ∀ x, g x = 0 ∨ g x = 1) (β : ℝ) (hβ : fourier p g ∅ = β)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    entropy p (fun x => 1 - 2 * g x) =
      4 * β * (∑ s : Finset (Fin n), entropyTerm (fourier p g s ^ 2 / β)) +
        binaryEntropy (4*β*(1-β)) - 4*β*binaryEntropy β := by
  classical
  let q : Finset (Fin n) → ℝ := fun s =>
    if s = ∅ then 0 else fourier p g s ^ 2 / (β * (1-β))
  have hb : 0 < β*(1-β) := mul_pos hβ₀ (by linarith)
  have hq : ∀ s, 0 ≤ q s := by
    intro s
    unfold q
    split
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) hb.le
  have htail : ∀ s, (if s = ∅ then 0 else fourier p g s ^ 2) = (β*(1-β)) * q s := by
    intro s
    by_cases hs : s = ∅
    · simp [q, hs]
    · simp [q, hs, mul_div_cancel₀ _ hb.ne']
  have hQ : ∑ s, q s = 1 := by
    have hm := indicator_spectral_mass p hp g hg
    rw [sum_split_empty, hβ] at hm
    simp_rw [htail] at hm
    rw [← Finset.mul_sum] at hm
    have hh : (β*(1-β)) * (∑ s, q s) = (β*(1-β)) * 1 := by
      linarith
    exact mul_left_cancel₀ hb.ne' hh
  have hnorm : (∑ s : Finset (Fin n), entropyTerm (fourier p g s ^ 2 / β)) =
      entropyTerm β + ∑ s, entropyTerm ((1-β) * q s) := by
    rw [sum_split_empty, hβ, pow_two, mul_div_cancel_left₀ _ hβ₀.ne']
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s = ∅
    · simp [q, hs, entropyTerm_zero]
    · simp only [q, hs, if_false]
      congr 1
      field_simp [hβ₀.ne', show 1-β ≠ 0 by linarith]
  have hbool : entropy p (fun x => 1-2*g x) =
      entropyTerm (1-4*β*(1-β)) +
        ∑ s, entropyTerm ((4*β*(1-β)) * q s) := by
    unfold entropy
    rw [sum_split_empty]
    simp_rw [fourier_one_sub_double]
    simp only [if_true, hβ]
    congr 1
    · congr 1
      ring
    · apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s = ∅
      · simp [q, hs, entropyTerm_zero]
      · simp only [q, hs, if_false]
        congr 1
        field_simp [hβ₀.ne', show 1-β ≠ 0 by linarith]
        ring
  rw [hbool, hnorm]
  exact reweight_spectral_tail β q hβ₀.le hβ₁.le hq hQ

abbrev OtherBits {n : ℕ} (i : Fin n) := { j : Fin n // j ≠ i } → Bool

def joinBit {n : ℕ} (i : Fin n) (b : Bool) (y : OtherBits i) : Assignment n :=
  (Equiv.funSplitAt i Bool).symm (b, y)

@[simp] theorem joinBit_at {n : ℕ} (i : Fin n) (b : Bool) (y : OtherBits i) :
    joinBit i b y i = b := by
  simp [joinBit, Equiv.funSplitAt_symm_apply]

theorem joinBit_away {n : ℕ} (i j : Fin n) (h : j ≠ i) (b : Bool) (y : OtherBits i) :
    joinBit i b y j = y ⟨j, h⟩ := by
  simp [joinBit, Equiv.funSplitAt_symm_apply, h]

theorem sum_split_bit {n : ℕ} (i : Fin n) (f : Assignment n → ℝ) :
    (∑ x, f x) = ∑ b : Bool, ∑ y : OtherBits i, f (joinBit i b y) := by
  classical
  rw [← Fintype.sum_prod_type (fun z : Bool × OtherBits i => f (joinBit i z.1 z.2))]
  exact (Equiv.funSplitAt i Bool).symm.sum_comp f |>.symm

def remainingMass {n : ℕ} (i : Fin n) (p : Fin n → ℝ) (y : OtherBits i) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, bitMass (p j) (joinBit i false y j)

theorem assignmentMass_joinBit {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (b : Bool)
    (y : OtherBits i) :
    assignmentMass p (joinBit i b y) = bitMass (p i) b * remainingMass i p y := by
  unfold assignmentMass remainingMass
  rw [← Finset.mul_prod_erase (f := fun j => bitMass (p j) (joinBit i b y j))
     _ (Finset.mem_univ i), joinBit_at]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [joinBit_away i j (Finset.ne_of_mem_erase hj)]

theorem character_joinBit_away {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∉ s) (b : Bool) (y : OtherBits i) :
    character p s (joinBit i b y) = character p s (joinBit i false y) := by
  unfold character
  apply Finset.prod_congr rfl
  intro j hj
  have h : j ≠ i := fun hh => hi (hh ▸ hj)
  simp only [joinBit_away i j h]

def sliceFourier {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) (b : Bool) : ℝ :=
  ∑ y : OtherBits i, remainingMass i p y *
    (f (joinBit i b y) * character p s (joinBit i false y))

theorem fourier_away_bit {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    fourier p f s = ∑ b : Bool, bitMass (p i) b * sliceFourier p f s i b := by
  unfold fourier sliceFourier
  rw [sum_split_bit i]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [assignmentMass_joinBit, character_joinBit_away p s i hi]
  ring

theorem fourier_with_bit {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    fourier p f (insert i s) =
      ∑ b : Bool, bitMass (p i) b * centeredBit (p i) b * sliceFourier p f s i b := by
  unfold fourier sliceFourier
  rw [sum_split_bit i]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [assignmentMass_joinBit]
  have hc : character p (insert i s) (joinBit i b y) =
      centeredBit (p i) b * character p s (joinBit i false y) := by
    rw [← character_joinBit_away p s i hi b y]
    simp [character, Finset.prod_insert hi]
  rw [hc]
  ring

/-- Summing the two frequencies above one mask gives the mixture of the two
slices' spectral masses, weighted by their probabilities. -/
theorem projected_spectral_mass {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (hp : 0 < p i) (hp' : p i < 1) :
    fourier p f s ^ 2 + fourier p f (insert i s) ^ 2 =
      (1-p i) * sliceFourier p f s i false ^ 2 + p i * sliceFourier p f s i true ^ 2 := by
  rw [fourier_away_bit p f s i hi, fourier_with_bit p f s i hi]
  simp only [Fintype.sum_bool, bitMass, Bool.false_eq_true, if_false, if_true]
  convert one_bit_parseval (p i) (sliceFourier p f s i false) (sliceFourier p f s i true) hp hp'
    using 1
  ring

/-- A function independent of coordinate `i` has no Fourier weight on a mask containing it. -/
theorem fourier_zero_of_ignores_bit {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (hf : ∀ y, f (joinBit i false y) = f (joinBit i true y)) :
    fourier p f s = 0 := by
  have he : sliceFourier p f (s.erase i) i true = sliceFourier p f (s.erase i) i false := by
    unfold sliceFourier
    simp_rw [hf]
  rw [← Finset.insert_erase hi, fourier_with_bit p f (s.erase i) i (Finset.notMem_erase _ _)]
  have hb : ∀ b : Bool, sliceFourier p f (s.erase i) i b =
      sliceFourier p f (s.erase i) i false := by
    intro b
    cases b
    · rfl
    · exact he
  simp_rw [hb]
  rw [← Finset.sum_mul, centeredBit_mean, zero_mul]

theorem fourier_sub {n : ℕ} (p : Fin n → ℝ) (f g : Assignment n → ℝ)
    (s : Finset (Fin n)) :
    fourier p (fun x => f x - g x) s = fourier p f s - fourier p g s := by
  simp only [fourier, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The mass of frequencies on which an approximant has no support is bounded
by its squared approximation error. This is the Parseval step of Section 2. -/
theorem spectral_tail_le_l2 {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f g : Assignment n → ℝ) (bad : Finset (Finset (Fin n)))
    (hg : ∀ s ∈ bad, fourier p g s = 0) :
    (∑ s ∈ bad, fourier p f s ^ 2) ≤
      ∑ x : Assignment n, assignmentMass p x * (f x - g x) ^ 2 := by
  classical
  rw [← parseval p hp (fun x => f x - g x)]
  calc
    _ = ∑ s ∈ bad, fourier p (fun x => f x - g x) s ^ 2 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [fourier_sub, hg s hs, sub_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => sq_nonneg (fourier p (fun x => f x - g x) s))

/-- Independence for products of one-bit factors with disjoint active coordinates. -/
theorem coordinate_product_independence {n : ℕ} (p : Fin n → ℝ)
    (a b : Fin n → Bool → ℝ)
    (h : ∀ i, (∀ z, a i z = 1) ∨ (∀ z, b i z = 1)) :
    (∑ x : Assignment n, assignmentMass p x * (∏ i, a i (x i)) * (∏ i, b i (x i))) =
      (∑ x : Assignment n, assignmentMass p x * (∏ i, a i (x i))) *
      (∑ x : Assignment n, assignmentMass p x * (∏ i, b i (x i))) := by
  simp only [assignmentMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : Bool) => bitMass (p i) x * a i x * b i x),
    ← Fintype.prod_sum (fun (i : Fin n) (x : Bool) => bitMass (p i) x * a i x),
    ← Fintype.prod_sum (fun (i : Fin n) (x : Bool) => bitMass (p i) x * b i x),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h i with ha | hb
  · simp only [ha, mul_one, bitMass_sum, one_mul]
  · simp only [hb, mul_one, bitMass_sum]

#print axioms coordinate_product_independence
#print axioms spectral_tail_le_l2
#print axioms projected_spectral_mass
#print axioms fourier_zero_of_ignores_bit
#print axioms indicator_to_boolean_entropy
#print axioms parseval
#print axioms indicator_spectral_mass
#print axioms fourier_one_sub_double
#print axioms bitMass_sum
#print axioms centeredBit_mean
#print axioms centeredBit_second_moment
#print axioms reweight_spectral_tail
#print axioms assignmentMass_sum
#print axioms one_bit_parseval

end
end BoundedReadFourier
