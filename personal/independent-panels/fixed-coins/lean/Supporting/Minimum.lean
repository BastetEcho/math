import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators
namespace FixedCoin.Optimal

def bit {n : ℕ} (w : Fin (2^n)) (i : Fin n) : Bool := w.val.testBit i.val

def rest {n : ℕ} (w : Fin (2^n)) (i : Fin n) : ℕ :=
  ((List.finRange n).filter (fun j => j != i && bit w j)).length

/-- Conditional acceptance under independent inputs, with coordinate i fixed. -/
def peek {n : ℕ} (f : Fin (2^n) → Bool) (p : ℝ) (i : Fin n) (b : Bool) : ℝ :=
  ∑ w : Fin (2^n), if bit w i = b ∧ f w = true then
    p ^ rest w i * (1-p) ^ (n-1-rest w i) else 0

def coeff (d h : ℕ) : ℤ × ℤ :=
  (List.range d).foldl (fun (a,b) j =>
    if j < h then (2*b,a) else (2*a-2*b,2*b-a)) (1,0)

def count {n : ℕ} (f : Fin (2^n) → Bool) (i : Fin n) (b : Bool) (k : Bool) : ℤ :=
  ∑ w : Fin (2^n), if bit w i = b ∧ f w = true then
    if k then (coeff (n-1) (rest w i)).2 else (coeff (n-1) (rest w i)).1 else 0

def sixRule (w : Fin (2^6)) : Bool :=
  [32,24,34,36,40,48,21,22,25,26,28,38,41,42,44,50,56,
   15,23,27,29,30,39,43,45,46,51,53,54,57,31,47,55,59,61,62].contains w.val

theorem sixCount (i : Fin 6) (b k : Bool) :
    count sixRule i b k = (if k then 16 else 0) := by
  fin_cases i <;> cases b <;> cases k <;> decide

private theorem weight4 (p : ℝ) (hp : p^2=1/2) (h : Fin 5) :
    16 * (p^h.val * (1-p)^(4-h.val)) =
      ((coeff 4 h.val).1 : ℝ) + 2*p*((coeff 4 h.val).2 : ℝ) := by
  fin_cases h
  · change 16 * (p^0 * (1-p)^4) =
      ((coeff 4 0).1 : ℝ) + 2*p*((coeff 4 0).2 : ℝ)
    rw [show coeff 4 0 = (68,-48) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (16*p^2 - 64*p + 104) * hp
  · change 16 * (p^1 * (1-p)^3) =
      ((coeff 4 1).1 : ℝ) + 2*p*((coeff 4 1).2 : ℝ)
    rw [show coeff 4 1 = (-28,20) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (-16*p^2 + 48*p - 56) * hp
  · change 16 * (p^2 * (1-p)^2) =
      ((coeff 4 2).1 : ℝ) + 2*p*((coeff 4 2).2 : ℝ)
    rw [show coeff 4 2 = (12,-8) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (16*p^2 - 32*p + 24) * hp
  · change 16 * (p^3 * (1-p)^1) =
      ((coeff 4 3).1 : ℝ) + 2*p*((coeff 4 3).2 : ℝ)
    rw [show coeff 4 3 = (-4,4) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (-16*p^2 + 16*p - 8) * hp
  · change 16 * (p^4 * (1-p)^0) =
      ((coeff 4 4).1 : ℝ) + 2*p*((coeff 4 4).2 : ℝ)
    rw [show coeff 4 4 = (4,0) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (16*p^2 + 8) * hp
private theorem weight5 (p : ℝ) (hp : p^2=1/2) (h : Fin 6) :
    32 * (p^h.val * (1-p)^(5-h.val)) =
      ((coeff 5 h.val).1 : ℝ) + 2*p*((coeff 5 h.val).2 : ℝ) := by
  fin_cases h
  · change 32 * (p^0 * (1-p)^5) =
      ((coeff 5 0).1 : ℝ) + 2*p*((coeff 5 0).2 : ℝ)
    rw [show coeff 5 0 = (232,-164) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (-32*p^3 + 160*p^2 - 336*p + 400) * hp
  · change 32 * (p^1 * (1-p)^4) =
      ((coeff 5 1).1 : ℝ) + 2*p*((coeff 5 1).2 : ℝ)
    rw [show coeff 5 1 = (-96,68) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (32*p^3 - 128*p^2 + 208*p - 192) * hp
  · change 32 * (p^2 * (1-p)^3) =
      ((coeff 5 2).1 : ℝ) + 2*p*((coeff 5 2).2 : ℝ)
    rw [show coeff 5 2 = (40,-28) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (-32*p^3 + 96*p^2 - 112*p + 80) * hp
  · change 32 * (p^3 * (1-p)^2) =
      ((coeff 5 3).1 : ℝ) + 2*p*((coeff 5 3).2 : ℝ)
    rw [show coeff 5 3 = (-16,12) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (32*p^3 - 64*p^2 + 48*p - 32) * hp
  · change 32 * (p^4 * (1-p)^1) =
      ((coeff 5 4).1 : ℝ) + 2*p*((coeff 5 4).2 : ℝ)
    rw [show coeff 5 4 = (8,-4) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (-32*p^3 + 32*p^2 - 16*p + 16) * hp
  · change 32 * (p^5 * (1-p)^0) =
      ((coeff 5 5).1 : ℝ) + 2*p*((coeff 5 5).2 : ℝ)
    rw [show coeff 5 5 = (0,4) by decide]
    norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
    linear_combination (32*p^3 + 16*p) * hp

private theorem restBound5 (i : Fin 5) (w : Fin (2^5)) : rest w i < 5 := by
  fin_cases i <;> fin_cases w <;> decide

private theorem restBound6 (i : Fin 6) (w : Fin (2^6)) : rest w i < 6 := by
  fin_cases i <;> fin_cases w <;> decide

private theorem bridge {n : ℕ} (f : Fin (2^n) → Bool) (p : ℝ) (i : Fin n) (b : Bool)
    (hw : ∀ w : Fin (2^n), (2:ℝ)^(n-1) * (p^(rest w i) * (1-p)^(n-1-rest w i)) =
      ((coeff (n-1) (rest w i)).1 : ℝ) + 2*p*((coeff (n-1) (rest w i)).2 : ℝ)) :
    (2:ℝ)^(n-1) * peek f p i b =
      (count f i b false : ℝ) + 2*p*(count f i b true : ℝ) := by
  simp only [count, peek, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : bit w i = b ∧ f w = true
  · simp only [if_pos h, Bool.false_eq_true, if_false, if_true]
    exact hw w
  · simp [h]

theorem six_flips (i : Fin 6) (b : Bool) :
    peek sixRule (Real.sqrt 2 / 2) i b = Real.sqrt 2 / 2 := by
  have hp : (Real.sqrt 2 / 2)^2 = 1/2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith
  have H := bridge sixRule (Real.sqrt 2 / 2) i b (fun w => by
    norm_num only [Nat.reduceSub, show (2 : ℝ)^5 = 32 by norm_num]; exact weight5 _ hp ⟨rest w i, restBound6 i w⟩)
  rw [sixCount, sixCount] at H
  norm_num at H
  linarith

-- First test summing fold and collecting linear inequalities.
private def indicator {n : ℕ} (f : Fin (2^n) → Bool) (w : Fin (2^n)) : ℤ :=
  if f w then 1 else 0

private theorem indicatorBounds (f : Fin (2^5) → Bool) (w : Fin (2^5)) :
    0 ≤ indicator f w ∧ indicator f w ≤ 1 := by
  cases h : f w <;> simp [indicator,h]


private def linear (f : Fin (2^5) → Bool) (g : Fin (2^5) → ℤ) : ℤ :=
  ∑ w, g w * indicator f w

private theorem linAdd (f : Fin (2^5) → Bool) (g h : Fin (2^5) → ℤ) :
    linear f (fun w => g w+h w) = linear f g + linear f h := by
  simp only [linear, add_mul, Finset.sum_add_distrib]

private theorem linScale (f : Fin (2^5) → Bool) (c : ℤ) (g : Fin (2^5) → ℤ) :
    linear f (fun w => c*g w) = c * linear f g := by
  simp only [linear, Finset.mul_sum, mul_assoc]

private theorem linSum (f : Fin (2^5) → Bool) (g : Fin 5 → Fin (2^5) → ℤ) :
    linear f (fun w => ∑ i, g i w) = ∑ i, linear f (g i) := by
  simp only [linear, Finset.sum_mul]
  rw [Finset.sum_comm]

private def co (i : Fin 5) (b k : Bool) (w : Fin (2^5)) : ℤ :=
  if bit w i = b then
    if k then (coeff 4 (rest w i)).2 else (coeff 4 (rest w i)).1 else 0

private theorem countAsLin (f : Fin (2^5) → Bool) (i : Fin 5) (b k : Bool) :
    count f i b k = linear f (co i b k) := by
  apply Finset.sum_congr rfl
  intro w _
  cases hf : f w <;> by_cases hb : bit w i = b <;> simp [hb,hf,indicator,co]

private def heads (w : Fin (2^5)) : ℕ :=
  ((List.finRange 5).filter (bit w)).length

private def byWeight (j : ℕ) (w : Fin (2^5)) : ℤ := if heads w = j then 1 else 0

private def headSlice (i : Fin 5) (j : ℕ) (w : Fin (2^5)) : ℤ :=
  if heads w = j ∧ bit w i = true then 1 else 0

private theorem globalCaps (f : Fin (2^5) → Bool) (j : Fin 6) :
    0 ≤ linear f (byWeight j.val) ∧
      linear f (byWeight j.val) ≤ ([1,5,10,10,5,1] : List ℤ)[j.val]! := by
  constructor
  · unfold linear
    apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg
    · unfold byWeight; split <;> omega
    · exact (indicatorBounds f w).1
  · have le : linear f (byWeight j.val) ≤ ∑ w, byWeight j.val w := by
      apply Finset.sum_le_sum
      intro w _
      unfold byWeight
      split <;> simp [(indicatorBounds f w).2]
    have exactCap : (∑ w, byWeight j.val w) = ([1,5,10,10,5,1] : List ℤ)[j.val]! := by
      fin_cases j <;> decide
    exact exactCap ▸ le

private theorem sliceUpper (f : Fin (2^5) → Bool) (i : Fin 5) (j : ℕ) :
    linear f (headSlice i j) ≤ linear f (byWeight j) := by
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_right _ (indicatorBounds f w).1
  unfold headSlice byWeight
  split <;> split <;> omega

private theorem sliceFour (f : Fin (2^5) → Bool) (i : Fin 5) :
    linear f (headSlice i 2) ≤ 4 := by
  have he : (∑ w, headSlice i 2 w) = 4 := by fin_cases i <;> decide
  rw [← he]
  apply Finset.sum_le_sum
  intro w _
  unfold headSlice
  split <;> simp [(indicatorBounds f w).2]

private theorem sliceThree (f : Fin (2^5) → Bool) (i : Fin 5) :
    linear f (byWeight 3) ≤ linear f (headSlice i 3) + 4 := by
  have he : (∑ w, (byWeight 3 w-headSlice i 3 w)) = 4 := by fin_cases i <;> decide
  unfold linear
  rw [← he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : heads w = 3 <;> cases hb : bit w i <;>
    simp [byWeight,headSlice,h,hb,(indicatorBounds f w).2]

private theorem aggregate00 (f : Fin (2^5) → Bool) :
    (∑ i : Fin 5, count f i false false) = (340) * linear f (byWeight 0) + (-112) * linear f (byWeight 1) + (36) * linear f (byWeight 2) + (-8) * linear f (byWeight 3) + (4) * linear f (byWeight 4) := by
  simp only [countAsLin, ← linScale, ← linAdd, ← linSum]
  congr 1
  funext w
  fin_cases w <;> decide

private theorem aggregate01 (f : Fin (2^5) → Bool) :
    (∑ i : Fin 5, count f i false true) = (-240) * linear f (byWeight 0) + (80) * linear f (byWeight 1) + (-24) * linear f (byWeight 2) + (8) * linear f (byWeight 3) := by
  simp only [countAsLin, ← linScale, ← linAdd, ← linSum]
  congr 1
  funext w
  fin_cases w <;> decide

private theorem aggregate10 (f : Fin (2^5) → Bool) :
    (∑ i : Fin 5, count f i true false) = (68) * linear f (byWeight 1) + (-56) * linear f (byWeight 2) + (36) * linear f (byWeight 3) + (-16) * linear f (byWeight 4) + (20) * linear f (byWeight 5) := by
  simp only [countAsLin, ← linScale, ← linAdd, ← linSum]
  congr 1
  funext w
  fin_cases w <;> decide

private theorem aggregate11 (f : Fin (2^5) → Bool) :
    (∑ i : Fin 5, count f i true true) = (-48) * linear f (byWeight 1) + (40) * linear f (byWeight 2) + (-24) * linear f (byWeight 3) + (16) * linear f (byWeight 4) := by
  simp only [countAsLin, ← linScale, ← linAdd, ← linSum]
  congr 1
  funext w
  fin_cases w <;> decide

private theorem headEq0 (f : Fin (2^5) → Bool) (i : Fin 5) :
    count f i true false = (68) * linear f (headSlice i 1) + (-28) * linear f (headSlice i 2) + (12) * linear f (headSlice i 3) + (-4) * linear f (headSlice i 4) + (4) * linear f (headSlice i 5) := by
  simp only [countAsLin, ← linScale, ← linAdd]
  congr 1
  funext w
  fin_cases i <;> fin_cases w <;> decide

private theorem headEq1 (f : Fin (2^5) → Bool) (i : Fin 5) :
    count f i true true = (-48) * linear f (headSlice i 1) + (20) * linear f (headSlice i 2) + (-8) * linear f (headSlice i 3) + (4) * linear f (headSlice i 4) := by
  simp only [countAsLin, ← linScale, ← linAdd]
  congr 1
  funext w
  fin_cases i <;> fin_cases w <;> decide

private theorem countFive (f : Fin (2^5) → Bool) (i : Fin 5) (b : Bool)
    (h : peek f (Real.sqrt 2 / 2) i b = Real.sqrt 2 / 2) :
    count f i b false = 0 ∧ count f i b true = 8 := by
  have hp : (Real.sqrt 2 / 2)^2 = 1/2 := by
    have H := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith
  have H := bridge f (Real.sqrt 2 / 2) i b (fun w => by
    norm_num only [Nat.reduceSub, show (2 : ℝ)^4 = 16 by norm_num]
    exact weight4 _ hp ⟨rest w i, restBound5 i w⟩)
  rw [h] at H
  norm_num at H
  by_cases h8 : count f i b true = 8
  · constructor
    · rw [h8] at H
      have hz : (count f i b false : ℝ) = 0 := by linarith
      exact_mod_cast hz
    · exact h8
  · exfalso
    have hd : (8 - count f i b true : ℤ) ≠ 0 := by omega
    apply irrational_sqrt_two.ne_rational (count f i b false) (8 - count f i b true)
    push_cast
    have hd' : (8 : ℝ) - (count f i b true : ℝ) ≠ 0 := by exact_mod_cast hd
    apply (eq_div_iff hd').2
    linarith

private theorem sliceOneSum (f : Fin (2^5) → Bool) :
    (∑ i : Fin 5, linear f (headSlice i 1)) = linear f (byWeight 1) := by
  rw [← linSum]
  congr 1
  funext w
  fin_cases w <;> decide

private theorem sliceFiveAll (f : Fin (2^5) → Bool) (i : Fin 5) :
    linear f (headSlice i 5) = linear f (byWeight 5) := by
  congr 1
  funext w
  fin_cases i <;> fin_cases w <;> decide

private theorem sliceOneCap (f : Fin (2^5) → Bool) (i : Fin 5) :
    linear f (headSlice i 1) ≤ 1 := by
  have he : (∑ w, headSlice i 1 w) = 1 := by fin_cases i <;> decide
  rw [← he]
  apply Finset.sum_le_sum
  intro w _
  unfold headSlice
  split <;> simp [(indicatorBounds f w).2]

theorem no_five_flips (f : Fin (2^5) → Bool) :
    ¬ (∀ (i : Fin 5) (b : Bool), peek f (Real.sqrt 2 / 2) i b = Real.sqrt 2 / 2) := by
  intro h
  have hC (i : Fin 5) (b : Bool) := countFive f i b (h i b)
  have a00 := aggregate00 f
  have a01 := aggregate01 f
  have a10 := aggregate10 f
  have a11 := aggregate11 f
  simp only [(hC _ _).1, Finset.sum_const_zero] at a00 a10
  simp [(hC _ _).2] at a01 a11
  have C0 := globalCaps f 0
  have C1 := globalCaps f 1
  have C2 := globalCaps f 2
  have C3 := globalCaps f 3
  have C4 := globalCaps f 4
  have C5 := globalCaps f 5
  change 0 ≤ linear f (byWeight 0) ∧ linear f (byWeight 0) ≤ 1 at C0
  change 0 ≤ linear f (byWeight 1) ∧ linear f (byWeight 1) ≤ 5 at C1
  change 0 ≤ linear f (byWeight 2) ∧ linear f (byWeight 2) ≤ 10 at C2
  change 0 ≤ linear f (byWeight 3) ∧ linear f (byWeight 3) ≤ 10 at C3
  change 0 ≤ linear f (byWeight 4) ∧ linear f (byWeight 4) ≤ 5 at C4
  change 0 ≤ linear f (byWeight 5) ∧ linear f (byWeight 5) ≤ 1 at C5
  have profile : linear f (byWeight 1) = 2 ∧ linear f (byWeight 3) = 9 ∧
      linear f (byWeight 4) = 2 ∧ linear f (byWeight 5) = 1 := by
    have h0 : linear f (byWeight 0) = 0 ∨ linear f (byWeight 0) = 1 := by omega
    have h5 : linear f (byWeight 5) = 0 ∨ linear f (byWeight 5) = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h5 with h5 | h5 <;> omega
  have hi : ∃ i : Fin 5, 0 < linear f (headSlice i 1) := by
    by_contra! H
    have sumNonpos : (∑ i : Fin 5, linear f (headSlice i 1)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => H i
    rw [sliceOneSum,profile.1] at sumNonpos
    omega
  obtain ⟨i,hi⟩ := hi
  have e0 := headEq0 f i
  have e1 := headEq1 f i
  rw [(hC i true).1] at e0
  rw [(hC i true).2] at e1
  have d1 := sliceOneCap f i
  have d2 := sliceFour f i
  have d3 := sliceThree f i
  have d4 := sliceUpper f i 4
  have d5 := sliceFiveAll f i
  omega

#print axioms six_flips
#print axioms no_five_flips
end FixedCoin.Optimal
