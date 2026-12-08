import Supporting.FourierEntropy
import Supporting.ClauseProbability

namespace BoundedReadFourier
open scoped BigOperators
noncomputable section
open Classical

def clauseScope {n : ℕ} (c : Clause n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (c i).isSome)

theorem clause_hasScope {n : ℕ} (c : Clause n) :
    HasScope (Clause.Matches c) (clauseScope c) := by
  intro x y h
  have he (i : Fin n) (b : Bool) (hb : c i = some b) : x i = y i :=
    h i (by simp [clauseScope, hb])
  exact ⟨fun hx i b hb => (he i b hb).symm.trans (hx i b hb),
    fun hy i b hb => (he i b hb).trans (hy i b hb)⟩

def literalIndicator (l : Option Bool) (b : Bool) : ℝ :=
  if l = none ∨ l = some b then 1 else 0

theorem match_indicator_product {n : ℕ} (c : Clause n) (x : Assignment n) :
    (if Clause.Matches c x then (1 : ℝ) else 0) =
      ∏ i, literalIndicator (c i) (x i) := by
  by_cases h : Clause.Matches c x
  · rw [if_pos h]
    symm
    apply Finset.prod_eq_one
    intro i _
    cases hc : c i with
    | none => simp [literalIndicator]
    | some b => simp [literalIndicator, h i b hc]
  · rw [if_neg h]
    symm
    have hn : ∃ (i : Fin n) (b : Bool), c i = some b ∧ x i ≠ b := by
      by_contra hn
      apply h
      intro i b hi
      by_contra hb
      exact hn ⟨i, b, hi, hb⟩
    obtain ⟨i, b, hi, hb⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [literalIndicator, hi, eq_comm] using hb)

def literalMass (p : ℝ) (l : Option Bool) : ℝ :=
  l.elim 1 (bitMass p)

theorem literalMass_eq_sum (p : ℝ) (l : Option Bool) :
    (∑ b : Bool, bitMass p b * literalIndicator l b) = literalMass p l := by
  cases l with
  | none => simp [literalIndicator, literalMass, bitMass]
  | some b => cases b <;> simp [literalIndicator, literalMass, bitMass]

theorem clause_matching_probability {n : ℕ} (p : Fin n → ℝ) (c : Clause n) :
    eventMass (fun i => bitMass (p i)) (Clause.Matches c) = ∏ i, literalMass (p i) (c i) := by
  unfold eventMass cubeMean
  simp_rw [match_indicator_product, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => bitMass (p i) b * literalIndicator (c i) b)]
  simp_rw [literalMass_eq_sum]

theorem biased_bit_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ i b, 0 ≤ bitMass (p i) b :=
  fun i b => bitMass_nonneg (p i) b (hp i).1 (hp i).2

def clauseFactor {n : ℕ} (c : Clause n) (u : ℝ) (x : Assignment n) : ℝ :=
  if Clause.Matches c x then 1+u else 1

theorem clauseFactor_supported {n : ℕ} (c : Clause n) (u : ℝ) :
    SupportedOn (clauseScope c) (clauseFactor c u) := by
  intro x y h
  simp only [clauseFactor, clause_hasScope c x y h]

theorem cubeMean_bit_affine {n : ℕ} (p : Fin n → ℝ) (F : Assignment n → ℝ) (a : ℝ) :
    cubeMean (fun i => bitMass (p i)) (fun x => 1 + a * F x) =
      1 + a * cubeMean (fun i => bitMass (p i)) F := by
  unfold cubeMean
  simp only [mul_add, mul_one, Finset.sum_add_distrib]
  rw [show (∑ x : Assignment n, ∏ i, bitMass (p i) (x i)) = 1 from assignmentMass_sum p]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem clauseFactor_moment {n r : ℕ} (p : Fin n → ℝ) (c : Clause n) (u : ℝ) :
    cubeMean (fun i => bitMass (p i)) (fun x => clauseFactor c u x ^ r) =
      1 + ((1+u)^r - 1) * ∏ i, literalMass (p i) (c i) := by
  rw [← clause_matching_probability]
  have h (x : Assignment n) : clauseFactor c u x ^ r =
      1 + ((1+u)^r - 1) * (if Clause.Matches c x then 1 else 0) := by
    by_cases t : Clause.Matches c x <;> simp [clauseFactor, t]
  simp_rw [h]
  exact cubeMean_bit_affine p _ _

theorem clause_product_moment {n m r : ℕ} (hr : 0 < r) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (d : Fin m → Clause n) (hd : ReadAtMost d r)
    (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) :
    cubeMean (fun i => bitMass (p i)) (fun x => ∏ j, clauseFactor (d j) (u j) x) ≤
      ∏ j, (1 + ((1+u j)^r - 1) * ∏ i, literalMass (p i) (d j i)) ^ ((r : ℝ)⁻¹) := by
  have hc (i : Fin n) : (Finset.univ.filter fun j => i ∈ clauseScope (d j)).card ≤ r := by
    simpa [clauseScope] using hd i
  have hZ (j : Fin m) (_ : j ∈ Finset.univ) (x : Assignment n) :
      1 ≤ clauseFactor (d j) (u j) x := by
    by_cases h : Clause.Matches (d j) x <;> simp [clauseFactor, h, hu j]
  have h := cube_read_holder Finset.univ r hr n (fun i => bitMass (p i))
    (biased_bit_nonneg hp) (fun i => bitMass_sum (p i)) (fun j => clauseScope (d j))
    (fun j => clauseFactor (d j) (u j)) hc hZ (fun j _ => clauseFactor_supported (d j) (u j))
  simpa only [clauseFactor_moment] using h

#print axioms clause_matching_probability
#print axioms clause_product_moment
end
end BoundedReadFourier
