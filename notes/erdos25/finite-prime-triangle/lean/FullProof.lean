import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Finset

namespace PrimeTriangle

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def bit (b : Bool) : ℕ := if b then 1 else 0

def projAB (T : A → B → C → Bool) (ab : A × B) : ℕ :=
  if ∃ c, T ab.1 ab.2 c = true then 1 else 0
def projAC (T : A → B → C → Bool) (ac : A × C) : ℕ :=
  if ∃ b, T ac.1 b ac.2 = true then 1 else 0
def projBC (T : A → B → C → Bool) (bc : B × C) : ℕ :=
  if ∃ a, T a bc.1 bc.2 = true then 1 else 0

def countT (T : A → B → C → Bool) : ℕ :=
  ∑ ab : A × B, ∑ c : C, bit (T ab.1 ab.2 c)
def countAB (T : A → B → C → Bool) : ℕ := ∑ ab, projAB T ab
def countAC (T : A → B → C → Bool) : ℕ := ∑ ac, projAC T ac
def countBC (T : A → B → C → Bool) : ℕ := ∑ bc, projBC T bc

theorem discrete_triangle (T : A → B → C → Bool) :
    countT T ^ 2 ≤ countAB T * countAC T * countBC T := by
  let f := projAB T
  let g := projAC T
  let h := projBC T
  let k (ab : A × B) : ℕ := ∑ c : C, g (ab.1,c) * h (ab.2,c)
  have hf (ab : A × B) : f ab ^ 2 = f ab := by
    dsimp [f, projAB]
    split <;> simp
  have hg (ac : A × C) : g ac ^ 2 = g ac := by
    dsimp [g, projAC]
    split <;> simp
  have hh (bc : B × C) : h bc ^ 2 = h bc := by
    dsimp [h, projBC]
    split <;> simp
  have cover (ab : A × B) (c : C) :
      bit (T ab.1 ab.2 c) ≤ f ab * (g (ab.1,c) * h (ab.2,c)) := by
    cases ht : T ab.1 ab.2 c
    · simp [bit]
    · have hab : ∃ c', T ab.1 ab.2 c' = true := ⟨c, ht⟩
      have hac : ∃ b', T ab.1 b' c = true := ⟨ab.2, ht⟩
      have hbc : ∃ a', T a' ab.2 c = true := ⟨ab.1, ht⟩
      simp [bit, f, g, h, projAB, projAC, projBC, hab, hac, hbc]
  have hT : countT T ≤ ∑ ab : A × B, f ab * k ab := by
    unfold countT
    apply Finset.sum_le_sum
    intro ab hab
    simp only [k, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => cover ab c
  have CS := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (A × B)) f k
  simp only [hf] at CS
  have hinner (ab : A × B) :
    k ab ^ 2 ≤ (∑ c : C, g (ab.1,c)) * ∑ c : C, h (ab.2,c) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset C)
      (fun c => g (ab.1,c)) (fun c => h (ab.2,c))
    simpa only [k, hg, hh] using hc
  have hsum : (∑ ab : A × B, k ab ^ 2) ≤ countAC T * countBC T := by
    calc
      _ ≤ ∑ ab : A × B, (∑ c : C, g (ab.1,c)) * ∑ c : C, h (ab.2,c) :=
        Finset.sum_le_sum fun ab _ => hinner ab
      _ = countAC T * countBC T := by
        simp only [Fintype.sum_prod_type, countAC, countBC, g, h]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
  calc
    countT T ^ 2 ≤ (∑ ab : A × B, f ab * k ab) ^ 2 :=
      Nat.pow_le_pow_left hT 2
    _ ≤ (∑ ab : A × B, f ab) * ∑ ab : A × B, k ab ^ 2 := CS
    _ ≤ countAB T * countAC T * countBC T := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hsum

abbrev Grid := Fin 2 → Fin 3 → Fin 5 → Bool

def score (T : Grid) : ℕ :=
  5 * (6 - countAB T) + 3 * (10 - countAC T) + 2 * (15 - countBC T)
def deleted (T : Grid) : ℕ := 30 - countT T

theorem proj_bound (T : Grid) :
    countAB T ≤ 6 ∧ countAC T ≤ 10 ∧ countBC T ≤ 15 := by
  constructor
  · unfold countAB
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 3, 1 :=
        Finset.sum_le_sum fun ab _ => by unfold projAB; split <;> omega
      _ = 6 := by simp
  constructor
  · unfold countAC
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 5, 1 :=
        Finset.sum_le_sum fun ac _ => by unfold projAC; split <;> omega
      _ = 10 := by simp
  · unfold countBC
    calc
      _ ≤ ∑ _ : Fin 3 × Fin 5, 1 :=
        Finset.sum_le_sum fun bc _ => by unfold projBC; split <;> omega
      _ = 15 := by simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem arithmetic_bound :
    ∀ (x : Fin 7) (y : Fin 11) (z : Fin 16),
      5*x.val + 3*y.val + 2*z.val ≤ 45 → x.val*y.val*z.val < 121 := by
  decide

theorem triangle_lower (T : Grid) (hs : 45 ≤ score T) : 20 ≤ deleted T := by
  obtain ⟨hab,hac,hbc⟩ := proj_bound T
  have hw := discrete_triangle T
  have hsum : 5 * countAB T + 3 * countAC T + 2 * countBC T ≤ 45 := by
    unfold score at hs
    omega
  have ha := arithmetic_bound
    ⟨countAB T, by omega⟩ ⟨countAC T, by omega⟩ ⟨countBC T, by omega⟩ hsum
  simp only at ha
  have hlt : countT T ^ 2 < 121 := lt_of_le_of_lt hw ha
  have hc : countT T ≤ 10 := by
    by_contra! hc
    have h11 : 11 ≤ countT T := hc
    have hpow := Nat.pow_le_pow_left h11 2
    omega
  unfold deleted
  omega

/-- Survivors are (x=1, y=1 or 2, any z). The other 20 cells are deleted. -/
def witness : Grid := fun a b _ => decide (a.val = 1 ∧ 1 ≤ b.val)

theorem triangle_witness : deleted witness = 20 ∧ score witness = 45 := by decide

theorem triangle_exact :
    (∀ T : Grid, 45 ≤ score T → 20 ≤ deleted T) ∧
    (∃ T : Grid, deleted T = 20 ∧ score T = 45) :=
  ⟨triangle_lower, ⟨witness, triangle_witness⟩⟩

def coords (n : Fin 30) : Fin 2 × Fin 3 × Fin 5 :=
  (⟨n.val % 2, Nat.mod_lt _ (by decide)⟩,
   ⟨n.val % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨n.val % 5, Nat.mod_lt _ (by decide)⟩)

def combine (x : Fin 2 × Fin 3 × Fin 5) : Fin 30 :=
  ⟨(15*x.1.val + 10*x.2.1.val + 6*x.2.2.val) % 30, Nat.mod_lt _ (by decide)⟩

theorem coords_left : ∀ n : Fin 30, combine (coords n) = n := by decide
theorem coords_right : ∀ x : Fin 2 × Fin 3 × Fin 5, coords (combine x) = x := by decide

def crtEquiv : Fin 30 ≃ Fin 2 × Fin 3 × Fin 5 :=
  ⟨coords, combine, coords_left, coords_right⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem gate_fibers : ∀ n m : Fin 30,
    ((n.val % 6 = m.val % 6) ↔
      ((coords n).1 = (coords m).1 ∧ (coords n).2.1 = (coords m).2.1)) ∧
    ((n.val % 10 = m.val % 10) ↔
      ((coords n).1 = (coords m).1 ∧ (coords n).2.2 = (coords m).2.2)) ∧
    ((n.val % 15 = m.val % 15) ↔
      ((coords n).2.1 = (coords m).2.1 ∧ (coords n).2.2 = (coords m).2.2)) := by
  decide

#print axioms discrete_triangle
#print axioms arithmetic_bound
#print axioms coords_left
#print axioms coords_right
#print axioms gate_fibers
#print axioms triangle_exact
end PrimeTriangle
