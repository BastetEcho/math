import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FixedCoin

/-- The two spare pairs provide a deciding bit when the first three have
one or three heads. -/
def gate (a b c d e f g : Bool) : Bool :=
  let heads := a.toNat + b.toNat + c.toNat
  if heads = 2 then true
  else if heads = 0 then false
  else xor (d && e) (f && g)

/-- An observation replaces the distribution of just that coordinate by a
point mass; an unobserved coordinate retains its independent Bernoulli law. -/
def evalBit (p : ℝ) (seen : Option Bool) (h : Bool → ℝ) : ℝ :=
  match seen with
  | some b => h b
  | none => (1-p) * h false + p * h true

def yes (b : Bool) : ℝ := if b then 1 else 0

def observed (o : Option (Fin 7 × Bool)) (i : Fin 7) : Option Bool :=
  match o with
  | none => none
  | some (j,b) => if j = i then some b else none

/-- Exact acceptance probability, unconditioned or after any single peek. -/
def acceptance (p : ℝ) (o : Option (Fin 7 × Bool)) : ℝ :=
  evalBit p (observed o 0) fun a =>
  evalBit p (observed o 1) fun b =>
  evalBit p (observed o 2) fun c =>
  evalBit p (observed o 3) fun d =>
  evalBit p (observed o 4) fun e =>
  evalBit p (observed o 5) fun f =>
  evalBit p (observed o 6) fun g => yes (gate a b c d e f g)

abbrev Pair := ℤ × ℤ

def step (o : Option Bool) (z : Bool → Pair) : Pair :=
  let (a,b) := z false
  let (c,d) := z true
  match o with
  | some false => (2*a,2*b)
  | some true => (2*c,2*d)
  | none => (2*a - 2*b + 2*d, 2*b - a + c)

def val (p : ℝ) (z : Pair) : ℝ :=
  (z.1 : ℝ) + 2*p*(z.2 : ℝ)

private theorem step_val (p : ℝ) (hp : p^2 = 1/2) (o : Option Bool)
    (z : Bool → Pair) :
    val p (step o z) = 2 * evalBit p o (fun b => val p (z b)) := by
  cases h0 : z false with
  | mk a b =>
    cases h1 : z true with
    | mk c d =>
      rcases o with _ | e
      · simp only [step, h0, h1, val, evalBit, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination (4*((b:ℝ)-(d:ℝ))) * hp
      · cases e <;>
          simp only [step, h0, h1, val, evalBit, Int.cast_mul, Int.cast_ofNat] <;> ring

def count (o : Option (Fin 7 × Bool)) : Pair :=
  step (observed o 0) fun a =>
  step (observed o 1) fun b =>
  step (observed o 2) fun c =>
  step (observed o 3) fun d =>
  step (observed o 4) fun e =>
  step (observed o 5) fun f =>
  step (observed o 6) fun g => if gate a b c d e f g then (1,0) else (0,0)

private theorem fold_const (p : ℝ) (o : Option Bool) (c : ℝ) (h : Bool → ℝ) :
    evalBit p o (fun b => c * h b) = c * evalBit p o h := by
  cases o <;> simp only [evalBit]; ring

private theorem val_count (p : ℝ) (hp : p^2=1/2) (o : Option (Fin 7 × Bool)) :
    val p (count o) = 128 * acceptance p o := by
  simp only [count, acceptance, step_val p hp, fold_const]
  have leaf (b : Bool) : val p (if b then (1,0) else (0,0)) = yes b := by
    cases b <;> simp [val, yes]
  simp only [leaf]
  ring

private theorem count_correct (o : Option (Fin 7 × Bool)) : count o = (0,64) := by
  rcases o with _ | ⟨i,b⟩
  · decide
  · fin_cases i <;> cases b <;> decide

theorem seven_flips (p : ℝ) (hp : p^2 = 1/2) (o : Option (Fin 7 × Bool)) :
    acceptance p o = p := by
  have h := val_count p hp o
  rw [count_correct] at h
  simp [val] at h
  linarith

end FixedCoin
