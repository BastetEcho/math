import Supporting.PanelLabelAverage
import Supporting.PanelRationalBox

open scoped BigOperators
open PanelAveraging PanelLabelAverage
namespace PanelBooleanLift
noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def form (N : ℕ) [NeZero N] (m : (I → X) → ℕ) (z : I → X × ZMod N) : ℚ :=
  labelScore N (m (fun i => (z i).1)) (fun i => (z i).2)

omit [DecidableEq X] in
theorem separate (N : ℕ) [NeZero N] (m : (I → X) → ℕ) (hm : ∀ x, m x ≤ N)
    (w : I → X → ℝ) (l : I → ZMod N → ℚ)
    (hl : ∀ i, ∑ a, l i a = 1) (i : I)
    (hi : ∀ a, l i a = 1 / (N : ℚ)) :
    (∑ z, joint (fun j (b : X × ZMod N) => w j b.1 * (l j b.2 : ℝ)) z *
        (form N m z : ℝ)) =
      ∑ x, joint w x * ((m x : ℚ) / N : ℚ) := by
  classical
  let e : (I → X × ZMod N) ≃ (I → X) × (I → ZMod N) :=
    { toFun := fun z => (fun j => (z j).1, fun j => (z j).2)
      invFun := fun y j => (y.1 j, y.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ p : (I → X) × (I → ZMod N), joint w p.1 *
        ((joint l p.2 * labelScore N (m p.1) p.2 : ℚ) : ℝ) := by
      apply Fintype.sum_equiv e
      intro z
      change _ = joint w (fun j => (z j).1) *
        ((joint l (fun j => (z j).2) * form N m z : ℚ) : ℝ)
      simp only [joint, Finset.prod_mul_distrib, Rat.cast_mul, Rat.cast_prod, mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      change (∑ y, joint w x * ((joint l y * labelScore N (m x) y : ℚ) : ℝ)) = _
      rw [← Finset.mul_sum, ← Rat.cast_sum, label_expectation N (m x) (hm x) i l hl hi]

def freeze {A : Type*} [DecidableEq A] {R : Type*} [Zero R] [One R]
    (S : Finset I) (y : I → A) (p : A → R) (i : I) (x : A) : R :=
  if i ∈ S then (if x = y i then 1 else 0) else p x

omit [Fintype I] in
theorem freeze_sum (S : Finset I) (y : I → X) (p : X → ℝ) (hp : ∑ x, p x = 1)
    (i : I) : ∑ x, freeze S y p i x = 1 := by
  by_cases h : i ∈ S <;> simp [freeze, h, hp]

/-- Every finite rational model with at least one unobserved panel lifts to a
deterministic zero-one model by including a uniform cyclic label in every panel. -/
theorem booleanize (p : X → ℝ) (r : (I → X) → ℚ)
    (hp : ∀ x, 0 < p x) (hp' : ∑ x, p x = 1)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1) (hsym : ∀ (e : Equiv.Perm I) x, r (x ∘ e) = r x) :
    ∃ (N : ℕ) (_ : NeZero N) (q : X × ZMod N → ℝ) (g : (I → X × ZMod N) → ℚ),
      (∀ x, 0 < q x) ∧ (∑ x, q x) = 1 ∧ (∀ z, g z = 0 ∨ g z = 1) ∧
      (∀ (e : Equiv.Perm I) z, g (z ∘ e) = g z) ∧
      ∀ (S : Finset I) (y : I → X × ZMod N), S ≠ Finset.univ →
        (∑ z, joint (freeze S y q) z * (g z : ℝ)) =
          ∑ x, joint (freeze S (fun i => (y i).1) p) x * (r x : ℝ) := by
  classical
  obtain ⟨N, m, hN, hm⟩ := PanelLabels.common_cutoffs r hr
  let : NeZero N := ⟨hN.ne'⟩
  let e : ZMod N → ℚ := fun _ => 1 / (N : ℚ)
  let q (b : X × ZMod N) : ℝ := p b.1 * (e b.2 : ℝ)
  have hepos (a : ZMod N) : 0 < e a := one_div_pos.mpr (by exact_mod_cast hN)
  have hesum : ∑ x, e x = 1 := by
    have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [e, ZMod.card, hn]
  refine ⟨N, inferInstance, q, form N m, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact mul_pos (hp _) (by exact_mod_cast hepos b.2)
  · simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, ← Rat.cast_sum, hesum,
      Rat.cast_one, mul_one, hp']
  · intro x
    unfold form labelScore
    split_ifs <;> simp
  · intro e z
    have hmp (x : I → X) : m (x ∘ e) = m x := by
      have h := ((hm (x ∘ e)).2.trans (hsym e x)).trans (hm x).2.symm
      have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      exact_mod_cast (div_left_inj' hn).mp h
    have hsum : (∑ i, (z (e i)).2) = ∑ i, (z i).2 :=
      Fintype.sum_equiv e _ _ (by intro i; rfl)
    unfold form labelScore
    change (if (∑ i, (z (e i)).2).val < m ((fun i => (z i).1) ∘ e) then 1 else 0) = _
    rw [hmp, hsum]
  · intro S y hS
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra! hn
      exact hS (Finset.eq_univ_of_forall hn)
    let w := freeze S (fun j => (y j).1) p
    let l := freeze S (fun j => (y j).2) e
    have hl (j : I) : ∑ a, l j a = 1 := by
      by_cases hj : j ∈ S <;> simp [l, freeze, hj, hesum]
    have hwi (j : I) (b : X × ZMod N) :
        freeze S y q j b = w j b.1 * (l j b.2 : ℝ) := by
      by_cases hj : j ∈ S
      · by_cases h₁ : b.1 = (y j).1 <;> by_cases h₂ : b.2 = (y j).2 <;>
          simp [freeze, hj, w, l, Prod.ext_iff, h₁, h₂]
      · simp [freeze, hj, w, l, q]
    simp_rw [joint, hwi]
    have H := separate N m (fun x => (hm x).1) w l hl i (by intro a; simp [l, freeze, hi, e])
    simpa only [joint, (fun x => (hm x).2)] using H

#print axioms separate
#print axioms booleanize
end
end PanelBooleanLift
