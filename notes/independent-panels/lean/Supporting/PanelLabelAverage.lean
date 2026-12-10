import Supporting.PanelLabels
import Supporting.PanelAveraging
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open PanelAveraging

namespace PanelLabelAverage

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : ℕ) [NeZero N]

def labelScore (m : ℕ) (x : I → ZMod N) : ℚ :=
  if (∑ i, x i : ZMod N).val < m then 1 else 0

theorem label_expectation (m : ℕ) (hm : m ≤ N) (i : I)
    (w : I → ZMod N → ℚ) (hw : ∀ j, ∑ a, w j a = 1)
    (hi : ∀ a, w i a = 1 / (N : ℚ)) :
    (∑ x, joint w x * labelScore N m x) = m / (N : ℚ) := by
  classical
  let B := {j : I // j ≠ i}
  let e := Equiv.funSplitAt i (ZMod N)
  let u (y : B → ZMod N) := ∏ j, w j.1 (y j)
  let c (y : B → ZMod N) := ∑ j, y j
  have hp (x : I → ZMod N) :
      joint w x = w i (x i) * u (fun j => x j) := by
    unfold joint u
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    rw [Finset.prod_subtype]
    simp
  have hs (x : I → ZMod N) : (∑ j, x j) = x i + c (fun j => x j) := by
    unfold c
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
    rw [Finset.sum_subtype]
    simp
  have htotal : ∑ y, u y = 1 := by
    unfold u
    rw [← Fintype.prod_sum]
    simp only [hw, Finset.prod_const_one]
  calc
    _ = ∑ p : ZMod N × (B → ZMod N),
        u p.2 * (1 / (N : ℚ)) * (if (p.1 + c p.2).val < m then 1 else 0) := by
      apply Fintype.sum_equiv e
      intro x
      change _ = u (fun j => x j) * (1 / (N : ℚ)) *
        (if (x i + c (fun j => x j)).val < m then 1 else 0)
      rw [labelScore, hp, hs, hi, mul_comm (1 / (N : ℚ)) (u _)]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      trans ∑ y, u y * ((m : ℚ) / N)
      · apply Finset.sum_congr rfl
        intro y _
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, PanelLabels.cutoff_average N m hm]
      · rw [← Finset.sum_mul, htotal, one_mul]

#print axioms label_expectation
end PanelLabelAverage
