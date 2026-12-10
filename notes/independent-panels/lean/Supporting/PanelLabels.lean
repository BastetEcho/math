import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace PanelLabels

private def cutoffEquiv (N m : ℕ) [NeZero N] (hm : m ≤ N) :
    {x : ZMod N // x.val < m} ≃ Fin m where
  toFun x := ⟨x.1.val, x.2⟩
  invFun i := ⟨(i.val : ZMod N), by rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm)]; exact i.isLt⟩
  left_inv x := Subtype.ext (ZMod.natCast_zmod_val x.1)
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_le hm))

theorem cutoff_count (N m : ℕ) [NeZero N] (hm : m ≤ N) (c : ZMod N) :
    (∑ x : ZMod N, if (x + c).val < m then (1 : ℚ) else 0) = (m : ℚ) := by
  classical
  calc
    _ = ∑ x : ZMod N, if x.val < m then (1 : ℚ) else 0 :=
      Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
    _ = (Fintype.card {x : ZMod N // x.val < m} : ℚ) := by
      rw [Finset.sum_boole]
      congr 1
      symm
      exact Fintype.card_ofFinset (Finset.univ.filter (fun x : ZMod N => x.val < m)) (by intro x; change _ ↔ x.val < m; simp)
    _ = (m : ℚ) := by rw [Fintype.card_congr (cutoffEquiv N m hm), Fintype.card_fin]

/-- A single remaining uniform label makes the acceptance probability independent
of the fixed offset contributed by every other label. -/
theorem cutoff_average (N m : ℕ) [NeZero N] (hm : m ≤ N) (c : ZMod N) :
    (∑ x : ZMod N, (1 / (N : ℚ)) * (if (x + c).val < m then 1 else 0)) =
      (m : ℚ) / N := by
  rw [← Finset.mul_sum, cutoff_count N m hm c]
  ring

theorem common_cutoffs {X : Type*} [Fintype X] (r : X → ℚ)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1) :
    ∃ (N : ℕ) (m : X → ℕ), 0 < N ∧ ∀ x, m x ≤ N ∧ (m x : ℚ) / N = r x := by
  classical
  let N : ℕ := ∏ x, (r x).den
  have hN : 0 < N := Finset.prod_pos fun x _ => (r x).den_pos
  have hd (x : X) : (r x).den ∣ N :=
    Finset.dvd_prod_of_mem (fun y => (r y).den) (Finset.mem_univ x)
  choose q hq using hd
  let m (x : X) : ℕ := (r x).num.toNat * q x
  refine ⟨N, m, hN, fun x => ?_⟩
  have hn : 0 ≤ (r x).num := (Rat.num_nonneg).mpr (hr x).1
  have hmul : (m x : ℚ) = r x * N := by
    dsimp only [m]
    have hc : (((r x).num.toNat : ℕ) : ℚ) = (r x).num := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [Nat.cast_mul, hc, hq x, Nat.cast_mul, ← mul_assoc]
    have hdq : ((r x).den : ℚ) ≠ 0 := by exact_mod_cast (r x).den_ne_zero
    rw [(eq_div_iff hdq).mp (Rat.num_div_den (r x)).symm]
  have hNq : 0 < (N : ℚ) := by exact_mod_cast hN
  exact ⟨by exact_mod_cast (show (m x : ℚ) ≤ N by nlinarith [(hr x).2]), 
    (div_eq_iff hNq.ne').2 hmul⟩

#print axioms cutoff_average
#print axioms common_cutoffs
end PanelLabels
