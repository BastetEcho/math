import Mathlib.Tactic
import Mathlib.Data.Nat.Log

namespace AnchorSampling

open scoped BigOperators

def dyadicBase (M K : ℕ) : ℕ := M * (4 * 2^K)^2 * (K+1)
def dyadicPool (M K j : ℕ) : ℕ := (M * 16 * 2^K * (K+1)) * 2^(K-j)
def dyadicTerminal (M K : ℕ) : ℕ := 16 * M * 2^K

theorem dyadic_pool_exact (M K j : ℕ) (hj : j ≤ K) :
    dyadicPool M K j * 2^j = dyadicBase M K := by
  unfold dyadicPool dyadicBase
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  ring

theorem dyadic_terminal_exact (M K : ℕ) :
    dyadicTerminal M K * 2^K = M * (4*2^K)^2 := by
  unfold dyadicTerminal
  ring

theorem dyadic_prefix_layers (M K : ℕ) :
    dyadicBase M K +
      (∑ j ∈ Finset.range K, dyadicPool M K j * (2*2^j)) ≤
    2 * M * (4*2^K)^2 * (K+1)^2 := by
  have hs : (∑ j ∈ Finset.range K, dyadicPool M K j * (2*2^j)) =
      K * (2*dyadicBase M K) := by
    trans ∑ _j ∈ Finset.range K, 2*dyadicBase M K
    · apply Finset.sum_congr rfl
      intro j hj
      have hx := dyadic_pool_exact M K j (Nat.le_of_lt (Finset.mem_range.mp hj))
      calc
        _ = 2*(dyadicPool M K j * 2^j) := by ring
        _ = _ := by rw [hx]
    · simp [nsmul_eq_mul]
  rw [hs]
  have ht : dyadicBase M K + K * (2*dyadicBase M K) ≤
      (2*(K+1))*dyadicBase M K := by
    calc
      _ = (1+2*K)*dyadicBase M K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact ht.trans_eq (by unfold dyadicBase; ring)

theorem dyadic_full_calls (M K n : ℕ) (h : 2 * 2^K ≤ n) :
    1 + dyadicTerminal M K ≤ 1 + 8*M*n := by
  unfold dyadicTerminal
  apply Nat.add_le_add_left
  calc
    _ = (8*M)*(2*2^K) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

#print axioms dyadic_prefix_layers
#print axioms dyadic_full_calls

end AnchorSampling
