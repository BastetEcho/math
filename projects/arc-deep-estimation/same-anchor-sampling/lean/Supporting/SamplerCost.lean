import Supporting.DyadicCost

namespace AnchorSampling
open scoped BigOperators

def lastLevel (n : ℕ) := Nat.log 2 (n/2)

theorem lastLevel_bounds (n : ℕ) (hn : 2 ≤ n) :
    2*2^(lastLevel n) ≤ n ∧ n < 4*2^(lastLevel n) := by
  have hL := Nat.pow_log_le_self 2 (show n/2 ≠ 0 by omega)
  have hU := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n/2)
  unfold lastLevel
  rw [pow_succ] at hU
  omega

def prefixCalls (M K : ℕ) : ℕ :=
  dyadicBase M K + (∑ j ∈ Finset.range K, dyadicPool M K j * (2*2^j))

def fullCalls (M K : ℕ) : ℕ := 1 + dyadicTerminal M K

/-- Classical scalar-operation budget: at most 20 n² per visited layer,
including accounting for a draw's input and its endpoint operations. -/
def scalarBudget (n M K : ℕ) : ℕ := 20*n^2*(prefixCalls M K + n*fullCalls M K)

theorem scalarBudget_bound (n M K : ℕ) (hn : 0 < n) (hM : 0 < M) (hD : 2*2^K ≤ n) :
    scalarBudget n M K ≤ 340*M*n^4*(K+1)^2 := by
  have hp : prefixCalls M K ≤ 8*M*n^2*(K+1)^2 := by
    apply (dyadic_prefix_layers M K).trans
    calc
      _ = 8*M*(2*2^K)^2*(K+1)^2 := by ring
      _ ≤ _ := by gcongr
  have hF : fullCalls M K ≤ 9*M*n := by
    apply (dyadic_full_calls M K n hD).trans
    have hN : 1 ≤ M*n := Nat.succ_le_of_lt (Nat.mul_pos hM hn)
    calc
      _ ≤ M*n + 8*M*n := Nat.add_le_add_right hN _
      _ = _ := by ring
  have hK : 1 ≤ (K+1)^2 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < K+1) _)
  have hc : n*fullCalls M K ≤ 9*M*n^2*(K+1)^2 := calc
    _ ≤ n*(9*M*n) := Nat.mul_le_mul_left _ hF
    _ = 9*M*n^2*1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hK
  unfold scalarBudget
  apply (Nat.mul_le_mul_left (20*n^2) (Nat.add_le_add hp hc)).trans_eq
  ring

theorem cube_le_doubling_tail (n : ℕ) (hn : 16 ≤ n) : n^3 ≤ 2^(n-1) := by
  have he : 16+(n-16) = n := by omega
  rw [← he]
  generalize n-16 = k
  induction k with
  | zero => decide
  | succ k ih =>
    have hS : (16+(k+1))^3 ≤ 2*(16+k)^3 := by
      have heq : 2*(16+k)^3 = (16+(k+1))^3 + (k^3+45*k^2+669*k+3279) := by ring
      rw [heq]
      omega
    calc
      _ ≤ 2*(16+k)^3 := hS
      _ ≤ 2*2^(16+k-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 16+(k+1)-1 = (16+k-1)+1 by omega,pow_succ']

#print axioms lastLevel_bounds
#print axioms scalarBudget_bound
#print axioms cube_le_doubling_tail
end AnchorSampling
