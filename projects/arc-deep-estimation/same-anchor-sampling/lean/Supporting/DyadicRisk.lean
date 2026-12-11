import Supporting.DyadicCost

namespace AnchorSampling
open scoped BigOperators
noncomputable section

theorem dyadic_rare_budget (M K n : ℕ) (hM : 0 < M) (hn : 0 < n)
    (hnD : n ≤ 4 * 2^K) (C : ℝ) (hC : 0 ≤ C)
    (v₀ vT : ℝ) (v : ℕ → ℝ)
    (h₀ : v₀ ≤ C/(n:ℝ))
    (hT : vT ≤ C/((n:ℝ)*2^K))
    (hV : ∀ j < K, v j ≤ C/((n:ℝ)*2^j)) :
    v₀/(dyadicBase M K : ℝ) +
       (∑ j ∈ Finset.range K, v j/(dyadicPool M K j : ℝ)) +
       vT/(dyadicTerminal M K : ℝ) ≤ 2*C/((M:ℝ)*(n:ℝ)^3) := by
  have hmp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  let d : ℝ := 2^K
  let b : ℝ := (M:ℝ)*(4*d)^2*((K:ℝ)+1)
  let t : ℝ := (M:ℝ)*(4*d)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have eb : (dyadicBase M K : ℝ) = b := by unfold dyadicBase b d; push_cast; rfl
  have et : (dyadicTerminal M K : ℝ) * d = t := by
    have h := dyadic_terminal_exact M K
    unfold t
    dsimp only [d]
    exact_mod_cast h
  have ev (j : ℕ) (hj : j < K) : (dyadicPool M K j : ℝ) * (2:ℝ)^j = b := by
    rw [← eb]
    exact_mod_cast dyadic_pool_exact M K j hj.le
  have eBase : v₀ / (dyadicBase M K : ℝ) ≤ C/((n:ℝ)*b) := by
    rw [eb, ← div_div C (n:ℝ) b]
    exact div_le_div_of_nonneg_right h₀ hb.le
  have eMid (j : ℕ) (hj : j ∈ Finset.range K) :
      v j / (dyadicPool M K j : ℝ) ≤ C/((n:ℝ)*b) := by
    have h := Finset.mem_range.mp hj
    rw [← ev j h, show (n:ℝ)*((dyadicPool M K j : ℝ)*2^j) =
      ((n:ℝ)*2^j)*(dyadicPool M K j : ℝ) by ring, ← div_div]
    exact div_le_div_of_nonneg_right (hV j h) (by positivity)
  have eTerm : vT/(dyadicTerminal M K : ℝ) ≤ C/((n:ℝ)*t) := by
    rw [← et, show (n:ℝ)*((dyadicTerminal M K : ℝ)*d) =
      ((n:ℝ)*d)*(dyadicTerminal M K : ℝ) by ring, ← div_div]
    exact div_le_div_of_nonneg_right hT (by positivity)
  have eSum :
      (∑ j ∈ Finset.range K, v j/(dyadicPool M K j : ℝ)) ≤ (K:ℝ)*(C/((n:ℝ)*b)) := by
    have h := Finset.sum_le_sum eMid
    simpa [nsmul_eq_mul] using h
  have hh : (n:ℝ) ≤ 4*d := by
    unfold d
    exact_mod_cast hnD
  calc
    _ ≤ C/((n:ℝ)*b) + (K:ℝ)*(C/((n:ℝ)*b)) + C/((n:ℝ)*t) :=
      add_le_add (add_le_add eBase eSum) eTerm
    _ = 2*C/((n:ℝ)*t) := by
      have hK : (K:ℝ)+1 ≠ 0 := by positivity
      have hB : b = t*((K:ℝ)+1) := rfl
      rw [hB]
      field_simp
      <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h2 : (n:ℝ)^2 ≤ (4*d)^2 := pow_le_pow_left₀ hnp.le hh 2
      dsimp [t]
      simpa [pow_succ, mul_left_comm, mul_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)*(M:ℝ) by positivity)

#print axioms dyadic_rare_budget
end
end AnchorSampling
