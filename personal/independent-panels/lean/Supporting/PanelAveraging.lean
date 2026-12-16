import Supporting.PanelConjugateMajority

open scoped BigOperators
open PanelConjugateMajority

namespace PanelAveraging

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

def joint (w : ∀ i, A i → R) (x : ∀ i, A i) : R := ∏ i, w i (x i)

theorem avg_product (w f : ∀ i, A i → R) :
    (∑ x, joint w x * ∏ i, f i (x i)) = ∏ i, ∑ a, w i a * f i a := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun x _ => (Finset.prod_mul_distrib).symm)

theorem avg_packet (w z : ∀ i, A i → R)
    (hw : ∀ i, ∑ a, w i a = 1) (b : I → Bool) :
    (∑ x, joint w x * packet (fun i => z i (x i)) b) =
      packet (fun i => ∑ a, w i a * z i a) b := by
  unfold packet
  rw [avg_product w (fun i a => if b i then z i a else 1 - z i a)]
  apply Finset.prod_congr rfl
  intro i _
  cases b i
  · simp only [Bool.false_eq_true, if_false, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  · simp

theorem avg_majority (k : ℕ) (w z : ∀ i, A i → R)
    (hw : ∀ i, ∑ a, w i a = 1) :
    (∑ x, joint w x * majority k (fun i => z i (x i))) =
      majority k (fun i => ∑ a, w i a * z i a) := by
  simp only [majority, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs
  · exact avg_packet w z hw b
  · simp

variable [Fintype J] [DecidableEq J]

/-- Once more than half of the panels average to the selected conjugate's indicator,
the conditional average of the entire embedding sum is the selected root. -/
theorem avg_selector (k : ℕ) (w : ∀ i, A i → R) (z : ∀ i, A i → J → R)
    (hw : ∀ i, ∑ a, w i a = 1) (s : Finset I) (hn : Fintype.card I ≤ 2*k+1)
    (hs : k < s.card) (v : J → R) (j₀ : J)
    (hz : ∀ i ∈ s, ∀ j, (∑ a, w i a * z i a j) = if j = j₀ then 1 else 0) :
    (∑ x, joint w x * ∑ j, v j * majority k (fun i => z i (x i) j)) = v j₀ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j, v j * majority k (fun i => ∑ a, w i a * z i a j)
  · apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_left_comm (joint w _) (v j)]
    rw [← Finset.mul_sum, avg_majority k w (fun i a => z i a j) hw]
  · exact select_conjugate k (fun i j => ∑ a, w i a * z i a j) s hn hs v j₀ hz

#print axioms avg_selector
end PanelAveraging
