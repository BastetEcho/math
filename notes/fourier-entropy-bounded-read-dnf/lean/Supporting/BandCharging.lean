import Supporting.CappedWeights

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

/-- On the descending side of a single exponential, a larger cost
contributes less weighted mass. This proof uses only `1+x≤exp x`. -/
theorem cost_times_exp_neg_antitone {u v k : ℝ} (h : u ≤ v) (_hk : 0 ≤ k)
    (hu : 0 ≤ u) (hku : 1 ≤ k*u) :
    v*Real.exp (-k*v) ≤ u*Real.exp (-k*u) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*(v-u))) hu
  have hv : v ≤ u * Real.exp (k*(v-u)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hku)]
  calc
    _ ≤ (u*Real.exp (k*(v-u)))*Real.exp (-k*v) :=
      mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show k*(v-u)+ -k*v = -k*u by ring]

theorem soft_cost_charge {u a : ℝ} (hu : 1 ≤ u) (hua : 2*u ≤ a) :
    a*Real.exp (-3*a/4) ≤ 2*u*Real.exp (-3*u/2) := by
  have h := cost_times_exp_neg_antitone (k := 3/4) hua (by norm_num)
    (by linarith) (by linarith)
  convert h using 1 <;> ring_nf

theorem quadratic_charge_absorbed (K u : ℝ) (hK : 0 ≤ K) (hu : 0 ≤ u) :
    (K*u)*(2*u*Real.exp (-3*u/2)) ≤ 4*K*(u*Real.exp (-u)) := by
  have h : u ≤ 2 * Real.exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  calc
    _ = 2*K*u*u*Real.exp (-3*u/2) := by ring
    _ ≤ 2*K*u*(2*Real.exp (u/2))*Real.exp (-3*u/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ 2*K*u)) (Real.exp_nonneg (-3*u/2))
    _ = _ := by
      rw [show 2*K*u*(2*Real.exp (u/2))*Real.exp (-3*u/2) =
          4*K*u*(Real.exp (u/2)*Real.exp (-3*u/2)) by ring]
      rw [← Real.exp_add, show u/2 + -3*u/2 = -u by ring]
      ring

/-- Badly unbalanced clauses can charge their decaying mass to small
neighbors. The whole charge is controlled by the ordinary clause budget. -/
theorem sum_irregular_cost_charge {ι : Type*} [Fintype ι]
    (Γ : ι → Finset ι) (a : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ j, 1 ≤ a j) (hΓ : ∀ i, ((Γ i).card : ℝ) ≤ K*a i)
    (hsym : ∀ i j, j ∈ Γ i → i ∈ Γ j) :
    (∑ i ∈ Finset.univ.filter (fun j => ¬regularCost Γ a j),
        a i*Real.exp (-3*a i/4)) ≤ 4*K*∑ i, a i*Real.exp (-a i) := by
  let V := Finset.univ.filter (fun j => ¬regularCost Γ a j)
  have hex (i : ι) (hi : i ∈ V) : ∃ j, j ∈ Γ i ∧ a j < a i / 2 := by
    by_contra hh
    apply (Finset.mem_filter.mp hi).2
    intro j hj
    exact le_of_not_gt (fun h => hh ⟨j, hj, h⟩)
  let f (i : ι) := if h : i ∈ V then Classical.choose (hex i h) else i
  have hf (i : ι) (hi : i ∈ V) : f i ∈ Γ i ∧ a (f i) < a i / 2 := by
    simpa only [f, dif_pos hi] using Classical.choose_spec (hex i hi)
  let F (j : ι) := V.filter (fun i => f i=j)
  have hF (j : ι) : F j ⊆ Γ j := fun i hi =>
    (Finset.mem_filter.mp hi).2 ▸ hsym i (f i) (hf i (Finset.mem_filter.mp hi).1).1
  have hcard (j : ι) : ((F j).card : ℝ) ≤ K*a j := by
    refine le_trans ?_ (hΓ j)
    exact_mod_cast Finset.card_le_card (hF j)
  let w (i : ι) := a i*Real.exp (-3*a i/4)
  have hb (j : ι) : (∑ i ∈ F j, w i) ≤ 4*K*(a j*Real.exp (-a j)) := by
    have ht (i : ι) (hi : i ∈ F j) : w i ≤ 2*a j*Real.exp (-3*a j/2) := by
      have hd := hf i (Finset.mem_filter.mp hi).1
      rw [(Finset.mem_filter.mp hi).2] at hd
      exact soft_cost_charge (ha j) (by linarith [hd.2])
    calc
      _ ≤ ∑ _i ∈ F j, 2*a j*Real.exp (-3*a j/2) := Finset.sum_le_sum ht
      _ = ((F j).card : ℝ)*(2*a j*Real.exp (-3*a j/2)) := by simp [nsmul_eq_mul]
      _ ≤ (K*a j)*(2*a j*Real.exp (-3*a j/2)) :=
        mul_le_mul_of_nonneg_right (hcard j) (by positivity [ha j])
      _ ≤ _ := quadratic_charge_absorbed K (a j) hK (by linarith [ha j])
  have hsum : (∑ i ∈ V, w i) = ∑ j, ∑ i ∈ F j, w i := by
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [eq_comm]
  change (∑ i ∈ V, w i) ≤ _
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => hb j)

#print axioms sum_irregular_cost_charge
end
end BoundedReadFourier
