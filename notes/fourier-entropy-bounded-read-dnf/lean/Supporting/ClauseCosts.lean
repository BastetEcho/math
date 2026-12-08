import Supporting.ClauseDNF
import Supporting.CappedWeights

namespace BoundedReadFourier
open scoped BigOperators
noncomputable section
open Classical

def literalCost (p : ℝ) (l : Option Bool) : ℝ := -Real.log (literalMass p l)

def clauseCost {n : ℕ} (p : Fin n → ℝ) (c : Clause n) : ℝ :=
  ∑ i, literalCost (p i) (c i)

theorem bounds_bitMass {p η : ℝ} (hp : η ≤ p ∧ p ≤ 1-η) (b : Bool) :
    η ≤ bitMass p b ∧ bitMass p b ≤ 1-η := by
  cases b <;> simp only [bitMass, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith [hp.1, hp.2]

theorem literal_cost_lower {p η : ℝ} (hη : 0 < η) (hp : η ≤ p ∧ p ≤ 1-η)
    (b : Bool) :
    -Real.log (1-η) ≤ literalCost p (some b) := by
  have h := bounds_bitMass hp b
  exact neg_le_neg (Real.log_le_log (hη.trans_le h.1) h.2)

theorem literal_cost_upper {p η : ℝ} (hη : 0 < η) (hp : η ≤ p ∧ p ≤ 1-η)
    (b : Bool) :
    literalCost p (some b) ≤ -Real.log η := by
  have h := bounds_bitMass hp b
  exact neg_le_neg (Real.log_le_log hη h.1)

theorem clause_cost_lower {n : ℕ} (p : Fin n → ℝ) (c : Clause n) (η : ℝ)
    (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    ((clauseScope c).card : ℝ) * (-Real.log (1-η)) ≤ clauseCost p c := by
  rw [show ((clauseScope c).card : ℝ) * (-Real.log (1-η)) =
      ∑ _i ∈ clauseScope c, -Real.log (1-η) by simp [nsmul_eq_mul]]
  unfold clauseCost
  have he : (∑ i ∈ clauseScope c, literalCost (p i) (c i)) = ∑ i, literalCost (p i) (c i) := by
    unfold clauseScope
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases hc : c i <;> simp [literalCost, literalMass]
  rw [← he]
  apply Finset.sum_le_sum
  intro i hi
  cases hc : c i with
  | none => simp [clauseScope, hc] at hi
  | some b =>
    exact literal_cost_lower hη (hp i) b

theorem clause_matching_probability_exp_cost {n : ℕ} (p : Fin n → ℝ) (c : Clause n)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    eventMass (fun i => bitMass (p i)) (Clause.Matches c) = Real.exp (-clauseCost p c) := by
  rw [clause_matching_probability, clauseCost, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hpos : 0 < literalMass (p i) (c i) := by
    cases hc : c i with
    | none => simp [literalMass]
    | some b => exact hη.trans_le (bounds_bitMass (hp i) b).1
  simp [literalCost, Real.exp_log hpos]

theorem clause_neighbor_card_le {n m r : ℕ} (d : Fin m → Clause n)
    (hr : ReadAtMost d r) (i : Fin m) :
    (overlapNeighbors (fun j => clauseScope (d j)) i).card ≤ r * (clauseScope (d i)).card := by
  let touches (v : Fin n) := Finset.univ.filter (fun j : Fin m => v ∈ clauseScope (d j))
  have hsub : overlapNeighbors (fun j => clauseScope (d j)) i ⊆ (clauseScope (d i)).biUnion touches := by
    intro j hj
    have hq : j ≠ i ∧ ¬Disjoint (clauseScope (d i)) (clauseScope (d j)) := by
      simpa only [overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hov := hq.2
    obtain ⟨v, hva, hvb⟩ := Finset.not_disjoint_iff.mp hov
    exact Finset.mem_biUnion.mpr ⟨v, hva, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩⟩
  calc
    _ ≤ ((clauseScope (d i)).biUnion touches).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ clauseScope (d i), (touches v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ clauseScope (d i), r :=
      Finset.sum_le_sum (fun v _ => by simpa [touches, clauseScope] using hr v)
    _ = _ := by simp [Nat.mul_comm]

theorem clause_neighbor_cost_bound {n m r : ℕ} (d : Fin m → Clause n)
    (hr : ReadAtMost d r) (p : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) (i : Fin m) :
    ((overlapNeighbors (fun j => clauseScope (d j)) i).card : ℝ) ≤
      ((r : ℝ) / (-Real.log (1-η))) * clauseCost p (d i) := by
  have hpos : 0 < -Real.log (1-η) := by
    exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have h := clause_cost_lower p (d i) η hη hp
  calc
    _ ≤ (r : ℝ) * ((clauseScope (d i)).card : ℝ) := by
      exact_mod_cast clause_neighbor_card_le d hr i
    _ ≤ (r : ℝ) * (clauseCost p (d i) / (-Real.log (1-η))) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).2 h) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The wide-clause portion of a bounded-read signed DNF admits the capped
local-lemma weights, with a uniform threshold independent of formula size. -/
theorem exists_clause_avoidance_weights (r : ℕ) (η δ : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 ≤ ε ∧ ε ≤ δ ∧
      ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
        (∀ i, η ≤ p i ∧ p i ≤ 1-η) → ReadAtMost d r →
        (∀ j, A ≤ clauseCost p (d j)) →
        let a := fun j => clauseCost p (d j)
        let Γ := overlapNeighbors (fun j => clauseScope (d j))
        let q := cappedAvoidWeight Γ a ε
        (∀ i, 0 < q i ∧ q i ≤ 1/2) ∧
        (∀ i, eventMass (fun l => bitMass (p l)) (Clause.Matches (d i)) ≤
          q i * ∏ j ∈ Γ i, (1-q j)) ∧
        (∀ i, avoidInflation Γ q i ≤ Real.exp (ε*a i)) ∧
        (∀ i, regularCost Γ a i → avoidInflation Γ q i ≤ 2) := by
  let K := (r : ℝ)/(-Real.log (1-η))
  have hk : 0 ≤ K := div_nonneg (Nat.cast_nonneg _)
    (neg_nonneg.mpr (Real.log_neg (by linarith) (by linarith)).le)
  obtain ⟨A, ε, hA, hε₀, hεδ, hε, hsmall, hlarge, hdecay⟩ :=
    exists_capped_weight_parameters K δ hk hδ hδ'
  refine ⟨A, ε, hA, hε₀, hεδ, ?_⟩
  intro n m p d hp hr ha
  dsimp only
  simp_rw [clause_matching_probability_exp_cost p _ η hη hp]
  exact capped_weights_feasible _ _ K A ε hk (by linarith) hε hsmall hlarge hdecay
    ha (clause_neighbor_cost_bound d hr p η hη hη' hp)

#print axioms exists_clause_avoidance_weights
#print axioms clause_matching_probability_exp_cost
#print axioms clause_neighbor_cost_bound
end
end BoundedReadFourier
