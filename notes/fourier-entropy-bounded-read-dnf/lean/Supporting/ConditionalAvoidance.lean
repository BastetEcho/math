import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The finite asymmetric local-lemma avoidance estimate. For an event family,
`avoid S` is the probability of avoiding all events in `S`, and `joint i S`
is the probability of event `i` occurring together with that avoidance.
No divisions or positive conditional probabilities are assumed in the induction. -/
namespace BoundedReadFourier
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem avoidance_chain (avoid : Finset ι → ℝ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ 1 - x i) (cap : Finset ι)
    (hstep : ∀ (S : Finset ι) (i : ι), S ⊂ cap → i ∉ S →
      (1-x i) * avoid S ≤ avoid (insert i S))
    (D S : Finset ι) (hDS : D ⊆ S) (hS : S ⊆ cap) :
    avoid D * (∏ i ∈ S \ D, (1-x i)) ≤ avoid S := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases he : S = D
  · subst S
    simp
  · have hn : (S \ D).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      apply he
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hDS
    obtain ⟨i, hiS, hiD⟩ := hn.imp (fun i hi => Finset.mem_sdiff.mp hi)
    let R := S.erase i
    have hRS : R ⊂ S := Finset.erase_ssubset hiS
    have hR : R ⊂ cap := hRS.trans_le hS
    have hiR : i ∉ R := Finset.notMem_erase _ _
    have hDR : D ⊆ R := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hiD (h ▸ hj), hDS hj⟩
    have hsplit : insert i (R \ D) = S \ D := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hiS, hiD]
      · simp [R, hj]
    calc
      _ = (1-x i) * (avoid D * ∏ j ∈ R \ D, (1-x j)) := by
        rw [← hsplit, Finset.prod_insert (fun h => hiR (Finset.mem_sdiff.mp h).1)]
        ring
      _ ≤ (1-x i) * avoid R := mul_le_mul_of_nonneg_left
        (ih R hRS hDR hR.le) (hx i)
      _ ≤ avoid S := by
        simpa only [R, Finset.insert_erase hiS] using hstep R i hR hiR

/-- The numerator form of the asymmetric local lemma: given an admissible
weight assignment, occurrence after avoiding any other event family has
probability at most its weight (times the probability of that avoidance). -/
theorem local_lemma_numerator
    (avoid : Finset ι → ℝ) (joint : ι → Finset ι → ℝ)
    (prob x : ι → ℝ) (neighbors : ι → Finset ι)
    (ha : ∀ S, 0 ≤ avoid S)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hstep : ∀ S i, i ∉ S → avoid (insert i S) = avoid S - joint i S)
    (hmono : ∀ i S T, S ⊆ T → joint i T ≤ joint i S)
    (hind : ∀ i S, i ∉ S → Disjoint S (neighbors i) → joint i S = prob i * avoid S)
    (hfeas : ∀ i, prob i ≤ x i * ∏ j ∈ neighbors i, (1-x j)) :
    ∀ S i, i ∉ S → joint i S ≤ x i * avoid S := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro i hiS
  let D := S \ neighbors i
  have hDS : D ⊆ S := Finset.sdiff_subset
  have hiD : i ∉ D := fun h => hiS (hDS h)
  have hh : Disjoint D (neighbors i) := Finset.sdiff_disjoint
  have hT : S \ D ⊆ neighbors i := by
    intro j hj
    simp only [D, Finset.mem_sdiff, not_and, not_not] at hj
    exact hj.2 hj.1
  have hx0 (j : ι) : 0 ≤ 1-x j := sub_nonneg.mpr (hx j).2
  have hprod : (∏ j ∈ neighbors i, (1-x j)) ≤ ∏ j ∈ S \ D, (1-x j) :=
    Finset.prod_le_prod_of_subset_of_le_one hT (fun j _ => hx0 j)
      (fun j _ _ => by linarith [(hx j).1])
  have hchain : avoid D * (∏ j ∈ S \ D, (1-x j)) ≤ avoid S := by
    apply avoidance_chain avoid x hx0 S _ D S hDS le_rfl
    intro R j hR hj
    rw [hstep R j hj]
    have h := ih R hR j hj
    linarith
  calc
    joint i S ≤ joint i D := hmono i D S hDS
    _ = prob i * avoid D := hind i D hiD hh
    _ ≤ (x i * ∏ j ∈ neighbors i, (1-x j)) * avoid D :=
      mul_le_mul_of_nonneg_right (hfeas i) (ha D)
    _ ≤ (x i * ∏ j ∈ S \ D, (1-x j)) * avoid D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hx i).1) (ha D)
    _ = x i * (avoid D * ∏ j ∈ S \ D, (1-x j)) := by ring
    _ ≤ x i * avoid S := mul_le_mul_of_nonneg_left hchain (hx i).1

/-- Given the one-event bounds, the avoidance probability of any finite family
is at least the product of the complementary weights. -/
theorem avoidance_product_lower (avoid : Finset ι → ℝ) (x : ι → ℝ)
    (hEmpty : avoid ∅ = 1) (hx : ∀ i, 0 ≤ 1-x i)
    (hstep : ∀ (S : Finset ι) (i : ι), i ∉ S →
      (1-x i) * avoid S ≤ avoid (insert i S)) (S : Finset ι) :
    (∏ i ∈ S, (1-x i)) ≤ avoid S := by
  simpa [hEmpty] using avoidance_chain avoid x hx S
    (fun R i _ h => hstep R i h) ∅ S (Finset.empty_subset _) le_rfl

/-- Conditional bound for an auxiliary event that is independent of the
avoidance of all nonneighbors. It takes one-event bounds as input, as supplied
by `local_lemma_numerator` and the avoidance recursion. -/
theorem conditional_aux_event (avoid eventJoint : Finset ι → ℝ) (x : ι → ℝ)
    (eventProb : ℝ) (neighbors S : Finset ι)
    (event_nonneg : 0 ≤ eventProb) (hx : ∀ i, 0 < 1-x i)
    (hstep : ∀ (R : Finset ι) (i : ι), i ∉ R →
      (1-x i) * avoid R ≤ avoid (insert i R))
    (hmono : ∀ D R, D ⊆ R → eventJoint R ≤ eventJoint D)
    (hind : ∀ D, Disjoint D neighbors → eventJoint D = eventProb * avoid D)
    (hS : 0 < avoid S) :
    eventJoint S / avoid S ≤ eventProb / ∏ i ∈ S ∩ neighbors, (1-x i) := by
  let D := S \ neighbors
  have hDS : D ⊆ S := Finset.sdiff_subset
  have hd : Disjoint D neighbors := Finset.sdiff_disjoint
  have hT : S \ D = S ∩ neighbors := by
    ext j
    simp only [D, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hl := avoidance_chain avoid x (fun i => (hx i).le) S
    (fun R i _ h => hstep R i h) D S hDS le_rfl
  rw [hT] at hl
  have ht : 0 < ∏ i ∈ S ∩ neighbors, (1-x i) :=
    Finset.prod_pos (fun i _ => hx i)
  apply (div_le_div_iff₀ hS ht).2
  calc
    _ ≤ eventJoint D * ∏ i ∈ S ∩ neighbors, (1-x i) :=
      mul_le_mul_of_nonneg_right (hmono D S hDS) ht.le
    _ = eventProb * (avoid D * ∏ i ∈ S ∩ neighbors, (1-x i)) := by
      rw [hind D hd]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl event_nonneg

#print axioms conditional_aux_event
#print axioms local_lemma_numerator

end BoundedReadFourier
