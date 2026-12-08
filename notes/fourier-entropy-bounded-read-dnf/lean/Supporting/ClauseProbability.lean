import Supporting.ConditionalAvoidance
import Supporting.ReadHolder

/-! The finite local lemma instantiated on scoped events of a finite product space. -/
namespace BoundedReadFourier
open scoped BigOperators
noncomputable section
open Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n : ℕ}

def eventMass (w : Fin n → Ω → ℝ) (A : (Fin n → Ω) → Prop) : ℝ :=
  cubeMean w (fun x => if A x then 1 else 0)

def avoidProp (E : ι → (Fin n → Ω) → Prop) (U : Finset ι) (x : Fin n → Ω) : Prop :=
  ∀ j ∈ U, ¬ E j x

def overlapNeighbors (scope : ι → Finset (Fin n)) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (scope i) (scope j)

theorem eventMass_nonneg (w : Fin n → Ω → ℝ) (hw : ∀ i b, 0 ≤ w i b)
    (A : (Fin n → Ω) → Prop) : 0 ≤ eventMass w A := by
  unfold eventMass cubeMean
  exact Finset.sum_nonneg (fun x _ =>
    mul_nonneg (Finset.prod_nonneg (fun i _ => hw i (x i))) (by by_cases h : A x <;> simp [h]))

theorem eventMass_mono (w : Fin n → Ω → ℝ) (hw : ∀ i b, 0 ≤ w i b)
    (A B : (Fin n → Ω) → Prop) (h : ∀ x, A x → B x) :
    eventMass w A ≤ eventMass w B := by
  apply cubeMean_mono w hw
  intro x
  by_cases ha : A x
  · simp [ha, h x ha]
  · simp [ha]; split <;> norm_num

omit [Fintype ι] in
theorem eventMass_Avoid_insert (w : Fin n → Ω → ℝ)
    (E : ι → (Fin n → Ω) → Prop) (U : Finset ι) (i : ι) :
    eventMass w (avoidProp E (insert i U)) =
      eventMass w (avoidProp E U) - eventMass w (fun x => E i x ∧ avoidProp E U x) := by
  simp only [eventMass, cubeMean, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have he : avoidProp E (insert i U) x ↔ ¬E i x ∧ avoidProp E U x := by simp [avoidProp]
  simp only [he]
  by_cases h₁ : E i x <;> by_cases h₂ : avoidProp E U x <;> simp [h₁, h₂]

def HasScope (A : (Fin n → Ω) → Prop) (s : Finset (Fin n)) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (A x ↔ A y)

omit [Fintype Ω] [Fintype ι] in
theorem avoidProp_hasScope (E : ι → (Fin n → Ω) → Prop)
    (scope : ι → Finset (Fin n)) (hs : ∀ j, HasScope (E j) (scope j)) (U : Finset ι) :
    HasScope (avoidProp E U) (U.biUnion scope) := by
  intro x y hxy
  unfold avoidProp
  have h (j : ι) (hj : j ∈ U) : E j x ↔ E j y :=
    hs j x y (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
  exact ⟨fun a j hj e => a j hj ((h j hj).mpr e),
    fun a j hj e => a j hj ((h j hj).mp e)⟩

theorem eventMass_and_of_disjoint (w : Fin n → Ω → ℝ) (hw : ∀ i, ∑ b, w i b = 1)
    (A B : (Fin n → Ω) → Prop) (s t : Finset (Fin n)) (hst : Disjoint s t)
    (ha : HasScope A s) (hb : HasScope B t) :
    eventMass w (fun x => A x ∧ B x) = eventMass w A * eventMass w B := by
  have ha' : SupportedOn s (fun x => if A x then (1 : ℝ) else 0) := by
    intro x y hxy
    simp only [ha x y hxy]
  have hb' : SupportedOn t (fun x => if B x then (1 : ℝ) else 0) := by
    intro x y hxy
    simp only [hb x y hxy]
  unfold eventMass
  rw [← cubeMean_mul_of_disjoint n w hw s t _ _ hst ha' hb']
  congr 1
  funext x
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

theorem disjoint_scope_avoidance (scope : ι → Finset (Fin n)) (i : ι) (U : Finset ι)
    (hi : i ∉ U) (hU : Disjoint U (overlapNeighbors scope i)) :
    Disjoint (scope i) (U.biUnion scope) := by
  apply Finset.disjoint_left.mpr
  intro k hki hku
  obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hku
  have hjne : j ≠ i := fun e => hi (e ▸ hj)
  have hnd : ¬ Disjoint (scope i) (scope j) :=
    fun h => Finset.disjoint_left.mp h hki hkj
  exact Finset.disjoint_left.mp hU hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne, hnd⟩)

theorem scoped_event_local_lemma (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i))
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j)) :
    ∀ U i, i ∉ U →
      eventMass w (fun x => E i x ∧ avoidProp E U x) ≤
        q i * eventMass w (avoidProp E U) := by
  apply local_lemma_numerator
    (fun U => eventMass w (avoidProp E U))
    (fun i U => eventMass w (fun x => E i x ∧ avoidProp E U x))
    (fun i => eventMass w (E i)) q (overlapNeighbors scope)
  · exact fun U => eventMass_nonneg w hw _
  · exact hq
  · intro U i _
    exact eventMass_Avoid_insert w E U i
  · intro i D U hDU
    apply eventMass_mono w hw
    intro x hx
    exact ⟨hx.1, fun j hj => hx.2 j (hDU hj)⟩
  · intro i U hi hU
    exact eventMass_and_of_disjoint w hw' _ _ (scope i) (U.biUnion scope)
      (disjoint_scope_avoidance scope i U hi hU) (hs i) (avoidProp_hasScope E scope hs U)
  · exact hf

omit [Fintype ι] in
theorem avoidMass_empty (w : Fin n → Ω → ℝ) (hw : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) : eventMass w (avoidProp E ∅) = 1 := by
  unfold eventMass cubeMean
  simp only [avoidProp, Finset.notMem_empty, false_implies, implies_true, if_true, mul_one]
  rw [← Fintype.prod_sum w]
  simp [hw]

theorem scoped_event_conditional_bound (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i))
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (A : (Fin n → Ω) → Prop) (s : Finset (Fin n)) (ha : HasScope A s) (U : Finset ι) :
    let N := Finset.univ.filter (fun j => ¬ Disjoint s (scope j))
    0 < eventMass w (avoidProp E U) ∧
      eventMass w (fun x => A x ∧ avoidProp E U x) / eventMass w (avoidProp E U) ≤
        eventMass w A / ∏ i ∈ U ∩ N, (1-q i) := by
  dsimp only
  let N := Finset.univ.filter (fun j => ¬ Disjoint s (scope j))
  have hL := scoped_event_local_lemma w hw hw' E scope hs q
    (fun i => ⟨(hq i).1, (hq i).2.le⟩) hf
  have hstep (D : Finset ι) (i : ι) (hi : i ∉ D) :
      (1-q i) * eventMass w (avoidProp E D) ≤ eventMass w (avoidProp E (insert i D)) := by
    rw [eventMass_Avoid_insert]
    have hd := hL D i hi
    linarith
  have hx (i : ι) : 0 < 1-q i := sub_pos.mpr (hq i).2
  have hpos : 0 < eventMass w (avoidProp E U) :=
    (Finset.prod_pos (fun i _ => hx i)).trans_le
      (avoidance_product_lower (fun D => eventMass w (avoidProp E D)) q
        (avoidMass_empty w hw' E) (fun i => (hx i).le) hstep U)
  refine ⟨hpos, ?_⟩
  apply conditional_aux_event (fun D => eventMass w (avoidProp E D))
    (fun D => eventMass w (fun x => A x ∧ avoidProp E D x)) q
    (eventMass w A) N U (eventMass_nonneg w hw A) hx hstep _ _ hpos
  · intro D V hDV
    apply eventMass_mono w hw
    intro x hx
    exact ⟨hx.1, fun j hj => hx.2 j (hDV hj)⟩
  · intro D hD
    apply eventMass_and_of_disjoint w hw' A _ s (D.biUnion scope) _ ha
      (avoidProp_hasScope E scope hs D)
    apply Finset.disjoint_left.mpr
    intro k hks hkd
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hkd
    exact Finset.disjoint_left.mp hD hj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => Finset.disjoint_left.mp h hks hkj⟩)

#print axioms scoped_event_conditional_bound
#print axioms scoped_event_local_lemma
end
end BoundedReadFourier
