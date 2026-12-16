import Supporting.PanelAlgebraicObstruction
import Supporting.PanelBooleanLift

open scoped BigOperators Classical
open PanelAveraging PanelAlgebraicity
namespace PanelLowerBounds

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

noncomputable def fixed (S : Finset I) (y : ∀ i, A i) (p : ∀ i, A i → ℝ)
    (i : I) (a : A i) : ℝ :=
  if i ∈ S then (if a = y i then 1 else 0) else p i a

noncomputable def conditional (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ)
    (S : Finset I) (y : ∀ i, A i) : ℝ :=
  ∑ x, joint (fixed S y p) x * (f x : ℝ)

theorem conditional_empty (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (y : ∀ i, A i) :
    conditional f p ∅ y = mean f p := by
  simp only [conditional, mean, fixed, Finset.notMem_empty, if_false, joint]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem conditional_univ (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (y : ∀ i, A i) :
    conditional f p Finset.univ y = f y := by
  classical
  unfold conditional
  rw [Finset.sum_eq_single y]
  · simp [joint, fixed]
  · intro x _ hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hx (funext h)
    have z : joint (fixed Finset.univ y p) x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fixed, hi])
    rw [z, zero_mul]
  · simp

theorem conditional_single (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ)
    (i : I) (y : ∀ i, A i) :
    conditional f p {i} y = panelMean f p i (y i) := by
  classical
  unfold conditional panelMean
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  unfold joint
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i, fixed {i} y p j (x j)) =
      ∏ j ∈ Finset.univ.erase i, p j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [fixed, (Finset.mem_erase.mp hj).1]
  rw [hprod]
  by_cases h : x i = y i <;> simp [fixed, h, mul_comm]

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)] in
theorem positive_profile (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    Nonempty (∀ i, A i) := by
  classical
  have h (i : I) : Nonempty (A i) := by
    by_contra! hh
    let : IsEmpty (A i) := hh
    simpa using hp i
  exact ⟨fun i => (h i).some⟩

theorem obstruction_algebraic (k : ℕ) (t : ℝ) (hk : 1 ≤ k)
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (h : ∀ (S : Finset I) y, S.card ≤ k → conditional f p S y = t) :
    IsAlgebraic ℚ t := by
  classical
  let y := (positive_profile p hp).some
  refine PanelTranscendence.algebraic_mean f p t hp ?_ ?_
  · rw [← conditional_empty f p y]
    exact h ∅ y (by simp)
  · intro i a
    have he := h {i} (Function.update y i a) (by simpa using hk)
    rw [conditional_single, Function.update_self] at he
    exact he

theorem obstruction_count (k : ℕ) (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1)
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (h : ∀ (S : Finset I) y, S.card ≤ k → conditional f p S y = t) :
    k < Fintype.card I := by
  by_contra! hk
  let y := (positive_profile p hp).some
  have he := h Finset.univ y (by simpa using hk)
  rw [conditional_univ] at he
  rcases hf y with hh|hh <;> rw [hh] at he <;> norm_num at he <;> linarith


/-- Grouping the observed and unobserved panels turn the conditional
expectations into row and column means of a rational matrix. -/
theorem obstruction_two_blocks (S : Finset I) (t : ℝ)
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (hr : ∀ y, conditional f p S y = t)
    (hc : ∀ y, conditional f p Sᶜ y = t) :
    ∃ r : ℚ, (r : ℝ) = t := by
  classical
  let X := ∀ i : {i // i ∈ S}, A i
  let Y := ∀ i : {i // i ∉ S}, A i
  let e : (∀ i, A i) ≃ X × Y := Equiv.piEquivPiSubtypeProd (· ∈ S) A
  let M (x : X) (y : Y) := f (e.symm (x,y))
  let P (x : X) : ℝ := ∏ i, p i.1 (x i)
  let Q (y : Y) : ℝ := ∏ i, p i.1 (y i)
  have hP : ∑ x, P x = 1 := by
    unfold P
    rw [← Fintype.prod_sum]
    simp only [hp, Finset.prod_const_one]
  have hQ : ∑ y, Q y = 1 := by
    unfold Q
    rw [← Fintype.prod_sum]
    simp only [hp, Finset.prod_const_one]
  have hsplit (z : ∀ i, A i) (x : ∀ i, A i) :
      joint (fixed S z p) x =
        if (e x).1 = (e z).1 then Q (e x).2 else 0 := by
    by_cases h : (e x).1 = (e z).1
    · rw [if_pos h]
      unfold joint Q
      rw [← Finset.prod_mul_prod_compl S]
      have hL : (∏ j ∈ S, fixed S z p j (x j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hh : x j = z j := congrFun h ⟨j,hj⟩
        simp [fixed, hj, hh]
      rw [hL, one_mul, Finset.prod_subtype (p := (· ∉ S)) Sᶜ (by simp)]
      apply Finset.prod_congr rfl
      intro j _
      simp [fixed, j.2, e, Equiv.piEquivPiSubtypeProd]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i : {i // i ∈ S}, x i ≠ z i := by
        by_contra! h'
        exact h (funext h')
      exact Finset.prod_eq_zero (Finset.mem_univ i.1) (by simp [fixed, i.2, hi])
  have hsplit' (z : ∀ i, A i) (x : ∀ i, A i) :
      joint (fixed Sᶜ z p) x =
        if (e x).2 = (e z).2 then P (e x).1 else 0 := by
    by_cases h : (e x).2 = (e z).2
    · rw [if_pos h]
      unfold joint P
      rw [← Finset.prod_mul_prod_compl S]
      have hR : (∏ j ∈ Sᶜ, fixed Sᶜ z p j (x j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hh : x j = z j := congrFun h ⟨j, Finset.mem_compl.mp hj⟩
        simp only [fixed, hj, if_true, hh]
      rw [hR, mul_one, Finset.prod_subtype (p := (· ∈ S)) S (by simp)]
      apply Finset.prod_congr rfl
      intro j _
      simp [fixed, j.2, e, Equiv.piEquivPiSubtypeProd]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i : {i // i ∉ S}, x i ≠ z i := by
        by_contra! h'
        exact h (funext h')
      exact Finset.prod_eq_zero (Finset.mem_univ i.1) (by simp [fixed, i.2, hi])
  have hx (x : X) : ∑ y, (M x y : ℝ) * Q y = t := by
    let y₀ : Y := fun i => (positive_profile p hp).some i
    calc
      _ = ∑ q : X × Y, (if q.1 = x then Q q.2 else 0) * (f (e.symm q) : ℝ) := by
        rw [Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single x]
        · simp [M, mul_comm]
        · intro y _ hy
          simp [hy]
        · simp
      _ = conditional f p S (e.symm (x,y₀)) := by
        unfold conditional
        symm
        apply Fintype.sum_equiv e
        intro z
        rw [hsplit, e.apply_symm_apply, e.symm_apply_apply]
      _ = t := hr _
  have hy (y : Y) : ∑ x, (M x y : ℝ) * P x = t := by
    let x₀ : X := fun i => (positive_profile p hp).some i
    calc
      _ = ∑ q : X × Y, (if q.2 = y then P q.1 else 0) * (f (e.symm q) : ℝ) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        symm
        rw [Finset.sum_eq_single y]
        · simp [M, mul_comm]
        · intro x _ hx
          simp [hx]
        · simp
      _ = conditional f p Sᶜ (e.symm (x₀,y)) := by
        unfold conditional
        symm
        apply Fintype.sum_equiv e
        intro z
        rw [hsplit', e.apply_symm_apply, e.symm_apply_apply]
      _ = t := hc _
  exact two_panel_rational M P Q t hP hQ hx hy

theorem obstruction_rational (k : ℕ) (t : ℝ)
    (hn : Fintype.card I ≤ 2*k) (hk : k ≤ Fintype.card I)
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (h : ∀ (S : Finset I) y, S.card ≤ k → conditional f p S y = t) :
    ∃ r : ℚ, (r : ℝ) = t := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (by simpa using hk)
  have hSc : Sᶜ.card ≤ k := by
    rw [Finset.card_compl, hS]
    omega
  exact obstruction_two_blocks S t f p hp (fun y => h S y hS.le) (fun y => h Sᶜ y hSc)

#print axioms obstruction_algebraic
#print axioms obstruction_count
#print axioms obstruction_rational
end PanelLowerBounds
