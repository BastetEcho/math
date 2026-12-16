import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Derivation.Basic

open scoped BigOperators

namespace PanelAlgebraicity

theorem derivation_prod
    {K I : Type*} [Field K] [CharZero K] [DecidableEq I]
    (D : Derivation ℚ K K) (s : Finset I) (p : I → K) :
    D (∏ i ∈ s, p i) = ∑ i ∈ s, (∏ j ∈ s.erase i, p j) * D (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert]
    · exact (mul_assoc _ _ _).symm
    · exact fun h => ha (Finset.mem_of_mem_erase h)

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- Expectation of a rational-valued rule on independent panels. -/
noncomputable def mean (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → K) : K :=
  ∑ x, (algebraMap ℚ K (f x)) * ∏ i, p i (x i)

/-- The conditional mean on the indicated panel, defined even at zero weight. -/
noncomputable def panelMean [∀ i, DecidableEq (A i)]
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → K) (i : I) (a : A i) : K :=
  ∑ x ∈ Finset.univ.filter (fun x : ∀ i, A i => x i = a),
    (algebraMap ℚ K (f x)) * ∏ j ∈ Finset.univ.erase i, p j (x j)

/-- Every rational derivation kills the mean when all one-panel means agree. -/
theorem derivation_mean_eq_zero [∀ i, DecidableEq (A i)]
    (D : Derivation ℚ K K) (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → K)
    (t : K) (hp : ∀ i, ∑ a, p i a = 1)
    (hf : ∀ i a, panelMean f p i a = t) : D (mean f p) = 0 := by
  classical
  unfold mean
  simp only [map_sum, D.leibniz, D.map_algebraMap, mul_zero, add_zero, smul_eq_mul,
    derivation_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_fiberwise Finset.univ (fun x : ∀ i, A i => x i)]
  apply Eq.trans _ (show (∑ a : A i, t * D (p i a)) = 0 from by
    rw [← Finset.mul_sum, ← map_sum, hp i, D.map_one_eq_zero, mul_zero])
  apply Finset.sum_congr rfl
  intro a _
  rw [← hf i a, panelMean, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2, mul_assoc]

/-- Two panels with a common conditional mean must have rational mean. -/
theorem two_panel_rational
    {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℚ) (p : X → K) (q : Y → K) (t : K)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (hrow : ∀ x, ∑ y, (algebraMap ℚ K (f x y)) * q y = t)
    (hcol : ∀ y, ∑ x, (algebraMap ℚ K (f x y)) * p x = t) :
    ∃ r : ℚ, algebraMap ℚ K r = t := by
  have hinj : LinearMap.ker (Algebra.linearMap ℚ K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap ℚ K) hinj
  have hL1 : L 1 = 1 := by
    have h := LinearMap.congr_fun hL (1 : ℚ)
    simpa using h
  have hq' : ∑ y, algebraMap ℚ K (L (q y)) = 1 := by
    rw [← map_sum, ← map_sum, hq, hL1, map_one]
  have hr (x : X) :
      ∑ y, (algebraMap ℚ K (f x y)) * algebraMap ℚ K (L (q y)) =
        algebraMap ℚ K (L t) := by
    have h := congrArg L (hrow x)
    simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at h
    convert congrArg (algebraMap ℚ K) h using 1
    rw [map_sum]
    simp only [map_mul]
  refine ⟨L t, ?_⟩
  calc
    algebraMap ℚ K (L t) = ∑ x, p x * (algebraMap ℚ K (L t)) := by
      rw [← Finset.sum_mul, hp, one_mul]
    _ = ∑ x, ∑ y, (algebraMap ℚ K (L (q y))) *
        ((algebraMap ℚ K (f x y)) * p x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← hr x, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    _ = t := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hcol]
      rw [← Finset.sum_mul, hq', one_mul]

#print axioms derivation_mean_eq_zero
#print axioms two_panel_rational

end PanelAlgebraicity
