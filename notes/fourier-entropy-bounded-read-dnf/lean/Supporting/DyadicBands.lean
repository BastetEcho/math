import Supporting.ClauseCosts
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def dyadicIndex (a : ℝ) : ℕ := Nat.log 2 ⌊a⌋₊

def dyadicScale (k : ℕ) : ℝ := (2 : ℝ)^k

theorem dyadicIndex_bounds {a : ℝ} (ha : 1 ≤ a) :
    dyadicScale (dyadicIndex a) ≤ a ∧ a < 2*dyadicScale (dyadicIndex a) := by
  have h₀ : 0 ≤ a := by linarith
  have h₁ : ⌊a⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff a).2 ha)
  constructor
  · apply le_trans _ (Nat.floor_le h₀)
    unfold dyadicScale dyadicIndex
    exact_mod_cast Nat.pow_log_le_self 2 h₁
  · have h := (Nat.floor_lt h₀).1 (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) ⌊a⌋₊)
    unfold dyadicScale dyadicIndex
    push_cast at h
    simpa [pow_succ, mul_comm] using h

theorem sum_dyadic_range (k : ℕ) :
    (∑ j ∈ Finset.range k, dyadicScale j) = dyadicScale k - 1 := by
  induction k with
  | zero => simp [dyadicScale]
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp [dyadicScale, pow_succ]; ring

theorem sum_dyadic_scales_le (T : Finset ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hT : ∀ k ∈ T, dyadicScale k ≤ a) :
    (∑ k ∈ T, dyadicScale k) ≤ 2*a := by
  have hsub : T ⊆ Finset.range (dyadicIndex a + 1) := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra h
    have hm : dyadicScale (dyadicIndex a + 1) ≤ dyadicScale k :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt h)
    have h₂ := (dyadicIndex_bounds ha).2
    have he : dyadicScale (dyadicIndex a + 1) = 2*dyadicScale (dyadicIndex a) := by
      simp [dyadicScale, pow_succ, mul_comm]
    linarith [hT k hk]
  calc
    _ ≤ ∑ k ∈ Finset.range (dyadicIndex a + 1), dyadicScale k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold dyadicScale; positivity)
    _ = dyadicScale (dyadicIndex a + 1) - 1 := sum_dyadic_range _
    _ ≤ _ := by
      have h := (dyadicIndex_bounds ha).1
      simp only [dyadicScale, pow_succ] at *
      linarith

def clausesTouching {n m : ℕ} (d : Fin m → Clause n) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j => v ∈ clauseScope (d j))

def cheapestCost {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (v : Fin n) : ℝ :=
  if h : ((clausesTouching d v).image a).Nonempty then ((clausesTouching d v).image a).min' h
  else 1

def clauseBands {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (j : Fin m) : Finset ℕ :=
  (clauseScope (d j)).image (fun v => dyadicIndex (cheapestCost d a v))

theorem cheapestCost_spec {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ)
    (v : Fin n) (j : Fin m) (hj : v ∈ clauseScope (d j)) :
    cheapestCost d a v ≤ a j ∧
      ∃ i, v ∈ clauseScope (d i) ∧ cheapestCost d a v = a i := by
  have ht : j ∈ clausesTouching d v := by simp [clausesTouching, hj]
  have hp : a j ∈ (clausesTouching d v).image a := Finset.mem_image_of_mem _ ht
  have h : ((clausesTouching d v).image a).Nonempty := ⟨a j, hp⟩
  rw [cheapestCost, dif_pos h]
  refine ⟨Finset.min'_le _ _ hp, ?_⟩
  obtain ⟨i, hi, hcost⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
  exact ⟨i, by simpa [clausesTouching] using hi, hcost.symm⟩

theorem clause_band_scale_bounds {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ)
    (A : ℝ) (hA : 1 ≤ A) (ha : ∀ i, A ≤ a i) (j : Fin m) (k : ℕ)
    (hk : k ∈ clauseBands d a j) :
    A/2 ≤ dyadicScale k ∧ dyadicScale k ≤ a j ∧
      (regularCost (overlapNeighbors (fun i => clauseScope (d i))) a j →
        a j/4 ≤ dyadicScale k) := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hle, i, hi, hci⟩ := cheapestCost_spec d a v j hv
  have hA' : A ≤ cheapestCost d a v := hci ▸ ha i
  obtain ⟨h₁, h₂⟩ := dyadicIndex_bounds (hA.trans hA')
  refine ⟨by linarith, h₁.trans hle, ?_⟩
  intro hreg
  have hhalf : a j/2 ≤ cheapestCost d a v := by
    rw [hci]
    by_cases h : i=j
    · subst i
      linarith [ha j]
    · apply hreg i
      have h' : ¬Disjoint (clauseScope (d j)) (clauseScope (d i)) :=
        Finset.not_disjoint_iff.mpr ⟨v, hv, hi⟩
      simpa only [overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show i ≠ j ∧ ¬Disjoint (clauseScope (d j)) (clauseScope (d i)) from ⟨h,h'⟩)
  linarith

theorem clause_band_total_scale {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ)
    (A : ℝ) (hA : 1 ≤ A) (ha : ∀ i, A ≤ a i) (j : Fin m) :
    (∑ k ∈ clauseBands d a j, dyadicScale k) ≤ 2*a j := by
  exact sum_dyadic_scales_le _ _ (hA.trans (ha j))
    (fun k hk => (clause_band_scale_bounds d a A hA ha j k hk).2.1)

#print axioms clause_band_scale_bounds
#print axioms clause_band_total_scale
end
end BoundedReadFourier
