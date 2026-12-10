import Supporting.PanelUpperBounds
import Supporting.PanelLowerBounds

open scoped BigOperators Classical
open PanelLowerBounds PanelUpperBounds PanelAveraging
namespace PanelFullProof

/-- Independent panels can have different finite alphabets and different laws. Zero-mass
outcomes are omitted from each alphabet. -/
def Realizable (n k : ℕ) (t : ℝ) : Prop :=
  ∃ (A : Fin n → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
    (p : ∀ i, A i → ℝ) (f : (∀ i, A i) → ℚ),
      (∀ i a, 0 < p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧ (∀ x, f x = 0 ∨ f x = 1) ∧
      ∀ (S : Finset (Fin n)) y, S.card ≤ k → conditional f p S y = t

theorem identical_is_realizable {n k : ℕ} {t : ℝ} (h : Feasible n k t) : Realizable n k t := by
  obtain ⟨A, hA, hD, p, f, hp, hp', hf, _, h⟩ := h
  exact ⟨fun _ => A, fun _ => hA, fun _ => hD, fun _ => p, f,
    fun _ => hp, fun _ => hp', hf, fun S y hS => h S y hS⟩

theorem realizable_isAlgebraic {n k : ℕ} {t : ℝ} (hk : 1 ≤ k)
    (h : Realizable n k t) : IsAlgebraic ℚ t := by
  obtain ⟨A, hA, hD, p, f, _, hp, _, h⟩ := h
  exact obstruction_algebraic k t hk f p hp h

theorem realizable_gt {n k : ℕ} {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1)
    (h : Realizable n k t) : k < n := by
  obtain ⟨A, hA, hD, p, f, _, hp, hf, h⟩ := h
  simpa only [Fintype.card_fin] using obstruction_count k t h₀ h₁ f p hp hf h

theorem realizable_rational_of_le {n k : ℕ} {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1)
    (hn : n ≤ 2*k) (h : Realizable n k t) : ∃ r : ℚ, (r : ℝ) = t := by
  have hkn := realizable_gt h₀ h₁ h
  obtain ⟨A, hA, hD, p, f, _, hp, _, h⟩ := h
  exact obstruction_rational k t (by simpa using hn) (by simpa using hkn.le) f p hp h

theorem minimum_rational (k : ℕ) (t : ℚ) (h₀ : 0 < t) (h₁ : t < 1) :
    IsLeast {n : ℕ | Realizable n k (t : ℝ)} (k+1) := by
  refine ⟨identical_is_realizable (feasible_rational k t h₀.le h₁.le), ?_⟩
  intro n h
  have : k < n := realizable_gt (by exact_mod_cast h₀) (by exact_mod_cast h₁) h
  omega

theorem minimum_irrational_algebraic (k : ℕ) (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1)
    (ha : IsAlgebraic ℚ t) (hi : ¬ ∃ r : ℚ, (r : ℝ) = t) :
    IsLeast {n : ℕ | Realizable n k t} (2*k+1) := by
  refine ⟨identical_is_realizable (feasible_algebraic k t ha h₀ h₁), ?_⟩
  intro n h
  by_contra! hn
  exact hi (realizable_rational_of_le h₀ h₁ (by omega) h)

theorem transcendental_impossible (n k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    (ht : Transcendental ℚ t) : ¬ Realizable n k t :=
  fun h => ht (realizable_isAlgebraic hk h)

#print axioms minimum_rational
#print axioms minimum_irrational_algebraic
#print axioms transcendental_impossible
end PanelFullProof
