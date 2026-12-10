import Supporting.PanelAlgebraicPacket
import Supporting.PanelBooleanLift

open scoped BigOperators Classical
open PanelAveraging PanelBooleanLift

namespace PanelUpperBounds

/-- The law of a true zero-one rule on n identical finite panels, unchanged
under every observation of at most k panels. -/
def Feasible (n k : ℕ) (t : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
    (p : A → ℝ) (f : (Fin n → A) → ℚ),
    (∀ a, 0 < p a) ∧ (∑ a, p a) = 1 ∧ (∀ x, f x = 0 ∨ f x = 1) ∧
    (∀ (e : Equiv.Perm (Fin n)) x, f (x ∘ e) = f x) ∧
    ∀ (S : Finset (Fin n)) (y : Fin n → A), S.card ≤ k →
      (∑ x, joint (freeze S y p) x * (f x : ℝ)) = t

theorem feasible_algebraic (k : ℕ) (t : ℝ)
    (ht : IsAlgebraic ℚ t) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Feasible (2*k+1) k t := by
  classical
  obtain ⟨d, p, r, hp, hp', hr, hsym, h⟩ :=
    PanelAlgebraicPacket.exists_rational_model k t ht ht₀ ht₁
  obtain ⟨N, hN, q, g, hq, hq', hg, Hsym, H⟩ :=
    booleanize p r hp hp' (fun x => ⟨(hr x).1.le, (hr x).2.le⟩) hsym
  let : NeZero N := hN
  refine ⟨(Fin d → Bool) × ZMod N, inferInstance, inferInstance, q, g, hq, hq', hg, Hsym, ?_⟩
  intro S y hS
  have hsc : S ≠ Finset.univ := by
    intro he
    rw [he, Finset.card_univ, Fintype.card_fin] at hS
    omega
  rw [H S y hsc]
  apply h Sᶜ
  · have hcomp := Finset.card_compl S
    rw [Fintype.card_fin] at hcomp
    omega
  · exact freeze_sum S _ p hp'
  · intro i hi
    funext x
    simp [freeze, Finset.mem_compl.mp hi]

theorem feasible_rational (k : ℕ) (t : ℚ)
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Feasible (k+1) k (t : ℝ) := by
  classical
  let p : Unit → ℝ := fun _ => 1
  let r : (Fin (k+1) → Unit) → ℚ := fun _ => t
  have hp (a : Unit) : 0 < p a := zero_lt_one
  have hp' : ∑ a, p a = 1 := by simp [p]
  obtain ⟨N, hN, q, g, hq, hq', hg, Hsym, H⟩ := booleanize p r hp hp' (fun _ => ⟨h₀,h₁⟩) (fun _ _ => rfl)
  let : NeZero N := hN
  refine ⟨Unit × ZMod N, inferInstance, inferInstance, q, g, hq, hq', hg, Hsym, ?_⟩
  intro S y hS
  have hsc : S ≠ Finset.univ := by
    intro he
    rw [he, Finset.card_univ, Fintype.card_fin] at hS
    omega
  rw [H S y hsc]
  simp only [r, ← Finset.sum_mul]
  have htotal : ∑ x, joint (freeze S (fun i => (y i).1) p) x = 1 := by
    unfold joint
    rw [← Fintype.prod_sum]
    simp only [freeze_sum _ _ _ hp', Finset.prod_const_one]
  rw [htotal, one_mul]

#print axioms feasible_algebraic
#print axioms feasible_rational
end PanelUpperBounds
