import Supporting.PanelConjugateMajority

open scoped BigOperators
open PanelConjugateMajority
namespace PanelSymmetry

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

theorem symm_majority (k : ℕ) (z : I → R) (e : Equiv.Perm I) :
    majority k (z ∘ e) = majority k z := by
  classical
  unfold majority
  let E : (I → Bool) ≃ (I → Bool) :=
    { toFun := fun b => b ∘ e.symm
      invFun := fun b => b ∘ e
      left_inv := fun b => by funext i; simp
      right_inv := fun b => by funext i; simp }
  apply Fintype.sum_equiv E
  intro b
  have hm : mass b = mass (E b) := by
    unfold mass
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [E] using hi
    · intro i _ j _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa [E] using hj
  rw [hm]
  split_ifs
  · unfold packet
    exact Fintype.prod_equiv e _ _ (by intro i; simp [E])
  · rfl

#print axioms symm_majority
end PanelSymmetry
