import Supporting.PanelTranscendence
import Supporting.PanelAlgebraicity

open scoped BigOperators
open PanelAlgebraicity

namespace PanelTranscendence
set_option linter.style.haveILetI false in

/-- A rational-valued function of finite independent panels cannot have a transcendental
mean if each individual panel leaves the mean unchanged. -/
theorem algebraic_mean
    {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (f : (∀ i, A i) → ℚ) (p : ∀ i, A i → K) (t : K)
    (hp : ∀ i, ∑ a, p i a = 1)
    (ht : mean f p = t)
    (hf : ∀ i a, panelMean f p i a = t) :
    IsAlgebraic ℚ t := by
  classical
  let s := Set.range (fun a : Sigma A => p a.1 a.2)
  let L := IntermediateField.adjoin ℚ s
  let pL (i : I) (a : A i) : L :=
    ⟨p i a, IntermediateField.subset_adjoin _ _ ⟨⟨i,a⟩, rfl⟩⟩
  letI : Algebra ℚ L := L.algebra'
  let sL := Set.range (fun a : Sigma A => pL a.1 a.2)
  let tL := mean f pL
  have hLtop : IntermediateField.adjoin ℚ sL = (⊤ : IntermediateField ℚ L) := by
    apply IntermediateField.lift_injective L
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    exact Set.range_comp Subtype.val (fun a : Sigma A => pL a.1 a.2) |>.symm
  let j : L →ₐ[ℚ] K := L.val
  have hj (i : I) (a : A i) : j (pL i a) = p i a := rfl
  have hpL (i : I) : ∑ a, pL i a = 1 := by
    apply j.injective
    change j _ = j _
    simpa only [map_sum, map_one, hj] using hp i
  have htL : j tL = t := by
    simp only [tL, mean, map_sum, map_mul, map_prod, hj]
    exact ht
  have hfL (i : I) (a : A i) : panelMean f pL i a = tL := by
    apply j.injective
    change j _ = j _
    rw [htL]
    simp only [panelMean, map_sum, map_mul, map_prod, hj]
    exact hf i a
  by_contra h
  have hn : Transcendental ℚ tL := fun H => h (htL ▸ H.algebraMap (A := K))
  obtain ⟨D, hD⟩ := derivation_of_transcendental tL hn sL (Set.finite_range _) hLtop
  exact one_ne_zero (hD.symm.trans (derivation_mean_eq_zero D f pL tL hpL hfL))

#print axioms algebraic_mean
end PanelTranscendence
