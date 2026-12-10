import Supporting.PanelRealization
import Mathlib.Algebra.Polynomial.Eval.Degree

open scoped BigOperators Classical IntermediateField
open Polynomial

namespace PanelAlgebraicPacket

noncomputable section

theorem exists_packet (t : ℝ) (ht : IsAlgebraic ℚ t) :
    ∃ (d : ℕ) (c : Fin d → ℚ⟮t⟯) (v : Fin d → ℝ) (σ₀ : ℚ⟮t⟯ →ₐ[ℚ] ℂ),
      (t : ℂ) = σ₀ (IntermediateField.AdjoinSimple.gen ℚ t) ∧
      ∀ σ, PanelRealization.coord c σ v = if σ = σ₀ then 1 else 0 := by
  let K := ℚ⟮t⟯
  let a : K := IntermediateField.AdjoinSimple.gen ℚ t
  let p : ℚ[X] := minpoly ℚ t
  let pK : K[X] := p.map (algebraMap ℚ K)
  let pC : ℂ[X] := p.map (algebraMap ℚ ℂ)
  let σ₀ : K →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp K.val
  have hσ₀ : σ₀ a = (t : ℂ) := rfl
  have hroot (σ : K →ₐ[ℚ] ℂ) : IsRoot pC (σ a) := by
    have ha : aeval a p = 0 := IntermediateField.aeval_gen_minpoly ℚ t
    simp only [IsRoot.def, pC, eval_map, ← aeval_def, aeval_algHom_apply, ha, map_zero]
  have hsep : p.Separable := (minpoly.irreducible ht.isIntegral).separable
  have hder (σ : K →ₐ[ℚ] ℂ) : pC.derivative.eval (σ a) ≠ 0 := by
    dsimp only [pC]
    rw [derivative_map, eval_map]
    exact hsep.eval₂_derivative_ne_zero _ (by simpa only [pC, IsRoot.def, eval_map] using hroot σ)
  let q : K[X] := pK /ₘ (X - C a)
  let d := q.natDegree + 1
  let c (j : Fin d) : K := q.coeff j / pK.derivative.eval a
  let v (j : Fin d) : ℝ := t ^ (j : ℕ)
  refine ⟨d, c, v, σ₀, hσ₀.symm, fun σ => ?_⟩
  have hmap : pK.map σ.toRingHom = pC := by
    simp only [pK, pC, map_map]
    congr 1
    exact RingHom.ext σ.commutes
  have hqmap : q.map σ.toRingHom = pC /ₘ (X - C (σ a)) := by
    dsimp only [q]
    rw [map_divByMonic _ (monic_X_sub_C a), hmap]
    simp
  have hdmap : σ (pK.derivative.eval a) = pC.derivative.eval (σ a) := by
    change σ.toRingHom (pK.derivative.eval a) = _
    rw [← eval_map_apply σ.toRingHom, ← derivative_map, hmap]
    rfl
  have hdistinct : σ₀ a = σ a ↔ σ = σ₀ := by
    constructor
    · intro h
      apply IntermediateField.adjoin_algHom_ext
      intro x hx
      have hx' : x = t := Set.mem_singleton_iff.mp hx
      subst x
      exact h.symm
    · rintro rfl
      rfl
  calc
    PanelRealization.coord c σ v =
        (q.map σ.toRingHom).eval (σ₀ a) / pC.derivative.eval (σ a) := by
      rw [eval_eq_sum_range' (n := d) (by
        rw [natDegree_map_eq_of_injective σ.injective]
        exact Nat.lt_succ_self _), ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [c, v, coeff_map, map_div₀, hdmap, hσ₀, Complex.ofReal_pow, AlgHom.toRingHom_eq_coe]
      change σ (q.coeff j) / pC.derivative.eval (σ a) * (t : ℂ)^j.val =
        σ (q.coeff j) * (t : ℂ)^j.val / pC.derivative.eval (σ a)
      ring
    _ = _ := by
      rw [hqmap, PanelConjugateMajority.root_coordinate _ _ _ (hroot σ) (hroot σ₀) (hder σ)]
      simp only [hdistinct]

/-- The finite rational-valued payoff for any algebraic t. Its expectation stays
fixed when arbitrary laws replace the laws of at most k panels. -/
theorem exists_rational_model (k : ℕ) (t : ℝ)
    (ht : IsAlgebraic ℚ t) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ (d : ℕ) (p : (Fin d → Bool) → ℝ) (r : (Fin (2*k+1) → Fin d → Bool) → ℚ),
      (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧ (∀ x, 0 < r x ∧ r x < 1) ∧
      (∀ (e : Equiv.Perm (Fin (2*k+1))) x, r (x ∘ e) = r x) ∧
      ∀ (s : Finset (Fin (2*k+1))) (w : Fin (2*k+1) → (Fin d → Bool) → ℝ),
        k < s.card → (∀ i, ∑ x, w i x = 1) → (∀ i ∈ s, w i = p) →
        (∑ x, PanelAveraging.joint w x * (r x : ℝ)) = t := by
  obtain ⟨d, c, v, σ₀, hσ₀, hc⟩ := exists_packet t ht
  let : FiniteDimensional ℚ ℚ⟮t⟯ := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  refine ⟨d, ?_⟩
  exact PanelRealization.rational_payoffs k _ c v σ₀ t hσ₀ ht₀ ht₁ (Fintype.card_fin _) hc

#print axioms exists_packet
#print axioms exists_rational_model
end
end PanelAlgebraicPacket
