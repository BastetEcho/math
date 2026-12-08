import Supporting.CoverEntropy
import Supporting.PivotalCombinatorics
import Supporting.OutputEntropy
import Supporting.BooleanEndpoint

/-!
# Bounded-read DNF Fourier entropy–influence inequality on biased product spaces

This file joins the local Fourier cover, entropy, pivotal influence, and
short-clause reduction. The final theorem proves the full stated inequality
with a constant depending only on the read cap and marginal floor.
-/
namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem dnfAvoidanceIndicator_eq_falseDNF {n m : ℕ} (d : Fin m → Clause n) :
    dnfAvoidanceIndicator d = falseDNF d := by
  funext x
  have he : avoidProp (fun j => Clause.Matches (d j)) Finset.univ x ↔ ¬Evaluates d x := by
    simp only [avoidProp, Evaluates, Finset.mem_univ, true_implies, not_exists]
  by_cases h : Evaluates d x
  · simp [dnfAvoidanceIndicator, falseDNF, avoidIndicator, he, h]
  · simp [dnfAvoidanceIndicator, falseDNF, avoidIndicator, he, h]

theorem dnfAvoidanceMass_eq_spectralMass {n m : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (d : Fin m → Clause n) :
    dnfAvoidanceMass p d = spectralMass p (falseDNF d) := by
  rw [indicator_mass_eq_mean p hp (falseDNF d) (falseDNF_indicator d)]
  rw [← dnfAvoidanceIndicator_eq_falseDNF]
  rfl

theorem spectralPotential_eq_mass_mul_law_entropy {n m : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (d : Fin m → Clause n)
    (hβ : 0 < dnfAvoidanceMass p d) :
    spectralPotential p (falseDNF d) =
      dnfAvoidanceMass p d * (∑ s, entropyTerm (dnfAvoidanceLaw p d s)) := by
  let β := dnfAvoidanceMass p d
  let Q := dnfAvoidanceLaw p d
  have hS : spectralMass p (falseDNF d) = β := (dnfAvoidanceMass_eq_spectralMass p hp d).symm
  have hQ : (∑ s, Q s) = 1 := by
    unfold Q dnfAvoidanceLaw
    rw [dnfAvoidanceIndicator_eq_falseDNF, ← Finset.sum_div]
    change spectralMass p (falseDNF d) / β = 1
    rw [hS, div_self hβ.ne']
  have hQ₀ (s : Finset (Fin n)) : 0 ≤ Q s := div_nonneg (sq_nonneg _) hβ.le
  have hmul (s : Finset (Fin n)) : β*Q s = fourier p (falseDNF d) s^2 := by
    unfold Q dnfAvoidanceLaw
    rw [dnfAvoidanceIndicator_eq_falseDNF]
    exact mul_div_cancel₀ _ hβ.ne'
  have hh := entropy_scaled β Q hβ.le hQ₀ hQ
  simp_rw [hmul] at hh
  unfold spectralPotential unnormalizedEntropy
  change (∑ s, entropyTerm (fourier p (falseDNF d) s^2)) -
    entropyTerm (spectralMass p (falseDNF d)) = _
  rw [hS, hh, add_sub_cancel_right]

theorem wide_spectralPotential_le_influence (r : ℕ) (η : ℝ)
    (hr : 0 < r) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ A K : ℝ, 1 ≤ A ∧ 0 ≤ K ∧
      ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
        (∀ i, η ≤ p i ∧ p i ≤ 1-η) → ReadAtMost d r →
        (∀ j, A ≤ clauseCost p (d j)) →
        spectralPotential p (falseDNF d) ≤ K*influence p (signedDNF d) := by
  obtain ⟨A₁, C, hA₁, hC, hcover⟩ := wide_dnf_avoidance_entropy r hr η hη hη'
  obtain ⟨A₂, hA₂, hpivot⟩ := exists_wide_dnf_oriented_pivotal_lower r η hη hη'
  let D : ℝ := 8*(-Real.log η)*(r:ℝ)
  have hD : 0 ≤ D := by
    have hlog := Real.log_nonpos hη.le (show η ≤ 1 by linarith)
    dsimp [D]
    exact mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog)) (Nat.cast_nonneg _)
  refine ⟨max A₁ A₂, (C*D)/(4*η^2), hA₁.trans (le_max_left _ _),
    div_nonneg (mul_nonneg hC hD) (by positivity), ?_⟩
  intro n m p d hp hread hcost
  have hp' (i : Fin n) : 0 < p i ∧ p i < 1 :=
    ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  obtain ⟨hβ, hcover⟩ := hcover n m p d hp hread (fun j => (le_max_left _ _).trans (hcost j))
  have hP := hpivot n m p d hp hread (fun j => (le_max_right _ _).trans (hcost j))
  let w := fun l => bitMass (p l)
  let β := dnfAvoidanceMass p d
  let W := ∑ j, clauseCost p (d j)*Real.exp (-clauseCost p (d j))
  let P := ∑ i, eventMass w (fun x => Evaluates d x ∧ ¬Evaluates d (flipBit x i))
  have hP' : β*W ≤ D*P := hP
  have hI : (4*η^2)*P ≤ influence p (signedDNF d) :=
    oriented_pivotal_mass_le_influence p d η hη hp
  have hPd : P ≤ influence p (signedDNF d)/(4*η^2) :=
    (le_div_iff₀ (by positivity : 0 < 4*η^2)).2 (by simpa only [mul_comm] using hI)
  rw [spectralPotential_eq_mass_mul_law_entropy p hp' d hβ]
  calc
    _ ≤ β*(C*W) := mul_le_mul_of_nonneg_left hcover hβ.le
    _ = C*(β*W) := by ring
    _ ≤ C*(D*P) := mul_le_mul_of_nonneg_left hP' hC
    _ ≤ C*(D*(influence p (signedDNF d)/(4*η^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPd hD) hC
    _ = _ := by ring

/-- The full biased-product Fourier entropy–influence result for signed
bounded-read DNFs, with no width or output-bias restrictions. -/
theorem bounded_read_dnf_fourier_entropy_influence : FullStatement := by
  intro r η hr hη hη'
  obtain ⟨A, K, hA, hK, hwide⟩ := wide_spectralPotential_le_influence r η
    (Nat.succ_le_iff.mp hr) hη hη'
  let P := shortClausePenalty η A
  let D := η^2*Real.log 2
  have hD : 0 < D := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hP : 0 ≤ P := shortClausePenalty_nonneg hη hη' (by linarith)
  refine ⟨4*K+4*P/D+8/D, by positivity, ?_⟩
  intro n m p d hp hread
  have hp' (i : Fin n) : 0 < p i ∧ p i < 1 :=
    ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  let β := spectralMass p (falseDNF d)
  let I := influence p (signedDNF d)
  have hpot : spectralPotential p (falseDNF d) ≤ K*I+P*entropyTerm β :=
    spectralPotential_of_wide_clauses p η A K hη hη' hp (by linarith) hK
      (fun m d hread hcost => hwide n m p d hp hread hcost) m d hread
  obtain ⟨hβ, hβ'⟩ := indicator_entropy_along_signed p d η hη hp
  have hb : entropyTerm β ≤ I/D := hβ
  have hb' : entropyTerm (1-β) ≤ I/D := hβ'
  have hout : entropy p (signedDNF d) ≤
      4*spectralPotential p (falseDNF d) + 4*(entropyTerm β+entropyTerm (1-β)) :=
    signedDNF_entropy_le_indicator p hp' d
  calc
    _ ≤ 4*(K*I+P*entropyTerm β)+4*(entropyTerm β+entropyTerm (1-β)) :=
      hout.trans (add_le_add (mul_le_mul_of_nonneg_left hpot (by norm_num)) le_rfl)
    _ ≤ 4*(K*I+P*(I/D))+4*(I/D+I/D) := by
      have hshort := mul_le_mul_of_nonneg_left hb hP
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hshort) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add hb hb') (by norm_num))
    _ = _ := by ring

#print axioms bounded_read_dnf_fourier_entropy_influence
end
end BoundedReadFourier
