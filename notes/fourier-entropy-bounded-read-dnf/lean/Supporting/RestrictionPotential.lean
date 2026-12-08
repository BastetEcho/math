import Supporting.FourierEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem entropyTerm_concave : ConcaveOn ℝ (Set.Ici 0) entropyTerm := by
  have h : 0 ≤ (Real.log 2)⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have h' := Real.concaveOn_negMulLog.smul h
  have he : (fun x : ℝ => (Real.log 2)⁻¹ • Real.negMulLog x) = entropyTerm := by
    funext x
    simp only [entropyTerm, Real.negMulLog, div_eq_mul_inv, smul_eq_mul]
    ring
  rwa [he] at h'

/-- The potential of an unnormalized slice rescales by exactly a log-mass term. -/
theorem entropyTerm_rescale (s b : ℝ) (hs : 0 < s) (hb : 0 ≤ b) :
    s*entropyTerm (b/s) = entropyTerm b + b*Real.log s/Real.log 2 := by
  rcases hb.eq_or_lt with hz | hb
  · rw [← hz]
    simp [entropyTerm]
  · unfold entropyTerm
    rw [Real.log_div hb.ne' hs.ne']
    have hlog : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hs.ne', hlog]
    ring

/-- A forced-zero child yields a strict drop for the entropy potential.
This is the one-block Jensen argument for peeling a short clause. -/
theorem forced_zero_potential_drop {ι : Type*} [Fintype ι] (π β : ι → ℝ) (j : ι)
    (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1) (hβ : ∀ i, 0 ≤ β i)
    (hz : β j = 0) (hremain : 0 < 1-π j) :
    let b := ∑ i, π i*β i
    (∑ i, π i*entropyTerm (β i)) ≤ entropyTerm b +
        b*Real.log (1-π j)/Real.log 2 := by
  dsimp only
  let T := Finset.univ.erase j
  let s := 1-π j
  let b := ∑ i, π i*β i
  have hT : (∑ i ∈ T, π i) = s := by
    have he := Finset.sum_erase_add Finset.univ π (Finset.mem_univ j)
    linarith
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hβ i)
  have hbT : (∑ i ∈ T, π i*β i) = b := by
    have he := Finset.sum_erase_add Finset.univ (fun i => π i*β i) (Finset.mem_univ j)
    simp [T, b, hz] at he ⊢
  have hHT : (∑ i ∈ T, π i*entropyTerm (β i)) = ∑ i, π i*entropyTerm (β i) := by
    have he := Finset.sum_erase_add Finset.univ (fun i => π i*entropyTerm (β i)) (Finset.mem_univ j)
    simp [T, hz, entropyTerm_zero] at he ⊢
  have hweights : (∑ i ∈ T, π i/s) = 1 := by
    rw [← Finset.sum_div, hT]
    exact div_self hremain.ne'
  have hj := entropyTerm_concave.le_map_sum (t := T) (w := fun i => π i/s) (p := β)
    (fun i _ => div_nonneg (hπ i) hremain.le) hweights (fun i _ => hβ i)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, hbT, hHT] at hj
  have hh := (div_le_iff₀ hremain).mp hj
  exact hh.trans_eq (by rw [mul_comm, entropyTerm_rescale s b hremain hb])

#print axioms forced_zero_potential_drop
end
end BoundedReadFourier
