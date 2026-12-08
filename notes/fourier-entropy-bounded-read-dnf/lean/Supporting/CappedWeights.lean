import Supporting.ConditionalMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BoundedReadFourier
open scoped BigOperators
noncomputable section
open Classical

def rawAvoidWeight (a ε : ℝ) : ℝ := Real.exp (-(1-ε)*a)

def regularCost {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ) (i : ι) : Prop :=
  ∀ j ∈ Γ i, a i / 2 ≤ a j

def cappedAvoidWeight {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ) (ε : ℝ) (i : ι) : ℝ :=
  if regularCost Γ a i then min (rawAvoidWeight (a i) ε) (2*Real.exp (-a i))
  else rawAvoidWeight (a i) ε

def avoidInflation {ι : Type*} (Γ : ι → Finset ι) (q : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ Γ i, (1-q j)⁻¹

theorem cappedAvoidWeight_pos {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ) (ε : ℝ) (i : ι) :
    0 < cappedAvoidWeight Γ a ε i := by
  unfold cappedAvoidWeight rawAvoidWeight
  split
  · exact lt_min (Real.exp_pos _) (by positivity)
  · exact Real.exp_pos _

theorem cappedAvoidWeight_le_raw {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ) (ε : ℝ) (i : ι) :
    cappedAvoidWeight Γ a ε i ≤ rawAvoidWeight (a i) ε := by
  unfold cappedAvoidWeight
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Feasible capped weights for any finite dependency graph with neighborhood
size at most proportional to the cost. Costs are in natural-log units. -/
theorem capped_weights_feasible {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ)
    (K A ε : ℝ) (_hK : 0 ≤ K) (hA : 0 ≤ A) (hε : ε ≤ 1/2)
    (hsmall : Real.exp (-A/2) ≤ 1/2)
    (hlarge : 2*K*Real.exp (-A/2) ≤ ε)
    (hdecay : ∀ u ≥ A, 2*K*u*Real.exp (-u/4) ≤ Real.log 2)
    (ha : ∀ i, A ≤ a i) (hΓ : ∀ i, ((Γ i).card : ℝ) ≤ K*a i) :
    (∀ i, 0 < cappedAvoidWeight Γ a ε i ∧ cappedAvoidWeight Γ a ε i ≤ 1/2) ∧
    (∀ i, Real.exp (-a i) ≤ cappedAvoidWeight Γ a ε i *
      ∏ j ∈ Γ i, (1-cappedAvoidWeight Γ a ε j)) ∧
    (∀ i, avoidInflation Γ (cappedAvoidWeight Γ a ε) i ≤ Real.exp (ε*a i)) ∧
    (∀ i, regularCost Γ a i → avoidInflation Γ (cappedAvoidWeight Γ a ε) i ≤ 2) := by
  classical
  let q := cappedAvoidWeight Γ a ε
  have hnon (i : ι) : 0 ≤ a i := hA.trans (ha i)
  have hq₀ (i : ι) : 0 < q i := cappedAvoidWeight_pos Γ a ε i
  have hraw (i : ι) : q i ≤ Real.exp (-a i / 2) := by
    apply (cappedAvoidWeight_le_raw Γ a ε i).trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ 1/2-ε by linarith) (hnon i)]
  have hqBound (i : ι) : q i ≤ Real.exp (-A/2) :=
    (hraw i).trans (Real.exp_le_exp.mpr (by linarith [ha i]))
  have hhalf (i : ι) : q i ≤ 1/2 := (hqBound i).trans hsmall
  have hsumExp (i : ι) : avoidInflation Γ q i ≤ Real.exp (2 * ∑ j ∈ Γ i, q j) :=
    inv_avoid_weights_le_exp _ _ (fun j _ => ⟨(hq₀ j).le, hhalf j⟩)
  have hsum (i : ι) (b : ℝ) (hb : 0 ≤ b) (hB : ∀ j ∈ Γ i, q j ≤ b) :
      (∑ j ∈ Γ i, q j) ≤ K*a i*b := by
    calc
      _ ≤ ∑ _j ∈ Γ i, b := Finset.sum_le_sum hB
      _ = ((Γ i).card : ℝ)*b := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hΓ i) hb
  have hd (i : ι) : avoidInflation Γ q i ≤ Real.exp (ε*a i) := by
    apply (hsumExp i).trans
    apply Real.exp_le_exp.mpr
    have h := hsum i _ (Real.exp_nonneg _) (fun j _ => hqBound j)
    have h' := mul_le_mul_of_nonneg_right hlarge (hnon i)
    linarith
  have hreg (i : ι) (hi : regularCost Γ a i) : avoidInflation Γ q i ≤ 2 := by
    apply (hsumExp i).trans
    refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (by norm_num : (0 : ℝ) < 2)).le
    have h := hsum i (Real.exp (-a i /4)) (Real.exp_nonneg _) (fun j hj =>
      (hraw j).trans (Real.exp_le_exp.mpr (by linarith [hi j hj])))
    linarith [hdecay (a i) (ha i)]
  refine ⟨fun i => ⟨hq₀ i, hhalf i⟩, ?_, hd, hreg⟩
  intro i
  have hprod : 0 < ∏ j ∈ Γ i, (1-q j) := Finset.prod_pos (fun j _ => by linarith [hhalf j])
  apply (div_le_iff₀ hprod).1
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  change Real.exp (-a i) * avoidInflation Γ q i ≤ q i
  have hY : Real.exp (-a i) * avoidInflation Γ q i ≤ rawAvoidWeight (a i) ε := by
    have hh := mul_le_mul_of_nonneg_left (hd i) (Real.exp_nonneg (-a i))
    unfold rawAvoidWeight
    rw [← Real.exp_add] at hh
    simpa only [show -a i + ε*a i = -(1-ε)*a i by ring] using hh
  by_cases hR : regularCost Γ a i
  · have hb := mul_le_mul_of_nonneg_left (hreg i hR) (Real.exp_nonneg (-a i))
    simpa only [q, cappedAvoidWeight, if_pos hR] using
      le_min hY (hb.trans_eq (mul_comm _ _))
  · simpa only [q, cappedAvoidWeight, if_neg hR] using hY

/-- Choose a global width threshold and an arbitrarily small loss rate.
The parameters are independent of the number of clauses and variables. -/
theorem exists_capped_weight_parameters (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 ≤ ε ∧ ε ≤ δ ∧ ε ≤ 1/2 ∧
      Real.exp (-A/2) ≤ 1/2 ∧ 2*K*Real.exp (-A/2) ≤ ε ∧
      ∀ u ≥ A, 2*K*u*Real.exp (-u/4) ≤ Real.log 2 := by
  let d := min (1/2 : ℝ) (min (δ/(2*(K+1))) (Real.log 2/(16*(K+1))))
  have hlo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by norm_num) (lt_min (div_pos hδ (by positivity)) (div_pos hlo (by positivity)))
  have hd₁ : d ≤ 1/2 := min_le_left _ _
  have hd₂ : d ≤ δ/(2*(K+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ Real.log 2/(16*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
  let A := max (1 : ℝ) (-8*Real.log d)
  have hA : 1 ≤ A := le_max_left _ _
  have hcut : Real.exp (-A/8) ≤ d := by
    have h : -8*Real.log d ≤ A := le_max_right _ _
    exact (Real.exp_le_exp.mpr (show -A/8 ≤ Real.log d by linarith)).trans_eq (Real.exp_log hd)
  have hhalf : Real.exp (-A/2) ≤ d :=
    (Real.exp_le_exp.mpr (by linarith)).trans hcut
  let ε := 2*K*Real.exp (-A/2)
  have hε : ε ≤ δ := by
    calc
      ε ≤ 2*(K+1)*Real.exp (-A/2) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ ≤ 2*(K+1)*(δ/(2*(K+1))) :=
        mul_le_mul_of_nonneg_left (hhalf.trans hd₂) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨A, ε, hA, by positivity, hε, hε.trans hδ', hhalf.trans hd₁, le_rfl, ?_⟩
  intro u hu
  have h₁ : u ≤ 8 * Real.exp (u/8) := by linarith [Real.add_one_le_exp (u/8)]
  have h₂ : Real.exp (-u/8) ≤ Real.log 2/(16*(K+1)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hcut.trans hd₃)
  calc
    _ ≤ 2*K*(8 * Real.exp (u/8)) * Real.exp (-u/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (Real.exp_nonneg _)
    _ = 16*K*Real.exp (-u/8) := by
      rw [show 2*K*(8*Real.exp (u/8))*Real.exp (-u/4) =
          16*K*(Real.exp (u/8)*Real.exp (-u/4)) by ring]
      rw [← Real.exp_add, show u/8 + -u/4 = -u/8 by ring]
    _ ≤ 16*K*(Real.log 2/(16*(K+1))) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ 16*(K+1)*(Real.log 2/(16*(K+1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := mul_div_cancel₀ _ (by positivity)

#print axioms exists_capped_weight_parameters
#print axioms capped_weights_feasible
end
end BoundedReadFourier
