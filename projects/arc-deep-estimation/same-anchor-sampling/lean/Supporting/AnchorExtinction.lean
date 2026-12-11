import Supporting.TrajectoryDrift
import Mathlib.MeasureTheory.Integral.Pi

namespace AnchorSampling
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory
noncomputable section

theorem gaussian_lower_half (v : NNReal) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Iic 0) = 1/2 := by
  let P := gaussianReal 0 v
  let f : ℝ → ℝ := (Iic 0).indicator (fun _ => 1)
  haveI : NullSingletonClass P := nullSingletonClass_gaussianReal hv
  have hf : Integrable f P := (integrable_const 1).indicator measurableSet_Iic
  have hneg : MeasurePreserving (fun x : ℝ => -x) P P :=
    ⟨by fun_prop, by dsimp [P]; rw [gaussianReal_map_neg, neg_zero]⟩
  have hsame : (∫ x, f (-x) ∂P) = ∫ x, f x ∂P := by
    rw [← integral_map hneg.measurable.aemeasurable (hneg.map_eq.symm ▸ hf.aestronglyMeasurable)]
    exact congrArg (fun m => ∫ x, f x ∂m) hneg.map_eq
  have hsum : (fun x => f x + f (-x)) =ᵐ[P] (fun _ => (1 : ℝ)) := by
    have hne : ∀ᵐ x : ℝ ∂P, x ≠ 0 := by
      rw [ae_iff]
      simpa using (measure_singleton (μ := P) (0 : ℝ))
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [f, h.le, not_le_of_gt (neg_pos.mpr h)]
    · simp [f, not_le_of_gt h, (neg_neg_of_pos h).le]
  have hh := integral_congr_ae hsum
  have hfm : Integrable (fun x => f (-x)) P := hneg.integrable_comp_of_integrable hf
  rw [integral_add hf hfm] at hh
  change (∫ x, f x ∂P) + (∫ x, f (-x) ∂P) = _ at hh
  rw [hsame] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [show (∫ x, f x ∂P) = P.real (Iic 0) by
    exact integral_indicator_one measurableSet_Iic] at hh
  linarith

theorem dot_lower_half {n : ℕ} (hn : 0 < n) (v : Vec n) (hv : v ≠ 0) :
    let M := Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)
    (∫ w, (if (∑ j, w j * v j) ≤ 0 then (1 : ℝ) else 0) ∂M) = 1/2 := by
  let c := ‖v‖
  have hc : 0 < c := norm_pos_iff.mpr hv
  let u := c⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le)]
    exact inv_mul_cancel₀ hc.ne'
  have huv : c • u = v := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hh (w : Fin n → ℝ) : (∑ j, w j * v j) = c * (∑ j, w j * u j) := by
    rw [← huv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [PiLp.smul_apply, mul_left_comm]
  dsimp
  simp_rw [hh, show ∀ t : ℝ, c * t ≤ 0 ↔ t ≤ 0 from
    fun t => ⟨fun h => nonpos_of_mul_nonpos_right h hc, fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩]
  have hs : (Real.sqrt (2 / (n : ℝ)))^2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have h := gaussian_dot_unit u hu (Real.sqrt (2 / (n : ℝ)))
  rw [hs] at h
  let f : ℝ → ℝ := (Iic 0).indicator (fun _ => 1)
  change (∫ w : Fin n → ℝ, f (∑ j, w j * u j) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)) = _
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]
  rw [show (∫ x, f x ∂gaussianReal 0 (2 / (n : ℝ)).toNNReal) = _ from
    integral_indicator_one measurableSet_Iic]
  apply gaussian_lower_half
  exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))


def lostEnergy {n : ℕ} (z : StatePair n) : ℝ :=
  if z.2 = 0 then ‖z.1‖^2 else 0

theorem lostEnergy_measurable (n : ℕ) : Measurable (lostEnergy (n := n)) := by
  unfold lostEnergy
  exact Measurable.ite (measurableSet_singleton 0 |>.preimage measurable_snd) (by fun_prop) measurable_const

theorem lostEnergy_nonneg {n : ℕ} (z : StatePair n) : 0 ≤ lostEnergy z := by
  unfold lostEnergy
  split <;> positivity

theorem lostEnergy_le {n : ℕ} (z : StatePair n) : lostEnergy z ≤ ‖z.1‖^2 := by
  unfold lostEnergy
  split
  · exact le_rfl
  · positivity

theorem he_fresh_lostEnergy_live {n : ℕ} (hn : 0 < n) (u v : Vec n) (hv : v ≠ 0) :
    (∫ W, lostEnergy (fresh W u, fresh W v) ∂heLaw n) ≤ (1/2 : ℝ)^(n-1) * ‖u‖^2 := by
  classical
  let M := Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)
  let E (w : Fin n → ℝ) := (max (∑ j, w j * u j) 0)^2
  let S (w : Fin n → ℝ) : ℝ := if (∑ j, w j * v j) ≤ 0 then 1 else 0
  have hEm : Measurable E := by dsimp [E]; fun_prop
  have hSm : Measurable S := by
    unfold S
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have hEI : ∀ i : Fin n, Integrable (fun W : Weights n => E (W i)) (heLaw n) := by
    intro i
    apply (he_fresh_norm_sq_integrable hn u).mono' ((hEm.comp (measurable_pi_apply i)).aestronglyMeasurable)
    filter_upwards with W
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), fresh_sq]
    exact Finset.single_le_sum (f := fun j => E (W j)) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hpoint (W : Weights n) :
      lostEnergy (fresh W u, fresh W v) ≤
        ∑ i : Fin n, E (W i) * ∏ j ∈ Finset.univ.erase i, S (W j) := by
    by_cases hz : fresh W v = 0
    · have hsign (j : Fin n) : S (W j) = 1 := by
        have hp := congrArg (fun z : Vec n => z j) hz
        change max (∑ k, W j k * v k) 0 = 0 at hp
        exact if_pos (max_eq_right_iff.mp hp)
      simp [lostEnergy, hz, fresh_sq, E, hsign]
    · simp only [lostEnergy, hz, if_false]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ => by
        dsimp [S]; split <;> norm_num)
  have hterm (i : Fin n) : Integrable
      (fun W : Weights n => E (W i) * ∏ j ∈ Finset.univ.erase i, S (W j)) (heLaw n) := by
    apply (hEI i).mono' (by fun_prop)
    filter_upwards with W
    have hq₀ : 0 ≤ ∏ j ∈ Finset.univ.erase i, S (W j) :=
      Finset.prod_nonneg fun j _ => by dsimp [S]; split <;> norm_num
    have hq₁ : ∏ j ∈ Finset.univ.erase i, S (W j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => by dsimp [S]; split <;> norm_num)
        (fun j _ => by dsimp [S]; split <;> norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hq₀)]
    simpa using mul_le_mul_of_nonneg_left hq₁ (sq_nonneg (max (∑ j, W i j * u j) 0))
  have hin : Integrable (fun W => lostEnergy (fresh W u, fresh W v)) (heLaw n) := by
    apply (he_fresh_norm_sq_integrable hn u).mono'
      ((lostEnergy_measurable n).comp (by unfold fresh; fun_prop)).aestronglyMeasurable
    filter_upwards with W
    change |lostEnergy (fresh W u, fresh W v)| ≤ _
    rw [abs_of_nonneg (lostEnergy_nonneg _)]
    exact lostEnergy_le _
  have hfactors (i : Fin n) :
      (∫ W : Weights n, E (W i) * ∏ j ∈ Finset.univ.erase i, S (W j) ∂heLaw n) =
        (1/2 : ℝ)^(n-1) * (∫ W : Weights n, E (W i) ∂heLaw n) := by
    let F (j : Fin n) : (Fin n → ℝ) → ℝ := if j = i then E else S
    have hF (j : Fin n) : Measurable (F j) := by dsimp [F]; split <;> assumption
    have splitF (W : Weights n) :
        (∏ j, F j (W j)) = E (W i) * ∏ j ∈ Finset.univ.erase i, S (W j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [F, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [F, (Finset.mem_erase.mp hj).1]
    simp_rw [← splitF]
    change (∫ W : Weights n, ∏ j, F j (W j) ∂(Measure.pi fun _ : Fin n => M)) = _
    rw [integral_fintype_prod_eq_prod F, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    have hm (i : Fin n) : (∫ W : Weights n, E (W i) ∂heLaw n) = ∫ w, E w ∂M := by
      have hp := measurePreserving_eval (fun _ : Fin n => M) i
      change (∫ W, E (W i) ∂(Measure.pi fun _ : Fin n => M)) = _
      rw [← integral_map hp.measurable.aemeasurable hEm.aestronglyMeasurable, hp.map_eq]
    rw [hm]
    simp only [F, if_pos rfl]
    congr 1
    calc
      _ = ∏ _ ∈ Finset.univ.erase i, (1/2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [if_neg (Finset.mem_erase.mp hj).1]
        exact dot_lower_half hn v hv
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  calc
    _ ≤ ∫ W : Weights n, ∑ i, E (W i) * ∏ j ∈ Finset.univ.erase i, S (W j) ∂heLaw n :=
      integral_mono hin (integrable_finsetSum _ fun i _ => hterm i) hpoint
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hterm i]
      simp_rw [hfactors]
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hEI i)]
      simp_rw [show ∀ W : Weights n, (∑ i, E (W i)) = ‖fresh W u‖^2 from
        fun W => (fresh_sq W u).symm]
      rw [he_fresh_norm_mean hn]


theorem he_fresh_lostEnergy {n : ℕ} (hn : 0 < n) (z : StatePair n) :
    (∫ W, lostEnergy (stepPair (z,W)) ∂heLaw n) ≤
      lostEnergy z + (1/2 : ℝ)^(n-1) * ‖z.1‖^2 := by
  by_cases hz : z.2 = 0
  · have h (W : Weights n) : lostEnergy (stepPair (z,W)) = ‖fresh W z.1‖^2 := by
      simp [stepPair, hz, fresh_zero, lostEnergy]
    simp_rw [h]
    rw [he_fresh_norm_mean hn]
    simpa [lostEnergy, hz] using
      (show ‖z.1‖^2 ≤ ‖z.1‖^2 + (1/2 : ℝ)^(n-1) * ‖z.1‖^2 by
        apply le_add_of_nonneg_right; positivity)
  · have h : lostEnergy z = 0 := if_neg hz
    rw [h, zero_add]
    exact he_fresh_lostEnergy_live hn z.1 z.2 hz

theorem depth_lostEnergy {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ] (d : ℕ) (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (hlive : ∀ᵐ x : StatePair n ∂μ, x.2 ≠ 0) :
    (∫ x, lostEnergy x ∂pairLaw μ d) ≤ (d : ℝ) * (1/2 : ℝ)^(n-1) * ∫ x, ‖x.1‖^2 ∂μ := by
  induction d with
  | zero =>
    rw [pairLaw]
    have he : (∫ x, lostEnergy x ∂μ) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hlive] with x hx using by simp [lostEnergy, hx]
    simpa using he.le
  | succ d hd =>
    let P := pairLaw μ d
    haveI : IsProbabilityMeasure P := pairLaw_probability μ d
    have ⟨hP, _, hm, _⟩ := pairLaw_marginal_moments hn μ d hu hv
    have hp : Integrable (lostEnergy (n := n)) P :=
      hP.mono' (lostEnergy_measurable n).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (lostEnergy_nonneg _)]
          exact lostEnergy_le _)
    have hi : Integrable (lostEnergy ∘ stepPair) (P.prod (heLaw n)) := by
      apply (fresh_sq_prod_integrable P hn Prod.fst measurable_fst hP).mono'
        ((lostEnergy_measurable n).comp (stepPair_measurable n)).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        change |lostEnergy (stepPair z)| ≤ ‖(stepPair z).1‖^2
        rw [abs_of_nonneg (lostEnergy_nonneg _)]
        exact lostEnergy_le _
    change (∫ x, lostEnergy x ∂(P.prod (heLaw n)).map stepPair) ≤ _
    rw [integral_map (stepPair_measurable n).aemeasurable (lostEnergy_measurable n).aestronglyMeasurable]
    change (∫ x, (lostEnergy ∘ stepPair) x ∂P.prod (heLaw n)) ≤ _
    rw [integral_prod _ hi]
    have hle :
        (∫ z, ∫ W, lostEnergy (stepPair (z,W)) ∂heLaw n ∂P) ≤
          ∫ z, lostEnergy z + (1/2 : ℝ)^(n-1) * ‖z.1‖^2 ∂P :=
      integral_mono hi.integral_prod_left (hp.add (hP.const_mul _))
        (he_fresh_lostEnergy hn)
    rw [integral_add hp (hP.const_mul _), integral_const_mul, hm] at hle
    change (∫ x, lostEnergy x ∂P) ≤ _ at hd
    push_cast
    apply hle.trans
    let b := (1/2 : ℝ)^(n-1)
    let m := ∫ x : StatePair n, ‖x.1‖^2 ∂μ
    change (∫ x, lostEnergy x ∂P) + b*m ≤ ((d : ℝ)+1)*b*m
    calc
      _ ≤ (d : ℝ)*b*m + b*m := add_le_add_left hd _
      _ = _ := by ring

#print axioms he_fresh_lostEnergy_live
#print axioms depth_lostEnergy
end
end AnchorSampling
