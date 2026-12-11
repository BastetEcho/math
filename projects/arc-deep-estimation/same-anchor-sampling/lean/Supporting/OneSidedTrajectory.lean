import Supporting.OneSided

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

theorem he_integrated_oneGap_recurrence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n : ℕ} (hn : 0 < n) (u v : Ω → Vec n) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun x => ‖u x‖^2) μ)
    (huN : (∫ x, ‖u x‖^2 ∂μ) ≤ n) :
    let A := ∫ x, oneGap (u x) (v x) / (n : ℝ) ∂μ
    (∫ x : Ω × Weights n, oneGap (fresh x.2 (u x.1)) (fresh x.2 (v x.1)) /
      (n : ℝ) ∂μ.prod (heLaw n)) ≤ A - angConst * A * Real.sqrt A := by
  let w (x : Ω) := ‖u x‖^2 / (n : ℝ)
  let t (x : Ω) := relGap (u x) (v x)
  let A := ∫ x, w x * t x ∂μ
  let f (x : Ω × Weights n) := oneGap (fresh x.2 (u x.1)) (fresh x.2 (v x.1)) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw (x : Ω) : 0 ≤ w x := by dsimp [w]; positivity
  have ht (x : Ω) : 0 ≤ t x := relGap_nonneg _ _
  have ht2 (x : Ω) : t x ≤ 2 := relGap_le_two _ _
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have htm : Measurable t := by dsimp [t, relGap, gap]; fun_prop
  have hwI : Integrable w μ := huI.div_const _
  have hwN : (∫ x, w x ∂μ) ≤ 1 := by
    dsimp [w]
    rw [integral_div]
    exact (div_le_iff₀ hn').2 (by simpa using huN)
  have hwt : Integrable (fun x => w x * t x) μ := by
    apply (hwI.const_mul 2).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw x) (ht x))]
    linarith [mul_le_mul_of_nonneg_left (ht2 x) (hw x)]
  have hwtp : Integrable (fun x => w x * (t x * Real.sqrt (t x))) μ := by
    apply (hwt.const_mul 2).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw x) (mul_nonneg (ht x) (Real.sqrt_nonneg _)))]
    have hs : Real.sqrt (t x) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [ht2 x]⟩
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (hw x) (ht x))
    linarith
  have hJ := weighted_power32 μ w t hw ht hwI hwt hwtp hwN
  have hU := fresh_sq_prod_integrable μ hn u hu huI
  have hfM : Measurable f := by dsimp [f, fresh, oneGap, relGap, gap]; fun_prop
  have hf : Integrable f (μ.prod (heLaw n)) := by
    apply ((hU.const_mul 2).div_const (n : ℝ)).mono' hfM.aestronglyMeasurable
    filter_upwards with x
    dsimp [f]
    rw [abs_div, abs_of_pos hn']
    apply (div_le_div_iff_of_pos_right hn').2
    simpa only [Real.norm_eq_abs] using oneGap_norm_le (fresh x.2 (u x.1)) (fresh x.2 (v x.1))
  have hwt_eq (x : Ω) : w x * t x = oneGap (u x) (v x) / (n : ℝ) := by
    dsimp [w,t,oneGap]
    rw [div_mul_eq_mul_div]
  have hstep (x : Ω) : (∫ W, f (x,W) ∂heLaw n) ≤
      w x * t x - angConst * (w x * (t x * Real.sqrt (t x))) := by
    dsimp [f]
    rw [integral_div]
    have h := div_le_div_of_nonneg_right (he_oneGap_fresh hn (u x) (v x)) hn'.le
    rw [hwt_eq]
    dsimp [w, t]
    rw [sub_div] at h
    apply h.trans_eq
    ring
  change (∫ x, f x ∂μ.prod (heLaw n)) ≤ _
  simp_rw [← hwt_eq]
  rw [integral_prod f hf]
  have h := integral_mono (hf.integral_prod_left) (hwt.sub (hwtp.const_mul angConst)) hstep
  have hh : (∫ x, ∫ W, f (x,W) ∂heLaw n ∂μ) ≤
      ∫ x, w x * t x - angConst * (w x * (t x * Real.sqrt (t x))) ∂μ := h
  rw [integral_sub hwt (hwtp.const_mul angConst), integral_const_mul] at hh
  have hk := mul_le_mul_of_nonneg_left hJ angConst_pos.le
  linarith


def depthOneGap {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) : ℝ :=
  ∫ x : StatePair n, oneGap x.1 x.2 / (n : ℝ) ∂pairLaw μ d

theorem depthOneGap_nonnegative {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) :
    0 ≤ depthOneGap μ d :=
  integral_nonneg fun x => div_nonneg (mul_nonneg (sq_nonneg _) (relGap_nonneg _ _)) (by positivity)

theorem depthOneGap_step {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) :
    depthOneGap μ (d+1) ≤ depthOneGap μ d -
      angConst * depthOneGap μ d * Real.sqrt (depthOneGap μ d) := by
  obtain ⟨hl,hr,hml,hmr⟩ := pairLaw_marginal_moments hn μ d hu hv
  have h := he_integrated_oneGap_recurrence (pairLaw μ d) hn Prod.fst Prod.snd
    measurable_fst measurable_snd hl (hml.trans_le huN)
  simp only [depthOneGap]
  change (∫ x : StatePair n, oneGap x.1 x.2 / (n : ℝ) ∂((pairLaw μ d).prod (heLaw n)).map stepPair) ≤ _
  have hm : Measurable (fun z : StatePair n => oneGap z.1 z.2 / (n:ℝ)) :=
    oneGap_measurable.div_const _
  rw [integral_map (stepPair_measurable n).aemeasurable hm.aestronglyMeasurable]
  exact h


theorem depthOneGap_sum {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) :
    (angConst / 2) * (∑ j ∈ Finset.range d, depthOneGap μ j) ≤
      Real.sqrt (depthOneGap μ 0) - Real.sqrt (depthOneGap μ d) :=
  deficit_sum (depthOneGap μ) angConst angConst_pos.le (depthOneGap_nonnegative μ)
    (depthOneGap_step hn μ hu hv huN hvN) d

theorem depthOneGap_quadratic {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) (hd : 0 < d) :
    depthOneGap μ d ≤ (2 / ((d : ℝ) * angConst))^2 := by
  rcases (depthOneGap_nonnegative μ d).eq_or_lt with hz | hp
  · rw [← hz]
    exact sq_nonneg _
  have hs := Real.sqrt_pos.mpr hp
  have hdn : 0 < (d : ℝ) := by exact_mod_cast hd
  have hk : 0 < (d : ℝ) * angConst := mul_pos hdn angConst_pos
  have h := inverse_sqrt_growth (depthOneGap μ) angConst angConst_pos.le
    (depthOneGap_nonnegative μ) (depthOneGap_step hn μ hu hv huN hvN) d hp
  have h0 : 0 ≤ 1 / Real.sqrt (depthOneGap μ 0) := by positivity
  have h1 : (d : ℝ) * (angConst/2) ≤ 1 / Real.sqrt (depthOneGap μ d) := by linarith
  have h2 := (le_div_iff₀ hs).1 h1
  have h3 : Real.sqrt (depthOneGap μ d) ≤ 2 / ((d : ℝ) * angConst) := by
    apply (le_div_iff₀ hk).2
    linarith
  have hh := pow_le_pow_left₀ hs.le h3 2
  rwa [Real.sq_sqrt hp.le] at hh


#print axioms depthOneGap_step
#print axioms depthOneGap_quadratic
end
end AnchorSampling
