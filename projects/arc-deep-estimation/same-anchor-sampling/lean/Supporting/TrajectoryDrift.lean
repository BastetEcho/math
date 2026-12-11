import Supporting.AngularBridge
import Supporting.Analysis

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Weights (n : ℕ) := Fin n → Fin n → ℝ

def heLaw (n : ℕ) : Measure (Weights n) :=
  Measure.pi (fun _ : Fin n =>
    Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal))

def fresh {n : ℕ} (W : Weights n) (u : Vec n) : Vec n :=
  WithLp.toLp 2 (fun i => max (∑ j, W i j * u j) 0)

theorem fresh_sq {n : ℕ} (W : Weights n) (u : Vec n) :
    ‖fresh W u‖ ^ 2 = ∑ i, max (∑ j, W i j * u j) 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem he_fresh_norm_mean {n : ℕ} (hn : 0 < n) (u : Vec n) :
    (∫ W, ‖fresh W u‖^2 ∂heLaw n) = ‖u‖^2 := by
  simp_rw [fresh_sq]
  exact he_relu_preserves_sq_length hn u

theorem he_fresh_norm_sq_integrable {n : ℕ} (hn : 0 < n) (u : Vec n) :
    Integrable (fun W => ‖fresh W u‖^2) (heLaw n) := by
  by_cases hz : u = 0
  · subst u
    simp_rw [fresh_sq]
    simp
  · by_contra H
    have he := he_fresh_norm_mean hn u
    rw [integral_undef H] at he
    exact (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)) he.symm

def gap {n : ℕ} (u v : Vec n) : ℝ := ‖u‖ * ‖v‖ - ⟪u,v⟫

theorem gap_nonneg {n : ℕ} (u v : Vec n) : 0 ≤ gap u v := by
  exact sub_nonneg.mpr (real_inner_le_norm u v)

theorem he_fresh_norm_product_integrable {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    Integrable (fun W => ‖fresh W u‖ * ‖fresh W v‖) (heLaw n) := by
  have h := ((he_fresh_norm_sq_integrable hn u).add (he_fresh_norm_sq_integrable hn v)).div_const 2
  apply h.mono' (by unfold fresh; fun_prop)
  filter_upwards with W
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change _ ≤ (‖fresh W u‖^2 + ‖fresh W v‖^2) / 2
  nlinarith [sq_nonneg (‖fresh W u‖ - ‖fresh W v‖)]

theorem he_fresh_inner_integrable {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    Integrable (fun W => ⟪fresh W u, fresh W v⟫) (heLaw n) := by
  apply (he_fresh_norm_product_integrable hn u v).mono' (by unfold fresh; fun_prop)
  filter_upwards with W
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem he_fresh_gap_unit {n : ℕ} (hn : 0 < n) (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ρ := ⟪u,v⟫
    let b := Real.sqrt ((1 - ρ) / 2)
    let K := (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4)
    (∫ W, gap (fresh W u) (fresh W v) ∂heLaw n) ≤ 1 - ρ - 2 * (K * b^3) := by
  have huI := he_fresh_norm_sq_integrable hn u
  have hvI := he_fresh_norm_sq_integrable hn v
  have hP := he_fresh_norm_product_integrable hn u v
  have hi := he_fresh_inner_integrable hn u v
  have hp : (∫ W, ‖fresh W u‖ * ‖fresh W v‖ ∂heLaw n) ≤ 1 := by
    calc
      _ ≤ ∫ W, (‖fresh W u‖^2 + ‖fresh W v‖^2) / 2 ∂heLaw n := by
        apply integral_mono hP ((huI.add hvI).div_const 2)
        intro W
        change ‖fresh W u‖ * ‖fresh W v‖ ≤ (‖fresh W u‖^2+‖fresh W v‖^2)/2
        nlinarith [sq_nonneg (‖fresh W u‖ - ‖fresh W v‖)]
      _ = 1 := by
        rw [integral_div, integral_add huI hvI, he_fresh_norm_mean hn u, he_fresh_norm_mean hn v]
        norm_num [hu, hv]
  have hiGain := he_fresh_inner_gain hn u v hu hv
  have inner_formula (W : Weights n) :
      ⟪fresh W u,fresh W v⟫ =
      ∑ i, max (∑ j, W i j * u j) 0 * max (∑ j, W i j * v j) 0 := by
    simp [PiLp.inner_apply, fresh, mul_comm]
  change 2 * _ ≤ (∫ W : Weights n, ∑ i, max (∑ j, W i j * u j) 0 *
       max (∑ j, W i j * v j) 0 ∂heLaw n) - ⟪u,v⟫ at hiGain
  simp_rw [← inner_formula] at hiGain
  dsimp only [gap]
  rw [integral_sub hP hi]
  linarith



theorem fresh_smul {n : ℕ} (W : Weights n) (u : Vec n) (c : ℝ) (hc : 0 ≤ c) :
    fresh W (c • u) = c • fresh W u := by
  rw [WithLp.ext_iff]
  funext i
  have hl : (∑ j, W i j * (c • u) j) = c * (∑ j, W i j * u j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [PiLp.smul_apply, mul_left_comm]
  change max (∑ j, W i j * (c • u) j) 0 = c * max (∑ j, W i j * u j) 0
  rw [hl, mul_max_of_nonneg _ _ hc, mul_zero]

theorem gap_smul {n : ℕ} (u v : Vec n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap (a • u) (b • v) = (a*b) * gap u v := by
  simp only [gap, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right]
  ring

def angConst : ℝ := ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 16

theorem angConst_pos : 0 < angConst := by unfold angConst; positivity

def relGap {n : ℕ} (u v : Vec n) : ℝ := gap u v / (‖u‖ * ‖v‖)

theorem gap_zero_l {n : ℕ} (v : Vec n) : gap 0 v = 0 := by simp [gap]
theorem gap_zero_r {n : ℕ} (u : Vec n) : gap u 0 = 0 := by simp [gap]
theorem fresh_zero {n : ℕ} (W : Weights n) : fresh W 0 = 0 := by
  rw [WithLp.ext_iff]
  funext i
  simp [fresh]

theorem he_fresh_gap {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    (∫ W, gap (fresh W u) (fresh W v) ∂heLaw n) ≤
    gap u v - angConst * (‖u‖ * ‖v‖) * (relGap u v * Real.sqrt (relGap u v)) := by
  by_cases hu : u = 0
  · simp [hu, fresh_zero, gap_zero_l]
  by_cases hv : v = 0
  · simp [hv, fresh_zero, gap_zero_r]
  let a := ‖u‖
  let b := ‖v‖
  have ha : 0 < a := norm_pos_iff.mpr hu
  have hb : 0 < b := norm_pos_iff.mpr hv
  let x := a⁻¹ • u
  let y := b⁻¹ • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact inv_mul_cancel₀ hb.ne'
  have hux : a • x = u := by dsimp [x]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hvy : b • y = v := by dsimp [y]; rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hab : 0 < a*b := mul_pos ha hb
  have hgap : gap u v = (a*b) * gap x y := by
    calc
      _ = gap (a • x) (b • y) := by rw [hux, hvy]
      _ = _ := gap_smul x y a b ha.le hb.le
  have hg : gap x y = 1 - ⟪x,y⟫ := by simp [gap, hx, hy]
  have hr : relGap u v = gap x y := by
    change gap u v / (a*b) = _
    rw [hgap, mul_comm (a*b), mul_div_cancel_right₀ _ hab.ne']
  have hE (W : Weights n) : gap (fresh W u) (fresh W v) =
      (a*b) * gap (fresh W x) (fresh W y) := by
    calc
      _ = gap (fresh W (a • x)) (fresh W (b • y)) := by rw [hux, hvy]
      _ = _ := by rw [fresh_smul W x a ha.le, fresh_smul W y b hb.le, gap_smul _ _ _ _ ha.le hb.le]
  have ht : 0 ≤ gap x y := gap_nonneg x y
  have hs : Real.sqrt (gap x y) / 2 ≤ Real.sqrt (gap x y / 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt ht]
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (gap x y) / 2 by positivity) hs 3
  have hp' : (Real.sqrt (gap x y) / 2)^3 = gap x y * Real.sqrt (gap x y) / 8 := by
    linear_combination (Real.sqrt (gap x y) / 8) * Real.sq_sqrt ht
  rw [hp'] at hp
  have H := he_fresh_gap_unit hn x y hx hy
  dsimp only at H
  rw [← hg] at H
  have Hpow := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) angConst_pos.le)
  have C : 8 * angConst = 2 * (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4) := by
    unfold angConst
    ring
  rw [C] at Hpow
  have H' : (∫ W, gap (fresh W x) (fresh W y) ∂heLaw n) ≤
      gap x y - angConst * (gap x y * Real.sqrt (gap x y)) := by
    unfold angConst at *
    linarith
  simp_rw [hE]
  rw [integral_const_mul, hgap, hr]
  change (a*b) * _ ≤ (a*b) * _ - angConst * (a*b) * _
  calc
    _ ≤ (a*b) * (gap x y - angConst * (gap x y * Real.sqrt (gap x y))) :=
      mul_le_mul_of_nonneg_left H' hab.le
    _ = _ := by ring

#print axioms he_fresh_gap
theorem power32_support (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (3 / 2) * Real.sqrt a * t - (1 / 2) * a * Real.sqrt a ≤ t * Real.sqrt t := by
  have h := mul_nonneg (sq_nonneg (Real.sqrt t - Real.sqrt a))
    (show 0 ≤ 2 * Real.sqrt t + Real.sqrt a by positivity)
  calc
    _ ≤ (3 / 2) * Real.sqrt a * t - (1 / 2) * a * Real.sqrt a +
        (Real.sqrt t - Real.sqrt a)^2 * (2 * Real.sqrt t + Real.sqrt a) / 2 := by linarith
    _ = _ := by
      have hA := Real.sq_sqrt ha
      have hT := Real.sq_sqrt ht
      linear_combination (Real.sqrt t - (3/2) * Real.sqrt a) * hT +
        (Real.sqrt a / 2) * hA

theorem weighted_power32 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w t : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ x, 0 ≤ t x)
    (hiw : Integrable w μ) (hwt : Integrable (fun x => w x * t x) μ)
    (hc : Integrable (fun x => w x * (t x * Real.sqrt (t x))) μ)
    (hmass : (∫ x, w x ∂μ) ≤ 1) :
    (∫ x, w x * t x ∂μ) * Real.sqrt (∫ x, w x * t x ∂μ) ≤
      ∫ x, w x * (t x * Real.sqrt (t x)) ∂μ := by
  let a := ∫ x, w x * t x ∂μ
  have ha : 0 ≤ a := integral_nonneg fun x => mul_nonneg (hw x) (ht x)
  have hA : Integrable (fun x => ((3 / 2) * Real.sqrt a) * (w x * t x)) μ :=
    hwt.const_mul _
  have hB : Integrable (fun x => ((1 / 2) * a * Real.sqrt a) * w x) μ :=
    hiw.const_mul _
  have h := integral_mono (hA.sub hB) hc (by
    intro x
    change ((3 / 2) * Real.sqrt a) * (w x * t x) - ((1 / 2) * a * Real.sqrt a) * w x ≤ w x * (t x * Real.sqrt (t x))
    linarith [mul_le_mul_of_nonneg_left (power32_support a (t x) ha (ht x)) (hw x)])
  have h' : (∫ x, ((3 / 2) * Real.sqrt a) * (w x * t x) -
      ((1 / 2) * a * Real.sqrt a) * w x ∂μ) ≤ _ := h
  rw [integral_sub hA hB, integral_const_mul, integral_const_mul] at h'
  change a * Real.sqrt a ≤ _
  have hmul := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (1 / 2) * a * Real.sqrt a by positivity)
  change ((3 / 2) * Real.sqrt a) * a - ((1 / 2) * a * Real.sqrt a) * (∫ x, w x ∂μ) ≤ _ at h'
  nlinarith


instance heLaw_probability (n : ℕ) : IsProbabilityMeasure (heLaw n) := by
  unfold heLaw
  infer_instance

theorem relGap_nonneg {n : ℕ} (u v : Vec n) : 0 ≤ relGap u v := by
  exact div_nonneg (gap_nonneg _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem gap_le_double {n : ℕ} (u v : Vec n) : gap u v ≤ 2 * (‖u‖ * ‖v‖) := by
  have h := (abs_le.mp (abs_real_inner_le_norm u v)).1
  unfold gap
  linarith

theorem relGap_le_two {n : ℕ} (u v : Vec n) : relGap u v ≤ 2 := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · simp [relGap, h]
  · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).2 (gap_le_double _ _)

theorem product_relGap {n : ℕ} (u v : Vec n) :
    (‖u‖ * ‖v‖) * relGap u v = gap u v := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · have hg := gap_le_double u v
    rw [h] at hg ⊢
    linarith [gap_nonneg u v]
  · unfold relGap
    rw [← mul_div_assoc, mul_comm (‖u‖ * ‖v‖), mul_div_cancel_right₀ _ h]

theorem fresh_sq_prod_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (u : Ω → Vec n) (hu : Measurable u)
    (huI : Integrable (fun x => ‖u x‖^2) μ) :
    Integrable (fun x : Ω × Weights n => ‖fresh x.2 (u x.1)‖^2) (μ.prod (heLaw n)) := by
  let F (x : Ω × Weights n) := ‖fresh x.2 (u x.1)‖^2
  have hF : Measurable F := by dsimp [F, fresh]; fun_prop
  apply (integrable_prod_iff hF.aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun x => he_fresh_norm_sq_integrable hn (u x)
  · convert huI using 1
    funext x
    change (∫ y, |‖fresh y (u x)‖^2| ∂heLaw n) = ‖u x‖^2
    have H : (fun y : Weights n => |‖fresh y (u x)‖^2|) = fun y => ‖fresh y (u x)‖^2 :=
      funext fun y => abs_of_nonneg (sq_nonneg _)
    rw [H]
    exact he_fresh_norm_mean hn (u x)

/-- Angular recurrence for the paper's norm-weighted deficit, after adding one
independent fresh Gaussian layer to any measurable pair of previous states. -/
theorem he_integrated_gap_recurrence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n : ℕ} (hn : 0 < n) (u v : Ω → Vec n) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun x => ‖u x‖^2) μ) (hvI : Integrable (fun x => ‖v x‖^2) μ)
    (huN : (∫ x, ‖u x‖^2 ∂μ) ≤ n) (hvN : (∫ x, ‖v x‖^2 ∂μ) ≤ n) :
    let A := ∫ x, gap (u x) (v x) / (n : ℝ) ∂μ
    (∫ x : Ω × Weights n, gap (fresh x.2 (u x.1)) (fresh x.2 (v x.1)) /
      (n : ℝ) ∂μ.prod (heLaw n)) ≤ A - angConst * A * Real.sqrt A := by
  let w (x : Ω) := (‖u x‖ * ‖v x‖) / (n : ℝ)
  let t (x : Ω) := relGap (u x) (v x)
  let A := ∫ x, w x * t x ∂μ
  let f (x : Ω × Weights n) := gap (fresh x.2 (u x.1)) (fresh x.2 (v x.1)) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw (x : Ω) : 0 ≤ w x := by dsimp [w]; positivity
  have ht (x : Ω) : 0 ≤ t x := relGap_nonneg _ _
  have ht2 (x : Ω) : t x ≤ 2 := relGap_le_two _ _
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have htm : Measurable t := by dsimp [t, relGap, gap]; fun_prop
  let q (x : Ω) := (‖u x‖^2 + ‖v x‖^2) / (2 * (n : ℝ))
  have hq : Integrable q μ := (huI.add hvI).div_const _
  have hwq (x : Ω) : w x ≤ q x := by
    dsimp [w, q]
    apply (div_le_div_iff₀ hn' (by positivity : 0 < 2 * (n : ℝ))).2
    have h := mul_nonneg (sq_nonneg (‖u x‖ - ‖v x‖)) hn'.le
    nlinarith
  have hwI : Integrable w μ := hq.mono' hwm.aestronglyMeasurable <|
    ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hw x)]; exact hwq x
  have hwN : (∫ x, w x ∂μ) ≤ 1 := by
    refine (integral_mono hwI hq hwq).trans ?_
    change (∫ x, (‖u x‖^2 + ‖v x‖^2) / (2 * (n : ℝ)) ∂μ) ≤ 1
    rw [integral_div, integral_add huI hvI]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).2
    linarith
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
  have hV := fresh_sq_prod_integrable μ hn v hv hvI
  have hf : Integrable f (μ.prod (heLaw n)) := by
    apply ((hU.add hV).div_const (n : ℝ)).mono' (by dsimp [f, fresh, gap]; fun_prop)
    filter_upwards with x
    have hh := gap_nonneg (fresh x.2 (u x.1)) (fresh x.2 (v x.1))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh hn'.le)]
    change _ / (n : ℝ) ≤ (‖fresh x.2 (u x.1)‖^2 + ‖fresh x.2 (v x.1)‖^2) / (n : ℝ)
    apply (div_le_div_iff_of_pos_right hn').2
    linarith [gap_le_double (fresh x.2 (u x.1)) (fresh x.2 (v x.1)),
        sq_nonneg (‖fresh x.2 (u x.1)‖ - ‖fresh x.2 (v x.1)‖)]
  have hwt_eq (x : Ω) : w x * t x = gap (u x) (v x) / (n : ℝ) := by
    have h := product_relGap (u x) (v x)
    change (‖u x‖ * ‖v x‖) / (n : ℝ) * relGap (u x) (v x) = _
    rw [div_mul_eq_mul_div, h]
  have hstep (x : Ω) : (∫ W, f (x,W) ∂heLaw n) ≤
      w x * t x - angConst * (w x * (t x * Real.sqrt (t x))) := by
    dsimp [f]
    rw [integral_div]
    have h := div_le_div_of_nonneg_right (he_fresh_gap hn (u x) (v x)) hn'.le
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

#print axioms he_integrated_gap_recurrence

abbrev StatePair (n : ℕ) := Vec n × Vec n

def stepPair {n : ℕ} (z : StatePair n × Weights n) : StatePair n :=
  (fresh z.2 z.1.1, fresh z.2 z.1.2)

theorem stepPair_measurable (n : ℕ) : Measurable (stepPair (n := n)) := by
  unfold stepPair fresh
  fun_prop

def pairLaw {n : ℕ} (μ : Measure (StatePair n)) : ℕ → Measure (StatePair n)
  | 0 => μ
  | d+1 => ((pairLaw μ d).prod (heLaw n)).map stepPair

instance pairLaw_probability {n : ℕ} (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (d : ℕ) : IsProbabilityMeasure (pairLaw μ d) := by
  induction d with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ d hd =>
    change IsProbabilityMeasure (((pairLaw μ d).prod (heLaw n)).map stepPair)
    let _ := hd
    exact Measure.isProbabilityMeasure_map (stepPair_measurable n).aemeasurable

theorem fresh_prod_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {n : ℕ} (hn : 0 < n) (u : Ω → Vec n) (hu : Measurable u)
    (hI : Integrable (fun x => ‖u x‖^2) μ) :
    (∫ x : Ω × Weights n, ‖fresh x.2 (u x.1)‖^2 ∂μ.prod (heLaw n)) =
      ∫ x, ‖u x‖^2 ∂μ := by
  rw [integral_prod _ (fresh_sq_prod_integrable μ hn u hu hI)]
  simp_rw [he_fresh_norm_mean hn]

theorem pairLaw_marginal_moments {n : ℕ} (hn : 0 < n)
    (μ : Measure (StatePair n)) [IsProbabilityMeasure μ] (d : ℕ)
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ) :
    Integrable (fun x : StatePair n => ‖x.1‖^2) (pairLaw μ d) ∧
    Integrable (fun x : StatePair n => ‖x.2‖^2) (pairLaw μ d) ∧
    (∫ x : StatePair n, ‖x.1‖^2 ∂pairLaw μ d) = (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ∧
    (∫ x : StatePair n, ‖x.2‖^2 ∂pairLaw μ d) = (∫ x : StatePair n, ‖x.2‖^2 ∂μ) := by
  induction d with
  | zero => exact ⟨hu,hv,rfl,rfl⟩
  | succ d hd =>
    obtain ⟨hl,hr,hml,hmr⟩ := hd
    change Integrable (fun x : StatePair n => ‖x.1‖^2)
      (((pairLaw μ d).prod (heLaw n)).map stepPair) ∧
      Integrable (fun x : StatePair n => ‖x.2‖^2)
      (((pairLaw μ d).prod (heLaw n)).map stepPair) ∧ _ ∧ _
    have hsm := (stepPair_measurable n).aemeasurable (μ := (pairLaw μ d).prod (heLaw n))
    refine ⟨(integrable_map_measure (by fun_prop) hsm).2
        (fresh_sq_prod_integrable (pairLaw μ d) hn Prod.fst measurable_fst hl),
      (integrable_map_measure (by fun_prop) hsm).2
        (fresh_sq_prod_integrable (pairLaw μ d) hn Prod.snd measurable_snd hr), ?_, ?_⟩
    · change (∫ x : StatePair n, ‖x.1‖^2 ∂((pairLaw μ d).prod (heLaw n)).map stepPair) = _
      rw [integral_map hsm (by fun_prop)]
      exact (fresh_prod_moment (pairLaw μ d) hn Prod.fst measurable_fst hl).trans hml
    · change (∫ x : StatePair n, ‖x.2‖^2 ∂((pairLaw μ d).prod (heLaw n)).map stepPair) = _
      rw [integral_map hsm (by fun_prop)]
      exact (fresh_prod_moment (pairLaw μ d) hn Prod.snd measurable_snd hr).trans hmr

def depthDeficit {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) : ℝ :=
  ∫ x : StatePair n, gap x.1 x.2 / (n : ℝ) ∂pairLaw μ d

theorem depthDeficit_nonnegative {n : ℕ} (μ : Measure (StatePair n)) (d : ℕ) :
    0 ≤ depthDeficit μ d :=
  integral_nonneg fun x => div_nonneg (gap_nonneg _ _) (by positivity)

theorem depthDeficit_step {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n)) [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) :
    depthDeficit μ (d+1) ≤ depthDeficit μ d -
      angConst * depthDeficit μ d * Real.sqrt (depthDeficit μ d) := by
  obtain ⟨hl,hr,hml,hmr⟩ := pairLaw_marginal_moments hn μ d hu hv
  have h := he_integrated_gap_recurrence (pairLaw μ d) hn Prod.fst Prod.snd
    measurable_fst measurable_snd hl hr (hml.trans_le huN) (hmr.trans_le hvN)
  simp only [depthDeficit]
  change (∫ x : StatePair n, gap x.1 x.2 / (n : ℝ) ∂((pairLaw μ d).prod (heLaw n)).map stepPair) ≤ _
  rw [integral_map (stepPair_measurable n).aemeasurable (by unfold gap; fun_prop)]
  exact h


theorem depthDeficit_sum {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) :
    (angConst / 2) * (∑ j ∈ Finset.range d, depthDeficit μ j) ≤
      Real.sqrt (depthDeficit μ 0) - Real.sqrt (depthDeficit μ d) :=
  deficit_sum (depthDeficit μ) angConst angConst_pos.le (depthDeficit_nonnegative μ)
    (depthDeficit_step hn μ hu hv huN hvN) d

theorem depthDeficit_quadratic {n : ℕ} (hn : 0 < n) (μ : Measure (StatePair n))
    [IsProbabilityMeasure μ]
    (hu : Integrable (fun x : StatePair n => ‖x.1‖^2) μ)
    (hv : Integrable (fun x : StatePair n => ‖x.2‖^2) μ)
    (huN : (∫ x : StatePair n, ‖x.1‖^2 ∂μ) ≤ n)
    (hvN : (∫ x : StatePair n, ‖x.2‖^2 ∂μ) ≤ n) (d : ℕ) (hd : 0 < d) :
    depthDeficit μ d ≤ (2 / ((d : ℝ) * angConst))^2 := by
  rcases (depthDeficit_nonnegative μ d).eq_or_lt with hz | hp
  · rw [← hz]
    exact sq_nonneg _
  have hs := Real.sqrt_pos.mpr hp
  have hdn : 0 < (d : ℝ) := by exact_mod_cast hd
  have hk : 0 < (d : ℝ) * angConst := mul_pos hdn angConst_pos
  have h := inverse_sqrt_growth (depthDeficit μ) angConst angConst_pos.le
    (depthDeficit_nonnegative μ) (depthDeficit_step hn μ hu hv huN hvN) d hp
  have h0 : 0 ≤ 1 / Real.sqrt (depthDeficit μ 0) := by positivity
  have h1 : (d : ℝ) * (angConst/2) ≤ 1 / Real.sqrt (depthDeficit μ d) := by linarith
  have h2 := (le_div_iff₀ hs).1 h1
  have h3 : Real.sqrt (depthDeficit μ d) ≤ 2 / ((d : ℝ) * angConst) := by
    apply (le_div_iff₀ hk).2
    linarith
  have hh := pow_le_pow_left₀ hs.le h3 2
  rwa [Real.sq_sqrt hp.le] at hh

#print axioms depthDeficit_sum
#print axioms depthDeficit_quadratic
#print axioms depthDeficit_step
#print axioms weighted_power32
#print axioms he_fresh_gap_unit

end
end AnchorSampling
