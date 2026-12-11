import Supporting.RadialDrift

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

set_option maxHeartbeats 800000

theorem he_fresh_unit_exchange {n : ℕ} (u v : Vec n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (heLaw n).map (fun W => (fresh W u, fresh W v)) =
    (heLaw n).map (fun W => (fresh W v, fresh W u)) := by
  let a := Real.sqrt ((1 + ⟪u,v⟫) / 2)
  let b := Real.sqrt ((1 - ⟪u,v⟫) / 2)
  have h : a^2+b^2=1 ∧ ⟪u,v⟫=a^2-b^2 := unit_correlation_coefficients u v hu hv
  obtain ⟨hab,hρ⟩ := h
  have hρ' : ⟪v,u⟫ = a^2 - b^2 := by rw [real_inner_comm]; exact hρ
  have hh := (he_relu_layer_pair u v hu hv a b hab hρ).trans
    (he_relu_layer_pair v u hv hu a b hab hρ').symm
  let pack : (Fin n → ℝ × ℝ) → Vec n × Vec n :=
    fun w => (WithLp.toLp 2 (fun i => (w i).1), WithLp.toLp 2 (fun i => (w i).2))
  have hp : Measurable pack := by dsimp [pack]; fun_prop
  have out := congrArg (fun m : Measure (Fin n → ℝ × ℝ) => m.map pack) hh
  rw [Measure.map_map hp (by fun_prop), Measure.map_map hp (by fun_prop)] at out
  exact out

def oneGap {n : ℕ} (u v : Vec n) : ℝ := ‖u‖^2 * relGap u v

theorem fresh_inner_nonneg {n : ℕ} (W : Weights n) (u v : Vec n) :
    0 ≤ ⟪fresh W u,fresh W v⟫ := by
  have hEq : ⟪fresh W u,fresh W v⟫ =
      ∑ i, max (∑ j, W i j * u j) 0 * max (∑ j, W i j * v j) 0 := by
    simp [PiLp.inner_apply, fresh, mul_comm]
  rw [hEq]
  apply Finset.sum_nonneg
  intro i hi
  positivity

theorem oneGap_pair_bound {n : ℕ} (u v : Vec n) (h : 0 ≤ ⟪u,v⟫) :
    oneGap u v + oneGap v u + 2 * ⟪u,v⟫ ≤ ‖u‖^2 + ‖v‖^2 := by
  by_cases hu : u = 0
  · simp [hu, oneGap, relGap]
  by_cases hv : v = 0
  · simp [hv, oneGap, relGap]
  have ha := norm_pos_iff.mpr hu
  have hb := norm_pos_iff.mpr hv
  have hp : 0 < ‖u‖ * ‖v‖ := mul_pos ha hb
  unfold oneGap relGap gap
  have heq : ⟪v,u⟫ = ⟪u,v⟫ := by rw [real_inner_comm]
  rw [heq, mul_comm ‖v‖ ‖u‖]
  have H := mul_nonneg h (sq_nonneg (‖u‖-‖v‖))
  have he : ‖u‖^2 * ((‖u‖*‖v‖-⟪u,v⟫)/(‖u‖*‖v‖)) +
      ‖v‖^2 * ((‖u‖*‖v‖-⟪u,v⟫)/(‖u‖*‖v‖)) =
      ((‖u‖^2+‖v‖^2)*(‖u‖*‖v‖-⟪u,v⟫))/(‖u‖*‖v‖) := by ring
  rw [he, ← le_sub_iff_add_le, div_le_iff₀ hp]
  nlinarith only [H]

theorem oneGap_measurable {n : ℕ} : Measurable (fun z : Vec n × Vec n => oneGap z.1 z.2) := by
  unfold oneGap relGap gap
  fun_prop

theorem oneGap_norm_le {n : ℕ} (x y : Vec n) : ‖oneGap x y‖ ≤ 2 * ‖x‖^2 := by
  have hnn : 0 ≤ oneGap x y := mul_nonneg (sq_nonneg ‖x‖) (relGap_nonneg x y)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold oneGap
  calc
    _ ≤ ‖x‖^2 * 2 := mul_le_mul_of_nonneg_left (relGap_le_two x y) (sq_nonneg ‖x‖)
    _ = _ := mul_comm _ _

theorem he_oneGap_measurable {n : ℕ} (u v : Vec n) :
    Measurable (fun W => oneGap (fresh W u) (fresh W v)) := by
  unfold oneGap relGap gap fresh
  fun_prop

theorem he_oneGap_dom {n : ℕ} (hn : 0 < n) (u : Vec n) :
    Integrable (fun W : Weights n => 2 * ‖fresh W u‖^2) (heLaw n) := by
  exact (he_fresh_norm_sq_integrable hn u).const_mul (2 : ℝ)

set_option maxHeartbeats 200000 in
theorem he_oneGap_integrable {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    Integrable (fun W => oneGap (fresh W u) (fresh W v)) (heLaw n) := by
  exact (he_oneGap_dom hn u).mono' (he_oneGap_measurable u v).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun W => oneGap_norm_le (fresh W u) (fresh W v)))

theorem he_oneGap_exchange {n : ℕ} (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ W, oneGap (fresh W u) (fresh W v) ∂heLaw n) =
    (∫ W, oneGap (fresh W v) (fresh W u) ∂heLaw n) := by
  let f : Vec n × Vec n → ℝ := fun z => oneGap z.1 z.2
  have hm : Measurable f := oneGap_measurable
  have mu : Measurable (fun W => (fresh W u, fresh W v)) := by unfold fresh; fun_prop
  have mv : Measurable (fun W => (fresh W v, fresh W u)) := by unfold fresh; fun_prop
  have h := congrArg (fun m : Measure (Vec n × Vec n) => ∫ z, f z ∂m)
    (he_fresh_unit_exchange u v hu hv)
  rw [integral_map mu.aemeasurable hm.aestronglyMeasurable,
      integral_map mv.aemeasurable hm.aestronglyMeasurable] at h
  exact h

theorem he_oneGap_unit {n : ℕ} (hn : 0 < n) (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ρ := ⟪u,v⟫
    let b := Real.sqrt ((1 - ρ) / 2)
    let K := (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4)
    (∫ W, oneGap (fresh W u) (fresh W v) ∂heLaw n) ≤ 1 - ρ - 2 * (K * b^3) := by
  have gain := he_fresh_inner_gain hn u v hu hv
  let ρ := ⟪u,v⟫
  let b := Real.sqrt ((1 - ρ) / 2)
  let K := (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4)
  change 2 * (K * b^3) ≤ (∫ W : Weights n, ∑ i, max (∑ j, W i j * u j) 0 *
       max (∑ j, W i j * v j) 0 ∂heLaw n) - ρ at gain
  have inner_formula (W : Weights n) :
      ⟪fresh W u,fresh W v⟫ =
      ∑ i, max (∑ j, W i j * u j) 0 * max (∑ j, W i j * v j) 0 := by
    simp [PiLp.inner_apply, fresh, mul_comm]
  simp_rw [← inner_formula] at gain
  have iu := he_oneGap_integrable hn u v
  have iv := he_oneGap_integrable hn v u
  have ii := (he_fresh_inner_integrable hn u v).const_mul 2
  have su := he_fresh_norm_sq_integrable hn u
  have sv := he_fresh_norm_sq_integrable hn v
  have h := integral_mono ((iu.add iv).add ii) (su.add sv)
    (fun W => oneGap_pair_bound _ _ (fresh_inner_nonneg W u v))
  simp only [Pi.add_apply] at h
  have a := integral_add (iu.add iv) ii
  have b₁ := integral_add iu iv
  have c := integral_add su sv
  simp only [Pi.add_apply] at a b₁ c
  rw [a, b₁, c] at h
  change (∫ W, oneGap (fresh W u) (fresh W v) ∂heLaw n) +
    (∫ W, oneGap (fresh W v) (fresh W u) ∂heLaw n) +
    (∫ W, 2 * ⟪fresh W u,fresh W v⟫ ∂heLaw n) ≤
    (∫ W, ‖fresh W u‖^2 ∂heLaw n) + (∫ W, ‖fresh W v‖^2 ∂heLaw n) at h
  rw [integral_const_mul, he_fresh_norm_mean hn u, he_fresh_norm_mean hn v, hu, hv,
    ← he_oneGap_exchange u v hu hv] at h
  change _ ≤ 1 - ρ - 2 * (K * b^3)
  linarith

#print axioms he_fresh_unit_exchange
#print axioms he_oneGap_unit

theorem oneGap_smul_pos {n : ℕ} (u v : Vec n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    oneGap (a • u) (b • v) = a^2 * oneGap u v := by
  by_cases hu : u = 0
  · simp [hu, oneGap, relGap]
  by_cases hv : v = 0
  · simp [hv, oneGap, relGap]
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [oneGap, relGap, gap_smul u v a b ha.le hb.le, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
  field_simp

theorem he_oneGap_fresh {n : ℕ} (hn : 0 < n) (u v : Vec n) :
    (∫ W, oneGap (fresh W u) (fresh W v) ∂heLaw n) ≤
    oneGap u v - angConst * ‖u‖^2 * (relGap u v * Real.sqrt (relGap u v)) := by
  by_cases hu : u = 0
  · simp [hu, fresh_zero, oneGap, relGap, gap_zero_l]
  by_cases hv : v = 0
  · simp [hv, fresh_zero, oneGap, relGap, gap_zero_r]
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
  have hE (W : Weights n) : oneGap (fresh W u) (fresh W v) =
      a^2 * oneGap (fresh W x) (fresh W y) := by
    calc
      _ = oneGap (fresh W (a • x)) (fresh W (b • y)) := by rw [hux, hvy]
      _ = _ := by rw [fresh_smul W x a ha.le, fresh_smul W y b hb.le, oneGap_smul_pos _ _ _ _ ha hb]
  have ht : 0 ≤ gap x y := gap_nonneg x y
  have hs : Real.sqrt (gap x y) / 2 ≤ Real.sqrt (gap x y / 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt ht]
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (gap x y) / 2 by positivity) hs 3
  have hp' : (Real.sqrt (gap x y) / 2)^3 = gap x y * Real.sqrt (gap x y) / 8 := by
    linear_combination (Real.sqrt (gap x y) / 8) * Real.sq_sqrt ht
  rw [hp'] at hp
  have H := he_oneGap_unit hn x y hx hy
  dsimp only at H
  rw [← hg] at H
  have Hpow := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) angConst_pos.le)
  have C : 8 * angConst = 2 * (((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4) := by
    unfold angConst
    ring
  rw [C] at Hpow
  have H' : (∫ W, oneGap (fresh W x) (fresh W y) ∂heLaw n) ≤
      gap x y - angConst * (gap x y * Real.sqrt (gap x y)) := by
    unfold angConst at *
    linarith
  change _ ≤ a^2 * relGap u v - angConst * a^2 * (relGap u v * Real.sqrt (relGap u v))
  simp_rw [hE]
  rw [integral_const_mul, hr]
  change _ ≤ a^2 * gap x y - _
  change a^2 * _ ≤ a^2 * _ - angConst * a^2 * _
  calc
    _ ≤ a^2 * (gap x y - angConst * (gap x y * Real.sqrt (gap x y))) :=
      mul_le_mul_of_nonneg_left H' (sq_nonneg a)
    _ = _ := by ring

#print axioms he_oneGap_fresh

end
end AnchorSampling
