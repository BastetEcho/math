import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

noncomputable def projections (u v : E) : E →L[ℝ] ℝ × ℝ :=
  (innerSL ℝ u).prod (innerSL ℝ v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dual_projections (u v : E) (f : StrongDual ℝ (ℝ × ℝ)) :
    f.comp (projections u v) = innerSL ℝ (f (1, 0) • u + f (0, 1) • v) := by
  ext x
  let a : ℝ := ⟪u, x⟫
  let b : ℝ := ⟪v, x⟫
  change f (a,b) = ⟪f (1, 0) • u + f (0, 1) • v, x⟫
  have he : (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [he]
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, smul_eq_mul]
  change a * f (1,0) + b * f (0,1) = f (1,0) * a + f (0,1) * b
  ring

/-- The same Gram matrix gives the same pair distribution, including degenerate correlations. -/
theorem gaussian_projection_pair_eq (u v : E) (s t : F)
    (hu : ‖u‖ = ‖s‖) (hv : ‖v‖ = ‖t‖) (hcross : ⟪u,v⟫ = ⟪s,t⟫) :
    (stdGaussian E).map (projections u v) = (stdGaussian F).map (projections s t) := by
  apply Measure.ext_of_charFunDual
  funext f
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian,
    dual_projections, dual_projections, innerSL_apply_norm, innerSL_apply_norm]
  have h (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = ‖a • s + b • t‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have hr : ⟪v,u⟫ = ⟪t,s⟫ := (real_inner_comm _ _).trans (hcross.trans (real_inner_comm _ _))
    simp only [hr, hcross, real_inner_self_eq_norm_sq, hu, hv]
  have he := h (f (1,0)) (f (0,1))
  have hn : ‖f (1,0) • u + f (0,1) • v‖ = ‖f (1,0) • s + f (0,1) • t‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  rw [hn]

/-- The same-row pair is exactly the usual two-independent-normal representation.
The input vectors are unit vectors; the scalar factors can be applied afterwards. -/
theorem gaussian_projection_pair_independent (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (hab : a^2 + b^2 = 1) (hc : ⟪u,v⟫ = a^2 - b^2) :
    (stdGaussian E).map (projections u v) =
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map
        (fun x => (a * x 0 + b * x 1, a * x 0 - b * x 1)) := by
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a,b]
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a,-b]
  have hs : ‖s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [s, Fin.sum_univ_two] using hab
  have ht : ‖t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [t, Fin.sum_univ_two] using hab
  have hs' : ‖s‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hs)
  have ht' : ‖t‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using ht)
  have hi : ⟪s,t⟫ = a^2 - b^2 := by
    simp [PiLp.inner_apply, s, t, Fin.sum_univ_two]
    ring
  rw [gaussian_projection_pair_eq u v s t (hu.trans hs'.symm) (hv.trans ht'.symm) (hc.trans hi.symm)]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  ext <;> simp [projections, PiLp.inner_apply, s, t, Fin.sum_univ_two] <;> ring

/-- Preactivations for two unit inputs under the same finite Gaussian row.
For a He row take c = sqrt(2/n); multiply each output by its input length
when evaluating nonunit inputs. -/
theorem scaled_gaussian_row_pair {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b c : ℝ)
    (hab : a^2 + b^2 = 1) (hc : ⟪u,v⟫ = a^2 - b^2) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 (c^2).toNNReal)).map
      (fun w => ((∑ j, w j * u j), (∑ j, w j * v j))) =
    (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map
      (fun x => (c * (a * x 0 + b * x 1), c * (a * x 0 - b * x 1))) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let scale (w : Fin n → ℝ) : Fin n → ℝ := fun j => c * w j
  let p : (Fin n → ℝ) → ℝ × ℝ := fun w => ((∑ j, w j * u j), (∑ j, w j * v j))
  let q : (Fin 2 → ℝ) → ℝ × ℝ := fun x => (a * x 0 + b * x 1, a * x 0 - b * x 1)
  let m : ℝ × ℝ → ℝ × ℝ := fun x => (c * x.1, c * x.2)
  have hscale : μ.map scale = Measure.pi (fun _ => gaussianReal 0 (c^2).toNNReal) := by
    change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun w j => c * w j) = _
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (c * ·)).aemeasurable)]
    simp [gaussianReal_map_const_mul, Real.toNNReal_of_nonneg (sq_nonneg c)]
  have hp : μ.map p = ν.map q := by
    have hh := gaussian_projection_pair_independent u v hu hv a b hab hc
    change (stdGaussian (EuclideanSpace ℝ (Fin n))).map (projections u v) = ν.map q at hh
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at hh
    convert hh using 2
    funext w
    ext <;> simp [p, projections, PiLp.inner_apply]
  have hp_meas : Measurable p := by dsimp [p]; fun_prop
  have hq_meas : Measurable q := by dsimp [q]; fun_prop
  have hm_meas : Measurable m := by dsimp [m]; fun_prop
  have hs_meas : Measurable scale := by dsimp [scale]; fun_prop
  have hcomp : p ∘ scale = m ∘ p := by
    funext w
    ext <;> simp only [Function.comp_apply, p, scale, m, Finset.mul_sum, mul_assoc]
  change (Measure.pi (fun _ => gaussianReal 0 (c^2).toNNReal)).map p = ν.map (m ∘ q)
  rw [← hscale, Measure.map_map hp_meas hs_meas, hcomp, ← Measure.map_map hm_meas hp_meas,
    hp, Measure.map_map hm_meas hq_meas]

/-- Push the paired row law through independent rows and ReLU, with exact He
variance, for two fixed unit states. This is a fresh-layer statement. -/
theorem he_relu_layer_pair {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ)
    (hab : a^2 + b^2 = 1) (hc : ⟪u,v⟫ = a^2 - b^2) :
    let c := Real.sqrt (2 / (n : ℝ))
    (Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal))).map
      (fun W i => (max (∑ j, W i j * u j) 0, max (∑ j, W i j * v j) 0)) =
    Measure.pi (fun _ : Fin n =>
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map
      (fun x => (max (c * (a * x 0 + b * x 1)) 0, max (c * (a * x 0 - b * x 1)) 0))) := by
  dsimp only
  let c := Real.sqrt (2 / (n : ℝ))
  let p : (Fin n → ℝ) → ℝ × ℝ := fun w => ((∑ j, w j * u j), (∑ j, w j * v j))
  let q : (Fin 2 → ℝ) → ℝ × ℝ := fun x => (c * (a * x 0 + b * x 1), c * (a * x 0 - b * x 1))
  let r : ℝ × ℝ → ℝ × ℝ := fun t => (max t.1 0, max t.2 0)
  let M : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ => gaussianReal 0 (2 / (n : ℝ)).toNNReal)
  let N : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hvar : c^2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hrow : M.map p = N.map q := by
    have hh := scaled_gaussian_row_pair u v hu hv a b c hab hc
    rw [hvar] at hh
    exact hh
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hq : Measurable q := by dsimp [q]; fun_prop
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hpr : Measurable (r ∘ p) := hr.comp hp
  have : ∀ _ : Fin n, IsProbabilityMeasure (M.map (r ∘ p)) :=
    fun _ => Measure.isProbabilityMeasure_map hpr.aemeasurable
  change (Measure.pi (fun _ : Fin n => M)).map (fun W i => (r ∘ p) (W i)) =
    Measure.pi (fun _ : Fin n => N.map (r ∘ q))
  rw [Measure.pi_map_pi (fun _ => hpr.aemeasurable)]
  simp only [← Measure.map_map hr hp, hrow, Measure.map_map hr hq]

theorem gaussian_relu_second_moment (var : NNReal) :
    (∫ z, (max z 0)^2 ∂gaussianReal 0 var) = (var : ℝ) / 2 := by
  let M := gaussianReal 0 var
  have hsq : Integrable (fun z : ℝ => z^2) M :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hpos : Integrable (fun z : ℝ => (max z 0)^2) M := by
    apply hsq.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]
      simpa using (sq_nonneg z)
    · rw [max_eq_left hz]
  have hflip : MeasurePreserving (fun z : ℝ => -z) M M :=
    ⟨by fun_prop, by simpa [M] using (gaussianReal_map_neg (μ := 0) (v := var))⟩
  have hneg : Integrable (fun z : ℝ => (max (-z) 0)^2) M :=
    hflip.integrable_comp_of_integrable hpos
  have hrefl : (∫ z, (max (-z) 0)^2 ∂M) = ∫ z, (max z 0)^2 ∂M :=
    by
      have hm := integral_map (μ := M) hflip.measurable.aemeasurable
        (f := fun z : ℝ => (max z 0)^2) (by fun_prop)
      rw [hflip.map_eq] at hm
      exact hm.symm
  have hsum : (fun z : ℝ => z^2) = fun z => (max z 0)^2 + (max (-z) 0)^2 := by
    funext z
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left hz, max_eq_right (by linarith)]
      ring
  have htwo : (∫ z, z^2 ∂M) = (var : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := var)
    rw [variance_eq_integral (by fun_prop : Measurable (fun x : ℝ => x)).aemeasurable] at h
    simpa [M, integral_id_gaussianReal] using h
  rw [hsum, integral_add hpos hneg, hrefl] at htwo
  change (∫ z, (max z 0)^2 ∂M) = (var : ℝ) / 2
  linarith

theorem gaussian_dot_unit {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (c : ℝ) :
    MeasurePreserving (fun (w : Fin n → ℝ) => ∑ j, w j * u j)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 (c^2).toNNReal))
      (gaussianReal 0 (c^2).toNNReal) := by
  refine ⟨by fun_prop, ?_⟩
  have hc : ⟪u,u⟫ = 1^2 - 0^2 := by simp [hu]
  have hp := scaled_gaussian_row_pair u u hu hu 1 0 c (by norm_num) hc
  simp only [one_mul, zero_mul, add_zero, sub_zero] at hp
  have h := congrArg (fun (m : Measure (ℝ × ℝ)) => m.map Prod.fst) hp
  rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
  change _ = (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (fun x => c * x 0) at h
  have hh : (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (fun x => c * x 0) =
      gaussianReal 0 (c^2).toNNReal := by
    rw [show (fun x : Fin 2 → ℝ => c * x 0) = (c * ·) ∘ Function.eval 0 from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).map_eq]
    simp [gaussianReal_map_const_mul, Real.toNNReal_of_nonneg (sq_nonneg c)]
  exact h.trans hh

/-- Conditional squared length is preserved for a fixed unit vector under a fresh He layer. -/
theorem he_relu_preserves_unit_sq_length {n : ℕ} (hn : 0 < n)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (∫ W : Fin n → Fin n → ℝ, ∑ i, (max (∑ j, W i j * u j) 0)^2
      ∂(Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)))) = 1 := by
  let var := (2 / (n : ℝ)).toNNReal
  let M : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 var)
  let L : Measure (Fin n → Fin n → ℝ) := Measure.pi (fun _ => M)
  let f (i : Fin n) (W : Fin n → Fin n → ℝ) := ∑ j, W i j * u j
  let g (z : ℝ) := (max z 0)^2
  have hc : (Real.sqrt (2 / (n : ℝ)))^2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hrow := gaussian_dot_unit u hu (Real.sqrt (2 / (n : ℝ)))
  rw [hc] at hrow
  have hi (i : Fin n) : MeasurePreserving (f i) L (gaussianReal 0 var) :=
    hrow.comp (measurePreserving_eval (fun _ : Fin n => M) i)
  have hgi : Integrable g (gaussianReal 0 var) := by
    apply ((memLp_id_gaussianReal (μ := 0) (v := var) 2).integrable_sq).mono' (by dsimp [g]; fun_prop)
    filter_upwards with z
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _)]
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]
      simpa using (sq_nonneg z)
    · rw [max_eq_left hz]
  change (∫ W, ∑ i, g (f i W) ∂L) = 1
  rw [integral_finsetSum]
  · have hmean (i : Fin n) : (∫ W, g (f i W) ∂L) = (var : ℝ) / 2 := by
      rw [← integral_map (hi i).measurable.aemeasurable (by dsimp [g]; fun_prop), (hi i).map_eq]
      exact gaussian_relu_second_moment var
    simp_rw [hmean]
    simp [var, Real.toNNReal_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ))]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
  · intro i _
    exact (hi i).integrable_comp_of_integrable hgi

/-- For an arbitrary fixed state, including zero, a fresh He layer preserves
its squared length in expectation under the concrete product law. -/
theorem he_relu_preserves_sq_length {n : ℕ} (hn : 0 < n)
    (u : EuclideanSpace ℝ (Fin n)) :
    (∫ W : Fin n → Fin n → ℝ, ∑ i, (max (∑ j, W i j * u j) 0)^2
      ∂(Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)))) = ‖u‖^2 := by
  by_cases hz : u = 0
  · simp [hz]
  let c := ‖u‖
  have hc : 0 < c := norm_pos_iff.mpr hz
  let v := c⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le)]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have huv : c • v = u := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have H (W : Fin n → Fin n → ℝ) :
      (∑ i, (max (∑ j, W i j * u j) 0)^2) =
       c^2 * (∑ i, (max (∑ j, W i j * v j) 0)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have Hdot : (∑ j, W i j * u j) = c * (∑ j, W i j * v j) := by
      rw [← huv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [PiLp.smul_apply, mul_left_comm]
    rw [Hdot, ← mul_pow, mul_max_of_nonneg _ _ hc.le, mul_zero]
  simp_rw [H]
  rw [integral_const_mul, he_relu_preserves_unit_sq_length hn v hv, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_correlation_coefficients (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ρ := ⟪u,v⟫
    let a := Real.sqrt ((1 + ρ) / 2)
    let b := Real.sqrt ((1 - ρ) / 2)
    a^2 + b^2 = 1 ∧ ρ = a^2 - b^2 := by
  dsimp only
  have h : |⟪u,v⟫| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  obtain ⟨hl, hh⟩ := abs_le.mp h
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  constructor <;> ring

/-- Global sign symmetry reduces the ReLU cross moment to the opposite-sign
wedge moment. Integrability is stated explicitly for this generic lemma. -/
theorem relu_pair_gap_from_involution {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (flip : Ω → Ω) (hflip : MeasurePreserving flip M M)
    (U V : Ω → ℝ) (hu : ∀ x, U (flip x) = -U x) (hv : ∀ x, V (flip x) = -V x)
    (hpp : Integrable (fun x => max (U x) 0 * max (V x) 0) M)
    (hpn : Integrable (fun x => max (U x) 0 * max (-V x) 0) M) :
    2 * (∫ x, max (U x) 0 * max (V x) 0 ∂M) - (∫ x, U x * V x ∂M) =
    2 * (∫ x, max (U x) 0 * max (-V x) 0 ∂M) := by
  let A (x : Ω) := max (U x) 0 * max (V x) 0
  let B (x : Ω) := max (U x) 0 * max (-V x) 0
  let C (x : Ω) := max (-U x) 0 * max (V x) 0
  let D (x : Ω) := max (-U x) 0 * max (-V x) 0
  change 2 * (∫ x, A x ∂M) - (∫ x, U x * V x ∂M) = 2 * (∫ x, B x ∂M)
  have hC : B ∘ flip = C := by funext x; simp [B, C, hu, hv]
  have hD : A ∘ flip = D := by funext x; simp [A, D, hu, hv]
  have hc : Integrable C M := hC ▸ hflip.integrable_comp_of_integrable hpn
  have hd : Integrable D M := hD ▸ hflip.integrable_comp_of_integrable hpp
  have wrap (f : Ω → ℝ) (hf : Integrable f M) :
      (∫ x, (f ∘ flip) x ∂M) = ∫ x, f x ∂M := by
    have ha : AEStronglyMeasurable f (M.map flip) := hflip.map_eq.symm ▸ hf.aestronglyMeasurable
    have hm := integral_map hflip.measurable.aemeasurable ha
    rw [hflip.map_eq] at hm
    exact hm.symm
  have ec := wrap B hpn
  have ed := wrap A hpp
  rw [hC] at ec
  rw [hD] at ed
  have part (z : ℝ) : z = max z 0 - max (-z) 0 := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left hz, max_eq_right (by linarith)]
      ring
  have he : (fun x => U x * V x) = fun x => A x - B x - C x + D x := by
    funext x
    have h := congrArg₂ (· * ·) (part (U x)) (part (V x))
    dsimp [A, B, C, D]
    rw [h]
    ring
  change Integrable A M at hpp
  change Integrable B M at hpn
  have hab : Integrable (fun x => A x - B x) M := hpp.sub hpn
  have habc : Integrable (fun x => A x - B x - C x) M := hab.sub hc
  rw [he, integral_add habc hd, integral_sub hab hc,
    integral_sub hpp hpn, ec, ed]
  ring

/-- The cross moment uses only the two marginal second moments: mixed terms cancel. -/
theorem gaussian_pair_cross_moment (a b : ℝ) :
    (∫ x : Fin 2 → ℝ, (a * x 0 + b * x 1) * (a * x 0 - b * x 1)
      ∂(Measure.pi (fun _ : Fin 2 => gaussianReal 0 1))) = a^2 - b^2 := by
  let N : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hp (i : Fin 2) : MeasurePreserving (Function.eval i) N (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) i
  have hI : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hInt (i : Fin 2) : Integrable (fun x : Fin 2 → ℝ => (x i)^2) N :=
    (hp i).integrable_comp_of_integrable hI
  have hTwo : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop : Measurable (fun x : ℝ => x)).aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  have he (i : Fin 2) : (∫ x : Fin 2 → ℝ, (x i)^2 ∂N) = 1 := by
    have h := integral_map (hp i).measurable.aemeasurable
      (μ := N) (f := fun z : ℝ => z^2) (by fun_prop)
    rw [(hp i).map_eq] at h
    exact h.symm.trans hTwo
  have eqn : (fun x : Fin 2 → ℝ => (a * x 0 + b * x 1) * (a * x 0 - b * x 1)) =
      (fun x : Fin 2 → ℝ => a^2 * (x 0)^2 - b^2 * (x 1)^2) := by funext x; ring
  rw [eqn, integral_sub ((hInt 0).const_mul _) ((hInt 1).const_mul _)]
  simp [integral_const_mul, he]

theorem standard_pair_neg_preserving :
    let M := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    MeasurePreserving (fun x : Fin 2 → ℝ => fun i => -(x i)) M M := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℝ => -z)).aemeasurable)]
  simp [gaussianReal_map_neg]

#print axioms gaussian_pair_cross_moment
#print axioms standard_pair_neg_preserving

#print axioms unit_correlation_coefficients
#print axioms relu_pair_gap_from_involution

#print axioms he_relu_preserves_sq_length

#print axioms he_relu_preserves_unit_sq_length

#print axioms gaussian_relu_second_moment

#print axioms he_relu_layer_pair

#print axioms scaled_gaussian_row_pair

#print axioms gaussian_projection_pair_independent

#print axioms gaussian_projection_pair_eq

end AnchorSampling
