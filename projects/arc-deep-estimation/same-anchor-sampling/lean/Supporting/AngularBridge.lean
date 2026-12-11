import Supporting.GaussianBridge
import Supporting.RowLaw

namespace AnchorSampling
open MeasureTheory ProbabilityTheory

theorem memLp_max_zero {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} {f : Ω → ℝ}
    (h : MemLp f 2 M) (hf : Measurable f) : MemLp (fun x => max (f x) 0) 2 M := by
  refine h.of_le (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The angular gap for the actual paired-coordinate law, with its moment and
integrability assumptions discharged on the product Gaussian measure. -/
theorem gaussian_pair_angular_gap (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let M := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
    2 * ((((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4) * b^3) ≤
    2 * (∫ x : Fin 2 → ℝ, max (a*x 0+b*x 1) 0 * max (a*x 0-b*x 1) 0 ∂M)
      - (a^2 - b^2) := by
  let M : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let U (x : Fin 2 → ℝ) := a*x 0+b*x 1
  let V (x : Fin 2 → ℝ) := a*x 0-b*x 1
  let P := fun x => max (U x) 0 * max (V x) 0
  let Q := fun x => max (U x) 0 * max (-V x) 0
  have hx (i : Fin 2) : MemLp (Function.eval i) 2 M :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ => gaussianReal 0 1) i)
  have hu : MemLp U 2 M := (hx 0 |>.const_mul a).add (hx 1 |>.const_mul b)
  have hv : MemLp V 2 M := (hx 0 |>.const_mul a).sub (hx 1 |>.const_mul b)
  have hup := memLp_max_zero hu (by dsimp [U]; fun_prop)
  have hvp := memLp_max_zero hv (by dsimp [V]; fun_prop)
  have hvn := memLp_max_zero hv.neg (by dsimp [V]; fun_prop)
  have hP : Integrable P M := hup.integrable_mul hvp
  have hQ : Integrable Q M := hup.integrable_mul hvn
  have s := relu_pair_gap_from_involution M _ standard_pair_neg_preserving U V
    (by intro x; dsimp [U]; ring) (by intro x; dsimp [V]; ring) hP hQ
  change 2 * (∫ x, P x ∂M) - (∫ x, U x * V x ∂M) = 2 * (∫ x, Q x ∂M) at s
  have hc : (∫ x, U x * V x ∂M) = a^2 - b^2 := gaussian_pair_cross_moment a b
  rw [hc] at s
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have he : MeasurePreserving e M ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    measurePreserving_piFinTwo (fun _ => gaussianReal 0 1)
  let q' := fun p : ℝ × ℝ => max (a*p.1+b*p.2) 0 * max (-a*p.1+b*p.2) 0
  have hcomp : q' ∘ e = Q := by
    funext x
    change max (a*x 0+b*x 1) 0 * max (-a*x 0+b*x 1) 0 =
      max (a*x 0+b*x 1) 0 * max (-(a*x 0-b*x 1)) 0
    congr 2
    ring
  have hq' : Integrable q' ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (he.integrable_comp (by dsimp [q']; fun_prop)).mp (hcomp.symm ▸ hQ)
  have hh := normal_rectangle_gap a b ha ha' hb hb' hq'
  change _ ≤ ∫ p, q' p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) at hh
  rw [← he.integral_comp' q', show (fun x => q' (e x)) = Q from hcomp] at hh
  change _ ≤ 2 * (∫ x, P x ∂M) - (a^2 - b^2)
  rw [s]
  linarith

open scoped RealInnerProductSpace

/-- Concrete fresh He layer: expected output inner product gains at least
the cubic angle term from the paper, for two fixed unit states. -/
theorem he_fresh_inner_gain {n : ℕ} (hn : 0 < n) (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let ρ := ⟪u,v⟫
    let b := Real.sqrt ((1 - ρ) / 2)
    2 * ((((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2))^2 / 4) * b^3) ≤
      (∫ W : Fin n → Fin n → ℝ, ∑ i, max (∑ j, W i j * u j) 0 *
        max (∑ j, W i j * v j) 0 ∂(Measure.pi (fun _ : Fin n =>
          Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal)))) - ρ := by
  let ρ := ⟪u,v⟫
  let a := Real.sqrt ((1 + ρ) / 2)
  let b := Real.sqrt ((1 - ρ) / 2)
  let c := Real.sqrt (2 / (n : ℝ))
  let N : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  let U (x : Fin 2 → ℝ) := a*x 0+b*x 1
  let V (x : Fin 2 → ℝ) := a*x 0-b*x 1
  let p (x : Fin 2 → ℝ) := (max (c * U x) 0, max (c * V x) 0)
  let q (x : Fin 2 → ℝ) := max (U x) 0 * max (V x) 0
  let Q : Measure (ℝ × ℝ) := N.map p
  let M : Measure (Fin n → Fin n → ℝ) := Measure.pi (fun _ : Fin n =>
    Measure.pi (fun _ : Fin n => gaussianReal 0 (2 / (n : ℝ)).toNNReal))
  let Wpair (W : Fin n → Fin n → ℝ) := fun i =>
    (max (∑ j, W i j * u j) 0, max (∑ j, W i j * v j) 0)
  let g (x : ℝ × ℝ) := x.1 * x.2
  have hcor := unit_correlation_coefficients u v hu hv
  change a^2 + b^2 = 1 ∧ ρ = a^2 - b^2 at hcor
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hlaw : M.map Wpair = Measure.pi (fun _ : Fin n => Q) :=
    he_relu_layer_pair u v hu hv a b hcor.1 hcor.2
  have hp : Measurable p := by dsimp [p, U, V]; fun_prop
  have hW : Measurable Wpair := by dsimp [Wpair]; fun_prop
  have hEq (x : Fin 2 → ℝ) : g (p x) = c^2 * q x := by
    dsimp [g, p, q]
    have hmax (z : ℝ) : max (c*z) 0 = c * max z 0 := by
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
    rw [hmax, hmax]
    ring
  have hx (i : Fin 2) : MemLp (Function.eval i) 2 N :=
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ => gaussianReal 0 1) i)
  have hU : MemLp U 2 N := (hx 0 |>.const_mul a).add (hx 1 |>.const_mul b)
  have hV : MemLp V 2 N := (hx 0 |>.const_mul a).sub (hx 1 |>.const_mul b)
  have hq : Integrable q N := (memLp_max_zero hU (by dsimp [U]; fun_prop)).integrable_mul
    (memLp_max_zero hV (by dsimp [V]; fun_prop))
  have hpQ : MeasurePreserving p N Q := ⟨hp, rfl⟩
  have hg : Integrable g Q := by
    apply (hpQ.integrable_comp (by dsimp [g]; fun_prop)).mp
    have hgq : g ∘ p = fun x => c^2 * q x := funext hEq
    rw [hgq]
    exact hq.const_mul _
  have hmean : (∫ x, g x ∂Q) = c^2 * (∫ x, q x ∂N) := by
    rw [integral_map (μ := N) hp.aemeasurable (f := g) (by dsimp [g]; fun_prop)]
    simp_rw [hEq, integral_const_mul]
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hp.aemeasurable
  let L := Measure.pi (fun _ : Fin n => Q)
  have hm (i : Fin n) : MeasurePreserving (Function.eval i) L Q :=
    measurePreserving_eval (fun _ => Q) i
  have es (i : Fin n) : (∫ Y : Fin n → ℝ × ℝ, g (Y i) ∂L) = ∫ x, g x ∂Q := by
    have h := integral_map (hm i).measurable.aemeasurable
      (μ := L) (f := g) (by dsimp [g]; fun_prop)
    rw [(hm i).map_eq] at h
    exact h.symm
  have he : (∫ W, ∑ i, g (Wpair W i) ∂M) = 2 * (∫ x, q x ∂N) := by
    have hey := integral_map (μ := M) hW.aemeasurable (f := fun Y => ∑ i, g (Y i))
      (by dsimp [g]; fun_prop)
    rw [hlaw] at hey
    rw [← hey, integral_finsetSum]
    · change (∑ i : Fin n, ∫ Y : Fin n → ℝ × ℝ, g (Y i) ∂L) = _
      rw [show (∑ i : Fin n, ∫ Y : Fin n → ℝ × ℝ, g (Y i) ∂L) =
        ∑ _i : Fin n, c^2 * (∫ x, q x ∂N) from
        Finset.sum_congr rfl fun i _ => (es i).trans hmean]
      have hc2 : c^2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [hc2]
      simp
      field_simp
    · intro i _
      exact (hm i).integrable_comp_of_integrable hg
  change _ ≤ (∫ W, ∑ i, g (Wpair W i) ∂M) - ρ
  rw [he, hcor.2]
  exact gaussian_pair_angular_gap a b ha ha1 hb hb1

#print axioms he_fresh_inner_gain

#print axioms gaussian_pair_angular_gap
end AnchorSampling
