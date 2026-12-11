import Supporting.RowLaw
import Supporting.GaussianMoments

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

abbrev StdRow (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def rowDot {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) : ℝ :=
  ∑ j, w j * u j

theorem std_row_dot {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    MeasurePreserving (rowDot u) (StdRow n) (gaussianReal 0 1) := by
  change MeasurePreserving (fun w => ∑ j, w j * u j)
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) (gaussianReal 0 1)
  simpa using gaussian_dot_unit u hu 1

theorem std_row_diff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    MeasurePreserving (fun w => rowDot u w - rowDot v w) (StdRow n)
      (gaussianReal 0 (2*(1-⟪u,v⟫)).toNNReal) := by
  let ρ := ⟪u,v⟫
  let a := Real.sqrt ((1 + ρ) / 2)
  let b := Real.sqrt ((1 - ρ) / 2)
  have hc : a^2+b^2=1 ∧ ρ=a^2-b^2 := unit_correlation_coefficients u v hu hv
  have hρ : ρ ≤ 1 := by simpa [ρ, hu, hv] using real_inner_le_norm u v
  have hbp : b^2 = (1-ρ)/2 := Real.sq_sqrt (by linarith)
  have hp := scaled_gaussian_row_pair u v hu hv a b 1 hc.1 hc.2
  simp only [one_pow, Real.toNNReal_one, one_mul] at hp
  let sub : ℝ × ℝ → ℝ := fun z => z.1-z.2
  have hsub : Measurable sub := by unfold sub; fun_prop
  have h := congrArg (fun M : Measure (ℝ × ℝ) => M.map sub) hp
  rw [Measure.map_map hsub (by fun_prop), Measure.map_map hsub (by fun_prop)] at h
  have hcalc :
      sub ∘ (fun x : Fin 2 → ℝ => (a*x 0+b*x 1, a*x 0-b*x 1)) =
      ((2*b)*·) ∘ Function.eval 1 := by
    funext x
    simp only [Function.comp_apply, Function.eval, sub]
    ring
  rw [hcalc] at h
  have hvv : (2*b)^2 = 2*(1-ρ) := by nlinarith only [hbp]
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hf : Measurable (fun x : ℝ => 2*b*x) := by fun_prop
  have he : MeasurePreserving (Function.eval (1 : Fin 2)) ν (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 1
  have hx : ν.map (((2*b)*·) ∘ Function.eval 1) = gaussianReal 0 (2*(1-ρ)).toNNReal := by
    rw [← Measure.map_map hf he.measurable, he.map_eq, gaussianReal_map_const_mul]
    simp [hvv]
    congr 1
    apply NNReal.eq
    simp [Real.coe_toNNReal', max_eq_left (by linarith : 0 ≤ 2*(1-ρ))]
  refine ⟨by unfold rowDot; fun_prop, ?_⟩
  change _ = gaussianReal 0 (2*(1-ρ)).toNNReal
  exact h.trans hx

theorem std_row_diff_fourth {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ w, (rowDot u w-rowDot v w)^4 ∂StdRow n) = 12*(1-⟪u,v⟫)^2 := by
  have hp := std_row_diff u v hu hv
  have hρ : ⟪u,v⟫ ≤ 1 := by simpa [hu,hv] using real_inner_le_norm u v
  rw [← integral_map hp.measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^4) ((StdRow n).map _)),
    hp.map_eq, gaussian_centered_moment_4, Real.coe_toNNReal', max_eq_left (by linarith : 0 ≤ 2 * (1-⟪u,v⟫))]
  ring

theorem std_row_diff_second {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ w, (rowDot u w-rowDot v w)^2 ∂StdRow n) = 2*(1-⟪u,v⟫) := by
  have hp := std_row_diff u v hu hv
  have hρ : ⟪u,v⟫ ≤ 1 := by simpa [hu,hv] using real_inner_le_norm u v
  rw [← integral_map hp.measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) ((StdRow n).map _)),
    hp.map_eq, gaussian_centered_moment_2, Real.coe_toNNReal', max_eq_left (by linarith : 0 ≤ 2 * (1-⟪u,v⟫))]

#print axioms std_row_diff
#print axioms std_row_diff_fourth
#print axioms std_row_diff_second

end
end AnchorSampling
