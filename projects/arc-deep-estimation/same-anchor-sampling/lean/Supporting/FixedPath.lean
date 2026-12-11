import Supporting.PathLaw

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def readoutEnergy {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, (w i)^2

theorem readout_sq_le {n : ℕ} (w : Fin n → ℝ) (u : Vec n) :
    (readout w u)^2 ≤ readoutEnergy w * ‖u‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w fun j => u j

def layerEnergy {n : ℕ} (W : Weights n) : ℝ := ∑ i, readoutEnergy (W i)

theorem fresh_sq_le {n : ℕ} (W : Weights n) (u : Vec n) :
    ‖fresh W u‖^2 ≤ layerEnergy W * ‖u‖^2 := by
  rw [fresh_sq, layerEnergy, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (readout_sq_le (W i) u)
  change max (readout (W i) u) 0 ^ 2 ≤ (readout (W i) u)^2
  rcases le_total (readout (W i) u) 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  · rw [max_eq_left h]

def pathEnergy {n : ℕ} : (d : ℕ) → Paths n d → ℝ
  | 0, _ => 1
  | d+1, w => layerEnergy w.2 * pathEnergy d w.1

theorem readoutEnergy_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ readoutEnergy w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem layerEnergy_nonneg {n : ℕ} (W : Weights n) : 0 ≤ layerEnergy W :=
  Finset.sum_nonneg fun i _ => readoutEnergy_nonneg (W i)

theorem runPath_sq_le {n : ℕ} (d : ℕ) (w : Paths n d) (u : Vec n) :
    ‖runPath u d w‖^2 ≤ pathEnergy d w * ‖u‖^2 := by
  induction d with
  | zero => change ‖u‖^2 ≤ 1 * ‖u‖^2; simp
  | succ d ih =>
    change ‖fresh w.2 (runPath u d w.1)‖^2 ≤ (layerEnergy w.2 * pathEnergy d w.1) * ‖u‖^2
    rw [mul_assoc]
    exact (fresh_sq_le _ _).trans (mul_le_mul_of_nonneg_left (ih w.1) (layerEnergy_nonneg _))

def pathOutput {n : ℕ} {d : ℕ} (p : Paths n d) (w : Fin n → ℝ) (x : Vec n) : ℝ :=
  readout w (runPath x d p)

theorem pathOutput_memLp {n d : ℕ} (p : Paths n d) (w : Fin n → ℝ)
    (μ : Measure (Vec n)) (hi : Integrable (fun x : Vec n => ‖x‖^2) μ) :
    MemLp (pathOutput p w) 2 μ := by
  have hm : Measurable (fun x : Vec n => runPath x d p) :=
    (runPath_measurable d).comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (pathOutput p w) := by
    unfold pathOutput readout
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable).comp hm)
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  apply (hi.const_mul (readoutEnergy w * pathEnergy d p)).mono' (hf.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_assoc]
  exact (readout_sq_le _ _).trans
    (mul_le_mul_of_nonneg_left (runPath_sq_le d p x) (readoutEnergy_nonneg w))

/-- Ratio proxy at a split, in coordinates of that split. -/
def stateProxy {n j : ℕ} (w : Paths n j) (v : Fin n → ℝ) (z : StatePair n) : ℝ :=
  (‖z.1‖ / ‖z.2‖) * readout v (runPath z.2 j w)

theorem readout_smul {n : ℕ} (v : Fin n → ℝ) (u : Vec n) (c : ℝ) :
    readout v (c • u) = c * readout v u := by
  unfold readout
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [PiLp.smul_apply, mul_left_comm]

theorem stateProxy_matched {n j : ℕ} (w : Paths n j) (v : Fin n → ℝ) (z : StatePair n) :
    stateProxy w v z = readout v (runPath (matchPair z).2 j w) := by
  by_cases h : z.2 = 0
  · simp [stateProxy, matchPair, h, runPath_zero, readout]
  · simp only [matchPair, h, if_false, stateProxy]
    rw [runPath_smul _ _ _ _ (by positivity), readout_smul]

#print axioms pathOutput_memLp
#print axioms stateProxy_matched
end
end AnchorSampling
