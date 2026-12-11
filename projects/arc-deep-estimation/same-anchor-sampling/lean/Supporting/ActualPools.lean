import Supporting.Sampling
import Supporting.RadialSums

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def sampleMean {Ω : Type*} {m : ℕ} (f : Ω → ℝ) (x : Fin m → Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, f (x i)

theorem sampleMean_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    MemLp (sampleMean (m := m) f) 2 (Measure.pi (fun _ : Fin m => μ)) := by
  unfold sampleMean
  exact (memLp_finsetSum _ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _

theorem sampleMean_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x : Fin m → Ω, sampleMean f x ∂(Measure.pi fun _ : Fin m => μ)) = ∫ x, f x ∂μ := by
  unfold sampleMean
  rw [integral_const_mul, product_block_sum_mean μ Finset.univ f hf]
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp
  field_simp

theorem sampleMean_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    variance (sampleMean (m := m) f) (Measure.pi (fun _ : Fin m => μ)) = variance f μ / (m : ℝ) := by
  let P := Measure.pi (fun _ : Fin m => μ)
  let X (i : Fin m) (x : Fin m → Ω) := f (x i)
  have hl (i : Fin m) : MeasurePreserving (Function.eval i) P μ := measurePreserving_eval _ i
  have hi : iIndepFun X P := iIndepFun_pi (X := fun _ : Fin m => f) (fun _ => hf.aemeasurable)
  have hv (i : Fin m) : variance (X i) P = variance f μ :=
    (hl i).variance_fun_comp hf.aemeasurable
  exact average_variance (μ := P) hm X
    (fun i => hf.comp_measurePreserving (hl i)) (fun i j hij => hi.indepFun hij)
    (variance f μ) hv

def poolLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (m : ι → ℕ) : Measure ((i : ι) → Fin (m i) → Ω) :=
  Measure.pi (fun i => Measure.pi (fun _ : Fin (m i) => μ))

def sumPoolMeans {Ω ι : Type*} [Fintype ι] {m : ι → ℕ} (f : ι → Ω → ℝ)
    (x : (i : ι) → Fin (m i) → Ω) : ℝ := ∑ i, sampleMean (f i) (x i)

theorem independent_pool_statistics {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
    let P := poolLaw μ m
    (∫ x, sumPoolMeans f x ∂P) = ∑ i, ∫ t, f i t ∂μ ∧
    variance (sumPoolMeans (m := m) f) P = ∑ i, variance (f i) μ / (m i : ℝ) := by
  let π (i : ι) : Measure (Fin (m i) → Ω) := Measure.pi fun _ => μ
  let P := poolLaw μ m
  haveI : IsProbabilityMeasure P := by unfold P poolLaw; infer_instance
  let g (i : ι) (x : Fin (m i) → Ω) := sampleMean (f i) x
  let X (i : ι) (x : (i : ι) → Fin (m i) → Ω) := g i (x i)
  have hp (i : ι) : MeasurePreserving (Function.eval i) P (π i) :=
    measurePreserving_eval π i
  have hg (i : ι) : MemLp (g i) 2 (π i) := sampleMean_memLp μ (f i) (hf i)
  have hx (i : ι) : MemLp (X i) 2 P := (hg i).comp_measurePreserving (hp i)
  have hind : iIndepFun X P := iIndepFun_pi (X := g) (fun i => (hg i).aemeasurable)
  have hmean (i : ι) : (∫ x, X i x ∂P) = ∫ t, f i t ∂μ := by
    change (∫ x, g i (x i) ∂P) = _
    have hei : AEStronglyMeasurable (g i) (P.map (Function.eval i)) := (hp i).map_eq.symm ▸ (hg i).aestronglyMeasurable
    rw [← integral_map (hp i).measurable.aemeasurable hei, (hp i).map_eq]
    exact sampleMean_expectation μ (hm i) (f i) ((hf i).integrable (by norm_num))
  have hv (i : ι) : variance (X i) P = variance (f i) μ / (m i : ℝ) :=
    ((hp i).variance_fun_comp (hg i).aemeasurable).trans
      (sampleMean_variance μ (hm i) (f i) (hf i))
  dsimp only
  constructor
  · change (∫ x, ∑ i, X i x ∂P) = _
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable (by norm_num))]
    exact Finset.sum_congr rfl fun i _ => hmean i
  · change variance (fun x => ∑ i, X i x) P = _
    rw [level_variance X hx (fun i j h => hind.indepFun h)]
    exact Finset.sum_congr rfl fun i _ => hv i

#print axioms independent_pool_statistics
end
end AnchorSampling
