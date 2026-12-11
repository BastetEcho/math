import Supporting.ActualPools
import Supporting.DyadicRisk

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

abbrev PoolIndex (K : ℕ) := Bool ⊕ Fin K

def dyadicCount (M K : ℕ) : PoolIndex K → ℕ
  | Sum.inl false => dyadicBase M K
  | Sum.inl true => dyadicTerminal M K
  | Sum.inr j => dyadicPool M K j

theorem dyadicCount_pos (M K : ℕ) (hM : 0 < M) (i : PoolIndex K) :
    0 < dyadicCount M K i := by
  cases i with
  | inl i => cases i <;> simp only [dyadicCount,dyadicBase,dyadicTerminal] <;> positivity
  | inr i => simp only [dyadicCount,dyadicPool]; positivity

def telescopeTerms {Ω : Type*} (K : ℕ) (f : Ω → ℝ) (g : ℕ → Ω → ℝ) :
    PoolIndex K → Ω → ℝ
  | Sum.inl false => g 0
  | Sum.inl true => fun x => f x - g K x
  | Sum.inr j => fun x => g (j+1) x - g j x

theorem telescopeTerms_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : ℕ) (f : Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (i : PoolIndex K) :
    MemLp (telescopeTerms K f g i) 2 μ := by
  cases i with
  | inl i =>
    cases i
    · exact hg 0
    · exact hf.sub (hg K)
  | inr i => exact (hg (i+1)).sub (hg i)

def dyadicEstimator {Ω : Type*} (M K : ℕ) (f : Ω → ℝ) (g : ℕ → Ω → ℝ)
    (x : (i : PoolIndex K) → Fin (dyadicCount M K i) → Ω) : ℝ :=
  sumPoolMeans (telescopeTerms K f g) x

theorem dyadic_conditional_statistics {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M K : ℕ) (hM : 0 < M) (f : Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    let P := poolLaw μ (dyadicCount M K)
    (∫ x, dyadicEstimator M K f g x ∂P) = ∫ y, f y ∂μ ∧
    (∫ x, (dyadicEstimator M K f g x - ∫ y, f y ∂μ)^2 ∂P) =
      variance (g 0) μ / (dyadicBase M K : ℝ) +
      (∑ j ∈ Finset.range K, variance (fun x => g (j+1) x - g j x) μ /
        (dyadicPool M K j : ℝ)) +
      variance (fun x => f x - g K x) μ / (dyadicTerminal M K : ℝ) := by
  let m := dyadicCount M K
  let P := poolLaw μ m
  let t := telescopeTerms K f g
  have hi := telescopeTerms_memLp μ K f g hf hg
  obtain ⟨he,hv⟩ := independent_pool_statistics μ m (dyadicCount_pos M K hM) t hi
  have hes : (∫ x, dyadicEstimator M K f g x ∂P) = ∫ y, f y ∂μ := by
    change (∫ x, sumPoolMeans t x ∂P) = _
    rw [he, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [t,telescopeTerms]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ x, g (j+1) x - g j x ∂μ)]
    have h := mean_telescope g (hf.integrable (by norm_num)) (fun i => (hg i).integrable (by norm_num)) K
    linarith only [h]
  dsimp only
  refine ⟨hes,?_⟩
  haveI : IsProbabilityMeasure P := by unfold P poolLaw; infer_instance
  have him : MemLp (dyadicEstimator M K f g) 2 P := by
    unfold dyadicEstimator sumPoolMeans
    apply memLp_finsetSum
    intro i _
    have h := sampleMean_memLp (m := m i) μ (t i) (hi i)
    exact h.comp_measurePreserving (measurePreserving_eval _ i)
  have e := variance_eq_integral him.aemeasurable
  rw [hes] at e
  rw [← e]
  change variance (sumPoolMeans t) P = _
  rw [hv,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [t, m, telescopeTerms, dyadicCount]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => variance (fun x => g (j+1) x - g j x) μ / (dyadicPool M K j : ℝ))]
  ring

#print axioms dyadic_conditional_statistics
end
end AnchorSampling
