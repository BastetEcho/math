import Supporting.RadialApply

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

theorem balanced_fin_blocks (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧ A ∪ B = Finset.univ ∧
      blockMass A + blockMass B = 1 ∧ 1/3 ≤ blockMass A ∧ 1/3 ≤ blockMass B := by
  classical
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := n/2) (by simp; omega)
  let B := Aᶜ
  have hB : B.card = n-A.card := by simp [B, Finset.card_compl]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hAB : (A.card:ℝ)+(B.card:ℝ)=n := by exact_mod_cast (show A.card+B.card=n by omega)
  have hA3 : (n:ℝ) ≤ 3*(A.card:ℝ) := by exact_mod_cast (show n≤3*A.card by omega)
  have hB3 : (n:ℝ) ≤ 3*(B.card:ℝ) := by exact_mod_cast (show n≤3*B.card by omega)
  refine ⟨A,B,by rw [Finset.disjoint_left]; simp [B],by simp [B], ?_, ?_, ?_⟩
  · unfold blockMass
    rw [← add_div, hAB, div_self hnR.ne']
  · unfold blockMass
    apply (le_div_iff₀ hnR).2
    linarith
  · unfold blockMass
    apply (le_div_iff₀ hnR).2
    linarith

theorem block_q_union {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (u : Vec n) (w : Weights n) :
    blockQ A u w+blockQ B u w = blockQ Finset.univ u w := by
  unfold blockQ
  rw [← mul_add, ← Finset.sum_union hAB, hU]

theorem ratio_integrable {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖=1) :
    Integrable (fun w => (blockQ A u w-blockQ A v w)^2/(stdLength u w+stdLength v w)^2)
      (StdMatrix n) := by
  have mm (z : Vec n) : Measurable (stdLength z) := (block_q_measurable _ _).sqrt
  have hM := (((block_q_measurable A u).sub (block_q_measurable A v)).pow_const 2).div
    (((mm u).add (mm v)).pow_const 2)
  apply (block_h_integrable A u v hu hv).mono' hM.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact local_block_domination A u v w

theorem standardized_radial_bound {n : ℕ} (hn : 2 ≤ n) (u v : Vec n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (∫ w, (stdLength u w-stdLength v w)^2 ∂StdMatrix n) ≤ 1360*(1-⟪u,v⟫)/(n:ℝ) := by
  classical
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hδ : 0 ≤ 1-⟪u,v⟫ := sub_nonneg.mpr (by simpa [hu,hv] using real_inner_le_norm u v)
  obtain ⟨A,B,hAB,hU,haB,ha,hb⟩ := balanced_fin_blocks n hn
  let r (w : Weights n) := stdLength u w
  let s (w : Weights n) := stdLength v w
  let d (w : Weights n) := blockQ A u w-blockQ A v w
  let e (w : Weights n) := blockQ B u w-blockQ B v w
  let x (w : Weights n) := d w^2/(r w+s w)^2
  let y (w : Weights n) := e w^2/(r w+s w)^2
  have ix : Integrable x (StdMatrix n) := ratio_integrable A u v hu hv
  have iy : Integrable y (StdMatrix n) := ratio_integrable B u v hu hv
  have hbound (w : Weights n) : (r w-s w)^2 ≤ 2*(x w+y w) := by
    have hR : (r w)^2=blockQ Finset.univ u w := Real.sq_sqrt (block_q_nonneg _ _ _)
    have hS : (s w)^2=blockQ Finset.univ v w := Real.sq_sqrt (block_q_nonneg _ _ _)
    apply radial_pair_div_sq (r w) (s w) (d w) (e w) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hR, hS, ← block_q_union A B hAB hU u w, ← block_q_union A B hAB hU v w]
    unfold d e
    ring
  have hm (z : Vec n) : Measurable (stdLength z) := (block_q_measurable _ _).sqrt
  have ir : Integrable (fun w => (r w-s w)^2) (StdMatrix n) := by
    apply ((ix.add iy).const_mul 2).mono' (((hm u).sub (hm v)).pow_const 2).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound w
  have ht := integral_mono ir ((ix.add iy).const_mul 2) hbound
  rw [integral_const_mul] at ht
  simp only [Pi.add_apply] at ht
  rw [integral_add ix iy] at ht
  apply ht.trans
  exact radial_block_bound_constant (blockMass A) (blockMass B) n (1-⟪u,v⟫) _ _
    hnR hδ haB ha hb (standardized_block_ratio_bound hn' A B hAB (by linarith) u v hu hv)
    (standardized_block_ratio_bound hn' B A hAB.symm (by linarith) u v hu hv)

#print axioms standardized_radial_bound

end
end AnchorSampling
