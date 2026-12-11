import Supporting.RadialSums
import Supporting.RadialNorm

namespace AnchorSampling

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators

noncomputable section

abbrev StdMatrix (n : ℕ) : Measure (Weights n) :=
  Measure.pi (fun _ : Fin n => StdRow n)

def blockQ {n : ℕ} (A : Finset (Fin n)) (u : Vec n) (w : Weights n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ A, reluEnergy (rowDot u (w i))

def blockH {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (w : Weights n) : ℝ :=
  (2/(n : ℝ)) * ∑ i ∈ A, (rowDot u (w i)-rowDot v (w i))^2

def blockMass {n : ℕ} (A : Finset (Fin n)) : ℝ := (A.card : ℝ)/(n : ℝ)

theorem row_diff_square_integrable {n : ℕ} (u v : Vec n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    Integrable (fun w => (rowDot u w-rowDot v w)^2) (StdRow n) := by
  have hp := std_row_diff u v hu hv
  exact hp.integrable_comp_of_integrable (memLp_id_gaussianReal 2).integrable_sq

theorem block_h_mean {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (∫ w, blockH A u v w ∂StdMatrix n) = 4*blockMass A*(1-⟪u,v⟫) := by
  unfold blockH blockMass
  rw [integral_const_mul, product_block_sum_mean _ A _ (row_diff_square_integrable u v hu hv),
    std_row_diff_second u v hu hv]
  ring

theorem block_h_integrable {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    Integrable (blockH A u v) (StdMatrix n) := by
  have hi := row_diff_square_integrable u v hu hv
  unfold blockH
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  exact (measurePreserving_eval (fun _ : Fin n => StdRow n) i).integrable_comp_of_integrable hi

theorem block_q_centered_sq {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (u : Vec n) (hu : ‖u‖=1) :
    (∫ w, (blockQ A u w-blockMass A)^2 ∂StdMatrix n) = 5*blockMass A/(n : ℝ) := by
  let g (w : Fin n → ℝ) : ℝ := reluEnergy (rowDot u w) - 1
  have hm : (∫ w, g w ∂StdRow n) = 0 := by
    dsimp [g]
    rw [integral_sub ((row_energy_memLp u hu).integrable (by norm_num)) (integrable_const _),
      row_energy_mean u hu]
    simp
  have hg : MemLp g 2 (StdRow n) := (row_energy_memLp u hu).sub (memLp_const 1)
  have he (w : Weights n) : blockQ A u w-blockMass A =
      (n : ℝ)⁻¹ * ∑ i ∈ A, g (w i) := by
    unfold blockQ blockMass g
    rw [Finset.sum_sub_distrib]
    simp
    ring
  simp_rw [he]
  rw [product_block_centered_second _ A g hg hm, row_energy_centered_sq u hu]
  unfold blockMass
  ring

theorem block_d_sq_le {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (∫ w, (blockQ A u w-blockQ A v w)^2 ∂StdMatrix n) ≤ 96*blockMass A*(1-⟪u,v⟫)/(n : ℝ) := by
  let g (w : Fin n → ℝ) : ℝ := reluEnergy (rowDot u w)-reluEnergy (rowDot v w)
  have iu := row_energy_memLp u hu
  have iv := row_energy_memLp v hv
  have hm : (∫ w, g w ∂StdRow n) = 0 := by
    dsimp [g]
    rw [integral_sub (iu.integrable (by norm_num)) (iv.integrable (by norm_num)),
      row_energy_mean u hu, row_energy_mean v hv]
    norm_num
  have he (w : Weights n) : blockQ A u w - blockQ A v w =
      (n : ℝ)⁻¹ * ∑ i ∈ A, g (w i) := by
    unfold blockQ g
    rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [he]
  rw [product_block_centered_second _ A g (iu.sub iv) hm]
  apply (mul_le_mul_of_nonneg_left (row_energy_diff_sq u v hu hv)
    (mul_nonneg (sq_nonneg _) (by positivity : 0 ≤ (A.card : ℝ)))).trans_eq
  unfold blockMass
  ring

def stdLength {n : ℕ} (u : Vec n) (w : Weights n) : ℝ :=
  Real.sqrt (blockQ Finset.univ u w)

theorem block_q_measurable {n : ℕ} (A : Finset (Fin n)) (u : Vec n) :
    Measurable (blockQ A u) := by unfold blockQ reluEnergy rowDot; fun_prop

theorem block_q_nonneg {n : ℕ} (A : Finset (Fin n)) (u : Vec n) (w : Weights n) :
    0 ≤ blockQ A u w := by
  unfold blockQ
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  unfold reluEnergy
  positivity

theorem block_q_le_univ {n : ℕ} (A : Finset (Fin n)) (u : Vec n) (w : Weights n) :
    blockQ A u w ≤ blockQ Finset.univ u w := by
  unfold blockQ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro i _ _
  unfold reluEnergy
  positivity

theorem block_q_memLp {n : ℕ} (A : Finset (Fin n)) (u : Vec n) (hu : ‖u‖=1) :
    MemLp (blockQ A u) 2 (StdMatrix n) := by
  unfold blockQ
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro i _
  exact (row_energy_memLp u hu).comp_measurePreserving (measurePreserving_eval _ i)

theorem block_h_nonneg {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (w : Weights n) :
    0 ≤ blockH A u v w := by
  unfold blockH
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem local_block_domination {n : ℕ} (A : Finset (Fin n)) (u v : Vec n) (w : Weights n) :
    (blockQ A u w-blockQ A v w)^2/(stdLength u w+stdLength v w)^2 ≤ blockH A u v w := by
  have ha := block_q_nonneg A u w
  have hb := block_q_nonneg A v w
  have hle : Real.sqrt (blockQ A u w)+Real.sqrt (blockQ A v w) ≤
      stdLength u w+stdLength v w :=
    add_le_add (Real.sqrt_le_sqrt (block_q_le_univ A u w))
      (Real.sqrt_le_sqrt (block_q_le_univ A v w))
  have hfrac := radial_local_div_sq _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hle
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hfrac
  apply hfrac.trans
  have hq (x : Vec n) :
      blockQ A x w = (2/(n:ℝ))*∑ i ∈ A, (max (rowDot x (w i)) 0)^2 := by
    unfold blockQ reluEnergy
    rw [← Finset.mul_sum]
    ring
  rw [hq u, hq v]
  exact scaled_relu_reverse_triangle A (fun i => rowDot u (w i))
    (fun i => rowDot v (w i)) (2/(n:ℝ)) (by positivity)

theorem block_h_q_indep {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B) (u v : Vec n) :
    IndepFun (blockH A u v) (fun w => (blockQ B u w - blockMass B)^2) (StdMatrix n) := by
  let f (w : A → (Fin n → ℝ)) := (2/(n:ℝ))*∑ i : A, (rowDot u (w i)-rowDot v (w i))^2
  let g (w : B → (Fin n → ℝ)) :=
    ((n:ℝ)⁻¹*∑ i : B, reluEnergy (rowDot u (w i))-blockMass B)^2
  have hf : Measurable f := by unfold f rowDot; fun_prop
  have hg : Measurable g := by unfold g rowDot reluEnergy; fun_prop
  have h := radial_pi_block_indep (StdRow n) A B hAB f g hf hg
  have hF : (fun w : Weights n => f (fun i : A => w i)) = blockH A u v := by
    funext w
    unfold f blockH
    exact congrArg (fun z : ℝ => (2/(n:ℝ))*z)
      (Finset.sum_coe_sort A (fun i : Fin n => (rowDot u (w i)-rowDot v (w i))^2))
  have hG : (fun w : Weights n => g (fun i : B => w i)) =
      (fun w => (blockQ B u w-blockMass B)^2) := by
    funext w
    unfold g blockQ
    exact congrArg (fun z : ℝ => ((n:ℝ)⁻¹*z-blockMass B)^2)
      (Finset.sum_coe_sort B (fun i : Fin n => reluEnergy (rowDot u (w i))))
  simpa only [hF,hG] using h

theorem standardized_block_ratio_bound {n : ℕ} (hn : 0 < n)
    (A B : Finset (Fin n)) (hAB : Disjoint A B) (hm : 0 < blockMass B)
    (u v : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∫ w, (blockQ A u w-blockQ A v w)^2/(stdLength u w+stdLength v w)^2 ∂StdMatrix n) ≤
      272*blockMass A*(1-⟪u,v⟫)/((n:ℝ)*blockMass B) := by
  let d (w : Weights n) := blockQ A u w-blockQ A v w
  let L (w : Weights n) := stdLength u w+stdLength v w
  have id : Integrable (fun w => d w^2) (StdMatrix n) :=
    ((block_q_memLp A u hu).sub (block_q_memLp A v hv)).integrable_sq
  have iqB : Integrable (fun w => (blockQ B u w-blockMass B)^2) (StdMatrix n) :=
    ((block_q_memLp B u hu).sub (memLp_const _)).integrable_sq
  have hL : Measurable L := by
    unfold L stdLength
    exact (block_q_measurable _ _).sqrt.add (block_q_measurable _ _).sqrt
  have hd : Measurable d := (block_q_measurable _ _).sub (block_q_measurable _ _)
  have hM : AEStronglyMeasurable (fun w => d w^2/L w^2) (StdMatrix n) :=
    ((hd.pow_const 2).div (hL.pow_const 2)).aestronglyMeasurable
  have hp (w : Weights n) : 0 ≤ blockH A u v w ∧ blockQ B u w ≤ L w^2 ∧
      d w^2/L w^2 ≤ blockH A u v w := by
    refine ⟨block_h_nonneg _ _ _ _, ?_, local_block_domination A u v w⟩
    have h1 : blockQ B u w ≤ blockQ Finset.univ u w := block_q_le_univ B u w
    have h2 : 0 ≤ stdLength u w := Real.sqrt_nonneg _
    have h3 : 0 ≤ stdLength v w := Real.sqrt_nonneg _
    have h4 : (stdLength u w)^2 = blockQ Finset.univ u w :=
      Real.sq_sqrt (block_q_nonneg _ _ _)
    dsimp [L]
    nlinarith only [h1,h2,h3,h4, mul_nonneg h2 h3, sq_nonneg (stdLength v w)]
  have h := radial_block_integral (StdMatrix n) d L (blockH A u v) (blockQ B u)
    (blockMass B) hm id (block_h_integrable A u v hu hv) iqB
    (block_h_q_indep A B hAB u v) hM hp
  rw [block_h_mean A u v hu hv, block_q_centered_sq hn B u hu] at h
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left (block_d_sq_le A u v hu hv)
    (show 0 ≤ 2/blockMass B by positivity)
  apply (add_le_add hh le_rfl).trans_eq
  convert radial_block_moment_coeff (blockMass A) (blockMass B) (n:ℝ) (1-⟪u,v⟫)
    (by exact_mod_cast hn) hm using 1 <;> ring

#print axioms standardized_block_ratio_bound
#print axioms block_h_mean
#print axioms block_q_centered_sq
#print axioms block_d_sq_le

end
end AnchorSampling
