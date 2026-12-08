import Supporting.BandBudget
import Supporting.CoverApprox

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def bandVariables {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (k : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => dyadicIndex (cheapestCost d a v) = k ∧ (clausesTouching d v).Nonempty

def nearBand {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (k : ℕ) :
    Finset (Fin m) := Finset.univ.filter fun j => k ∈ clauseBands d a j

def coveredAt {ι : Type*} {n : ℕ} (J : Finset ι) (scope : ι → Finset (Fin n))
    (B s : Finset (Fin n)) (a : ι → ℝ) (t : ℝ) : Prop :=
  ∃ V ⊆ J, (∑ i ∈ V, a i) ≤ t ∧ s ∩ B ⊆ V.biUnion scope

theorem farBand_disjoint {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (k : ℕ) :
    Disjoint (bandVariables d a k) ((Finset.univ \ nearBand d a k).biUnion (fun j => clauseScope (d j))) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j, hj, hji⟩ := Finset.mem_biUnion.mp hj
  have hk : dyadicIndex (cheapestCost d a i) = k := (Finset.mem_filter.mp hi).2.1
  apply (Finset.mem_sdiff.mp hj).2
  unfold nearBand
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨i, hji, hk⟩

theorem band_inflation_le_full {ι : Type*} [Fintype ι] {n : ℕ}
    (scope : ι → Finset (Fin n)) (U : Finset ι) (q : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1/2) (i : ι) (hi : i ∉ U) :
    inflation scope U q i ≤ avoidInflation (overlapNeighbors scope) q i := by
  unfold inflation avoidInflation
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    have h : j ≠ i := fun e => hi (e ▸ hj'.1)
    simp only [overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hj'.2⟩
  · intro j _
    exact inv_nonneg.mpr (by linarith [(hq j).2])
  · intro j _ _
    exact (one_le_inv₀ (by linarith [(hq j).2])).2 (by linarith [(hq j).1])

theorem inflated_moment_term_le (a b d D : ℝ) (r : ℕ)
    (ha : 0 ≤ a) (hb : 0 < b) (hd₀ : 0 ≤ d) (hd : d ≤ D) (hD : 1 ≤ D) :
    Real.exp (-a) * ((1+(4*Real.exp (a/b)-1)*d)^r-1) ≤
      Real.exp (-a)*(4:ℝ)^r*D^r*Real.exp ((r : ℝ)*a/b) := by
  have he : 1 ≤ Real.exp (a/b) := Real.one_le_exp (div_nonneg ha hb.le)
  have hu : 0 ≤ 4*Real.exp (a/b)-1 := by linarith
  have hbase : 1+(4*Real.exp (a/b)-1)*d ≤ 4*Real.exp (a/b)*D := by
    have h := mul_le_mul_of_nonneg_left hd hu
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(4*Real.exp (a/b)-1)*d) hbase r
  calc
    _ ≤ Real.exp (-a)*(4*Real.exp (a/b)*D)^r :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      rw [show (r : ℝ)*(a/b) = (r : ℝ)*a/b by ring]
      ring

theorem uncovered_band_tail_majorant {n m r : ℕ} (hr : 0 < r) (η : ℝ) (hη : 0 < η)
    (p : Fin n → ℝ) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (hread : ReadAtMost d r) (ε : ℝ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ clauseCost p (d i))
    (hq : ∀ i, 0 ≤ cappedAvoidWeight (overlapNeighbors (fun j => clauseScope (d j)))
      (fun j => clauseCost p (d j)) ε i ∧
      cappedAvoidWeight (overlapNeighbors (fun j => clauseScope (d j)))
      (fun j => clauseCost p (d j)) ε i ≤ 1/2)
    (hf : ∀ i,
      let Γ := overlapNeighbors (fun j => clauseScope (d j))
      let q := cappedAvoidWeight Γ (fun j => clauseCost p (d j)) ε
      eventMass (fun l => bitMass (p l)) (Clause.Matches (d i)) ≤
      q i * ∏ j ∈ Γ i, (1-q j)) :
    let a := fun j => clauseCost p (d j)
    let E := fun j => Clause.Matches (d j)
    let U := nearBand d a k
    let S := fun j => clauseScope (d j)
    let B := bandVariables d a k
    let β := eventMass (fun l => bitMass (p l)) (avoidProp E Finset.univ)
    let f := avoidIndicator E Finset.univ
    let L := bandMajorant d a ε r k
    (∑ s ∈ Finset.univ.filter (fun s => ¬coveredAt U S B s a t),
      (fourier p f s ^ 2) / β) ≤ Real.exp (2*L)*(4/3 : ℝ)*(Real.exp L-1) *
        Real.exp (-t/(dyadicScale k)) := by
  classical
  dsimp only
  let a := fun j => clauseCost p (d j)
  let E := fun j => Clause.Matches (d j)
  let S := fun j => clauseScope (d j)
  let U := nearBand d a k
  let F := Finset.univ \ U
  let B := bandVariables d a k
  let Γ := overlapNeighbors S
  let q := cappedAvoidWeight Γ a ε
  let w := fun l => bitMass (p l)
  let b := dyadicScale k
  let C := fun j => avoidInflation Γ q j
  let L := bandMajorant d a ε r k
  let J := Finset.univ.filter (fun s => ¬coveredAt U S B s a t)
  let L' := ∑ j ∈ U, eventMass w (E j) *
    ((1+(4*Real.exp (b⁻¹*a j)-1)*inflation S F q j)^r-1)
  have hb : 0 < b := by unfold b dyadicScale; positivity
  have hw : ∀ i c, 0 ≤ w i c :=
    biased_bit_nonneg (fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩)
  have hp' : ∀ i, 0 < p i ∧ p i < 1 :=
    fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  have hbad (s : Finset (Fin n)) (hs : s ∈ J) :
      ∀ V ∈ U.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
      ∃ i ∈ s, i ∈ B ∧ i ∉ V.biUnion S := by
    intro V hV
    by_contra h
    apply (Finset.mem_filter.mp hs).2
    refine ⟨V, Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1,
      (Finset.mem_filter.mp hV).2, ?_⟩
    intro i hi
    by_contra hu
    exact h ⟨i, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2, hu⟩
  have hrc (i : Fin n) : (U.filter fun j => i ∈ S j).card ≤ r := by
    apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    simpa [S, clauseScope] using hread i
  have htail := normalized_cover_tail p hp' E S (fun i => clause_hasScope (d i))
    q hq hf F U B J a ha t b⁻¹ ht (inv_nonneg.mpr hb.le) r hr hrc
    (farBand_disjoint d a k) hbad
  dsimp only at htail
  have hsum : @Union.union (Finset (Fin m))
      (@Finset.instUnion (Fin m) (fun a b => Classical.propDecidable (a=b))) F U =
      Finset.univ := by
    apply Finset.ext
    intro i
    simp only [F, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em' _
  rw [hsum] at htail
  have hC (j : Fin m) : 1 ≤ C j := Finset.one_le_prod (fun i _ =>
    (one_le_inv₀ (by linarith [(hq i).2])).2 (by linarith [(hq i).1]))
  have hm (j : Fin m) (hj : j ∈ U) :
      eventMass w (E j)*((1+(4*Real.exp (b⁻¹*a j)-1)*inflation S F q j)^r-1) ≤
        Real.exp (-a j)*(4:ℝ)^r*(C j)^r*Real.exp ((r : ℝ)*a j/b) := by
    have hjF : j ∉ F := by simp [F, hj]
    have hd₀ : 0 ≤ inflation S F q j := Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (by linarith [(hq i).2])
    rw [show eventMass w (E j) = Real.exp (-a j) from
      clause_matching_probability_exp_cost p (d j) η hη hp]
    rw [show b⁻¹*a j = a j/b by ring]
    exact inflated_moment_term_le _ _ _ _ r (ha j) hb hd₀
      (band_inflation_le_full S F q hq j hjF) (hC j)
  have hL' : L' ≤ L := by
    apply Finset.sum_le_sum
    intro j hj
    have hqj := (hq j).1
    have h := hm j hj
    change _ ≤ q j + _
    linarith
  have hQ : (∑ j ∈ U, q j) ≤ L := by
    apply Finset.sum_le_sum
    intro j _
    have hCj := (hC j).trans' zero_le_one
    change q j ≤ q j + _
    exact le_add_of_nonneg_right (by positivity)
  have hL'₀ : 0 ≤ L' := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (eventMass_nonneg w hw _)
    apply sub_nonneg.mpr
    apply one_le_pow₀
    have hR := Real.one_le_exp (mul_nonneg (inv_nonneg.mpr hb.le) (ha j))
    have hd₀ : 0 ≤ inflation S F q j := Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (by linarith [(hq i).2])
    nlinarith [mul_nonneg (show 0 ≤ 4*Real.exp (b⁻¹*a j)-1 by linarith) hd₀]
  have hmprod : Real.exp (2*∑ j ∈ U, q j)*(4/3 : ℝ)*(Real.exp L'-1) ≤
      Real.exp (2*L)*(4/3 : ℝ)*(Real.exp L-1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    · exact sub_le_sub_right (Real.exp_le_exp.mpr hL') _
    · exact sub_nonneg.mpr (Real.one_le_exp hL'₀)
    · positivity
  have htail' := htail.trans (mul_le_mul_of_nonneg_right hmprod (Real.exp_nonneg (-(b⁻¹)*t)))
  have hrate : -(b⁻¹)*t = -t/(dyadicScale k) := by unfold b; ring
  simpa only [hrate] using htail'

#print axioms uncovered_band_tail_majorant
end
end BoundedReadFourier
