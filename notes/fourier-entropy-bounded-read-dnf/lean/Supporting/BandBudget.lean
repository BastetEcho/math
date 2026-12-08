import Supporting.BandCharging
import Supporting.DyadicBands

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def localMajorant (r : ℕ) (a b q d : ℝ) : ℝ :=
  q + Real.exp (-a) * (4 : ℝ)^r * d^r * Real.exp ((r : ℝ)*a/b)

def regularMajorantConstant (r : ℕ) : ℝ := 2 + (8 : ℝ)^r * Real.exp (4*r)

def irregularMajorantConstant (r : ℕ) : ℝ := 1 + (4 : ℝ)^r

theorem regular_majorant_bound (r : ℕ) (a b q d : ℝ)
    (hb : 0 < b) (hab : a ≤ 4*b) (hq : q ≤ 2*Real.exp (-a))
    (hd₀ : 0 ≤ d) (hd : d ≤ 2) :
    localMajorant r a b q d ≤ regularMajorantConstant r * Real.exp (-a) := by
  have he : Real.exp ((r : ℝ)*a/b) ≤ Real.exp (4*r) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hb).2
    have h := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    nlinarith
  have hpow : d^r ≤ (2 : ℝ)^r := pow_le_pow_left₀ hd₀ hd _
  unfold localMajorant regularMajorantConstant
  calc
    _ ≤ 2*Real.exp (-a) + Real.exp (-a)*(4 : ℝ)^r*2^r*Real.exp (4*r) := by
      apply add_le_add hq
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hpow (by positivity)
      · exact he
      · positivity
      · positivity
    _ = _ := by rw [show (8 : ℝ) = 4*2 by norm_num, mul_pow]; ring

theorem irregular_majorant_bound (r : ℕ) (a b q d ε : ℝ)
    (ha : 0 ≤ a) (_hb : 0 < b) (hrb : (r : ℝ)/b ≤ 1/8)
    (hε : ε ≤ 1/4) (hrε : (r : ℝ)*ε ≤ 1/8)
    (hq : q ≤ Real.exp (-(1-ε)*a)) (hd₀ : 0 ≤ d)
    (hd : d ≤ Real.exp (ε*a)) :
    localMajorant r a b q d ≤ irregularMajorantConstant r * Real.exp (-3*a/4) := by
  have hq' : q ≤ Real.exp (-3*a/4) := by
    exact hq.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hε)]))
  have hd' : d^r ≤ Real.exp (a/8) := by
    apply (pow_le_pow_left₀ hd₀ hd r).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hrε ha])
  have he : Real.exp ((r : ℝ)*a/b) ≤ Real.exp (a/8) := by
    apply Real.exp_le_exp.mpr
    rw [show (r : ℝ)*a/b = ((r : ℝ)/b)*a by ring]
    exact (mul_le_mul_of_nonneg_right hrb ha).trans_eq (by ring)
  unfold localMajorant irregularMajorantConstant
  calc
    _ ≤ Real.exp (-3*a/4) + Real.exp (-a)*(4 : ℝ)^r*Real.exp (a/8)*Real.exp (a/8) := by
      apply add_le_add hq'
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hd' (by positivity)
      · exact he
      · positivity
      · positivity
    _ = _ := by
      rw [show Real.exp (-a)*(4:ℝ)^r*Real.exp (a/8)*Real.exp (a/8) =
          (4:ℝ)^r*(Real.exp (-a) * Real.exp (a/8) * Real.exp (a/8)) by ring]
      rw [← Real.exp_add, ← Real.exp_add, show -a+a/8+a/8 = -3*a/4 by ring]
      ring

def bandMajorant {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ)
    (ε : ℝ) (r k : ℕ) : ℝ :=
  let Γ := overlapNeighbors (fun j => clauseScope (d j))
  let q := cappedAvoidWeight Γ a ε
  ∑ j ∈ Finset.univ.filter (fun j => k ∈ clauseBands d a j),
    localMajorant r (a j) (dyadicScale k) (q j) (avoidInflation Γ q j)

theorem bandMajorant_total {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ)
    (r : ℕ) (A K ε : ℝ) (T : Finset ℕ)
    (hA : 1 ≤ A) (hAr : 16*(r : ℝ) ≤ A) (hK : 0 ≤ K)
    (hε : ε ≤ 1/4) (hrε : (r : ℝ)*ε ≤ 1/8)
    (ha : ∀ j, A ≤ a j)
    (hΓ : ∀ i, ((overlapNeighbors (fun j => clauseScope (d j)) i).card : ℝ) ≤ K*a i)
    (hd : ∀ i, avoidInflation (overlapNeighbors (fun j => clauseScope (d j)))
      (cappedAvoidWeight (overlapNeighbors (fun j => clauseScope (d j))) a ε) i ≤
        Real.exp (ε*a i))
    (hdR : ∀ i, regularCost (overlapNeighbors (fun j => clauseScope (d j))) a i →
      avoidInflation (overlapNeighbors (fun j => clauseScope (d j)))
        (cappedAvoidWeight (overlapNeighbors (fun j => clauseScope (d j))) a ε) i ≤ 2) :
    (∑ k ∈ T, dyadicScale k * bandMajorant d a ε r k) ≤
      (2*regularMajorantConstant r + 8*K*irregularMajorantConstant r) *
        ∑ j, a j*Real.exp (-a j) := by
  let Γ := overlapNeighbors (fun j => clauseScope (d j))
  let q := cappedAvoidWeight Γ a ε
  let R := fun j => regularCost Γ a j
  let cR := regularMajorantConstant r
  let cI := irregularMajorantConstant r
  let C := fun j => if R j then cR*Real.exp (-a j) else cI*Real.exp (-3*a j/4)
  let L := fun j k => localMajorant r (a j) (dyadicScale k) (q j) (avoidInflation Γ q j)
  have hApos (j : Fin m) : 1 ≤ a j := hA.trans (ha j)
  have hC (j : Fin m) : 0 ≤ C j := by
    dsimp only [C, cR, cI]
    unfold regularMajorantConstant irregularMajorantConstant
    split <;> positivity
  have hL (j : Fin m) (k : ℕ) (hk : k ∈ clauseBands d a j) : L j k ≤ C j := by
    obtain ⟨hbase, _, hshort⟩ := clause_band_scale_bounds d a A hA ha j k hk
    have hb : 0 < dyadicScale k := by linarith
    have hnon : 0 ≤ avoidInflation Γ q j := Finset.prod_nonneg fun i _ =>
      inv_nonneg.mpr (by
        have h : q i ≤ Real.exp (-a i/2) := (cappedAvoidWeight_le_raw Γ a ε i).trans
          (Real.exp_le_exp.mpr (by
            nlinarith [mul_nonneg (show 0 ≤ 1/2-ε by linarith) (show 0 ≤ a i by linarith [hApos i])]))
        have hh : Real.exp (-a i/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hApos i])
        exact sub_nonneg.mpr (h.trans hh))
    by_cases hrj : R j
    · rw [show C j = cR*Real.exp (-a j) by simp [C, hrj]]
      apply regular_majorant_bound _ _ _ _ _ hb (by linarith [hshort hrj]) _ hnon (hdR j hrj)
      have hR : regularCost Γ a j := hrj
      simp only [q, cappedAvoidWeight, if_pos hR]
      exact min_le_right _ _
    · rw [show C j = cI*Real.exp (-3*a j/4) by simp [C, hrj]]
      have hrb : (r : ℝ)/dyadicScale k ≤ 1/8 := (div_le_iff₀ hb).mpr (by linarith)
      apply irregular_majorant_bound _ _ _ _ _ ε (by linarith [hApos j]) hb hrb hε hrε
        _ hnon (hd j)
      exact cappedAvoidWeight_le_raw Γ a ε j
  have hswap : (∑ k ∈ T, dyadicScale k * bandMajorant d a ε r k) =
      ∑ j : Fin m, ∑ k ∈ T.filter (fun k => k ∈ clauseBands d a j),
        dyadicScale k * L j k := by
    have hdef (k : ℕ) : bandMajorant d a ε r k =
        ∑ j ∈ Finset.univ.filter (fun j => k ∈ clauseBands d a j), L j k := rfl
    simp_rw [hdef, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_comm
  have hpiece (j : Fin m) :
      (∑ k ∈ T.filter (fun k => k ∈ clauseBands d a j), dyadicScale k * L j k) ≤
        2*a j*C j := by
    calc
      _ ≤ ∑ k ∈ T.filter (fun k => k ∈ clauseBands d a j), dyadicScale k * C j :=
        Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
          (hL j k (Finset.mem_filter.mp hk).2) (by unfold dyadicScale; positivity))
      _ = (∑ k ∈ T.filter (fun k => k ∈ clauseBands d a j), dyadicScale k) * C j := by
        rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_filter.mp hk).2)
          (fun _ _ _ => by unfold dyadicScale; positivity)).trans
            (clause_band_total_scale d a A hA ha j)) (hC j)
  have hsym (i j : Fin m) (hj : j ∈ Γ i) : i ∈ Γ j := by
    have hp : j ≠ i ∧ ¬Disjoint (clauseScope (d i)) (clauseScope (d j)) := by
      simpa only [Γ, overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    simpa only [Γ, overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show i ≠ j ∧ ¬Disjoint (clauseScope (d j)) (clauseScope (d i)) from
        ⟨hp.1.symm, fun h => hp.2 h.symm⟩)
  have hI := sum_irregular_cost_charge Γ a K hK hApos hΓ hsym
  rw [hswap]
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpiece j)).trans ?_
  let W := fun j => a j*Real.exp (-a j)
  let V := fun j => a j*Real.exp (-3*a j/4)
  have hh : (∑ j : Fin m, 2*a j*C j) =
      (2*cR)*(∑ j ∈ Finset.univ.filter R, W j) +
        (2*cI)*(∑ j ∈ Finset.univ.filter (fun j => ¬ R j), V j) := by
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R j <;> simp [C, h, W, V] <;> ring
  rw [hh]
  have hreg : (∑ j ∈ Finset.univ.filter R, W j) ≤ ∑ j, W j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (by linarith [hApos j]) (Real.exp_nonneg _))
  have hreg' := mul_le_mul_of_nonneg_left hreg
    (by unfold cR regularMajorantConstant; positivity : 0 ≤ 2*cR)
  have hI' := mul_le_mul_of_nonneg_left hI
    (by unfold cI irregularMajorantConstant; positivity : 0 ≤ 2*cI)
  refine (add_le_add hreg' hI').trans_eq ?_
  change 2*cR*(∑ j, W j) + 2*cI*(4*K*(∑ j, W j)) =
    (2*cR+8*K*cI)*(∑ j, W j)
  ring

/-- Uniform choices of the wide-clause cutoff and capped loss rate guarantee
both local-lemma feasibility and a bounded global band budget. -/
theorem exists_wide_clause_budget (r : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ A ε C : ℝ, 1 ≤ A ∧ 0 ≤ ε ∧ 0 ≤ C ∧
      ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
        (∀ i, η ≤ p i ∧ p i ≤ 1-η) → ReadAtMost d r →
        (∀ j, A ≤ clauseCost p (d j)) →
        let a := fun j => clauseCost p (d j)
        let Γ := overlapNeighbors (fun j => clauseScope (d j))
        let q := cappedAvoidWeight Γ a ε
        (∀ i, 0 < q i ∧ q i ≤ 1/2) ∧
        (∀ i, eventMass (fun l => bitMass (p l)) (Clause.Matches (d i)) ≤
          q i * ∏ j ∈ Γ i, (1-q j)) ∧
        (∀ T, (∑ k ∈ T, dyadicScale k * bandMajorant d a ε r k) ≤
          C * ∑ j, a j*Real.exp (-a j)) := by
  let δ : ℝ := (8*((r : ℝ)+1))⁻¹
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hδ₀ : 0 < δ := inv_pos.mpr (by positivity)
  have hδ : δ ≤ 1/4 := by
    change (8*((r : ℝ)+1))⁻¹ ≤ 1/4
    rw [← one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let K := (r : ℝ)/(-Real.log (1-η))
  have hK : 0 ≤ K := div_nonneg hr
    (neg_nonneg.mpr (Real.log_neg (by linarith) (by linarith)).le)
  obtain ⟨A₀, ε, hA₀, hε₀, hεδ, hmake⟩ :=
    exists_clause_avoidance_weights r η δ hη hη' hδ₀ (hδ.trans (by norm_num))
  let A := max A₀ (16*(r : ℝ))
  have hA : 1 ≤ A := hA₀.trans (le_max_left _ _)
  have hrε : (r : ℝ)*ε ≤ 1/8 := by
    apply (mul_le_mul_of_nonneg_left hεδ hr).trans
    change (r : ℝ)*(8*((r : ℝ)+1))⁻¹ ≤ 1/8
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let C := 2*regularMajorantConstant r + 8*K*irregularMajorantConstant r
  refine ⟨A, ε, C, hA, hε₀, by unfold C regularMajorantConstant irregularMajorantConstant; positivity, ?_⟩
  intro n m p d hp hr' ha
  obtain ⟨hhalf, hfeas, hd, hdR⟩ := hmake n m p d hp hr' (fun j => (le_max_left _ _).trans (ha j))
  exact ⟨hhalf, hfeas, fun T => bandMajorant_total d (fun j => clauseCost p (d j)) r A K ε T
    hA (le_max_right _ _) hK (hεδ.trans hδ) hrε ha (clause_neighbor_cost_bound d hr' p η hη hη' hp)
    hd hdR⟩

#print axioms exists_wide_clause_budget
#print axioms bandMajorant_total
#print axioms regular_majorant_bound
#print axioms irregular_majorant_bound
end
end BoundedReadFourier
