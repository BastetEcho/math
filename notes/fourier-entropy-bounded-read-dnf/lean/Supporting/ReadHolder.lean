import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Weighted Hölder in the form used to eliminate one coordinate of a read-bounded family. -/
namespace BoundedReadFourier
open scoped BigOperators

theorem geom_mean_le_with_slack {ι : Type*} (S : Finset ι) (a : ℝ)
    (ha : 0 ≤ a) (hcard : (S.card : ℝ) * a ≤ 1) (z : ι → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) :
    (∏ i ∈ S, z i ^ a) ≤ (1-(S.card : ℝ)*a) + ∑ i ∈ S, a * z i := by
  classical
  let w := fun i : Option ι => i.elim (1-(S.card : ℝ)*a) (fun _ => a)
  let v := fun i : Option ι => i.elim 1 z
  have hw : ∀ i ∈ S.insertNone, 0 ≤ w i :=
    Finset.forall_mem_insertNone.2 ⟨sub_nonneg.mpr hcard, fun _ _ => ha⟩
  have hv : ∀ i ∈ S.insertNone, 0 ≤ v i :=
    Finset.forall_mem_insertNone.2 ⟨by change (0 : ℝ) ≤ 1; norm_num, hz⟩
  have hW : ∑ i ∈ S.insertNone, w i = 1 := by
    simp only [Finset.sum_insertNone, w, Option.elim, Finset.sum_const, nsmul_eq_mul]
    ring
  simpa [w, v, Finset.prod_insertNone, Finset.sum_insertNone] using
    Real.geom_mean_le_arith_mean_weighted S.insertNone w v hw hW hv

/-- Weighted one-step product inequality. The unused weight is assigned
to the constant function 1, allowing any number of factors up to the read cap. -/
theorem weighted_holder_step {ι Ω : Type*} [Fintype Ω]
    (S : Finset ι) (a : ℝ) (ha : 0 ≤ a) (hcard : (S.card : ℝ)*a ≤ 1)
    (w : Ω → ℝ) (hw : ∀ t, 0 ≤ w t) (hW : ∑ t, w t = 1)
    (G : ι → Ω → ℝ) (hG : ∀ i ∈ S, ∀ t, 0 ≤ G i t)
    (hM : ∀ i ∈ S, 0 < ∑ t, w t * G i t) :
    (∑ t, w t * (∏ i ∈ S, (G i t) ^ a)) ≤
      ∏ i ∈ S, (∑ t, w t * G i t) ^ a := by
  classical
  let m (i : ι) := ∑ t, w t * G i t
  let C := ∏ i ∈ S, (m i) ^ a
  have hC : 0 < C := Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (hM i hi) _)
  have hscale (t : Ω) :
      (∏ i ∈ S, (G i t / m i) ^ a) = (∏ i ∈ S, (G i t) ^ a) / C := by
    unfold C
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i hi => Real.div_rpow (hG i hi t) (hM i hi).le _)
  have hnorm (i : ι) (hi : i ∈ S) : (∑ t, w t * (G i t / m i)) = 1 := by
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_self (hM i hi).ne'
  have hAM (t : Ω) :
      (∏ i ∈ S, (G i t / m i) ^ a) ≤
        (1-(S.card : ℝ)*a) + ∑ i ∈ S, a * (G i t / m i) :=
    geom_mean_le_with_slack S a ha hcard _ (fun i hi => div_nonneg (hG i hi t) (hM i hi).le)
  have hd : (∑ t, w t * ((1-(S.card : ℝ)*a) + ∑ i ∈ S, a * (G i t / m i))) = 1 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hW, one_mul]
    rw [show (∑ t, w t * ∑ i ∈ S, a * (G i t / m i)) =
        ∑ i ∈ S, a * ∑ t, w t * (G i t / m i) by
      simp_rw [Finset.mul_sum, mul_left_comm (a := w _)]
      rw [Finset.sum_comm]]
    rw [show (∑ i ∈ S, a * ∑ t, w t * (G i t / m i)) = ∑ _i ∈ S, a by
      exact Finset.sum_congr rfl (fun i hi => by rw [hnorm i hi, mul_one])]
    simp [nsmul_eq_mul]
  have hL := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun t _ =>
    mul_le_mul_of_nonneg_left (hAM t) (hw t))
  rw [hd] at hL
  simp only [hscale, ← mul_div_assoc, ← Finset.sum_div] at hL
  exact (div_le_iff₀ hC).1 hL |>.trans_eq (one_mul C)

section Cube

variable {Ω : Type*} [Fintype Ω]

def cubeMean {n : ℕ} (w : Fin n → Ω → ℝ) (F : (Fin n → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ i, w i (x i)) * F x

def headMean {n : ℕ} (w : Fin (n+1) → Ω → ℝ)
    (F : (Fin (n+1) → Ω) → ℝ) (y : Fin n → Ω) : ℝ :=
  ∑ b, w 0 b * F (Fin.cons b y)

theorem cubeMean_succ {n : ℕ} (w : Fin (n+1) → Ω → ℝ)
    (F : (Fin (n+1) → Ω) → ℝ) :
    cubeMean w F = cubeMean (fun i => w i.succ) (headMean w F) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
  unfold cubeMean
  calc
    _ = ∑ z : Ω × (Fin n → Ω), (∏ i, w i (e z i)) * F (e z) :=
      (e.sum_comp (fun x => (∏ i, w i (x i)) * F x)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type (fun z : Ω × (Fin n → Ω) =>
        (∏ i, w i (e z i)) * F (e z)), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      unfold headMean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      change (∏ i, w i (Fin.cons (α := fun _ => Ω) b y i)) * F (Fin.cons b y) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

theorem cubeMean_mono {n : ℕ} (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) {F G : (Fin n → Ω) → ℝ}
    (hFG : ∀ x, F x ≤ G x) : cubeMean w F ≤ cubeMean w G := by
  unfold cubeMean
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hFG x)
    (Finset.prod_nonneg (fun i _ => hw i (x i))))

theorem headMean_ge_one {n : ℕ} (w : Fin (n+1) → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (F : (Fin (n+1) → Ω) → ℝ) (hF : ∀ x, 1 ≤ F x) (y : Fin n → Ω) :
    1 ≤ headMean w F y := by
  rw [← hw' 0]
  unfold headMean
  exact Finset.sum_le_sum (fun b _ => by
    simpa using mul_le_mul_of_nonneg_left (hF (Fin.cons b y)) (hw 0 b))

def SupportedOn {n : ℕ} (S : Finset (Fin n)) (F : (Fin n → Ω) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y

theorem headMean_supported {n : ℕ} (w : Fin (n+1) → Ω → ℝ)
    (S : Finset (Fin (n+1))) (F : (Fin (n+1) → Ω) → ℝ) (hf : SupportedOn S F) :
    SupportedOn (Finset.univ.filter fun i : Fin n => i.succ ∈ S) (headMean w F) := by
  intro x y hxy
  unfold headMean
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply hf
  intro i hi
  refine Fin.cases ?_ (fun k => ?_) i hi
  · intro _
    simp
  · intro hk
    simpa using hxy k (by simp [hk])

theorem headMean_of_not_mem {n : ℕ} (w : Fin (n+1) → Ω → ℝ)
    (hw : ∀ i, ∑ b, w i b = 1) (S : Finset (Fin (n+1)))
    (F : (Fin (n+1) → Ω) → ℝ) (hf : SupportedOn S F) (hs : 0 ∉ S)
    (b : Ω) (y : Fin n → Ω) : headMean w F y = F (Fin.cons b y) := by
  unfold headMean
  have he (c : Ω) : F (Fin.cons c y) = F (Fin.cons b y) := by
    apply hf
    intro i hi
    refine Fin.cases ?_ (fun k => ?_) i hi
    · intro h
      exact (hs h).elim
    · intro _
      simp
  simp only [he, ← Finset.sum_mul, hw, one_mul]

theorem headMean_prod_le {ι : Type*} {n : ℕ} (J : Finset ι) (a : ℝ) (ha : 0 ≤ a)
    (w : Fin (n+1) → Ω → ℝ) (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (S : ι → Finset (Fin (n+1))) (G : ι → (Fin (n+1) → Ω) → ℝ)
    (hc : ((J.filter fun j => (0 : Fin (n+1)) ∈ S j).card : ℝ) * a ≤ 1)
    (hG : ∀ j ∈ J, ∀ x, 1 ≤ G j x) (hd : ∀ j ∈ J, SupportedOn (S j) (G j))
    (y : Fin n → Ω) :
    headMean w (fun x => ∏ j ∈ J, (G j x) ^ a) y ≤
      ∏ j ∈ J, (headMean w (G j) y) ^ a := by
  classical
  let active (j : ι) : Prop := 0 ∈ S j
  let A := J.filter active
  let B := J.filter fun j => ¬ active j
  let C := ∏ j ∈ B, (headMean w (G j) y) ^ a
  have hC : 0 ≤ C := Finset.prod_nonneg fun j hj => Real.rpow_nonneg
    ((headMean_ge_one w hw hw' (G j) (hG j (Finset.mem_filter.mp hj).1) y).trans_lt' zero_lt_one).le _
  have hsplit (b : Ω) :
      (∏ j ∈ J, (G j (Fin.cons b y)) ^ a) =
        (∏ j ∈ A, (G j (Fin.cons b y)) ^ a) * C := by
    rw [← Finset.prod_filter_mul_prod_filter_not J active]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [headMean_of_not_mem w hw' (S j) (G j) (hd j (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2 b y]
  have hh := weighted_holder_step A a ha hc (w 0) (hw 0) (hw' 0)
    (fun j b => G j (Fin.cons b y))
    (fun j hj b => zero_le_one.trans (hG j (Finset.mem_filter.mp hj).1 _))
    (fun j hj => zero_lt_one.trans_le
      (headMean_ge_one w hw hw' (G j) (hG j (Finset.mem_filter.mp hj).1) y))
  change (∑ b, w 0 b * ∏ j ∈ J, (G j (Fin.cons b y)) ^ a) ≤ _
  simp_rw [hsplit, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not J active]
  exact mul_le_mul_of_nonneg_right hh hC

/-- Finite product-space Finner inequality for factors at least one.
The variables may have different distributions. The scopes can overlap
arbitrarily, subject only to the weight cap for each coordinate. -/
theorem cube_weighted_read_holder {ι : Type*} (J : Finset ι) (a : ℝ) (ha : 0 ≤ a) :
    ∀ (n : ℕ) (w : Fin n → Ω → ℝ), (∀ i b, 0 ≤ w i b) → (∀ i, ∑ b, w i b = 1) →
      ∀ (S : ι → Finset (Fin n)) (G : ι → (Fin n → Ω) → ℝ),
        (∀ i, ((J.filter fun j => i ∈ S j).card : ℝ)*a ≤ 1) →
        (∀ j ∈ J, ∀ x, 1 ≤ G j x) →
        (∀ j ∈ J, SupportedOn (S j) (G j)) →
        cubeMean w (fun x => ∏ j ∈ J, (G j x) ^ a) ≤
          ∏ j ∈ J, (cubeMean w (G j)) ^ a := by
  classical
  intro n
  induction n with
  | zero =>
    intro w hw hw' S G hc hG hd
    simp [cubeMean]
  | succ n ih =>
    intro w hw hw' S G hc hG hd
    let w' (i : Fin n) := w i.succ
    let S' (j : ι) := Finset.univ.filter fun i : Fin n => i.succ ∈ S j
    let G' (j : ι) := headMean w (G j)
    have hc' (i : Fin n) : ((J.filter fun j => i ∈ S' j).card : ℝ)*a ≤ 1 := by
      simpa [S'] using hc i.succ
    have hG' (j : ι) (hj : j ∈ J) (y : Fin n → Ω) : 1 ≤ G' j y :=
      headMean_ge_one w hw hw' (G j) (hG j hj) y
    have hd' (j : ι) (hj : j ∈ J) : SupportedOn (S' j) (G' j) :=
      headMean_supported w (S j) (G j) (hd j hj)
    have hmono := cubeMean_mono w' (fun i b => hw i.succ b)
      (headMean_prod_le J a ha w hw hw' S G (hc 0) hG hd)
    have hrest := ih w' (fun i b => hw i.succ b) (fun i => hw' i.succ) S' G'
      hc' hG' hd'
    rw [cubeMean_succ]
    simp_rw [cubeMean_succ w (G _)]
    exact hmono.trans hrest

/-- Read-`r` Hölder in the ordinary moment form used in the proof draft.
All factors are at least (1), as is the case in the clause moment. -/
theorem cube_read_holder {ι : Type*} (J : Finset ι) (r : ℕ) (hr : 0 < r)
    (n : ℕ) (w : Fin n → Ω → ℝ) (hw : ∀ i b, 0 ≤ w i b)
    (hw' : ∀ i, ∑ b, w i b = 1) (S : ι → Finset (Fin n))
    (Z : ι → (Fin n → Ω) → ℝ)
    (hc : ∀ i, (J.filter fun j => i ∈ S j).card ≤ r)
    (hZ : ∀ j ∈ J, ∀ x, 1 ≤ Z j x)
    (hd : ∀ j ∈ J, SupportedOn (S j) (Z j)) :
    cubeMean w (fun x => ∏ j ∈ J, Z j x) ≤
      ∏ j ∈ J, (cubeMean w (fun x => Z j x ^ r)) ^ ((r : ℝ)⁻¹) := by
  classical
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' (i : Fin n) : ((J.filter fun j => i ∈ S j).card : ℝ) * ((r : ℝ)⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr', one_mul]
    exact_mod_cast hc i
  have hm := cube_weighted_read_holder J ((r : ℝ)⁻¹) (inv_nonneg.mpr hr'.le)
    n w hw hw' S (fun i x => Z i x ^ r) hc'
    (fun j hj x => one_le_pow₀ (hZ j hj x))
    (fun j hj x y hxy => congrArg (fun t : ℝ => t ^ r) (hd j hj x y hxy))
  convert hm using 1
  congr 1
  funext x
  apply Finset.prod_congr rfl
  intro j hj
  exact (Real.pow_rpow_inv_natCast (zero_le_one.trans (hZ j hj x)) hr.ne').symm

/-- Independence of arbitrary functions of disjoint coordinate sets. -/
theorem cubeMean_mul_of_disjoint :
    ∀ (n : ℕ) (w : Fin n → Ω → ℝ), (∀ i, ∑ b, w i b = 1) →
    ∀ (S T : Finset (Fin n)) (F G : (Fin n → Ω) → ℝ), Disjoint S T →
      SupportedOn S F → SupportedOn T G →
      cubeMean w (fun x => F x * G x) = cubeMean w F * cubeMean w G := by
  classical
  intro n
  induction n with
  | zero =>
    intro w hw S T F G hst hf hg
    simp [cubeMean]
  | succ n ih =>
    intro w hw S T F G hst hf hg
    let w' (i : Fin n) := w i.succ
    let S' := Finset.univ.filter fun i : Fin n => i.succ ∈ S
    let T' := Finset.univ.filter fun i : Fin n => i.succ ∈ T
    have hst' : Disjoint S' T' := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Finset.disjoint_left.mp hst (by simpa [S'] using hi) (by simpa [T'] using hj)
    have hhead (y : Fin n → Ω) :
        headMean w (fun x => F x * G x) y = headMean w F y * headMean w G y := by
      by_cases hS : (0 : Fin (n+1)) ∈ S
      · have hT : (0 : Fin (n+1)) ∉ T := Finset.disjoint_left.mp hst hS
        calc
          _ = (∑ b, w 0 b * F (Fin.cons b y)) * headMean w G y := by
            change (∑ b, w 0 b * (F (Fin.cons b y) * G (Fin.cons b y))) = _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro b _
            rw [← headMean_of_not_mem w hw T G hg hT b y]
            ring
          _ = _ := rfl
      · calc
          _ = headMean w F y * (∑ b, w 0 b * G (Fin.cons b y)) := by
            change (∑ b, w 0 b * (F (Fin.cons b y) * G (Fin.cons b y))) = _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            rw [← headMean_of_not_mem w hw S F hf hS b y]
            ring
          _ = _ := rfl
    rw [cubeMean_succ w (fun x => F x * G x), cubeMean_succ w F, cubeMean_succ w G]
    rw [show headMean w (fun x => F x * G x) =
      (fun y => headMean w F y * headMean w G y) from funext hhead]
    exact ih w' (fun i => hw i.succ) S' T' _ _ hst'
      (headMean_supported w S F hf) (headMean_supported w T G hg)

end Cube

#print axioms cubeMean_mul_of_disjoint
#print axioms cube_read_holder
#print axioms cube_weighted_read_holder
#print axioms cubeMean_succ
#print axioms weighted_holder_step
end BoundedReadFourier
