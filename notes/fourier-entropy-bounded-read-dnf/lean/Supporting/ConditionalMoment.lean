import Supporting.ClauseProbability
import Mathlib.Analysis.Complex.Exponential

namespace BoundedReadFourier
open scoped BigOperators
noncomputable section
open Classical
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n : ℕ}

def allHit (E : ι → (Fin n → Ω) → Prop) (V : Finset ι) (x : Fin n → Ω) : Prop :=
  ∀ j ∈ V, E j x

def eventFactor (E : (Fin n → Ω) → Prop) (u : ℝ) (x : Fin n → Ω) : ℝ :=
  if E x then 1+u else 1

omit [Fintype Ω] [Fintype ι] in
theorem weightedHit_prod (E : ι → (Fin n → Ω) → Prop) (V : Finset ι)
    (u : ι → ℝ) (x : Fin n → Ω) :
    (∏ j ∈ V, if E j x then u j else 0) =
      (if allHit E V x then 1 else 0) * ∏ j ∈ V, u j := by
  by_cases h : allHit E V x
  · rw [if_pos h, one_mul]
    exact Finset.prod_congr rfl (fun j hj => if_pos (h j hj))
  · rw [if_neg h, zero_mul]
    have hn : ∃ j ∈ V, ¬E j x := by
      by_contra H
      apply h
      intro j hj
      by_contra hj'
      exact H ⟨j, hj, hj'⟩
    obtain ⟨j, hj, hE⟩ := hn
    exact Finset.prod_eq_zero hj (if_neg hE)

omit [Fintype ι] in
theorem event_product_expansion (w : Fin n → Ω → ℝ)
    (E : ι → (Fin n → Ω) → Prop) (A : (Fin n → Ω) → Prop)
    (J : Finset ι) (u : ι → ℝ) :
    cubeMean w (fun x => (∏ j ∈ J, eventFactor (E j) (u j) x) * (if A x then 1 else 0)) =
      ∑ V ∈ J.powerset, (∏ j ∈ V, u j) *
        eventMass w (fun x => A x ∧ allHit E V x) := by
  have he (j : ι) (x : Fin n → Ω) : eventFactor (E j) (u j) x =
      1 + (if E j x then u j else 0) := by
    by_cases h : E j x <;> simp [h, eventFactor]
  simp only [cubeMean, eventMass]
  simp_rw [he, Finset.prod_one_add, weightedHit_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases he : allHit E V x <;> simp [ha, he]
  ring

omit [Fintype ι] in
/-- Positive product expansion transfers a bound on the probability of every
joint match to a conditional bound on the whole product moment. -/
theorem event_product_inflation (w : Fin n → Ω → ℝ)
    (E : ι → (Fin n → Ω) → Prop) (A : (Fin n → Ω) → Prop)
    (J : Finset ι) (u d : ι → ℝ) (hu : ∀ i ∈ J, 0 ≤ u i)
    (hjoint : ∀ V ⊆ J, eventMass w (fun x => A x ∧ allHit E V x) ≤
      eventMass w A * (∏ j ∈ V, d j) * eventMass w (allHit E V)) :
    cubeMean w (fun x => (∏ j ∈ J, eventFactor (E j) (u j) x) * (if A x then 1 else 0)) ≤
      eventMass w A * cubeMean w (fun x => ∏ j ∈ J, eventFactor (E j) (u j*d j) x) := by
  rw [event_product_expansion w E A J u]
  have h := event_product_expansion w E (fun _ => True) J (fun j => u j*d j)
  simp only [if_true, mul_one, true_and] at h
  rw [h, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro V hV
  have hsub := Finset.mem_powerset.mp hV
  rw [Finset.prod_mul_distrib]
  calc
    _ ≤ (∏ j ∈ V, u j) * (eventMass w A * (∏ j ∈ V, d j) * eventMass w (allHit E V)) :=
      mul_le_mul_of_nonneg_left (hjoint V hsub)
        (Finset.prod_nonneg fun j hj => hu j (hsub hj))
    _ = _ := by ring

omit [Fintype Ω] [Fintype ι] in
theorem allHit_hasScope (E : ι → (Fin n → Ω) → Prop)
    (scope : ι → Finset (Fin n)) (hs : ∀ j, HasScope (E j) (scope j)) (V : Finset ι) :
    HasScope (allHit E V) (V.biUnion scope) := by
  intro x y hxy
  have h (j : ι) (hj : j ∈ V) : E j x ↔ E j y :=
    hs j x y (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
  exact ⟨fun hx j hj => (h j hj).mp (hx j hj), fun hy j hj => (h j hj).mpr (hy j hj)⟩

theorem biUnion_prod_upper {κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
    (V : Finset κ) (F : κ → Finset τ) (g : τ → ℝ) (hg : ∀ i, 1 ≤ g i) :
    (∏ i ∈ V.biUnion F, g i) ≤ ∏ j ∈ V, ∏ i ∈ F j, g i := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert j V hj ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hj]
    calc
      _ ≤ (∏ i ∈ F j ∪ V.biUnion F, g i) * ∏ i ∈ F j ∩ V.biUnion F, g i :=
        le_mul_of_one_le_right
          (Finset.prod_nonneg (fun i _ => zero_le_one.trans (hg i)))
          (Finset.one_le_prod (fun i _ => hg i))
      _ = (∏ i ∈ F j, g i) * ∏ i ∈ V.biUnion F, g i := Finset.prod_union_inter
      _ ≤ _ := mul_le_mul_of_nonneg_left ih
        (Finset.prod_nonneg (fun i _ => zero_le_one.trans (hg i)))

def inflation (scope : ι → Finset (Fin n)) (U : Finset ι) (q : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ U.filter (fun j => ¬Disjoint (scope i) (scope j)), (1-q j)⁻¹

theorem joint_match_inflation (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (U V : Finset ι) :
    eventMass w (fun x => avoidProp E U x ∧ allHit E V x) ≤
      eventMass w (avoidProp E U) * (∏ i ∈ V, inflation scope U q i) *
        eventMass w (allHit E V) := by
  let N := U ∩ Finset.univ.filter (fun j => ¬ Disjoint (V.biUnion scope) (scope j))
  let F := fun i => U.filter (fun j => ¬Disjoint (scope i) (scope j))
  have hN : N ⊆ V.biUnion F := by
    intro j hj
    have hy := Finset.mem_inter.mp hj
    obtain ⟨k, hkV, hkj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hy.2).2
    obtain ⟨i, hi, hk⟩ := Finset.mem_biUnion.mp hkV
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
      ⟨hy.1, Finset.not_disjoint_iff.mpr ⟨k, hk, hkj⟩⟩⟩
  have hfac (j : ι) : 1 ≤ (1-q j)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (hq j).2)).2 (by linarith [(hq j).1])
  have hprod : (∏ j ∈ N, (1-q j)⁻¹) ≤ ∏ i ∈ V, inflation scope U q i := by
    unfold inflation
    exact (Finset.prod_le_prod_of_subset_of_one_le hN
      (fun j _ => zero_le_one.trans (hfac j)) (fun j _ _ => hfac j)).trans
      (biUnion_prod_upper V F (fun j => (1-q j)⁻¹) hfac)
  obtain ⟨hpos, hb⟩ := scoped_event_conditional_bound w hw hw' E scope hs q hq hf
    (allHit E V) (V.biUnion scope) (allHit_hasScope E scope hs V) U
  have hbound :
      eventMass w (fun x => allHit E V x ∧ avoidProp E U x) ≤
        (eventMass w (allHit E V) * ∏ j ∈ N, (1-q j)⁻¹) * eventMass w (avoidProp E U) := by
    apply (div_le_iff₀ hpos).mp
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact hb
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod (eventMass_nonneg w hw (allHit E V))) hpos.le
  have ht := hbound.trans hm
  rw [show (fun x => avoidProp E U x ∧ allHit E V x) =
      (fun x => allHit E V x ∧ avoidProp E U x) by
    funext x; exact propext and_comm]
  exact ht.trans_eq (by ring)

/-- The conditional product moment bound in Section 2 before the application
of read-r Hölder and the final exponential estimates. -/
theorem scoped_conditional_product (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (U J : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ J, 0 ≤ u i) :
    cubeMean w (fun x => (∏ j ∈ J, eventFactor (E j) (u j) x) *
        (if avoidProp E U x then 1 else 0)) ≤
      eventMass w (avoidProp E U) *
        cubeMean w (fun x => ∏ j ∈ J, eventFactor (E j) (u j*inflation scope U q j) x) := by
  exact event_product_inflation w E _ J u _ hu
    (fun V _ => joint_match_inflation w hw hw' E scope hs q hq hf U V)

omit [Fintype ι] in
theorem eventFactor_rpow_moment (w : Fin n → Ω → ℝ) (hw' : ∀ i, ∑ b, w i b = 1)
    (A : (Fin n → Ω) → Prop) (u : ℝ) (r : ℕ) :
    cubeMean w (fun x => eventFactor A u x ^ r) =
      1 + ((1+u)^r - 1) * eventMass w A := by
  have h (x : Fin n → Ω) : eventFactor A u x ^ r =
      1 + ((1+u)^r - 1) * (if A x then 1 else 0) := by
    by_cases ha : A x <;> simp [ha, eventFactor]
  simp only [cubeMean, eventMass, h, mul_add, mul_one, Finset.sum_add_distrib]
  have hm : (∑ x : Fin n → Ω, ∏ i, w i (x i)) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hw']
  rw [hm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- An exponential upper bound for a read-bounded product after conditioning
on the avoidance of other scoped events. -/
theorem scoped_conditional_exp_moment (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (U J : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ J, 0 ≤ u i)
    (r : ℕ) (hr : 0 < r) (hc : ∀ i, (J.filter fun j => i ∈ scope j).card ≤ r) :
    cubeMean w (fun x => (∏ j ∈ J, eventFactor (E j) (u j) x) *
        (if avoidProp E U x then 1 else 0)) ≤
      eventMass w (avoidProp E U) *
        Real.exp (∑ j ∈ J, eventMass w (E j) * ((1 + u j*inflation scope U q j)^r - 1)) := by
  have hcond := scoped_conditional_product w hw hw' E scope hs q hq hf U J u hu
  let v := fun i => u i * inflation scope U q i
  have hn (i : ι) (hi : i ∈ J) : 0 ≤ v i := by
    apply mul_nonneg (hu i hi)
    exact Finset.prod_nonneg fun j _ => inv_nonneg.mpr (sub_nonneg.mpr (hq j).2.le)
  have hZ (j : ι) (hj : j ∈ J) (x : Fin n → Ω) : 1 ≤ eventFactor (E j) (v j) x := by
    by_cases he : E j x <;> simp [eventFactor, he, hn j hj]
  have hScope (j : ι) (_ : j ∈ J) : SupportedOn (scope j) (eventFactor (E j) (v j)) := by
    intro x y hxy
    simp only [eventFactor, hs j x y hxy]
  have hh := cube_read_holder J r hr n w hw hw' scope
    (fun j => eventFactor (E j) (v j)) hc hZ hScope
  simp_rw [eventFactor_rpow_moment w hw'] at hh
  refine hcond.trans (mul_le_mul_of_nonneg_left (hh.trans ?_) (eventMass_nonneg w hw _))
  let b := fun j => ((1+v j)^r - 1) * eventMass w (E j)
  have hb (j : ι) (hj : j ∈ J) : 0 ≤ b j := mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by linarith [hn j hj]))) (eventMass_nonneg w hw _)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have he : ((r : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hr'
  calc
    _ ≤ ∏ j ∈ J, (1+b j) := by
      apply Finset.prod_le_prod
      · intro j hj
        exact Real.rpow_nonneg (by linarith [hb j hj]) _
      · intro j hj
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+b j by linarith [hb j hj]) he)
    _ ≤ Real.exp (∑ j ∈ J, b j) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun j hj => add_nonneg zero_le_one (hb j hj))
        (fun j _ => by simpa only [add_comm] using Real.add_one_le_exp (b j))
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem inv_one_sub_le_exp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (1-x)⁻¹ ≤ Real.exp (2*x) := by
  have h : 0 < 1-x := by linarith
  have hsq : 0 ≤ x*(1-2*x) := mul_nonneg hx (by linarith)
  calc
    _ = (1 : ℝ)/(1-x) := (one_div _).symm
    _ ≤ 1+2*x := (div_le_iff₀ h).mpr (by linarith)
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (2*x)

theorem inv_avoid_weights_le_exp {κ : Type*} (T : Finset κ) (q : κ → ℝ)
    (hq : ∀ i ∈ T, 0 ≤ q i ∧ q i ≤ 1/2) :
    (∏ i ∈ T, (1-q i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ T, q i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi => inv_nonneg.mpr (by linarith [(hq i hi).2]))
    (fun i hi => inv_one_sub_le_exp _ (hq i hi).1 (hq i hi).2)

/-- Discarding some avoidance requirements can increase probability only by
the exponential of twice the sum of their local-lemma weights. -/
theorem avoidance_ratio_le_exp (w : Fin n → Ω → ℝ)
    (hw : ∀ i b, 0 ≤ w i b) (hw' : ∀ i, ∑ b, w i b = 1)
    (E : ι → (Fin n → Ω) → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ i, HasScope (E i) (scope i)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2)
    (hf : ∀ i, eventMass w (E i) ≤ q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (D W : Finset ι) (hDW : D ⊆ W) :
    eventMass w (avoidProp E D) / eventMass w (avoidProp E W) ≤
      Real.exp (2 * ∑ i ∈ W \ D, q i) := by
  have hL := scoped_event_local_lemma w hw hw' E scope hs q
    (fun i => ⟨(hq i).1, by linarith [(hq i).2]⟩) hf
  have hx (i : ι) : 0 < 1-q i := by linarith [(hq i).2]
  have hstep (S : Finset ι) (i : ι) (hi : i ∉ S) :
      (1-q i) * eventMass w (avoidProp E S) ≤ eventMass w (avoidProp E (insert i S)) := by
    rw [eventMass_Avoid_insert]
    have h := hL S i hi
    linarith
  have hchain := avoidance_chain (fun S => eventMass w (avoidProp E S)) q
    (fun i => (hx i).le) W (fun S i _ h => hstep S i h) D W hDW le_rfl
  have hpos : 0 < eventMass w (avoidProp E W) :=
    (Finset.prod_pos fun i _ => hx i).trans_le
      (avoidance_product_lower (fun S => eventMass w (avoidProp E S)) q
        (avoidMass_empty w hw' E) (fun i => (hx i).le) hstep W)
  have hprod : 0 < ∏ i ∈ W \ D, (1-q i) := Finset.prod_pos fun i _ => hx i
  calc
    _ ≤ ∏ i ∈ W \ D, (1-q i)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      apply (div_le_iff₀ hpos).2
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hprod).2 hchain
    _ ≤ _ := inv_avoid_weights_le_exp _ q (fun i _ => hq i)

#print axioms avoidance_ratio_le_exp
#print axioms scoped_conditional_exp_moment
#print axioms scoped_conditional_product
#print axioms event_product_inflation
end
end BoundedReadFourier
