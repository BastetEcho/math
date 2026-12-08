import Supporting.BandTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def flipBit {n : ℕ} (x : Assignment n) (i : Fin n) : Assignment n :=
  Function.update x i (!x i)

def conflictVars {n : ℕ} (c d : Clause n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ b, c v = some b ∧ d v = some (!b))

theorem flipBit_at {n : ℕ} (x : Assignment n) (i : Fin n) :
    flipBit x i i = !x i := by simp [flipBit]

theorem flipBit_away {n : ℕ} (x : Assignment n) (i j : Fin n) (h : j ≠ i) :
    flipBit x i j = x j := by simp [flipBit, h]

theorem clause_scope_some {n : ℕ} (c : Clause n) (v : Fin n) :
    v ∈ clauseScope c ↔ ∃ b, c v = some b := by
  cases h : c v <;> simp [clauseScope, h]

theorem flip_destroys_own {n : ℕ} (c : Clause n) (x : Assignment n) (i : Fin n)
    (hi : i ∈ clauseScope c) (hm : Clause.Matches c x) :
    ¬Clause.Matches c (flipBit x i) := by
  obtain ⟨b, hb⟩ := (clause_scope_some c i).mp hi
  intro hf
  have h₁ := hm i b hb
  have h₂ := hf i b hb
  rw [flipBit_at, h₁] at h₂
  cases b <;> contradiction

theorem flipped_match_conflicts_subset {n : ℕ} (c d : Clause n) (x : Assignment n) (i : Fin n)
    (hc : Clause.Matches c x) (hd : Clause.Matches d (flipBit x i)) :
    conflictVars c d ⊆ {i} := by
  intro j hj
  have hh : ∃ b, c j = some b ∧ d j = some (!b) := by
    simpa only [conflictVars, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  obtain ⟨b, hb, hb'⟩ := hh
  rw [Finset.mem_singleton]
  by_contra h
  have h₁ := hc j b hb
  have h₂ := hd j (!b) hb'
  rw [flipBit_away _ _ _ h, h₁] at h₂
  cases b <;> contradiction

theorem flipped_match_shared_is_conflict {n : ℕ} (c d : Clause n) (x : Assignment n) (i : Fin n)
    (hi : i ∈ clauseScope c) (hi' : i ∈ clauseScope d)
    (hc : Clause.Matches c x) (hd : Clause.Matches d (flipBit x i)) :
    conflictVars c d = {i} := by
  refine Finset.Subset.antisymm (flipped_match_conflicts_subset c d x i hc hd) ?_
  rw [Finset.singleton_subset_iff]
  obtain ⟨b, hb⟩ := (clause_scope_some c i).mp hi
  obtain ⟨b', hb'⟩ := (clause_scope_some d i).mp hi'
  have h₁ := hc i b hb
  have h₂ := hd i b' hb'
  rw [flipBit_at, h₁] at h₂
  subst b'
  cases b <;> simp [conflictVars, hb, hb']

theorem flip_destroys_shared_unless_single_conflict {n : ℕ} (c d : Clause n)
    (x : Assignment n) (i : Fin n) (hi : i ∈ clauseScope c) (hi' : i ∈ clauseScope d)
    (hc : Clause.Matches c x) (hconf : conflictVars c d ≠ {i}) :
    ¬Clause.Matches d (flipBit x i) := fun hd =>
  hconf (flipped_match_shared_is_conflict c d x i hi hi' hc hd)

def restrictOutside {n : ℕ} (d : Clause n) (S : Finset (Fin n)) : Clause n :=
  fun j => if j ∈ S then none else d j

theorem flipped_match_implies_exterior {n : ℕ} (c d : Clause n) (x : Assignment n) (i : Fin n)
    (hi : i ∈ clauseScope c) (hd : Clause.Matches d (flipBit x i)) :
    Clause.Matches (restrictOutside d (clauseScope c)) x := by
  intro j b hb
  by_cases hj : j ∈ clauseScope c
  · simp [restrictOutside, hj] at hb
  · have hne : j ≠ i := fun e => hj (e ▸ hi)
    have hv : d j = some b := by simpa [restrictOutside, hj] using hb
    simpa only [flipBit_away _ _ _ hne] using hd j b hv

def retainedClause {ι : Type*} (Γ : ι → Finset ι) (a : ι → ℝ) (γ : ℝ) (i : ι) : Prop :=
  ∀ j ∈ Γ i, (1-γ)*a i ≤ a j

theorem sum_discarded_pivotal_cost {ι : Type*} [Fintype ι]
    (Γ : ι → Finset ι) (a : ι → ℝ) (K A γ : ℝ)
    (hA : 0 ≤ A) (_hK : 0 ≤ K) (hγ : 0 < γ)
    (ha : ∀ i, A ≤ a i)
    (hdeg : ∀ i, ((Γ i).card : ℝ) ≤ K*a i)
    (hsym : ∀ i j, j ∈ Γ i → i ∈ Γ j) :
    (∑ i ∈ Finset.univ.filter (fun j => ¬retainedClause Γ a γ j),
        a i*Real.exp (-a i)) ≤
      (K*(2/γ)*Real.exp (-γ*A/2))*(∑ i, a i*Real.exp (-a i)) := by
  let V := Finset.univ.filter (fun j => ¬retainedClause Γ a γ j)
  have hex (i : ι) (hi : i ∈ V) : ∃ j, j ∈ Γ i ∧ a j < (1-γ)*a i := by
    by_contra hh
    apply (Finset.mem_filter.mp hi).2
    intro j hj
    exact le_of_not_gt (fun h => hh ⟨j, hj, h⟩)
  let f (i : ι) := if h : i ∈ V then Classical.choose (hex i h) else i
  have hf (i : ι) (hi : i ∈ V) : f i ∈ Γ i ∧ a (f i) < (1-γ)*a i := by
    simpa only [f, dif_pos hi] using Classical.choose_spec (hex i hi)
  let F (j : ι) := V.filter (fun i => f i=j)
  have hF (j : ι) : F j ⊆ Γ j := fun i hi =>
    (Finset.mem_filter.mp hi).2 ▸ hsym i (f i) (hf i (Finset.mem_filter.mp hi).1).1
  have hcard (j : ι) : ((F j).card : ℝ) ≤ K*a j := by
    refine le_trans ?_ (hdeg j)
    exact_mod_cast Finset.card_le_card (hF j)
  let W (i : ι) := a i*Real.exp (-a i)
  let C := (2/γ)*Real.exp (-γ*A/2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (j : ι) : (∑ i ∈ F j, W i) ≤ K*C*W j := by
    have ht (i : ι) (hi : i ∈ F j) : W i ≤ C*Real.exp (-a j) := by
      have hd := hf i (Finset.mem_filter.mp hi).1
      rw [(Finset.mem_filter.mp hi).2] at hd
      have hcost : -a i ≤ -γ*a i-a j := by linarith [hd.2]
      have han : 0 ≤ a i := hA.trans (ha i)
      have hscale : a i ≤ (2/γ)*Real.exp (γ*a i/2) := by
        have he := Real.add_one_le_exp (γ*a i/2)
        rw [show (2/γ)*Real.exp (γ*a i/2) = (2*Real.exp (γ*a i/2))/γ by ring]
        exact (le_div_iff₀ hγ).mpr (by nlinarith)
      calc
        _ ≤ a i * Real.exp (-γ*a i-a j) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) han
        _ = (a i*Real.exp (-γ*a i))*Real.exp (-a j) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        _ ≤ (2/γ)*Real.exp (-γ*a i/2)*Real.exp (-a j) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc
            _ ≤ ((2/γ)*Real.exp (γ*a i/2))*Real.exp (-γ*a i) :=
              mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg _)
            _ = _ := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (ha i) hγ.le])
    calc
      _ ≤ ∑ _i ∈ F j, C*Real.exp (-a j) := Finset.sum_le_sum ht
      _ = ((F j).card : ℝ)*(C*Real.exp (-a j)) := by simp [nsmul_eq_mul]
      _ ≤ (K*a j)*(C*Real.exp (-a j)) :=
        mul_le_mul_of_nonneg_right (hcard j) (by positivity)
      _ = _ := by unfold W; ring
  have hsum : (∑ i ∈ V, W i) = ∑ j, ∑ i ∈ F j, W i := by
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [eq_comm]
  change (∑ i ∈ V, W i) ≤ (K*(2/γ)*Real.exp (-γ*A/2))*∑ i, W i
  rw [show K*(2/γ)*Real.exp (-γ*A/2) = K*C by unfold C; ring]
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => hb j)

def sharedLiteralCost {n : ℕ} (p : Fin n → ℝ) (c d : Clause n) : ℝ :=
  ∑ v ∈ clauseScope c ∩ clauseScope d, literalCost (p v) (c v)

def designatedStrong {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (θ : ℝ) (j : Fin m) : Finset (Fin m) :=
  (overlapNeighbors (fun j => clauseScope (d j)) j).filter (fun i =>
    (1-θ)*clauseCost p (d j) < sharedLiteralCost p (d j) (d i))

def candidateBits {n m : ℕ} (d : Fin m → Clause n) (j : Fin m)
    (strong : Finset (Fin m)) : Finset (Fin n) :=
  (clauseScope (d j)).filter (fun v =>
    ∀ i ∈ strong, v ∈ clauseScope (d i) ∧ conflictVars (d j) (d i) ≠ {v})

theorem candidateBits_avoids_strong {n m : ℕ} (d : Fin m → Clause n) (j : Fin m)
    (strong : Finset (Fin m)) (v : Fin n) (hv : v ∈ candidateBits d j strong)
    (x : Assignment n) (hx : Clause.Matches (d j) x) (i : Fin m) (hi : i ∈ strong) :
    ¬ Clause.Matches (d i) (flipBit x v) := by
  have hs : v ∈ clauseScope (d j) ∧
      ∀ l ∈ strong, v ∈ clauseScope (d l) ∧ conflictVars (d j) (d l) ≠ {v} := by
    simpa only [candidateBits, Finset.mem_filter] using hv
  exact flip_destroys_shared_unless_single_conflict _ _ _ _ hs.1 (hs.2 i hi).1 hx (hs.2 i hi).2

theorem sum_biUnion_pivotal_le {ι υ : Type*} [DecidableEq ι] [DecidableEq υ]
    (V : Finset ι) (F : ι → Finset υ) (g : υ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ V.biUnion F, g i) ≤ ∑ j ∈ V, ∑ i ∈ F j, g i := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert j V hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have h := Finset.sum_union_inter (s₁ := F j) (s₂ := V.biUnion F) (f := g)
    have h' : 0 ≤ ∑ i ∈ F j ∩ V.biUnion F, g i := Finset.sum_nonneg fun i _ => hg i
    linarith

theorem sum_literalCost_scope {n : ℕ} (p : Fin n → ℝ) (c : Clause n) :
    (∑ i ∈ clauseScope c, literalCost (p i) (c i)) = clauseCost p c := by
  unfold clauseCost clauseScope
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases hc : c i <;> simp [literalCost, literalMass]

theorem literalCost_nonneg_of_bounds {p η : ℝ} (hη : 0 < η) (_hη' : η ≤ 1/2)
    (hp : η ≤ p ∧ p ≤ 1-η) (l : Option Bool) : 0 ≤ literalCost p l := by
  cases l with
  | none => simp [literalCost, literalMass]
  | some b =>
    have hm := bounds_bitMass hp b
    change 0 ≤ -Real.log (bitMass p b)
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hm.1]) (by linarith [hm.2]))

theorem literalCost_upper_of_bounds {p η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (hp : η ≤ p ∧ p ≤ 1-η) (l : Option Bool) : literalCost p l ≤ -Real.log η := by
  cases l with
  | none =>
    have hh : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη.le (by linarith))
    simpa [literalCost, literalMass] using hh
  | some b => exact literal_cost_upper hη hp b

theorem overlap_budget_sum {n m r : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (hread : ReadAtMost d r) (j : Fin m) (U : Finset (Fin m))
    (hn : ∀ v, 0 ≤ literalCost (p v) (d j v)) :
    (∑ i ∈ U, sharedLiteralCost p (d j) (d i)) ≤ (r : ℝ)*clauseCost p (d j) := by
  let w := fun v => literalCost (p v) (d j v)
  have he (i : Fin m) : sharedLiteralCost p (d j) (d i) =
      ∑ v ∈ clauseScope (d j), if v ∈ clauseScope (d i) then w v else 0 := by
    unfold sharedLiteralCost
    rw [← Finset.sum_filter]
    congr 1
  simp_rw [he]
  rw [Finset.sum_comm, ← sum_literalCost_scope]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hcard : (U.filter (fun i => v ∈ clauseScope (d i))).card ≤ r := by
    apply le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    simpa [clauseScope] using hread v
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hn v)

theorem candidateBits_mass {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n) (j : Fin m)
    (strong : Finset (Fin m)) (θ C : ℝ)
    (hn : ∀ v, 0 ≤ literalCost (p v) (d j v))
    (hC : ∀ v, literalCost (p v) (d j v) ≤ C)
    (hC₀ : 0 ≤ C)
    (hs : ∀ i ∈ strong, (1-θ)*clauseCost p (d j) ≤ sharedLiteralCost p (d j) (d i)) :
    clauseCost p (d j) - (strong.card : ℝ)*(θ*clauseCost p (d j)+C) ≤
      ∑ v ∈ candidateBits d j strong, literalCost (p v) (d j v) := by
  let S := clauseScope (d j)
  let w := fun v => literalCost (p v) (d j v)
  let Miss (i : Fin m) := S \ clauseScope (d i)
  let Blame (i : Fin m) := S.filter (fun v => conflictVars (d j) (d i) = {v})
  have hm (i : Fin m) (hi : i ∈ strong) : (∑ v ∈ Miss i, w v) ≤ θ*clauseCost p (d j) := by
    have h := Finset.sum_union_inter (s₁ := Miss i) (s₂ := S ∩ clauseScope (d i)) (f := w)
    have he : Miss i ∪ (S ∩ clauseScope (d i)) = S := Finset.sdiff_union_inter _ _
    have hd : Disjoint (Miss i) (S ∩ clauseScope (d i)) := Finset.disjoint_sdiff_inter _ _
    rw [he, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sum_empty, add_zero, sum_literalCost_scope] at h
    have hh := hs i hi
    change (1-θ)*clauseCost p (d j) ≤ (∑ v ∈ S ∩ clauseScope (d i), w v) at hh
    linarith
  have hb (i : Fin m) : (∑ v ∈ Blame i, w v) ≤ C := by
    have hcard : (Blame i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have h₁ : conflictVars (d j) (d i) = {x} := (Finset.mem_filter.mp hx).2
      have h₂ : conflictVars (d j) (d i) = {y} := (Finset.mem_filter.mp hy).2
      simpa using h₁.symm.trans h₂
    calc
      _ ≤ ∑ _v ∈ Blame i, C := Finset.sum_le_sum (fun v _ => hC v)
      _ = ((Blame i).card : ℝ)*C := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : ((Blame i).card : ℝ) ≤ 1) hC₀
  let bad := S \ candidateBits d j strong
  have hsub : bad ⊆ strong.biUnion (fun i => Miss i ∪ Blame i) := by
    intro v hv
    obtain ⟨hvS, hvbad⟩ := Finset.mem_sdiff.mp hv
    have h : ¬∀ i ∈ strong, v ∈ clauseScope (d i) ∧ conflictVars (d j) (d i) ≠ {v} := by
      intro h
      apply hvbad
      simpa only [candidateBits, Finset.mem_filter] using And.intro hvS h
    push Not at h
    obtain ⟨i, hi, hvbad'⟩ := h
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hi, ?_⟩
    by_cases hv' : v ∈ clauseScope (d i)
    · exact Finset.mem_union_right _ (by simp [Blame, hvS, hvbad' hv'])
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS,hv'⟩)
  have hsum : (∑ v ∈ bad, w v) ≤ (strong.card : ℝ)*(θ*clauseCost p (d j)+C) := by
    calc
      _ ≤ ∑ v ∈ strong.biUnion (fun i => Miss i ∪ Blame i), w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hn v)
      _ ≤ ∑ i ∈ strong, ∑ v ∈ Miss i ∪ Blame i, w v := sum_biUnion_pivotal_le _ _ _ hn
      _ ≤ ∑ i ∈ strong, (θ*clauseCost p (d j)+C) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.sum_union_inter (s₁ := Miss i) (s₂ := Blame i) (f := w)
        have h₀ : 0 ≤ ∑ v ∈ Miss i ∩ Blame i, w v := Finset.sum_nonneg (fun v _ => hn v)
        linarith [hm i hi, hb i]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hsplit := Finset.sum_union_inter (s₁ := bad) (s₂ := candidateBits d j strong) (f := w)
  have hsub' : candidateBits d j strong ⊆ S := Finset.filter_subset _ _
  have hd : Disjoint bad (candidateBits d j strong) := Finset.sdiff_disjoint
  rw [show bad ∪ candidateBits d j strong = S from Finset.sdiff_union_of_subset hsub',
    Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sum_empty, add_zero, sum_literalCost_scope] at hsplit
  linarith

theorem candidateBits_card {n m r : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (hread : ReadAtMost d r) (j : Fin m) (θ C : ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1/2) (hθr : (2*(r:ℝ))*θ ≤ 1/4)
    (hA : 8*(r:ℝ)*C ≤ clauseCost p (d j))
    (ha : 0 < clauseCost p (d j))
    (hC₀ : 0 ≤ C)
    (hn : ∀ v, 0 ≤ literalCost (p v) (d j v))
    (hC : ∀ v, literalCost (p v) (d j v) ≤ C) :
    clauseCost p (d j) / 2 ≤
      ((candidateBits d j (designatedStrong p d θ j)).card : ℝ)*C := by
  let S := designatedStrong p d θ j
  let a := clauseCost p (d j)
  have hS (i : Fin m) (hi : i ∈ S) : (1-θ)*a ≤ sharedLiteralCost p (d j) (d i) :=
    ((Finset.mem_filter.mp hi).2).le
  have hcount : (S.card : ℝ) ≤ 2*(r:ℝ) := by
    have h₁ : (S.card : ℝ)*(1/2*a) ≤ ∑ i ∈ S, sharedLiteralCost p (d j) (d i) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun i hi => (by nlinarith [hθ.2,ha.le] :
        1/2*a ≤ (1-θ)*a).trans (hS i hi))
    have hh := h₁.trans (overlap_budget_sum p d hread j S hn)
    have h₂ : (S.card : ℝ)*a ≤ (2*(r:ℝ))*a := by linarith
    exact (mul_le_mul_iff_left₀ ha).mp h₂
  have hh := candidateBits_mass p d j S θ C hn hC hC₀ hS
  have hbudget : (S.card : ℝ)*(θ*a+C) ≤ a/2 := by
    calc
      _ ≤ (2*(r:ℝ))*(θ*a+C) := mul_le_mul_of_nonneg_right hcount (by positivity [hθ.1, ha])
      _ ≤ a/2 := by
        have hp := mul_le_mul_of_nonneg_right hθr ha.le
        linarith
  have hlow : a/2 ≤ ∑ v ∈ candidateBits d j S, literalCost (p v) (d j v) := by
    change a-(S.card:ℝ)*(θ*a+C) ≤ _ at hh
    linarith
  refine hlow.trans ?_
  calc
    _ ≤ ∑ _v ∈ candidateBits d j S, C := Finset.sum_le_sum (fun v _ => hC v)
    _ = _ := by simp [nsmul_eq_mul, S]

theorem restrictOutside_scope {n : ℕ} (d : Clause n) (S : Finset (Fin n)) :
    clauseScope (restrictOutside d S) = clauseScope d \ S := by
  apply Finset.ext
  intro i
  rw [clause_scope_some, Finset.mem_sdiff, clause_scope_some]
  by_cases hi : i ∈ S <;> simp [restrictOutside, hi]

theorem restrictOutside_cost {n : ℕ} (p : Fin n → ℝ) (d : Clause n) (S : Finset (Fin n)) :
    clauseCost p (restrictOutside d S) =
      ∑ v ∈ clauseScope d \ S, literalCost (p v) (d v) := by
  rw [← sum_literalCost_scope, restrictOutside_scope]
  apply Finset.sum_congr rfl
  intro v hv
  simp [restrictOutside, (Finset.mem_sdiff.mp hv).2]

theorem literal_eq_of_no_conflict {n : ℕ} (c d : Clause n) (v : Fin n)
    (hc : v ∈ clauseScope c) (hd : v ∈ clauseScope d) (h : v ∉ conflictVars c d) :
    c v = d v := by
  obtain ⟨b,hb⟩ := (clause_scope_some c v).mp hc
  obtain ⟨b',hb'⟩ := (clause_scope_some d v).mp hd
  rw [hb,hb']
  by_contra hn
  have hh : b' = !b := by
    cases b <;> cases b' <;> simp_all
  apply h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b,hb,hh ▸ hb'⟩⟩

theorem exterior_cost_lower {n : ℕ} (p : Fin n → ℝ) (c d : Clause n) (C : ℝ)
    (hC₀ : 0 ≤ C) (hC : ∀ v, literalCost (p v) (d v) ≤ C)
    (hn : ∀ v, 0 ≤ literalCost (p v) (c v)) (hconf : (conflictVars c d).card ≤ 1) :
    clauseCost p d - sharedLiteralCost p c d - C ≤
      clauseCost p (restrictOutside d (clauseScope c)) := by
  let T := clauseScope c ∩ clauseScope d
  have hcost : (∑ v ∈ T, literalCost (p v) (d v)) ≤ sharedLiteralCost p c d + C := by
    unfold sharedLiteralCost
    have hh : (∑ v ∈ T, literalCost (p v) (d v)) ≤
        ∑ v ∈ T, (literalCost (p v) (c v) + if v ∈ conflictVars c d then C else 0) := by
      apply Finset.sum_le_sum
      intro v hv
      by_cases h : v ∈ conflictVars c d
      · simp [h]; linarith [hC v, hn v]
      · rw [if_neg h, add_zero, literal_eq_of_no_conflict c d v
          (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2 h]
    rw [Finset.sum_add_distrib] at hh
    refine hh.trans (add_le_add le_rfl ?_)
    rw [← Finset.sum_filter]
    have hsub : T.filter (fun v => v ∈ conflictVars c d) ⊆ conflictVars c d :=
      fun v hv => (Finset.mem_filter.mp hv).2
    calc
      _ ≤ ∑ _v ∈ conflictVars c d, C :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hC₀)
      _ = ((conflictVars c d).card : ℝ)*C := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hconf : ((conflictVars c d).card : ℝ) ≤ 1) hC₀
  rw [restrictOutside_cost]
  have hsplit := Finset.sum_union_inter (s₁ := clauseScope d \ clauseScope c)
    (s₂ := clauseScope d ∩ clauseScope c) (f := fun v => literalCost (p v) (d v))
  have hd := Finset.disjoint_sdiff_inter (clauseScope d) (clauseScope c)
  rw [Finset.sdiff_union_inter, Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sum_empty,
    add_zero, sum_literalCost_scope, Finset.inter_comm] at hsplit
  linarith

def farNeighbors {n m : ℕ} (d : Fin m → Clause n) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i ≠ j ∧ Disjoint (clauseScope (d j)) (clauseScope (d i)))

def weakThreats {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (θ : ℝ) (j : Fin m) : Finset (Fin m) :=
  (overlapNeighbors (fun j => clauseScope (d j)) j).filter (fun i =>
    sharedLiteralCost p (d j) (d i) ≤ (1-θ)*clauseCost p (d j) ∧
      (conflictVars (d j) (d i)).card ≤ 1)

theorem eventMass_union_finset_pivotal {ι : Type*} {n : ℕ} (w : Fin n → Bool → ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (J : Finset ι) (E : ι → Assignment n → Prop) :
    eventMass w (fun x => ∃ j ∈ J, E j x) ≤ ∑ j ∈ J, eventMass w (E j) := by
  unfold eventMass cubeMean
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hw i (x i))
  simp only
  split
  · rename_i hx
    obtain ⟨j,hj,he⟩ := hx
    have hs := Finset.single_le_sum (f := fun i => if E i x then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) hj
    simpa only [if_pos he] using hs
  · exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)

theorem eventMass_and_sub_and_not {n : ℕ} (w : Fin n → Bool → ℝ)
    (A B : Assignment n → Prop) :
    eventMass w (fun x => A x ∧ ¬B x) =
      eventMass w A - eventMass w (fun x => A x ∧ B x) := by
  unfold eventMass cubeMean
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb]

theorem true_to_false_by_weak_avoidance {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (θ : ℝ) (j : Fin m) (v : Fin n) (hv : v ∈ candidateBits d j (designatedStrong p d θ j))
    (x : Assignment n) (hm : Clause.Matches (d j) x)
    (hfar : avoidProp (fun i => Clause.Matches (d i)) (farNeighbors d j) x)
    (hweak : avoidProp (fun i => Clause.Matches (restrictOutside (d i) (clauseScope (d j))))
      (weakThreats p d θ j) x) :
    ¬Evaluates d (flipBit x v) := by
  have hv' : v ∈ clauseScope (d j) := by
    have h : candidateBits d j (designatedStrong p d θ j) ⊆ clauseScope (d j) :=
      Finset.filter_subset _ _
    exact h hv
  rintro ⟨i,hi⟩
  by_cases hij : i=j
  · subst i
    exact flip_destroys_own _ _ _ hv' hm hi
  by_cases hdis : Disjoint (clauseScope (d j)) (clauseScope (d i))
  · have hf : i ∈ farNeighbors d j := by
      simpa only [farNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hij hdis
    apply hfar i hf
    apply (clause_hasScope (d i) x (flipBit x v) _).mpr hi
    intro k hk
    exact (flipBit_away _ _ _ (fun e => Finset.disjoint_left.mp hdis hv' (by simpa only [← e] using hk))).symm
  have hnei : i ∈ overlapNeighbors (fun i => clauseScope (d i)) j := by
    simpa only [overlapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using And.intro hij hdis
  by_cases hs : (1-θ)*clauseCost p (d j) < sharedLiteralCost p (d j) (d i)
  · apply candidateBits_avoids_strong d j _ v hv x hm i _ hi
    simpa only [designatedStrong, Finset.mem_filter] using And.intro hnei hs
  have hconf : (conflictVars (d j) (d i)).card ≤ 1 := by
    simpa using Finset.card_le_card (flipped_match_conflicts_subset _ _ x v hm hi)
  have hw : i ∈ weakThreats p d θ j := by
    simpa only [weakThreats, Finset.mem_filter] using And.intro hnei
      (And.intro (le_of_not_gt hs) hconf)
  exact hweak i hw (flipped_match_implies_exterior _ _ x v hv' hi)

theorem pivotal_candidate_mass_from_weak_probability {n m : ℕ}
    (p : Fin n → ℝ) (d : Fin m → Clause n) (θ : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (j : Fin m)
    (v : Fin n) (hv : v ∈ candidateBits d j (designatedStrong p d θ j))
    (hbound : let w := fun i => bitMass (p i)
      let Far := avoidProp (fun i => Clause.Matches (d i)) (farNeighbors d j)
      (∑ i ∈ weakThreats p d θ j, eventMass w
        (fun x => Far x ∧ Clause.Matches (restrictOutside (d i) (clauseScope (d j))) x))
      ≤ eventMass w Far / 2) :
    let w := fun i => bitMass (p i)
    let β := eventMass w (avoidProp (fun i => Clause.Matches (d i)) Finset.univ)
    β / 2 * eventMass w (Clause.Matches (d j)) ≤
      eventMass w (fun x => Clause.Matches (d j) x ∧ ¬Evaluates d (flipBit x v)) := by
  dsimp only at hbound ⊢
  let w := fun i => bitMass (p i)
  have hw : ∀ i b, 0 ≤ w i b := biased_bit_nonneg hp
  let σ := fun i => clauseScope (d i)
  let E := fun i => Clause.Matches (d i)
  let F := farNeighbors d j
  let T := weakThreats p d θ j
  let X := fun i => restrictOutside (d i) (σ j)
  let XF := fun i => Clause.Matches (X i)
  let A := avoidProp E F
  let H := fun x => ∃ i ∈ T, XF i x
  let B := fun x => A x ∧ ¬H x
  have hAB : eventMass w (fun x => A x ∧ H x) ≤ eventMass w A / 2 := by
    have he : (fun x => A x ∧ H x) = (fun x => ∃ i ∈ T, A x ∧ XF i x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨hA,i,hi,hX⟩
        exact ⟨i,hi,hA,hX⟩
      · rintro ⟨i,hi,hA,hX⟩
        exact ⟨hA,i,hi,hX⟩
    rw [he]
    exact (eventMass_union_finset_pivotal w hw T _).trans hbound
  have hB : eventMass w A / 2 ≤ eventMass w B := by
    unfold B
    rw [eventMass_and_sub_and_not]
    linarith
  have hF : Disjoint (σ j) (F.biUnion σ) := by
    apply Finset.disjoint_left.mpr
    intro i hi hF
    obtain ⟨l,hl,hli⟩ := Finset.mem_biUnion.mp hF
    have h' : l ≠ j ∧ Disjoint (σ j) (σ l) := by
      simpa only [F, farNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, σ] using hl
    exact Finset.disjoint_left.mp h'.2 hi hli
  have hT : Disjoint (σ j) (T.biUnion (fun i => clauseScope (X i))) := by
    apply Finset.disjoint_left.mpr
    intro i hi hT
    obtain ⟨l,_,hli⟩ := Finset.mem_biUnion.mp hT
    rw [show clauseScope (X l) = σ l \ σ j from restrictOutside_scope _ _] at hli
    exact (Finset.mem_sdiff.mp hli).2 hi
  have hScope : HasScope B ((F.biUnion σ) ∪ T.biUnion (fun i => clauseScope (X i))) := by
    intro x y hxy
    have hA := avoidProp_hasScope E σ (fun i => clause_hasScope (d i)) F x y
      (fun i hi => hxy i (Finset.mem_union_left _ hi))
    have hH : H x ↔ H y := by
      have hX (l : Fin m) (hl : l ∈ T) : XF l x ↔ XF l y :=
        clause_hasScope (X l) x y (fun i hi =>
          hxy i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,hi⟩)))
      constructor
      · rintro ⟨l,hl,h⟩
        exact ⟨l,hl,(hX l hl).mp h⟩
      · rintro ⟨l,hl,h⟩
        exact ⟨l,hl,(hX l hl).mpr h⟩
    exact and_congr hA (not_congr hH)
  have hind := eventMass_and_of_disjoint w (fun i => bitMass_sum (p i)) (E j) B (σ j) _
    (Finset.disjoint_union_right.mpr ⟨hF,hT⟩) (clause_hasScope (d j)) hScope
  have hβ : eventMass w (avoidProp E Finset.univ) ≤ eventMass w A := by
    apply eventMass_mono w hw
    intro x h i hi
    exact h i (Finset.mem_univ _)
  change eventMass w (avoidProp E Finset.univ)/2 * eventMass w (E j) ≤ _
  calc
    _ ≤ eventMass w (E j)*eventMass w B := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hβ (by norm_num)).trans hB)
        (eventMass_nonneg w hw (E j))
    _ = eventMass w (fun x => E j x ∧ B x) := hind.symm
    _ ≤ _ := by
      apply eventMass_mono w hw
      intro x hx
      exact ⟨hx.1, true_to_false_by_weak_avoidance p d θ j v hv x hx.1 hx.2.1
        (fun i hi he => hx.2.2 ⟨i,hi,he⟩)⟩

/-- Event masses from matching clauses can overcount a pivotal flip by at most the read bound. -/
theorem sum_pivotal_witnesses_le_read {n m r : ℕ}
    (w : Fin n → Bool → ℝ) (hw : ∀ i b, 0 ≤ w i b)
    (d : Fin m → Clause n) (hr : ReadAtMost d r)
    (J : Finset (Fin m)) (V : Fin m → Finset (Fin n))
    (hV : ∀ j, V j ⊆ clauseScope (d j)) :
    (∑ j ∈ J, ∑ v ∈ V j,
      eventMass w (fun x => Clause.Matches (d j) x ∧ ¬Evaluates d (flipBit x v))) ≤
      (r:ℝ) * ∑ v, eventMass w (fun x => Evaluates d x ∧ ¬Evaluates d (flipBit x v)) := by
  let E (j : Fin m) (v : Fin n) (x : Assignment n) :=
    Clause.Matches (d j) x ∧ ¬Evaluates d (flipBit x v)
  have hs : (∑ j ∈ J, ∑ v ∈ V j, eventMass w (E j v)) =
      ∑ v, ∑ j ∈ J.filter (fun j => v ∈ V j), eventMass w (E j v) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  change (∑ j ∈ J, ∑ v ∈ V j, eventMass w (E j v)) ≤ _
  rw [hs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  unfold eventMass cubeMean
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => hw i (x i)))
  let T := (J.filter (fun j => v ∈ V j)).filter (fun j => E j v x)
  have ht : (∑ j ∈ J.filter (fun j => v ∈ V j), (if E j v x then (1:ℝ) else 0)) =
      (T.card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [T]
  have hT : T.card ≤ r := by
    apply (Finset.card_le_card ?_).trans (hr v)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (hV j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)).2⟩
  simp only
  refine Eq.trans_le ?_ (show (T.card:ℝ) ≤ _ from ?_)
  · refine (Finset.sum_congr rfl ?_).trans ht
    intro j _
    by_cases hj : E j v x <;> simp [hj]
  split
  · simpa using (show (T.card:ℝ) ≤ r by exact_mod_cast hT)
  · rename_i hx
    have hempty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := (Finset.mem_filter.mp hj).2
      exact hx ⟨⟨j,he.1⟩,he.2⟩
    simp [hempty]

#print axioms sum_pivotal_witnesses_le_read

theorem count_clauses_touching_scope {n m r : ℕ} (d : Fin m → Clause n)
    (hr : ReadAtMost d r) (s : Finset (Fin n)) :
    (Finset.univ.filter (fun j : Fin m => ¬Disjoint s (clauseScope (d j)))).card
      ≤ r*s.card := by
  let touches (v : Fin n) := Finset.univ.filter (fun j : Fin m => v ∈ clauseScope (d j))
  calc
    _ ≤ (s.biUnion touches).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨v,hv,hjv⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjv⟩⟩
    _ ≤ ∑ v ∈ s, (touches v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ s, r := Finset.sum_le_sum (fun v _ => by
      simpa only [touches, clauseScope, Finset.mem_filter, Finset.mem_univ, true_and] using hr v)
    _ = _ := by simp [mul_comm]

/-- For a clause restricted to outside coordinates, conditioning on far avoidance
costs at most half of its log-probability when local-lemma weights are small. -/
theorem clause_mass_given_avoidance_le_exp {n m r : ℕ}
    (p : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (hr : ReadAtMost d r)
    (q : Fin m → ℝ) (Q : ℝ) (hQ : 0 ≤ Q ∧ Q ≤ 1/2)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q)
    (hsmall : 2*((r:ℝ)/(-Real.log (1-η)))*Q ≤ 1/2)
    (hf : ∀ i, eventMass (fun i => bitMass (p i)) (Clause.Matches (d i)) ≤
      q i * ∏ j ∈ overlapNeighbors (fun j => clauseScope (d j)) i, (1-q j))
    (c : Clause n) (F : Finset (Fin m)) :
    let w := fun i => bitMass (p i)
    let Far := avoidProp (fun i => Clause.Matches (d i)) F
    eventMass w (fun x => Far x ∧ Clause.Matches c x) ≤
      Real.exp (-clauseCost p c / 2) * eventMass w Far := by
  let w := fun i => bitMass (p i)
  let E := fun i => Clause.Matches (d i)
  let _ : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
  let σ := fun i => clauseScope (d i)
  let N := Finset.univ.filter (fun i => ¬Disjoint (clauseScope c) (σ i))
  let K := (r:ℝ)/(-Real.log (1-η))
  let u := clauseCost p c
  have hpos : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hu : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg _) hpos.le).trans (clause_cost_lower p c η hη hp)
  have hcard : ((F ∩ N).card:ℝ) ≤ K*u := by
    have h₁ : ((F ∩ N).card:ℝ) ≤ (r:ℝ)*(clauseScope c).card := by
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right : F ∩ N ⊆ N)).trans
        (count_clauses_touching_scope d hr (clauseScope c))
    apply h₁.trans
    dsimp [K]
    rw [div_mul_eq_mul_div]
    have hc := mul_le_mul_of_nonneg_left (clause_cost_lower p c η hη hp)
      (Nat.cast_nonneg (α := ℝ) r)
    exact (le_div_iff₀ hpos).mpr (by dsimp [u]; nlinarith only [hc])
  have hsum : (∑ i ∈ F ∩ N, q i) ≤ K*u*Q := by
    calc
      _ ≤ ∑ _i ∈ F ∩ N, Q := Finset.sum_le_sum (fun i _ => (hq i).2)
      _ = ((F ∩ N).card:ℝ)*Q := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hQ.1
  have hprod := inv_avoid_weights_le_exp (F ∩ N) q
      (fun i _ => ⟨(hq i).1,(hq i).2.trans hQ.2⟩)
  have hsum' : 2*(∑ i ∈ F ∩ N, q i) ≤ u/2 := by
    have h := mul_le_mul_of_nonneg_right hsmall hu
    change (2*K*Q)*u ≤ (1/2)*u at h
    linarith [show 2*(K*u*Q)=(2*K*Q)*u by ring]
  have hcond := scoped_event_conditional_bound w (biased_bit_nonneg (fun i => by
      have h := hp i
      constructor <;> linarith)) (fun i => bitMass_sum (p i)) E σ
    (fun i => clause_hasScope (d i)) q (fun i => ⟨(hq i).1, by linarith [(hq i).2,hQ.2]⟩)
    hf (Clause.Matches c) _ (clause_hasScope c) F
  rcases hcond with ⟨hFar,h⟩
  change eventMass w (fun x => Clause.Matches c x ∧ avoidProp E F x) /
      eventMass w (avoidProp E F) ≤ eventMass w (Clause.Matches c) / ∏ i ∈ F ∩ N, (1-q i) at h
  rw [clause_matching_probability_exp_cost p c η hη hp] at h
  rw [show Real.exp (-clauseCost p c) / (∏ i ∈ F ∩ N, (1-q i)) =
    Real.exp (-clauseCost p c) * ∏ i ∈ F ∩ N, (1-q i)⁻¹ by
      rw [div_eq_mul_inv, Finset.prod_inv_distrib]] at h
  have hf' := h.trans (mul_le_mul_of_nonneg_left
    (hprod.trans (Real.exp_le_exp.mpr hsum')) (Real.exp_nonneg (-u)))
  rw [← Real.exp_add, show -u + u/2 = -u/2 by ring] at hf'
  change eventMass w (fun x => avoidProp E F x ∧ Clause.Matches c x) ≤ _ 
  simpa only [and_comm] using (div_le_iff₀ hFar).mp hf'

#print axioms clause_mass_given_avoidance_le_exp

theorem weak_threat_mass_sum {n m r : ℕ}
    (p : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (hr : ReadAtMost d r)
    (q : Fin m → ℝ) (Q : ℝ) (hQ : 0 ≤ Q ∧ Q ≤ 1/2)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q)
    (hsmall : 2*((r:ℝ)/(-Real.log (1-η)))*Q ≤ 1/2)
    (hf : ∀ i, eventMass (fun i => bitMass (p i)) (Clause.Matches (d i)) ≤
      q i * ∏ j ∈ overlapNeighbors (fun j => clauseScope (d j)) i, (1-q j))
    (θ : ℝ) (j : Fin m)
    (hret : retainedClause (overlapNeighbors (fun i => clauseScope (d i)))
      (fun i => clauseCost p (d i)) (θ/2) j)
    (hcost : -Real.log η ≤ θ * clauseCost p (d j) / 4)
    (hbudget : ((r:ℝ)/(-Real.log (1-η)))*clauseCost p (d j)*
      Real.exp (-θ*clauseCost p (d j)/8) ≤ 1/2) :
    let w := fun i => bitMass (p i)
    let Far := avoidProp (fun i => Clause.Matches (d i)) (farNeighbors d j)
    (∑ i ∈ weakThreats p d θ j, eventMass w
        (fun x => Far x ∧ Clause.Matches (restrictOutside (d i) (clauseScope (d j))) x)) ≤
      eventMass w Far / 2 := by
  let a := clauseCost p (d j)
  let C := -Real.log η
  let K := (r:ℝ)/(-Real.log (1-η))
  let w := fun i => bitMass (p i)
  let Far := avoidProp (fun i => Clause.Matches (d i)) (farNeighbors d j)
  let T := weakThreats p d θ j
  dsimp only
  change (∑ i ∈ T, eventMass w
    (fun x => Far x ∧ Clause.Matches (restrictOutside (d i) (clauseScope (d j))) x)) ≤
    eventMass w Far / 2
  have h₀ : 0 ≤ eventMass w Far := eventMass_nonneg w
    (biased_bit_nonneg (fun i => by have h := hp i; constructor <;> linarith)) _
  have hT : T ⊆ overlapNeighbors (fun j => clauseScope (d j)) j := Finset.filter_subset _ _
  have hcount : (T.card:ℝ) ≤ K*a :=
    (by exact_mod_cast Finset.card_le_card hT : (T.card:ℝ) ≤ _).trans
      (clause_neighbor_cost_bound d hr p η hη hη' hp j)
  have hc : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hc₀ : 0 ≤ C := neg_nonneg.mpr (Real.log_nonpos hη.le (by linarith))
  calc
    _ ≤ ∑ _i ∈ T, Real.exp (-θ*a/8)*eventMass w Far := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hU : ∀ v, literalCost (p v) (d i v) ≤ C := by
        intro v
        cases hv : d i v with
        | none => simpa [hv,literalCost,literalMass] using hc₀
        | some b => simpa [hv,literalCost,literalMass,C] using literal_cost_upper hη (hp v) b
      have hL : ∀ v, 0 ≤ literalCost (p v) (d j v) := by
        intro v
        cases hv : d j v with
        | none => simp [literalCost,literalMass]
        | some b => exact hc.le.trans (literal_cost_lower hη (hp v) b)
      have hlower := exterior_cost_lower p (d j) (d i) C hc₀ hU hL hi'.2
      have hwidth := hret i (hT hi)
      have hshared : sharedLiteralCost p (d j) (d i) ≤ (1-θ)*a := hi'.1
      have hl : θ*a/4 ≤ clauseCost p (restrictOutside (d i) (clauseScope (d j))) := by
        change (1-θ/2)*a ≤ clauseCost p (d i) at hwidth
        change C ≤ θ*a/4 at hcost
        linarith
      exact (clause_mass_given_avoidance_le_exp p η hη hη' hp d hr q Q hQ hq hsmall hf _ _).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) h₀)
    _ = (T.card:ℝ)*(Real.exp (-θ*a/8)*eventMass w Far) := by simp [nsmul_eq_mul]
    _ ≤ (K*a)*(Real.exp (-θ*a/8)*eventMass w Far) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (Real.exp_nonneg _) h₀)
    _ = (K*a*Real.exp (-θ*a/8))*eventMass w Far := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hbudget h₀
      change (K*a*Real.exp (-θ*a/8))*eventMass w Far ≤ 1/2 * eventMass w Far at h
      linarith only [h]

#print axioms weak_threat_mass_sum
/-- The wide-clause pivotal bound, given quantitative width and local-lemma budgets. -/
theorem wide_dnf_oriented_pivotal_lower {n m r : ℕ}
    (p : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (hr : ReadAtMost d r)
    (A θ : ℝ) (hA : 0 < A) (hθ : 0 < θ ∧ θ ≤ 1/2)
    (hθr : 2*(r:ℝ)*θ ≤ 1/4)
    (hwidth : ∀ j, A ≤ clauseCost p (d j))
    (hwidth₁ : 8*(r:ℝ)*(-Real.log η) ≤ A)
    (hwidth₂ : -Real.log η ≤ θ*A/4)
    (hwidth₃ : ∀ a ≥ A, ((r:ℝ)/(-Real.log (1-η)))*a*Real.exp (-θ*a/8) ≤ 1/2)
    (hwidth₄ : ((r:ℝ)/(-Real.log (1-η)))*(2/(θ/2))*Real.exp (-(θ/2)*A/2) ≤ 1/2)
    (q : Fin m → ℝ) (Q : ℝ) (hQ : 0 ≤ Q ∧ Q ≤ 1/2)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q)
    (hsmall : 2*((r:ℝ)/(-Real.log (1-η)))*Q ≤ 1/2)
    (hf : ∀ i, eventMass (fun i => bitMass (p i)) (Clause.Matches (d i)) ≤
      q i * ∏ j ∈ overlapNeighbors (fun j => clauseScope (d j)) i, (1-q j)) :
    let w := fun i => bitMass (p i)
    let β := eventMass w (avoidProp (fun i => Clause.Matches (d i)) Finset.univ)
    β * (∑ j, clauseCost p (d j)*Real.exp (-clauseCost p (d j))) ≤
      (8*(-Real.log η)*(r:ℝ)) *
        ∑ v, eventMass w (fun x => Evaluates d x ∧ ¬Evaluates d (flipBit x v)) := by
  let w := fun i => bitMass (p i)
  let β := eventMass w (avoidProp (fun i => Clause.Matches (d i)) Finset.univ)
  let Γ := overlapNeighbors (fun i => clauseScope (d i))
  let a := fun i => clauseCost p (d i)
  let R := Finset.univ.filter (retainedClause Γ a (θ/2))
  let V := fun j => candidateBits d j (designatedStrong p d θ j)
  let C := -Real.log η
  let K := (r:ℝ)/(-Real.log (1-η))
  let M := fun j v => eventMass w (fun x => Clause.Matches (d j) x ∧ ¬Evaluates d (flipBit x v))
  let W := fun j => a j * Real.exp (-a j)
  let I := ∑ v, eventMass w (fun x => Evaluates d x ∧ ¬Evaluates d (flipBit x v))
  change β * (∑ j, W j) ≤ (8*C*(r:ℝ))*I
  have hbits : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    have h := hp i
    constructor <;> linarith
  have hw := biased_bit_nonneg hbits
  have hβ := eventMass_nonneg w hw (avoidProp (fun i => Clause.Matches (d i)) Finset.univ)
  have hc : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hC : 0 ≤ C := neg_nonneg.mpr (Real.log_nonpos hη.le (by linarith))
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) hc.le
  have hs (i j : Fin m) (hij : j ∈ Γ i) : i ∈ Γ j := by
    have h : j ≠ i ∧ ¬Disjoint (clauseScope (d i)) (clauseScope (d j)) := by
      simpa only [Γ,overlapNeighbors,Finset.mem_filter,Finset.mem_univ,true_and] using hij
    simpa only [Γ,overlapNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,disjoint_comm]
      using And.intro h.1.symm h.2
  have hdrop := sum_discarded_pivotal_cost Γ a K A (θ/2) hA.le hK (by linarith [hθ.1])
    hwidth (clause_neighbor_cost_bound d hr p η hη hη' hp) hs
  change (∑ j ∈ Finset.univ.filter (fun j => ¬retainedClause Γ a (θ/2) j), W j) ≤ _ at hdrop
  have htotal : 0 ≤ ∑ j, W j := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hA.le.trans (hwidth j)) (Real.exp_nonneg _))
  have hhalf : (∑ j, W j)/2 ≤ ∑ j ∈ R, W j := by
    have hadd := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := retainedClause Γ a (θ/2)) W
    change (∑ j ∈ R, W j) +
       (∑ j ∈ Finset.univ.filter (fun j => ¬retainedClause Γ a (θ/2) j), W j) =
       (∑ j, W j) at hadd
    have hh := mul_le_mul_of_nonneg_right hwidth₄ htotal
    change K*(2/(θ/2))*Real.exp (-(θ/2)*A/2) * (∑ j, W j) ≤ (1/2)*(∑ j,W j) at hh
    linarith only [hadd,hdrop,hh]
  have hj (j : Fin m) (hjR : j ∈ R) : β*W j ≤ 4*C*∑ v ∈ V j, M j v := by
    have hjcost : C ≤ θ*a j/4 := by
      have hh := mul_le_mul_of_nonneg_left (hwidth j) hθ.1.le
      linarith only [hh,hwidth₂]
    have hjweak := weak_threat_mass_sum p η hη hη' hp d hr q Q hQ hq hsmall hf θ j
      (Finset.mem_filter.mp hjR).2 hjcost (hwidth₃ _ (hwidth j))
    have hjprob (v : Fin n) (hv : v ∈ V j) :
        β/2 * Real.exp (-a j) ≤ M j v := by
      have hh := pivotal_candidate_mass_from_weak_probability p d θ hbits j v hv hjweak
      simpa only [clause_matching_probability_exp_cost p (d j) η hη hp] using hh
    have hL : ∀ v, 0 ≤ literalCost (p v) (d j v) := by
      intro v
      cases hv : d j v with
      | none => simp [literalCost,literalMass]
      | some b => exact hc.le.trans (literal_cost_lower hη (hp v) b)
    have hjcard := candidateBits_card p d hr j θ C ⟨hθ.1.le,hθ.2⟩ hθr
      (hwidth₁.trans (hwidth j)) (hA.trans_le (hwidth j)) hC hL
      (fun v => by
        cases hv : d j v with
        | none => simpa [hv,literalCost,literalMass] using hC
        | some b => simpa [hv,literalCost,literalMass,C] using literal_cost_upper hη (hp v) b)
    change a j/2 ≤ ((V j).card:ℝ)*C at hjcard
    have hbound := mul_le_mul_of_nonneg_right hjcard
      (mul_nonneg (div_nonneg hβ (show (0:ℝ) ≤ 2 by norm_num)) (Real.exp_nonneg (-a j)))
    have hsum := Finset.sum_le_sum (s := V j) (fun v hv => hjprob v hv)
    have hsum' : ((V j).card:ℝ)*(β/2 * Real.exp (-a j)) ≤ ∑ v ∈ V j, M j v := by
      simpa [nsmul_eq_mul] using hsum
    have hmul := mul_le_mul_of_nonneg_left hsum' hC
    unfold W
    linarith only [hbound,hmul]
  have hb := Finset.sum_le_sum (s := R) (fun j h => hj j h)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hb
  have hover := sum_pivotal_witnesses_le_read w hw d hr R V
    (fun j => Finset.filter_subset _ _)
  change (∑ j ∈ R, ∑ v ∈ V j, M j v) ≤ (r:ℝ)*I at hover
  have h₁ := mul_le_mul_of_nonneg_left hhalf hβ
  have h₂ := mul_le_mul_of_nonneg_left hover (show 0 ≤ 4*C by positivity)
  linarith only [h₁,hb,h₂]

#print axioms wide_dnf_oriented_pivotal_lower
open Filter in
open scoped Topology in
/-- The wide-clause lower bound with a threshold depending only on the read cap and bias bound. -/
theorem exists_wide_dnf_oriented_pivotal_lower (r : ℕ) (η : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
      (∀ i, η ≤ p i ∧ p i ≤ 1-η) → ReadAtMost d r →
      (∀ j, A ≤ clauseCost p (d j)) →
      let w := fun i => bitMass (p i)
      let β := eventMass w (avoidProp (fun i => Clause.Matches (d i)) Finset.univ)
      β * (∑ j, clauseCost p (d j)*Real.exp (-clauseCost p (d j))) ≤
        (8*(-Real.log η)*(r:ℝ)) *
          ∑ v, eventMass w (fun x => Evaluates d x ∧ ¬Evaluates d (flipBit x v)) := by
  obtain ⟨A₀,ε,hA₀,_,hε₁,hll⟩ := exists_clause_avoidance_weights r η (1/2) hη hη'
    (by norm_num) le_rfl
  let θ : ℝ := 1/(8*((r:ℝ)+1))
  let K : ℝ := (r:ℝ)/(-Real.log (1-η))
  let C := -Real.log η
  have hr₀ : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hθ₀ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1/2 := by
    dsimp [θ]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 8*((r:ℝ)+1))).mpr
    linarith
  have hθr : 2*(r:ℝ)*θ ≤ 1/4 := by
    dsimp [θ]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 8*((r:ℝ)+1))).mpr
    linarith
  have hK₀ : 0 ≤ K := div_nonneg hr₀ (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))).le
  let Q := min (1/2:ℝ) (1/(4*(K+1)))
  have hQ₀ : 0 < Q := by dsimp [Q]; positivity
  have hQ₁ : Q ≤ 1/2 := min_le_left _ _
  have hsmall : 2*K*Q ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 4*(K+1) by positivity)).mp (min_le_right (1/2:ℝ) (1/(4*(K+1))))
    nlinarith [hQ₀.le]
  have hexp (b : ℝ) (hb : 0 < b) :
      Tendsto (fun x : ℝ => Real.exp (-b*x)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hb)
    simpa only [Function.comp_def,id_eq,neg_mul] using h
  have hlimit₁ : Tendsto (fun x : ℝ => K*x*Real.exp (-θ*x/8)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (θ/8)
      (by positivity)).const_mul K
    rw [mul_zero] at h
    simpa only [Real.rpow_one, ← mul_assoc, show ∀ x : ℝ, -(θ/8)*x = -θ*x/8 from fun x => by ring] using h
  have hlimit₂ : Tendsto (fun x : ℝ => K*(2/(θ/2))*Real.exp (-(θ/2)*x/2)) atTop (𝓝 0) := by
    have h := (hexp (θ/4) (by positivity)).const_mul (K*(2/(θ/2)))
    rw [mul_zero] at h
    exact h.congr (fun x => by congr 2; ring)
  have hlimit₃ : Tendsto (fun x : ℝ => Real.exp (-x/2)) atTop (𝓝 0) := by
    exact (hexp (1/2) (by norm_num)).congr (fun x => by congr 1; ring)
  obtain ⟨A₁,hA₁⟩ := eventually_atTop.mp (hlimit₁.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨A₂,hA₂⟩ := eventually_atTop.mp (hlimit₂.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨A₃,hA₃⟩ := eventually_atTop.mp (hlimit₃.eventually_lt_const hQ₀)
  let A := max (max (max A₀ A₁) (max A₂ A₃)) (max (8*(r:ℝ)*C) (4*C/θ))
  have hbound₀ : A₀ ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hbound₁ : A₁ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hbound₂ : A₂ ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbound₃ : A₃ ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbound₄ : 8*(r:ℝ)*C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hbound₅ : 4*C/θ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 1 ≤ A := hA₀.trans hbound₀
  refine ⟨A,hA,?_⟩
  intro n m p d hp hr hwidth
  let a := fun j => clauseCost p (d j)
  let Γ := overlapNeighbors (fun j => clauseScope (d j))
  let q := cappedAvoidWeight Γ a ε
  obtain ⟨hq,hf,_,_⟩ := hll n m p d hp hr (fun j => hbound₀.trans (hwidth j))
  have hQA : ∀ i, 0 ≤ q i ∧ q i ≤ Q := by
    intro i
    refine ⟨(hq i).1.le, (cappedAvoidWeight_le_raw Γ a ε i).trans ?_⟩
    have hai : 0 ≤ a i := by linarith [hwidth i, hA]
    have hh : -(1-ε)*a i ≤ -a i/2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hε₁) hai]
    exact (Real.exp_le_exp.mpr hh).trans (hA₃ (a i) (hbound₃.trans (hwidth i))).le
  apply wide_dnf_oriented_pivotal_lower p η hη hη' hp d hr A θ (by positivity [hA]) ⟨hθ₀,hθ₁⟩
    hθr hwidth hbound₄ _ _ (hA₂ A hbound₂).le q Q ⟨hQ₀.le,hQ₁⟩ hQA hsmall hf
  · have h := (div_le_iff₀ hθ₀).mp hbound₅
    linarith only [h]
  · intro x hx
    exact (hA₁ x (hbound₁.trans hx)).le

#print axioms exists_wide_dnf_oriented_pivotal_lower
#print axioms pivotal_candidate_mass_from_weak_probability

#print axioms candidateBits_card
#print axioms exterior_cost_lower

#print axioms candidateBits_mass
#print axioms overlap_budget_sum

#print axioms sum_discarded_pivotal_cost
#print axioms flip_destroys_shared_unless_single_conflict
#print axioms flipped_match_implies_exterior
end
end BoundedReadFourier
