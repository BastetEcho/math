import GapFinal
import PrimeRefinement
open Finset
namespace Board5460
open PrimeRefinement
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev Core := (Fin 4 × Fin 3) × Fin 5
abbrev Grid (a b : ℕ) := (Core × Fin (7^(1+a))) × Fin (13^(1+b))

def coreWeight (x : Core) : ℤ := (price 0 x.1.1.val : ℤ) * price 1 x.1.2.val * price 2 x.2.val

theorem coreWeight_nonneg (x : Core) : 0 ≤ coreWeight x := by
  unfold coreWeight
  positivity

def gridWeight (a b : ℕ) (x : Grid a b) : ℤ :=
  (coreWeight x.1.1 * rank 7 (1+a) x.1.2.val) * rank 13 (1+b) x.2.val

def gridCost (a b : ℕ) (S : Finset (Grid a b)) : ℤ :=
  ∑ x ∈ S, gridWeight a b x

def oldEquiv : Grid 0 0 ≃ Point where
  toFun x := pt x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2
  invFun x := ((((x 0,x 1),x 2),x 3),x 4)
  left_inv x := by rcases x with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩; rfl
  right_inv x := pt_eta x

theorem oldEquiv_below (x y : Grid 0 0) : below (oldEquiv x) (oldEquiv y) ↔ x ≤ y := by
  constructor
  · intro h
    exact ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩
  · intro h i
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2

theorem rank7_price (x : Fin 7) : rank 7 1 x.val = (price 3 x.val : ℤ) := by
  fin_cases x <;> decide

theorem rank13_price (x : Fin 13) : rank 13 1 x.val = (price 4 x.val : ℤ) := by
  fin_cases x <;> decide

theorem oldEquiv_weight (x : Grid 0 0) : (weight (oldEquiv x) : ℤ) = gridWeight 0 0 x := by
  unfold weight gridWeight coreWeight
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero,mul_one,Int.natCast_mul]
  change (price 0 x.1.1.1.1.val : ℤ) * ((price 1 x.1.1.1.2.val : ℤ) *
    ((price 2 x.1.1.2.val : ℤ) * ((price 3 x.1.2.val : ℤ) * (price 4 x.2.val : ℤ)))) =
      (((price 0 x.1.1.1.1.val : ℤ) * price 1 x.1.1.1.2.val * price 2 x.1.1.2.val) * rank 7 1 x.1.2.val) * rank 13 1 x.2.val
  rw [rank7_price,rank13_price]
  ring

theorem oldEquiv_cost (S : Finset (Grid 0 0)) :
    (cost (S.map oldEquiv.toEmbedding) : ℤ) = gridCost 0 0 S := by
  unfold cost gridCost
  push_cast
  rw [sum_map]
  exact sum_congr rfl (fun x _ => oldEquiv_weight x)

theorem old_gap (S : Finset (Grid 0 0)) (hS : ∀ x∈S,∀ y,y≤x→y∈S) (hc : 288<S.card) :
    14956062 ≤ gridCost 0 0 S := by
  let D := S.map oldEquiv.toEmbedding
  have hD : down D := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
    let y' := oldEquiv.symm y
    have he : oldEquiv y' = y := oldEquiv.apply_symm_apply y
    apply mem_map.mpr
    refine ⟨y',hS x' hx' y' ((oldEquiv_below _ _).mp ?_),he⟩
    change below (oldEquiv y') (oldEquiv x')
    rwa [he]
  by_contra hn
  have hcost : cost D ≤ 14956061 := by
    have H := oldEquiv_cost S
    change (cost D : ℤ) = _ at H
    omega
  have H := gap_upper_bound D hD hcost
  simp only [D,card_map] at H
  omega

def swapLast {Y A B : Type*} : (Y×A)×B ≃ (Y×B)×A where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem swapLast_le {Y A B : Type*} [Preorder Y] [Preorder A] [Preorder B] (x y : (Y×A)×B) :
    swapLast x ≤ swapLast y ↔ x ≤ y := by
  constructor <;> intro h <;> exact ⟨⟨h.1.1,h.2⟩,h.1.2⟩

theorem swap_down {Y A B : Type*} [Preorder Y] [Preorder A] [Preorder B]
    (S : Finset ((Y×A)×B)) (hS : ∀ x∈S,∀ z,z≤x→z∈S) :
    ∀ x∈S.map swapLast.toEmbedding,∀ y,y≤x→y∈S.map swapLast.toEmbedding := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
  refine mem_map.mpr ⟨swapLast.symm y, hS x' hx' _ ((swapLast_le _ _).mp ?_),swapLast.apply_symm_apply y⟩
  simpa using hy

theorem double_refinement (a b : ℕ) (S : Finset (Grid a b))
    (hS : ∀ x∈S,∀ y,y≤x→y∈S)
    (hB : gridCost a b S ≤ (7:ℤ)^(2*a)*13^(2*b)*14905800) :
    S.card ≤ 7^a*13^b*288 := by
  let v : Core × Fin (7^(1+a)) → ℤ := fun y => coreWeight y.1 * rank 7 (1+a) y.2.val
  have hv : ∀ y, 0 ≤ v y := fun y => mul_nonneg (coreWeight_nonneg _) (le_trans (by norm_num) (rank_pos _ _ _ (by omega)))
  obtain ⟨U,hU,hcardU,hcostU⟩ := downset_refinement 13 1 b (by omega) v hv S hS
  let W := U.map swapLast.toEmbedding
  have hW : ∀ x∈W,∀ y,y≤x→y∈W := swap_down U hU
  let v' : Core × Fin 13 → ℤ := fun y => coreWeight y.1 * rank 13 1 y.2.val
  have hv' : ∀ y,0≤v' y := fun y => mul_nonneg (coreWeight_nonneg _) (le_trans (by norm_num) (rank_pos _ _ _ (by omega)))
  obtain ⟨V,hV,hcardV,hcostV⟩ := downset_refinement 7 1 a (by omega) v' hv' W hW
  let T : Finset (Grid 0 0) := V.map swapLast.toEmbedding
  have hT : ∀ x∈T,∀ y,y≤x→y∈T := swap_down V hV
  have hcardW : W.card=U.card := card_map _
  have hcardT : T.card=V.card := card_map _
  have hcostW : (∑ x∈W,v' x.1*rank 7 (1+a) x.2.val) = gridCost a 0 U := by
    dsimp only [W]
    rw [sum_map,gridCost]
    apply sum_congr rfl
    intro x hx
    change coreWeight x.1.1 * rank 13 1 x.2.val * rank 7 (1+a) x.1.2.val = coreWeight x.1.1 * rank 7 (1+a) x.1.2.val * rank 13 1 x.2.val
    ring
  have hcostT : gridCost 0 0 T = ∑ x∈V,v' x.1*rank 7 1 x.2.val := by
    dsimp only [T]
    rw [gridCost,sum_map]
    apply sum_congr rfl
    intro x hx
    change coreWeight x.1.1 * rank 7 1 x.2.val * rank 13 1 x.1.2.val = coreWeight x.1.1 * rank 13 1 x.1.2.val * rank 7 1 x.2.val
    ring
  change 2198 * gridCost a b S ≥ 2197 * (13:ℤ)^(2*b) * gridCost a 0 U at hcostU
  change 344 * (∑ x∈W,v' x.1*rank 7 (1+a) x.2.val) ≥ 343 * (7:ℤ)^(2*a) * (∑ x∈V,v' x.1*rank 7 1 x.2.val) at hcostV
  rw [hcostW,←hcostT] at hcostV
  change 344 * gridCost a 0 U ≥ 343 * (7:ℤ)^(2*a) * gridCost 0 0 T at hcostV
  by_contra hn
  have hCT : 288<T.card := by
    by_contra hnT
    push Not at hnT
    have h1 := Nat.mul_le_mul_left (7^a) hnT
    rw [hcardT] at h1
    have h2 := Nat.mul_le_mul_left (13^b) (le_trans hcardV h1)
    rw [hcardW] at h2
    have H := le_trans hcardU h2
    apply hn
    simpa [mul_comm,mul_left_comm,mul_assoc] using H
  have hG := old_gap T hT hCT
  have hK := mul_le_mul_of_nonneg_left hcostU (show (0:ℤ)≤344 by norm_num)
  have hL := mul_le_mul_of_nonneg_left hcostV (show 0≤2197*(13:ℤ)^(2*b) by positivity)
  have hM := mul_le_mul_of_nonneg_left hB (show (0:ℤ)≤756112 by norm_num)
  have hN := mul_le_mul_of_nonneg_left hG (show 0≤753571*((7:ℤ)^(2*a)*13^(2*b)) by positivity)
  have hf : (0:ℤ)<(7:ℤ)^(2*a)*13^(2*b) := by positivity
  nlinarith only [hK,hL,hM,hN,hf]

#print axioms old_gap
#print axioms double_refinement
end Board5460
