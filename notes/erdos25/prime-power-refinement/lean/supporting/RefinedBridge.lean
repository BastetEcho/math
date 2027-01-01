import GapAttainment
import CRTVariable
import OrderIdeal
open Finset
namespace RefinedCRT
open PrimeDigit.Compression
open PrimeRefinement
open Board5460 hiding p e n
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem starts_transfer (a b : ℕ) (B : Finset (ZMod (M a b))) (u : ZMod (M a b)) :
    (cyclicStarts a b B u).image (crtEquiv a b) =
      productStarts (p:=p) (e:=e a b) (B.image (crtEquiv a b)) (crtEquiv a b u) := by
  classical
  ext z
  simp only [mem_image,cyclicStarts,mem_filter,mem_univ,true_and,productStarts,productHit]
  constructor
  · rintro ⟨v,⟨x,hx,t,rfl⟩,rfl⟩
    refine ⟨crtEquiv a b (v+t*u),⟨v+t*u,hx,rfl⟩,crtEquiv a b t,?_⟩
    intro i
    exact congrFun (by simp only [map_add,map_mul] : crtEquiv a b (v+t*u)=crtEquiv a b v+crtEquiv a b t*crtEquiv a b u) i
  · rintro ⟨x,⟨y,hy,rfl⟩,t,ht⟩
    let v := (crtEquiv a b).symm z
    let s := (crtEquiv a b).symm t
    have hv : crtEquiv a b v = z := (crtEquiv a b).apply_symm_apply z
    have hs : crtEquiv a b s = t := (crtEquiv a b).apply_symm_apply t
    refine ⟨v,⟨y,hy,s,?_⟩,hv⟩
    apply (crtEquiv a b).injective
    rw [map_add,map_mul,hv,hs]
    funext i
    exact ht i

theorem hit_transfer (a b : ℕ) (B : Finset (ZMod (M a b))) :
    cyclicHitCount a b B = productHitCount (p:=p) (e:=e a b) (B.image (crtEquiv a b)) := by
  classical
  unfold cyclicHitCount productHitCount
  apply Fintype.sum_equiv (crtEquiv a b).toEquiv
  intro u
  change (cyclicStarts a b B u).card = (productStarts (p:=p) (e:=e a b) (B.image (crtEquiv a b)) (crtEquiv a b u)).card
  rw [← starts_transfer,card_image_of_injective _ (crtEquiv a b).injective]

abbrev RankPoint (a b : ℕ) := ∀ i : Fin 5, Fin (n a b i)

def gridFun (a b : ℕ) (x : Grid a b) : RankPoint a b :=
  Fin.cases x.1.1.1.1 (Fin.cases x.1.1.1.2 (Fin.cases x.1.1.2 (Fin.cases x.1.2 (Fin.cases x.2 (fun i=>Fin.elim0 i)))))

def gridEquiv (a b : ℕ) : Grid a b ≃ RankPoint a b where
  toFun := gridFun a b
  invFun x := ((((x 0,x 1),x 2),x 3),x 4)
  left_inv x := by rcases x with ⟨⟨⟨⟨u,v⟩,w⟩,s⟩,t⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem gridEquiv_le (a b : ℕ) (x y : Grid a b) :
    (∀ i,(gridEquiv a b x i).val≤(gridEquiv a b y i).val) ↔ x≤y := by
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

theorem gridDown (a b : ℕ) (S : Finset (Grid a b)) (hS : ∀ x∈S,∀ y,y≤x→y∈S) :
    IsDownset (S.map (gridEquiv a b).toEmbedding) := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
  let y' := (gridEquiv a b).symm y
  have he : gridEquiv a b y' = y := (gridEquiv a b).apply_symm_apply y
  refine mem_map.mpr ⟨y',hS x' hx' y' ((gridEquiv_le a b _ _).mp ?_),he⟩
  change ∀ i,(y i).val≤(gridEquiv a b x' i).val at hy
  simpa only [he] using hy

theorem gridDown_inv (a b : ℕ) (D : Finset (RankPoint a b)) (hD : IsDownset D) :
    ∀ x∈D.map (gridEquiv a b).symm.toEmbedding,∀ y,y≤x→y∈D.map (gridEquiv a b).symm.toEmbedding := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
  refine mem_map.mpr ⟨gridEquiv a b y,hD x' hx' (gridEquiv a b y) ?_,(gridEquiv a b).symm_apply_apply y⟩
  have H := (gridEquiv_le a b y ((gridEquiv a b).symm x')).2 hy
  simpa using H

theorem rank_to_real (p e i : ℕ) (hp : 0<p) :
    (rank p e i : ℝ) = localRankCost p e i := by
  rw [rank_formula_valuation p e i hp]
  unfold localRankCost
  push_cast
  congr 1

theorem rank_core0 (x : Fin 4) : rank 2 2 x.val = (price 0 x.val : ℤ) := by fin_cases x <;> decide
theorem rank_core1 (x : Fin 3) : rank 3 1 x.val = (price 1 x.val : ℤ) := by fin_cases x <;> decide
theorem rank_core2 (x : Fin 5) : rank 5 1 x.val = (price 2 x.val : ℤ) := by fin_cases x <;> decide

theorem weight_match (a b : ℕ) (x : Grid a b) :
    (∏ i, localRankCost (p i) (e a b i) ((gridEquiv a b x i).val)) = (gridWeight a b x : ℝ) := by
  have h (i : Fin 5) : localRankCost (p i) (e a b i) ((gridEquiv a b x i).val) = (rank (p i) (e a b i) ((gridEquiv a b x i).val) : ℝ) := (rank_to_real _ _ _ (prime i).pos).symm
  simp_rw [h]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_zero,mul_one]
  change (rank 2 2 x.1.1.1.1.val : ℝ)*((rank 3 1 x.1.1.1.2.val : ℝ)*((rank 5 1 x.1.1.2.val : ℝ)*((rank 7 (1+a) x.1.2.val : ℝ)*(rank 13 (1+b) x.2.val : ℝ)))) = _
  rw [rank_core0,rank_core1,rank_core2]
  unfold gridWeight coreWeight
  push_cast
  ring

theorem cost_match (a b : ℕ) (S : Finset (Grid a b)) :
    (∑ x∈S.map (gridEquiv a b).toEmbedding,∏ i,localRankCost (p i) (e a b i) (x i).val) =
    (gridCost a b S : ℝ) := by
  rw [sum_map,gridCost]
  push_cast
  exact sum_congr rfl (fun x _=>weight_match a b x)

theorem grid_map_inv (a b : ℕ) (D : Finset (RankPoint a b)) :
    (D.map (gridEquiv a b).symm.toEmbedding).map (gridEquiv a b).toEmbedding = D := by
  ext x
  simp only [mem_map]
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    simpa using hz
  · intro hx
    exact ⟨(gridEquiv a b).symm x,⟨x,hx,rfl⟩,(gridEquiv a b).apply_symm_apply x⟩

/-- Exact optimum on the cyclic board of size 5460 * 7^a * 13^b.
Every start and jump is counted, including zero jumps. -/
theorem cyclic_optimum (a b : ℕ) :
    (∀ B : Finset (ZMod (M a b)), cyclicHitCount a b B ≤ 7^(2*a)*13^(2*b)*14905800 →
      B.card ≤ 7^a*13^b*288) ∧
    (∃ B : Finset (ZMod (M a b)), B.card=7^a*13^b*288 ∧
      cyclicHitCount a b B=7^(2*a)*13^(2*b)*14902272) := by
  classical
  constructor
  · intro B hB
    rw [hit_transfer] at hB
    obtain ⟨C,hcard,hdown,_,hc⟩ := productOrbitCompression (p:=p) (e:=e a b) prime (B.image (crtEquiv a b))
    let D := C.image (rankAll prime)
    let S := D.map (gridEquiv a b).symm.toEmbedding
    have hS : ∀ x∈S,∀ y,y≤x→y∈S := gridDown_inv a b D hdown
    have H := productHitCount_rank_cost (p:=p) (e:=e a b) prime C hdown
    change (productHitCount C:ℝ) = ∑ x∈D,∏ i,localRankCost (p i) (e a b i) (x i).val at H
    have HS : S.map (gridEquiv a b).toEmbedding=D := grid_map_inv a b D
    rw [←HS,cost_match] at H
    have hbS : gridCost a b S ≤ (7:ℤ)^(2*a)*13^(2*b)*14905800 := by
      have hcb : productHitCount C ≤ 7^(2*a)*13^(2*b)*14905800 := hc.trans hB
      have hh : (productHitCount C : ℝ) ≤ (7:ℝ)^(2*a)*13^(2*b)*14905800 := by exact_mod_cast hcb
      rw [H] at hh
      exact_mod_cast hh
    have Hcard := double_refinement a b S hS hbS
    dsimp only [S,D] at Hcard
    rw [card_map,card_image_of_injective _ (rankAll prime).injective,hcard,card_image_of_injective _ (crtEquiv a b).injective] at Hcard
    exact Hcard
  · let S := enlargedWitness a b
    let D := S.map (gridEquiv a b).toEmbedding
    have hD : IsDownset D := gridDown a b S (enlargedWitness_down a b)
    let C := D.image (rankAll prime).symm
    have HC : C.image (rankAll prime)=D := by
      unfold C
      rw [image_image]
      simp [Function.comp_def]
    let B := C.image (crtEquiv a b).symm
    have HB : B.image (crtEquiv a b)=C := by
      unfold B
      rw [image_image]
      simp [Function.comp_def]
    refine ⟨B,?_,?_⟩
    · dsimp only [B,C,D]
      rw [card_image_of_injective _ (crtEquiv a b).symm.injective,card_image_of_injective _ (rankAll prime).symm.injective,card_map]
      exact enlargedWitness_card a b
    · have H := productHitCount_rank_cost (p:=p) (e:=e a b) prime C (HC.symm ▸ hD)
      rw [HC] at H
      change (productHitCount C:ℝ) = ∑ x∈S.map (gridEquiv a b).toEmbedding,∏ i,localRankCost (p i) (e a b i) (x i).val at H
      rw [cost_match,enlargedWitness_cost] at H
      rw [hit_transfer,HB]
      exact_mod_cast H

/-- The half-budget form of the theorem, exactly as in the manuscript. -/
theorem cyclic_half_optimum (a b : ℕ) :
    (∀ B : Finset (ZMod (M a b)), 2*cyclicHitCount a b B ≤ (M a b)^2 →
      B.card ≤ 7^a*13^b*288) ∧
    (∃ B : Finset (ZMod (M a b)), B.card=7^a*13^b*288 ∧
      cyclicHitCount a b B=7^(2*a)*13^(2*b)*14902272 ∧
      2*cyclicHitCount a b B ≤ (M a b)^2) := by
  constructor
  · intro B hB
    rw [←half_budget] at hB
    exact (cyclic_optimum a b).1 B (by omega)
  · obtain ⟨B,hcard,hcost⟩ := (cyclic_optimum a b).2
    refine ⟨B,hcard,hcost,?_⟩
    rw [hcost,←half_budget]
    have H := Nat.mul_le_mul_left (7^(2*a)*13^(2*b)) (by decide : 14902272≤14905800)
    omega

#print axioms cyclic_half_optimum
#print axioms hit_transfer
#print axioms cost_match
#print axioms cyclic_optimum
end RefinedCRT

