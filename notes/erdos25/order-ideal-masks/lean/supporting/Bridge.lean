import OrderIdeal
import CRT
import CertFinal
open Finset
open PrimeDigit.Compression
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance (i : Fin 5) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (Board5460CRT.prime i).ne_zero⟩

theorem rank_price (i : Fin 5) (x : Fin (n i)) :
    localRankCost (p i) (e i) x.val = (price i x.val : ℝ) := by
  fin_cases i <;> fin_cases x <;> norm_num [localRankCost,price,p,e,Finset.sum_range_succ]

theorem rank_cost (D : Finset Point) :
    (∑ x ∈ D, ∏ i, localRankCost (p i) (e i) (x i).val) = (cost D:ℝ) := by
  unfold cost weight
  push_cast
  apply sum_congr rfl
  intro x hx
  apply prod_congr rfl
  intro i hi
  exact rank_price i (x i)

theorem down_iff (D : Finset Point) :
    down D ↔ PrimeDigit.Compression.IsDownset D := Iff.rfl

theorem optimal_product :
    (∀ B : Finset (∀ i : Fin 5, ZMod (p i^e i)), productHitCount B ≤ 14905800 → B.card ≤ 288) ∧
    (∃ B : Finset (∀ i : Fin 5, ZMod (p i^e i)), B.card = 288 ∧ productHitCount B = 14902272) := by
  classical
  have hp : ∀ i : Fin 5, (p i).Prime := Board5460CRT.prime
  constructor
  · intro B hB
    by_contra h
    have hc : 289 ≤ B.card := by omega
    obtain ⟨D,hD,hdown,hcost⟩ := (orbit_mask_knapsack_feasible_iff (p:=p) (e:=e) hp 289 14905800).1 ⟨B,hc,by exact_mod_cast hB⟩
    rw [rank_cost] at hcost
    have H := upper_bound D hdown (by exact_mod_cast hcost)
    omega
  · let B := witness.image (rankAll (p:=p) (e:=e) hp).symm
    have HC : B.image (rankAll (p:=p) (e:=e) hp) = witness := by
      unfold B
      rw [image_image]
      simp [Function.comp_def]
    refine ⟨B,?_,?_⟩
    · simpa [B,card_image_of_injective _ (rankAll hp).symm.injective] using witness_ok.1
    · have H := productHitCount_rank_cost hp B (HC.symm ▸ witness_down)
      rw [HC,rank_cost,witness_ok.2] at H
      exact_mod_cast H

/-- Exact finite optimum for the actual cyclic board:
keep at least half the start/jump pairs avoiding the mask. -/
theorem cyclic_optimum :
    (∀ B : Finset (ZMod 5460), Board5460CRT.cyclicHitCount B ≤ 14905800 → B.card ≤ 288) ∧
    (∃ B : Finset (ZMod 5460), B.card = 288 ∧ Board5460CRT.cyclicHitCount B = 14902272) := by
  classical
  constructor
  · intro B hB
    rw [Board5460CRT.hit_transfer] at hB
    have H := optimal_product.1 (B.image Board5460CRT.crtEquiv) hB
    rw [card_image_of_injective _ Board5460CRT.crtEquiv.injective] at H
    exact H
  · obtain ⟨B,hc,hB⟩ := optimal_product.2
    let C := B.image Board5460CRT.crtEquiv.symm
    refine ⟨C,?_,?_⟩
    · simpa [C,card_image_of_injective _ Board5460CRT.crtEquiv.symm.injective] using hc
    · rw [Board5460CRT.hit_transfer]
      have HC : C.image Board5460CRT.crtEquiv = B := by
        unfold C
        rw [image_image]
        simp [Function.comp_def]
      rw [HC]
      exact hB

#print axioms cyclic_optimum
end Board5460
