import GapTransfer
open Finset
namespace Board5460
open PrimeRefinement
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem prefCost_aligned (p e a k : ℕ) (hp : 0<p) :
    prefCost p (e+a) (p^a*k) = (p:ℤ)^(2*a)*prefCost p e k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : e+(a+1)=e+a+1 := by omega
    have hk : p^(a+1)*k=(p^a*k)*p := by rw [pow_succ]; ring
    rw [he,hk,prefCost,up_eq p _ hp,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ hp,ih]
    have H : 2*(a+1)=2+2*a := by omega
    rw [H,pow_add]
    push_cast
    ring

def prefixSet (n k : ℕ) : Finset (Fin n) := univ.filter (fun x=>x.val<k)

theorem prefixSet_card (n k : ℕ) (hk : k≤n) : (prefixSet n k).card=k := by
  rw [card_eq_sum_ones,prefixSet,sum_filter,sum_fin_prefix n k hk (fun _ => (1:ℕ))]
  simp

theorem prefixSet_cost (p e k : ℕ) (hp : 0<p) (hk : k≤p^e) :
    ∑ x∈prefixSet (p^e) k,rank p e x.val = prefCost p e k := by
  rw [prefixSet,sum_filter,sum_fin_prefix _ _ hk,←prefix_sum p e k hp]

def coreBox : Finset Core := ({(0,0)} : Finset (Fin 4×Fin 3)) ×ˢ (prefixSet 5 4)

theorem coreBox_card : coreBox.card=4 := by decide
theorem coreBox_cost : ∑ x∈coreBox,coreWeight x = 1848 := by decide

def enlargedWitness (a b : ℕ) : Finset (Grid a b) :=
  (coreBox ×ˢ (prefixSet (7^(1+a)) (7^a*6))) ×ˢ (prefixSet (13^(1+b)) (13^b*12))

theorem enlargedWitness_down (a b : ℕ) : ∀ x∈enlargedWitness a b,∀ z,z≤x→z∈enlargedWitness a b := by
  intro x hx z hz
  simp only [enlargedWitness,coreBox,mem_product,mem_singleton,prefixSet,mem_filter,mem_univ,true_and] at hx ⊢
  refine ⟨⟨⟨?_,lt_of_le_of_lt hz.1.1.2 hx.1.1.2⟩,lt_of_le_of_lt hz.1.2 hx.1.2⟩,lt_of_le_of_lt hz.2 hx.2⟩
  have H := hz.1.1.1
  rw [hx.1.1.1] at H
  exact le_antisymm H (by exact bot_le)

theorem enlargedWitness_card (a b : ℕ) : (enlargedWitness a b).card=7^a*13^b*288 := by
  have h7 : 7^a*6≤7^(1+a) := by rw [pow_add,pow_one]; omega
  have h13 : 13^b*12≤13^(1+b) := by rw [pow_add,pow_one]; omega
  rw [enlargedWitness,card_product,card_product,coreBox_card,prefixSet_card _ _ h7,prefixSet_card _ _ h13]
  ring

theorem enlargedWitness_cost (a b : ℕ) :
    gridCost a b (enlargedWitness a b) = (7:ℤ)^(2*a)*13^(2*b)*14902272 := by
  have h7 : 7^a*6≤7^(1+a) := by rw [pow_add,pow_one]; omega
  have h13 : 13^b*12≤13^(1+b) := by rw [pow_add,pow_one]; omega
  rw [gridCost,enlargedWitness,sum_product]
  simp only [gridWeight,←sum_mul]
  rw [sum_product]
  simp only [←mul_sum,←sum_mul,coreBox_cost]
  rw [prefixSet_cost _ _ _ (by omega) h7,prefixSet_cost _ _ _ (by omega) h13,
    prefCost_aligned _ _ _ _ (by omega),prefCost_aligned _ _ _ _ (by omega)]
  have H7 : prefCost 7 1 6=48 := by decide
  have H13 : prefCost 13 1 12=168 := by decide
  rw [H7,H13]
  ring

theorem enlargedGrid_optimum (a b : ℕ) :
    (∀ S : Finset (Grid a b),(∀ x∈S,∀ y,y≤x→y∈S) →
      gridCost a b S ≤ (7:ℤ)^(2*a)*13^(2*b)*14905800 → S.card≤7^a*13^b*288) ∧
    (∃ S : Finset (Grid a b),(∀ x∈S,∀ y,y≤x→y∈S) ∧ S.card=7^a*13^b*288 ∧
      gridCost a b S=(7:ℤ)^(2*a)*13^(2*b)*14902272) := by
  exact ⟨double_refinement a b,⟨enlargedWitness a b,enlargedWitness_down a b,enlargedWitness_card a b,enlargedWitness_cost a b⟩⟩

#print axioms enlargedGrid_optimum
end Board5460
