import Mathlib

namespace FixedCoin

/-- The numerator of the yes probability after exactly the indices in S
are exposed as tails. Each unexposed tail carries numerator 2, each
unexposed head numerator 1, and the denominator is 3^(n - |S|). -/
def tailsNumerator (n : ℕ) (yes : Finset (Fin n) → Bool)
    (S : Finset (Fin n)) : ℕ :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun A => S ⊆ A),
    (yes A).toNat * 2 ^ (A.card - S.card)

private theorem tailsParity (n : ℕ) (yes : Finset (Fin n) → Bool)
    (S : Finset (Fin n)) : tailsNumerator n yes S % 2 = (yes S).toNat := by
  classical
  let B := (Finset.univ : Finset (Fin n)).powerset.filter (fun A => S ⊆ A)
  let F := fun A : Finset (Fin n) => (yes A).toNat * 2 ^ (A.card - S.card)
  have hS : S ∈ B := by simp [B]
  have hsum : (∑ A ∈ B.erase S, F A) + F S = ∑ A ∈ B, F A :=
    Finset.sum_erase_add _ _ hS
  have hd : 2 ∣ ∑ A ∈ B.erase S, F A := by
    apply Finset.dvd_sum
    intro A hA
    have hne := (Finset.mem_erase.mp hA).1
    have hs : S ⊆ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hA).2).2
    have hc : S.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm hne⟩)
    have he : A.card - S.card = (A.card - S.card - 1) + 1 := by omega
    dsimp [F]
    rw [he, pow_succ, ← mul_assoc]
    exact dvd_mul_left 2 _
  change (∑ A ∈ B, F A) % 2 = _
  rw [← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  cases h : yes S <;> simp [F, h]

/-- Necessary equalities for 4/9, even restricted to peeks showing tails,
are inconsistent for every finite number of one-third-biased flips. -/
theorem no_two_peeks_four_ninths (n : ℕ) (yes : Finset (Fin n) → Bool)
    (immune : ∀ S, S.card ≤ 2 →
      9 * tailsNumerator n yes S = 4 * 3 ^ (n - S.card)) : False := by
  have hsmall (S : Finset (Fin n)) (hS : S.card ≤ 2) : yes S = false := by
    have hm := congrArg (fun a : ℕ => a % 2) (immune S hS)
    change (9 * tailsNumerator n yes S) % 2 = (4 * 3 ^ (n - S.card)) % 2 at hm
    rw [Nat.mul_mod 9, Nat.mul_mod 4, tailsParity] at hm
    cases h : yes S <;> simp_all
  have he : 8 ∣ tailsNumerator n yes ∅ := by
    unfold tailsNumerator
    apply Finset.dvd_sum
    intro A _
    by_cases h : A.card ≤ 2
    · simp [hsmall A h]
    · have hh : A.card = A.card - 3 + 3 := by omega
      rw [Finset.card_empty, Nat.sub_zero, hh, pow_add, ← mul_assoc]
      change 8 ∣ _ * 8; exact dvd_mul_left 8 _
  have hh := immune ∅ (by simp)
  simp only [Finset.card_empty, Nat.sub_zero] at hh
  have ho : Odd (3 ^ n) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨k,hk⟩ := ho
  obtain ⟨z,hz⟩ := he
  rw [hk,hz] at hh
  omega

/-- A target with even numerator a and denominator 3^d needs at least as
many powers of two in a as one plus its allowed number of peeks. -/
theorem third_coin_even_numerator_budget (n k a d : ℕ)
    (yes : Finset (Fin n) → Bool) (ha : a % 2 = 0)
    (immune : ∀ S, S.card ≤ k →
       3 ^ d * tailsNumerator n yes S = a * 3 ^ (n - S.card)) :
    2 ^ (k + 1) ∣ a := by
  have hsmall (S : Finset (Fin n)) (hS : S.card ≤ k) : yes S = false := by
    have hp : (3 ^ d) % 2 = 1 := by
      obtain ⟨u, hu⟩ := (by decide : Odd (3 : ℕ)).pow (n := d)
      omega
    have hm := congrArg (fun z : ℕ => z % 2) (immune S hS)
    change (3 ^ d * tailsNumerator n yes S) % 2 = (a * 3 ^ (n - S.card)) % 2 at hm
    rw [Nat.mul_mod (3 ^ d), Nat.mul_mod a, hp, ha, tailsParity] at hm
    cases h : yes S <;> simp_all
  have hd : 2 ^ (k + 1) ∣ tailsNumerator n yes ∅ := by
    unfold tailsNumerator
    apply Finset.dvd_sum
    intro A _
    by_cases h : A.card ≤ k
    · simp [hsmall A h]
    · have hh : A.card = A.card - (k+1) + (k+1) := by omega
      have hpow : (2 : ℕ)^A.card = 2^(A.card-(k+1)) * 2^(k+1) := by
        exact (congrArg (fun z : ℕ => (2 : ℕ)^z) hh).trans (pow_add _ _ _)
      rw [Finset.card_empty, Nat.sub_zero, hpow, ← mul_assoc]
      exact dvd_mul_left _ _
  have h := immune ∅ (by simp)
  simp only [Finset.card_empty, Nat.sub_zero] at h
  have hm : 2 ^ (k+1) ∣ a * 3^n := by
    rw [← h]
    exact dvd_mul_of_dvd_right hd _
  exact (by decide : Nat.Coprime 2 3).pow_left (k+1) |>.pow_right n |>.dvd_of_dvd_mul_right hm

/-- Also allow the observation of heads on the disjoint set H. -/
def thirdNumerator (n : ℕ) (yes : Finset (Fin n) → Bool)
    (S H : Finset (Fin n)) : ℕ :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset.filter
      (fun A => S ⊆ A ∧ Disjoint A H),
    (yes A).toNat * 2 ^ (A.card - S.card)

theorem three_flips_four_ninths :
    ∀ S H : Finset (Fin 3), Disjoint S H → S.card + H.card ≤ 1 →
      9 * thirdNumerator 3 (fun A => decide (A.card = 2)) S H =
        4 * 3 ^ (3 - S.card - H.card) := by
  decide

end FixedCoin
