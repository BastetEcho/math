import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace PanelConjugateMajority

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def packet (z : I → R) (b : I → Bool) : R :=
  ∏ i, if b i then z i else 1 - z i

theorem packet_sum (z : I → R) : ∑ b, packet z b = 1 := by
  unfold packet
  rw [← Fintype.prod_sum (fun (i : I) (b : Bool) => if b then z i else 1 - z i)]
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hb, sub_add_cancel]

def mass (b : I → Bool) : ℕ := (Finset.univ.filter (fun i => b i = true)).card

def majority (k : ℕ) (z : I → R) : R :=
  ∑ b, if k < mass b then packet z b else 0

theorem majority_zero (k : ℕ) (z : I → R) (s : Finset I)
    (hn : Fintype.card I ≤ 2 * k + 1) (hs : k < s.card)
    (hz : ∀ i ∈ s, z i = 0) : majority k z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro b _
  split_ifs with hb
  · let T := Finset.univ.filter (fun i : I => b i = true)
    change k < T.card at hb
    have hnd : ¬ Disjoint s T := by
      intro h
      have hu := Finset.card_le_univ (s ∪ T)
      rw [Finset.card_union_of_disjoint h] at hu
      omega
    obtain ⟨i, his, hit⟩ := Finset.not_disjoint_iff.mp hnd
    have hi : b i = true := (Finset.mem_filter.mp hit).2
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hz i his])
  · rfl

theorem majority_one (k : ℕ) (z : I → R) (s : Finset I)
    (hs : k < s.card) (hz : ∀ i ∈ s, z i = 1) : majority k z = 1 := by
  classical
  rw [← packet_sum z]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hb
  · rfl
  · symm
    let T := Finset.univ.filter (fun i : I => b i = true)
    change ¬ k < T.card at hb
    have hns : ¬ s ⊆ T := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hns
    have hi : b i = false := by
      cases hh : b i with
      | false => rfl
      | true => exact False.elim (hit (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hz i his])

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Majority acts as a selector on the affine coordinates of the conjugates. -/
theorem select_conjugate (k : ℕ) (z : I → J → R) (s : Finset I)
    (hn : Fintype.card I ≤ 2 * k + 1) (hs : k < s.card)
    (a : J → R) (j₀ : J)
    (h : ∀ i ∈ s, ∀ j, z i j = if j = j₀ then 1 else 0) :
    (∑ j, a j * majority k (fun i => z i j)) = a j₀ := by
  have hmaj (j : J) : majority k (fun i => z i j) = if j = j₀ then 1 else 0 := by
    by_cases h' : j = j₀
    · rw [if_pos h']
      exact majority_one k _ s hs (fun i hi => by simpa [h'] using h i hi j)
    · rw [if_neg h']
      exact majority_zero k _ s hn hs (fun i hi => by simpa [h'] using h i hi j)
  simp [hmaj, mul_ite]

#print axioms select_conjugate


theorem map_majority {S : Type*} [CommRing S] (g : R →+* S) (k : ℕ) (z : I → R) :
    g (majority k z) = majority k (fun i => g (z i)) := by
  unfold majority
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs
  · unfold packet
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> simp
  · simp

open Polynomial in
/-- Normalized division by the linear factor at a simple root makes the
    corresponding coordinate selector on the roots of the polynomial. -/
theorem root_coordinate {K : Type*} [Field K] [DecidableEq K] (p : K[X]) (a b : K)
    (ha : IsRoot p a) (hb : IsRoot p b) (hs : p.derivative.eval a ≠ 0) :
    (p /ₘ (X - C a)).eval b / p.derivative.eval a =
      if b = a then 1 else 0 := by
  classical
  let q := p /ₘ (X - C a)
  have hq : (X - C a) * q = p := mul_divByMonic_eq_iff_isRoot.mpr ha
  by_cases h : b = a
  · subst b
    rw [if_pos rfl]
    change q.eval a / p.derivative.eval a = 1
    have he : p.derivative.eval a = q.eval a := by
      rw [← hq]
      simp [derivative_mul]
    exact (div_eq_one_iff_eq hs).2 he.symm
  · rw [if_neg h]
    change q.eval b / p.derivative.eval a = 0
    have he : (b - a) * q.eval b = 0 := by
      have hh := congrArg (eval b) hq
      simpa [IsRoot.def.mp hb] using hh
    simp [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)]

section Trace
variable {F K E : Type*} [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [IsAlgClosed E]
variable [FiniteDimensional F K] [Algebra.IsSeparable F K]

/-- Trace packages the conjugate sum over the base field. When enough
    coordinates mark the same embedding, the trace evaluates to its value. -/
theorem trace_majority (k : ℕ) (z : I → K) (s : Finset I)
    (hn : Fintype.card I ≤ 2 * k + 1) (hs : k < s.card)
    (a : K) (σ₀ : K →ₐ[F] E)
    (h₁ : ∀ i ∈ s, σ₀ (z i) = 1)
    (h₀ : ∀ i ∈ s, ∀ σ : K →ₐ[F] E, σ ≠ σ₀ → σ (z i) = 0) :
    algebraMap F E (Algebra.trace F K (a * majority k z)) = σ₀ a := by
  classical
  rw [trace_eq_sum_embeddings E]
  simp_rw [map_mul]
  have hmap (σ : K →ₐ[F] E) : σ (majority k z) = majority k (fun i => σ (z i)) :=
    map_majority σ.toRingHom k z
  simp_rw [hmap]
  exact select_conjugate k (fun i σ => σ (z i)) s hn hs (fun σ => σ a) σ₀ (by
    intro i hi σ
    by_cases he : σ = σ₀
    · subst σ; simp [h₁ i hi]
    · simp [he, h₀ i hi σ he])
end Trace

#print axioms root_coordinate
#print axioms trace_majority

end PanelConjugateMajority
