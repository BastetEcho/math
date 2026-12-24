import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

namespace GateTransfer

noncomputable section
open Classical

/-- Positive integers at most X satisfying a predicate. -/
def points (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter P

theorem mem_points {P : ℕ → Prop} {X n : ℕ} :
    n ∈ points P X ↔ n ∈ Icc 1 X ∧ P n := by
  unfold points
  exact Finset.mem_filter

def fraction (P : ℕ → Prop) (X : ℕ) : ℝ :=
  (points P X).card / (X : ℝ)

def HasDensity (P : ℕ → Prop) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, |fraction P X - b| < ε

/-- At the original cutoff, a residue class modulo d costs at most floor(X/d)
    points: every hit is at least d. This is uniform in the residue. -/
theorem gate_card (X d a : ℕ) (hd : 0 < d) :
    (points (fun n => d ≤ n ∧ n % d = a) X).card ≤ X / d := by
  classical
  have H : (points (fun n => d ≤ n ∧ n % d = a) X).card ≤
      (Icc 1 (X / d)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / d)
    · intro n hn
      have hn' := mem_points.mp hn
      have hx := Finset.mem_Icc.mp hn'.1
      apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.div_pos hn'.2.1 hd
      · exact Nat.div_le_div_right hx.2
    · intro x hx y hy hxy
      have hx' := (mem_points.mp hx).2
      have hy' := (mem_points.mp hy).2
      have h₁ := Nat.div_add_mod x d
      have h₂ := Nat.div_add_mod y d
      change x / d = y / d at hxy
      rw [hxy, hx'.2] at h₁
      rw [hy'.2] at h₂
      omega
  simpa using H

theorem gate_cost (X d a : ℕ) (hd : 0 < d) :
    ((points (fun n => d ≤ n ∧ n % d = a) X).card : ℝ) ≤
      (X : ℝ) * (1 / (d : ℝ)) := by
  have hh : (points (fun n => d ≤ n ∧ n % d = a) X).card * d ≤ X :=
    (Nat.mul_le_mul_right d (gate_card X d a hd)).trans (Nat.div_mul_le_self X d)
  have hh' : ((points (fun n => d ≤ n ∧ n % d = a) X).card : ℝ) * (d : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hh
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mul_one_div]
  exact (le_div_iff₀ hp).2 hh'

/-- Several rules assigned to the same gate pay for that gate only once. -/
theorem finite_gate_bound (X : ℕ) (G : Finset ℕ) (d a : ℕ → ℕ)
    (hd : ∀ j ∈ G, 0 < d j) :
    ((G.biUnion (fun j => points (fun n => d j ≤ n ∧ n % d j = a j) X)).card : ℝ) ≤
      (X : ℝ) * ∑ j ∈ G, (1 / (d j : ℝ)) := by
  classical
  calc
    _ ≤ ∑ j ∈ G, ((points (fun n => d j ≤ n ∧ n % d j = a j) X).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.card_biUnion_le (s := G)
        (t := fun j => points (fun n => d j ≤ n ∧ n % d j = a j) X)
    _ ≤ ∑ j ∈ G, (X : ℝ) * (1 / (d j : ℝ)) :=
      Finset.sum_le_sum fun j hj => gate_cost X (d j) (a j) (hd j hj)
    _ = _ := by rw [Finset.mul_sum]

/-- Optional gate groups are identified by a map g from rule moduli to gate indices.
    At most one forbidden remainder per modulus is used. -/
def deleted (R : ℕ → Prop) (r : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ q, R q ∧ 0 < q ∧ q ≤ n ∧ n % q = r q

def retained (R : ℕ → Prop) (r g : ℕ → ℕ) (J n : ℕ) : Prop :=
  ∃ q, R q ∧ 0 < q ∧ q ≤ n ∧ n % q = r q ∧ g q ≤ J

/-- Tail gate cost controls the full count relative to a truncated sieve. -/
theorem omitted_bound (R : ℕ → Prop) (r g d a : ℕ → ℕ) (J X : ℕ) (ε : ℝ)
    (hd : ∀ j, 0 < d j)
    (hgate : ∀ q n, R q → 0 < q → q ≤ n → n % q = r q →
      d (g q) ≤ n ∧ n % d (g q) = a (g q))
    (htail : ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, (1 / (d j : ℝ)) ≤ ε) :
    ((points (deleted R r) X).card : ℝ) ≤
      ((points (retained R r g J) X).card : ℝ) + (X : ℝ) * ε := by
  classical
  let G := ((range (X+1)).filter fun q => J < g q).image g
  have hG : ∀ j ∈ G, J < j := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hq).2
  let U := G.biUnion (fun j => points (fun n => d j ≤ n ∧ n % d j = a j) X)
  have hsub : points (deleted R r) X ⊆ points (retained R r g J) X ∪ U := by
    intro n hn
    obtain ⟨hnx, q, hq, hp, hqn, hr⟩ := Finset.mem_filter.mp hn
    by_cases hj : g q ≤ J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnx, q,hq,hp,hqn,hr,hj⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨g q, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, by omega⟩,rfl⟩, ?_⟩
      · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hnx).2; omega)
      · exact mem_points.mpr ⟨hnx,hgate q n hq hp hqn hr⟩
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcount' : ((points (deleted R r) X).card : ℝ) ≤
      ((points (retained R r g J) X).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hcount
  have hu : (U.card : ℝ) ≤ (X : ℝ) * ε := by
    exact (finite_gate_bound X G d a fun j _ => hd j).trans
      (mul_le_mul_of_nonneg_left (htail G hG) (Nat.cast_nonneg X))
  linarith

/-- Grouped form: the budget is for the union of all gates of a group, not
    the sum of their individual costs. B may depend on the counting scale. -/
theorem grouped_bound (R : ℕ → Prop) (r g : ℕ → ℕ)
    (B : ℕ → ℕ → ℕ → Prop) (w : ℕ → ℝ) (J X : ℕ) (ε : ℝ)
    (hcover : ∀ q n X, R q → 0 < q → q ≤ n → n ≤ X →
      n % q = r q → B (g q) X n)
    (hcost : ∀ j X, ((points (B j X) X).card : ℝ) ≤ (X : ℝ) * w j)
    (htail : ∀ G : Finset ℕ, (∀ j ∈ G, J < j) → ∑ j ∈ G, w j ≤ ε) :
    ((points (deleted R r) X).card : ℝ) ≤
      ((points (retained R r g J) X).card : ℝ) + (X : ℝ) * ε := by
  classical
  let G := ((range (X+1)).filter fun q => J < g q).image g
  have hG : ∀ j ∈ G, J < j := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hq).2
  let U := G.biUnion (fun j => points (B j X) X)
  have hsub : points (deleted R r) X ⊆ points (retained R r g J) X ∪ U := by
    intro n hn
    obtain ⟨hnx,q,hq,hp,hqn,hr⟩ := mem_points.mp hn
    have hnx' := (Finset.mem_Icc.mp hnx).2
    by_cases hj : g q ≤ J
    · exact Finset.mem_union_left _ (mem_points.mpr ⟨hnx,q,hq,hp,hqn,hr,hj⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨g q, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_,by omega⟩,rfl⟩, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact mem_points.mpr ⟨hnx,hcover q n X hq hp hqn hnx' hr⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : ((points (deleted R r) X).card : ℝ) ≤
      ((points (retained R r g J) X).card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hc
  have hu : (U.card : ℝ) ≤ (X : ℝ) * ε := by
    calc
      _ ≤ ∑ j ∈ G, ((points (B j X) X).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (Finset.card_biUnion_le (s := G) (t := fun j => points (B j X) X))
      _ ≤ ∑ j ∈ G, (X : ℝ) * w j := Finset.sum_le_sum fun j _ => hcost j X
      _ = (X : ℝ) * ∑ j ∈ G, w j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (htail G hG) (Nat.cast_nonneg X)
  linarith

/-- Transfer ordinary density at the original activation rule. The finite/fixed
    truncated densities are supplied as hypotheses, as is their limiting value.
    This theorem does not assume convergence of the full sieve. -/
theorem density_transfer (R : ℕ → Prop) (r g d a : ℕ → ℕ) (ρ : ℕ → ℝ) (β : ℝ)
    (hd : ∀ j, 0 < d j)
    (hgate : ∀ q n, R q → 0 < q → q ≤ n → n % q = r q →
      d (g q) ≤ n ∧ n % d (g q) = a (g q))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, (1 / (d j : ℝ)) ≤ ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  intro ε hε
  obtain ⟨J₀,hJ₀⟩ := htail (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := hlim (ε/3) (by positivity)
  let J := max J₀ K
  obtain ⟨N,hN⟩ := hρ J (ε/3) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsub : points (retained R r g J) X ⊆ points (deleted R r) X := by
    intro n hn
    obtain ⟨hnx,q,hq,hp,hqn,hr,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnx,q,hq,hp,hqn,hr⟩
  have hc : ((points (retained R r g J) X).card : ℝ) ≤
      ((points (deleted R r) X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hl : fraction (retained R r g J) X ≤ fraction (deleted R r) X :=
    div_le_div_of_nonneg_right hc hX'.le
  have hb := omitted_bound R r g d a J X (ε/3) hd hgate
      (fun G hG => hJ₀ G (fun j hj => lt_of_le_of_lt (le_max_left _ _) (hG j hj)))
  have hu : fraction (deleted R r) X ≤ fraction (retained R r g J) X + ε/3 := by
    unfold fraction
    apply (div_le_iff₀ hX').2
    rw [add_mul, div_mul_cancel₀ _ hX'.ne']
    linarith
  have hr := abs_lt.mp (hN X (le_trans (le_max_left _ _) hX))
  have hb' := abs_lt.mp (hK J (le_max_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Transfer ordinary density at the original activation rule. The finite/fixed
    truncated densities are supplied as hypotheses, as is their limiting value.
    This theorem does not assume convergence of the full sieve. -/
theorem grouped_density_transfer (R : ℕ → Prop) (r g : ℕ → ℕ)
    (B : ℕ → ℕ → ℕ → Prop) (w ρ : ℕ → ℝ) (β : ℝ)
    (hcover : ∀ q n X, R q → 0 < q → q ≤ n → n ≤ X →
      n % q = r q → B (g q) X n)
    (hcost : ∀ j X, ((points (B j X) X).card : ℝ) ≤ (X : ℝ) * w j)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, w j ≤ ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  intro ε hε
  obtain ⟨J₀,hJ₀⟩ := htail (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := hlim (ε/3) (by positivity)
  let J := max J₀ K
  obtain ⟨N,hN⟩ := hρ J (ε/3) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsub : points (retained R r g J) X ⊆ points (deleted R r) X := by
    intro n hn
    obtain ⟨hnx,q,hq,hp,hqn,hr,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnx,q,hq,hp,hqn,hr⟩
  have hc : ((points (retained R r g J) X).card : ℝ) ≤
      ((points (deleted R r) X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hl : fraction (retained R r g J) X ≤ fraction (deleted R r) X :=
    div_le_div_of_nonneg_right hc hX'.le
  have hb := grouped_bound R r g B w J X (ε/3) hcover hcost
      (fun G hG => hJ₀ G (fun j hj => lt_of_le_of_lt (le_max_left _ _) (hG j hj)))
  have hu : fraction (deleted R r) X ≤ fraction (retained R r g J) X + ε/3 := by
    unfold fraction
    apply (div_le_iff₀ hX').2
    rw [add_mul, div_mul_cancel₀ _ hX'.ne']
    linarith
  have hr := abs_lt.mp (hN X (le_trans (le_max_left _ _) hX))
  have hb' := abs_lt.mp (hK J (le_max_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Ordinary density transfer for genuine divisor gates. -/
theorem divisor_gate_density (R : ℕ → Prop) (r g d a : ℕ → ℕ) (ρ : ℕ → ℝ) (β : ℝ)
    (hd : ∀ j, 0 < d j)
    (hdiv : ∀ q, R q → 0 < q → d (g q) ∣ q)
    (hcompat : ∀ q, R q → 0 < q → r q % d (g q) = a (g q))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, (1 / (d j : ℝ)) ≤ ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  apply density_transfer R r g d a ρ β hd _ htail hρ hlim
  intro q n hq hp hqn hr
  have hdq := hdiv q hq hp
  constructor
  · exact (Nat.le_of_dvd hp hdq).trans hqn
  · calc
      n % d (g q) = (n % q) % d (g q) := (Nat.mod_mod_of_dvd n hdq).symm
      _ = a (g q) := by rw [hr, hcompat q hq hp]

/-- A group-specific rational power gap can be written exactly with natural
    exponents: D^u ≤ q^v. The inequality certifies that an active hit at q
    is caught by the short-gate union at scale X. -/
def shortGate (D : ℕ → Finset ℕ) (a : ℕ → ℕ → ℕ) (u v : ℕ → ℕ)
    (j X n : ℕ) : Prop :=
  ∃ d ∈ D j, d ^ u j ≤ X ^ v j ∧ n % d = a j d

/-- This is the transfer of the grouped short-gate count estimate, not a proof
    of the external analytic estimate itself. The scale-dependent estimates
    are explicit hypotheses. No fixed power gap across groups is required. -/
theorem power_gate_density (R : ℕ → Prop) (r g : ℕ → ℕ) (D : ℕ → Finset ℕ)
    (a : ℕ → ℕ → ℕ) (u v : ℕ → ℕ) (w ρ : ℕ → ℝ) (β : ℝ)
    (hwitness : ∀ q, R q → 0 < q → ∃ d ∈ D (g q), d ∣ q ∧
      d ^ u (g q) ≤ q ^ v (g q) ∧ r q % d = a (g q) d)
    (hcost : ∀ j X, ((points (shortGate D a u v j X) X).card : ℝ) ≤ (X : ℝ) * w j)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, w j ≤ ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  apply grouped_density_transfer R r g (shortGate D a u v) w ρ β _ hcost htail hρ hlim
  intro q n X hq hp hqn hnx hr
  obtain ⟨d,hd,hdq,hpow,ha⟩ := hwitness q hq hp
  refine ⟨d,hd,hpow.trans (Nat.pow_le_pow_left (hqn.trans hnx) _),?_⟩
  calc
    n % d = (n % q) % d := (Nat.mod_mod_of_dvd n hdq).symm
    _ = a (g q) d := by rw [hr,ha]

/-- Tail covers permit exploiting overlap even across different gate groups.
    No summability assumption on individual group costs is needed. -/
theorem tail_density_transfer (R : ℕ → Prop) (r g : ℕ → ℕ)
    (B : ℕ → ℕ → ℕ → Prop) (ρ : ℕ → ℝ) (β : ℝ)
    (hcover : ∀ J q n X, R q → 0 < q → q ≤ n → n ≤ X →
      n % q = r q → J < g q → B J X n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ X,
      ((points (B J X) X).card : ℝ) ≤ (X : ℝ) * ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  intro ε hε
  obtain ⟨J₀,hJ₀⟩ := hsmall (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := hlim (ε/3) (by positivity)
  let J := max J₀ K
  obtain ⟨N,hN⟩ := hρ J (ε/3) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsub : points (retained R r g J) X ⊆ points (deleted R r) X := by
    intro n hn
    obtain ⟨hnx,q,hq,hp,hqn,hr,_⟩ := mem_points.mp hn
    exact mem_points.mpr ⟨hnx,q,hq,hp,hqn,hr⟩
  have hc : ((points (retained R r g J) X).card : ℝ) ≤
      ((points (deleted R r) X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hl : fraction (retained R r g J) X ≤ fraction (deleted R r) X :=
    div_le_div_of_nonneg_right hc hX'.le
  have hs : points (deleted R r) X ⊆ points (retained R r g J) X ∪ points (B J X) X := by
    intro n hn
    obtain ⟨hnx,q,hq,hp,hqn,hr⟩ := mem_points.mp hn
    by_cases hj : g q ≤ J
    · exact Finset.mem_union_left _ (mem_points.mpr ⟨hnx,q,hq,hp,hqn,hr,hj⟩)
    · exact Finset.mem_union_right _ (mem_points.mpr ⟨hnx, hcover J q n X hq hp hqn
        (Finset.mem_Icc.mp hnx).2 hr (by omega)⟩)
  have hcnt := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hcnt' : ((points (deleted R r) X).card : ℝ) ≤
      ((points (retained R r g J) X).card : ℝ) + ((points (B J X) X).card : ℝ) := by
    exact_mod_cast hcnt
  have hb := hJ₀ J (le_max_left _ _) X
  have hu : fraction (deleted R r) X ≤ fraction (retained R r g J) X + ε/3 := by
    unfold fraction
    apply (div_le_iff₀ hX').2
    rw [add_mul, div_mul_cancel₀ _ hX'.ne']
    linarith
  have hr := abs_lt.mp (hN X (le_trans (le_max_left _ _) hX))
  have hb' := abs_lt.mp (hK J (le_max_right _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The collective-tail version with the precise rational power witness.
    Hsmall is the uniform bound on late gates, not on late rule moduli. -/
theorem tail_power_gate_density (R : ℕ → Prop) (r g : ℕ → ℕ)
    (D : ℕ → Finset ℕ) (a : ℕ → ℕ → ℕ) (u v : ℕ → ℕ)
    (ρ : ℕ → ℝ) (β : ℝ)
    (hwitness : ∀ q, R q → 0 < q → ∃ d ∈ D (g q), d ∣ q ∧
      d ^ u (g q) ≤ q ^ v (g q) ∧ r q % d = a (g q) d)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ X,
      ((points (fun n => ∃ j, J < j ∧ shortGate D a u v j X n) X).card : ℝ)
        ≤ (X : ℝ) * ε)
    (hρ : ∀ J, HasDensity (retained R r g J) (ρ J))
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ J ≥ K, |ρ J - β| < ε) :
    HasDensity (deleted R r) β := by
  apply tail_density_transfer R r g (fun J X n => ∃ j, J < j ∧ shortGate D a u v j X n)
    ρ β _ hsmall hρ hlim
  intro J q n X hq hp hqn hnx hr hj
  obtain ⟨d,hd,hdq,hpow,ha⟩ := hwitness q hq hp
  refine ⟨g q,hj,d,hd,hpow.trans (Nat.pow_le_pow_left (hqn.trans hnx) _),?_⟩
  calc
    n % d = (n % q) % d := (Nat.mod_mod_of_dvd n hdq).symm
    _ = a (g q) d := by rw [hr,ha]

#print axioms gate_card
#print axioms finite_gate_bound
#print axioms omitted_bound
#print axioms density_transfer
#print axioms grouped_bound
#print axioms grouped_density_transfer
#print axioms divisor_gate_density
#print axioms power_gate_density
#print axioms tail_density_transfer
#print axioms tail_power_gate_density

end
end GateTransfer


namespace GateTransfer
noncomputable section
open Classical Finset

/-- Count a periodic residue mask using complete periods and at most one incomplete period. -/
theorem periodic_mask_card (X L : ℕ) (hL : 0 < L) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < L) :
    X / L * A.card ≤ ((range X).filter (fun n => n % L ∈ A)).card ∧
    ((range X).filter (fun n => n % L ∈ A)).card ≤ (X / L + 1) * A.card := by
  rw [← sum_card_fiberwise_eq_card_filter (range X) A (fun n => n % L)]
  have hc (a : ℕ) (ha : a ∈ A) : X / L ≤
      ((range X).filter (fun n => n % L = a)).card ∧
      ((range X).filter (fun n => n % L = a)).card ≤ X / L + 1 := by
    have hm : a % L = a := Nat.mod_eq_of_lt (hA a ha)
    have he : ((range X).filter (fun n => n % L = a)).card =
        X / L + if a < X % L then 1 else 0 := by
      rw [← Nat.count_eq_card_filter_range]
      simpa [Nat.ModEq, hm] using Nat.count_modEq_card X hL a
    rw [he]
    split_ifs <;> omega
  constructor
  · simpa [Nat.mul_comm] using Finset.sum_le_sum (fun a ha => (hc a ha).1)
  · simpa [Nat.mul_comm] using Finset.sum_le_sum (fun a ha => (hc a ha).2)

/-- Exact natural density of a residue mask, in the positive-integer convention. -/
theorem periodic_mask_density (L : ℕ) (hL : 0 < L) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < L) :
    HasDensity (fun n => (n-1) % L ∈ A) ((A.card : ℝ) / L) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((A.card : ℝ) / ε)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have he : (points (fun n => (n-1) % L ∈ A) X).card =
      ((range X).filter (fun n => n % L ∈ A)).card := by
    have hset : ((range X).filter (fun n => n % L ∈ A)).map
        ⟨fun n => n+1, fun x y h => by change x+1 = y+1 at h; omega⟩ =
        points (fun n => (n-1) % L ∈ A) X := by
      ext n
      simp only [mem_map, mem_filter, mem_range, mem_points, mem_Icc]
      constructor
      · rintro ⟨m,⟨hm,ha⟩,rfl⟩
        change (1 ≤ m+1 ∧ m+1 ≤ X) ∧ (m+1-1)%L ∈ A
        exact ⟨⟨by omega,by omega⟩,by simpa using ha⟩
      · rintro ⟨⟨hn,hx⟩,ha⟩
        refine ⟨n-1,⟨by omega,ha⟩,?_⟩
        change n-1+1 = n
        omega
    rw [← hset, card_map]
  have ⟨hl,hu⟩ := periodic_mask_card X L hL A hA
  rw [← he] at hl hu
  have hl' : (X / L : ℕ) * (A.card : ℝ) ≤
      ((points (fun n => (n-1) % L ∈ A) X).card : ℝ) := by exact_mod_cast hl
  have hu' : ((points (fun n => (n-1) % L ∈ A) X).card : ℝ) ≤
      ((X / L : ℕ) + 1 : ℝ) * (A.card : ℝ) := by exact_mod_cast hu
  have hq : ((X / L : ℕ) : ℝ) * L ≤ X := by exact_mod_cast Nat.div_mul_le_self X L
  have hq' : (X : ℝ) ≤ (((X / L : ℕ) : ℝ) + 1) * L := by
    exact_mod_cast (show X ≤ (X/L+1)*L by
      have h := Nat.div_add_mod X L
      have hm := Nat.mod_lt X hL
      rw [Nat.add_mul, one_mul]
      rw [Nat.mul_comm L (X/L)] at h
      omega)
  have hsmall : (A.card : ℝ) < ε * X := by
    have hnx : (N : ℝ) ≤ X := by exact_mod_cast (show N ≤ X by omega)
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).mp (hN.trans_le hnx)
  have hnon : 0 ≤ (A.card : ℝ) / L := by positivity
  have hmul : ((A.card : ℝ) / L) * L = A.card := by
    field_simp
  have hqA := mul_le_mul_of_nonneg_left hq hnon
  have hqA' := mul_le_mul_of_nonneg_left hq' hnon
  have hrewrite (t : ℝ) : (A.card : ℝ) / L * (t * L) = t * A.card := by
    rw [mul_comm t, ← mul_assoc, hmul, mul_comm]
  rw [hrewrite] at hqA
  rw [hrewrite] at hqA'
  unfold fraction
  apply abs_lt.mpr
  constructor
  · have hh : (A.card / (L : ℝ) - ε) * X <
        ((points (fun n => (n-1) % L ∈ A) X).card : ℝ) := by nlinarith
    have := (lt_div_iff₀ hX').2 hh
    linarith
  · have hh : ((points (fun n => (n-1) % L ∈ A) X).card : ℝ) <
        (A.card / (L : ℝ) + ε) * X := by nlinarith
    have := (div_lt_iff₀ hX').2 hh
    linarith


/-- A finite change does not affect natural density. -/
theorem density_eventually_eq {P Q : ℕ → Prop} {b : ℝ} (M : ℕ)
    (he : ∀ n ≥ M, P n ↔ Q n) (hQ : HasDensity Q b) :
    HasDensity P b := by
  intro ε hε
  obtain ⟨N,hN⟩ := hQ (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt ((M : ℝ) / (ε/2))
  refine ⟨max (max N K) 1, ?_⟩
  intro X hX
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h1 : points P X ⊆ points Q X ∪ range M := by
    intro n hn
    obtain ⟨hnx,hp⟩ := mem_points.mp hn
    by_cases hm : M ≤ n
    · exact mem_union_left _ (mem_points.mpr ⟨hnx,(he n hm).mp hp⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have h2 : points Q X ⊆ points P X ∪ range M := by
    intro n hn
    obtain ⟨hnx,hq⟩ := mem_points.mp hn
    by_cases hm : M ≤ n
    · exact mem_union_left _ (mem_points.mpr ⟨hnx,(he n hm).mpr hq⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have h1c := (card_le_card h1).trans (card_union_le _ _)
  have h2c := (card_le_card h2).trans (card_union_le _ _)
  rw [card_range] at h1c h2c
  have h1r : ((points P X).card : ℝ) ≤ (points Q X).card + M := by exact_mod_cast h1c
  have h2r : ((points Q X).card : ℝ) ≤ (points P X).card + M := by exact_mod_cast h2c
  have hkx : (K : ℝ) ≤ X := by exact_mod_cast (show K ≤ X by omega)
  have hm : (M : ℝ) / X < ε/2 := by
    apply (div_lt_iff₀ hX').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hK.trans_le hkx)
  have h1d := div_le_div_of_nonneg_right h1r hX'.le
  have h2d := div_le_div_of_nonneg_right h2r hX'.le
  rw [add_div] at h1d h2d
  have ht := abs_lt.mp (hN X (by omega))
  unfold fraction at *
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Any finite collection of positive congruence rules has ordinary density
    even with original activation at the modulus. -/
theorem finite_sieve_density (F : Finset ℕ) (r : ℕ → ℕ)
    (hF : ∀ q ∈ F, 0 < q) :
    ∃ b : ℝ, HasDensity (deleted (fun q => q ∈ F) r) b := by
  let L := ∏ q ∈ F, q
  have hL : 0 < L := Finset.prod_pos fun q hq => hF q hq
  let M := F.sup id + 1
  let A := (range L).filter (fun a => ∃ q ∈ F, (a+1) % q = r q)
  have hA : ∀ a ∈ A, a < L := fun a ha => mem_range.mp (mem_filter.mp ha).1
  refine ⟨(A.card : ℝ)/L, density_eventually_eq M ?_ (periodic_mask_density L hL A hA)⟩
  intro n hn
  have hn' : 1 ≤ n := by dsimp [M] at hn; omega
  have hqL (q : ℕ) (hq : q ∈ F) : q ∣ L := Finset.dvd_prod_of_mem id hq
  have hmod (q : ℕ) (hq : q ∈ F) : ((n-1)%L+1)%q = n%q := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (hqL q hq), ← Nat.add_mod]
    congr 1
    omega
  have hqle (q : ℕ) (hq : q ∈ F) : q ≤ n := by
    have h := Finset.le_sup (f := id) hq
    dsimp [M] at hn
    exact (show q ≤ F.sup id from h).trans (by omega)
  change (∃ q, q ∈ F ∧ 0 < q ∧ q ≤ n ∧ n % q = r q) ↔ (n-1)%L ∈ A
  simp only [A,mem_filter,mem_range,Nat.mod_lt _ hL,true_and]
  constructor
  · rintro ⟨q,hq,_,_,he⟩
    exact ⟨q,hq,(hmod q hq).trans he⟩
  · rintro ⟨q,hq,he⟩
    exact ⟨q,hq,hF q hq,hqle q hq,(hmod q hq).symm.trans he⟩

/-- Density values respect set inclusion. -/
theorem density_mono {P Q : ℕ → Prop} {a b : ℝ}
    (hab : ∀ n, P n → Q n) (ha : HasDensity P a) (hb : HasDensity Q b) :
    a ≤ b := by
  by_contra! h
  let ε := (a-b)/3
  have hp : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := ha ε hp
  obtain ⟨M,hM⟩ := hb ε hp
  let X := max N M
  have hf : fraction P X ≤ fraction Q X := by
    unfold fraction
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (show points P X ⊆ points Q X from
      fun n hn => mem_points.mpr ⟨(mem_points.mp hn).1, hab n (mem_points.mp hn).2⟩)
  have h1 := abs_lt.mp (hN X (le_max_left _ _))
  have h2 := abs_lt.mp (hM X (le_max_right _ _))
  dsimp [ε] at h1 h2
  linarith

theorem density_le_one {P : ℕ → Prop} {a : ℝ} (ha : HasDensity P a) : a ≤ 1 := by
  by_contra! h
  obtain ⟨N,hN⟩ := ha ((a-1)/2) (by linarith)
  let X := max N 1
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by dsimp [X]; omega)
  have hf : fraction P X ≤ 1 := by
    unfold fraction
    apply (div_le_iff₀ hx).mpr
    rw [one_mul]
    exact_mod_cast (show (points P X).card ≤ X by
      have h := card_le_card (filter_subset P (Icc 1 X))
      simpa [points] using h)
  have ht := abs_lt.mp (hN X (le_max_left _ _))
  linarith

/-- A summably gated sieve with finitely many rules per bounded group
    has ordinary density, with no assumed retained densities or limit. -/
theorem finite_bank_density (R : ℕ → Prop) (r g d a : ℕ → ℕ)
    (hd : ∀ j, 0 < d j)
    (hdiv : ∀ q, R q → 0 < q → d (g q) ∣ q)
    (hcompat : ∀ q, R q → 0 < q → r q % d (g q) = a (g q))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, (1 / (d j : ℝ)) ≤ ε)
    (hfinite : ∀ J, ∃ F : Finset ℕ, ∀ q, q ∈ F ↔ R q ∧ 0 < q ∧ g q ≤ J) :
    ∃ β : ℝ, HasDensity (deleted R r) β := by
  have hρ : ∀ J, ∃ b : ℝ, HasDensity (retained R r g J) b := by
    intro J
    obtain ⟨F,hF⟩ := hfinite J
    obtain ⟨b,hb⟩ := finite_sieve_density F r (fun q hq => ((hF q).mp hq).2.1)
    refine ⟨b,density_eventually_eq 0 ?_ hb⟩
    intro n _
    simp only [retained,deleted,hF]
    constructor
    · rintro ⟨q,hq,hp,hqn,hr,hj⟩
      exact ⟨q,⟨hq,hp,hj⟩,hp,hqn,hr⟩
    · rintro ⟨q,⟨hq,hp,hj⟩,_,hqn,hr⟩
      exact ⟨q,hq,hp,hqn,hr,hj⟩
  choose ρ hρ using hρ
  have hmono : Monotone ρ := by
    intro i j hij
    apply density_mono _ (hρ i) (hρ j)
    rintro n ⟨q,hq,hp,hn,hr,hg⟩
    exact ⟨q,hq,hp,hn,hr,hg.trans hij⟩
  have hbd : BddAbove (Set.range ρ) := ⟨1,by rintro _ ⟨i,rfl⟩; exact density_le_one (hρ i)⟩
  let β := sSup (Set.range ρ)
  refine ⟨β,divisor_gate_density R r g d a ρ β hd hdiv hcompat htail hρ ?_⟩
  intro ε hε
  have ht : β-ε < β := by linarith
  obtain ⟨y,hy,hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty ρ) ht
  obtain ⟨J,rfl⟩ := hy
  refine ⟨J,fun i hi => abs_lt.mpr ⟨?_,?_⟩⟩
  · have hh := hmono hi
    linarith
  · have hh : ρ i ≤ β := le_csSup hbd (Set.mem_range_self i)
    linarith

#print axioms periodic_mask_density
#print axioms finite_sieve_density
#print axioms finite_bank_density
end
end GateTransfer

namespace GateTransfer
noncomputable section
open Classical Finset Filter
open scoped Topology

/-- Odd primes have arbitrarily large finite reciprocal sums. -/
theorem large_odd_prime_pool (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) ∧
      B ≤ ∑ p ∈ P, (1 / (p : ℝ)) := by
  have h : ∃ S : Finset Nat.Primes, B+1 < ∑ p ∈ S, (1 / (p : ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨S,hS⟩ := h
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let T := S.erase two
  have hT : B ≤ ∑ p ∈ T, (1 / (p : ℝ)) := by
    by_cases hmem : two ∈ S
    · have he := Finset.sum_erase_add S (fun p : Nat.Primes => (1 / (p : ℝ))) hmem
      change (∑ p ∈ T, (1 / (p : ℝ))) + 1 / (two.val : ℝ) = _ at he
      norm_num [two] at he
      simp only [one_div] at hS ⊢
      linarith
    · rw [show T = S from erase_eq_of_notMem hmem]
      linarith
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨q.property,fun he => (mem_erase.mp hq).1 (Subtype.ext he)⟩
  · change B ≤ ∑ p ∈ T.image (fun q : Nat.Primes => q.val), (1 / (p : ℝ))
    have he := Finset.sum_image (s := T) (g := fun q : Nat.Primes => q.val)
      (f := fun p : ℕ => (1 / (p : ℝ))) (fun a _ b _ e => Subtype.ext e)
    rw [he]
    exact hT

def dyadicGate (K j : ℕ) : ℕ := 2^(K+j+1)

def dyadicIndex (K q : ℕ) : ℕ := q.factorization 2 - (K+1)

theorem dyadicGate_pos (K j : ℕ) : 0 < dyadicGate K j := by
  unfold dyadicGate
  positivity

theorem dyadicIndex_rule (K j p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    dyadicIndex K (dyadicGate K j * p) = j := by
  have hnot : ¬ 2 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h' | h'
    · omega
    · exact hp2 h'.symm
  unfold dyadicIndex dyadicGate
  rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnot]
  omega

/-- The rule bank for each exact 2-adic valuation can be chosen independently. -/
def dyadicRules (K : ℕ) (P : ℕ → Finset ℕ) (q : ℕ) : Prop :=
  ∃ j p, p ∈ P j ∧ q = dyadicGate K j * p

theorem dyadic_tail (K : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ G : Finset ℕ, (∀ j ∈ G, J < j) →
      ∑ j ∈ G, 1 / (dyadicGate K j : ℝ) ≤ ε := by
  intro ε hε
  have ht : Tendsto (fun j : ℕ => ((1 : ℝ)/2)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨J,fun G hG => ?_⟩
  let f : ℕ → ℝ := fun j => if J+1 ≤ j then (2⁻¹ : ℝ)^j else 0
  have hs : Summable f := by
    exact (summable_geometric_two.indicator {i | J+1 ≤ i}).congr
      (fun i => by simp [f, Set.indicator, one_div])
  have hsum : (∑' j, f j) = (2⁻¹ : ℝ)^J := by
    rw [show (∑' j, f j) = 2 * (2⁻¹ : ℝ)^(J+1) from tsum_geometric_inv_two_ge (J+1), pow_succ]
    ring
  calc
    _ ≤ ∑ j ∈ G, f j := by
      apply Finset.sum_le_sum
      intro j hj
      have hge : J+1 ≤ j := by have := hG j hj; omega
      simp only [f, if_pos hge, dyadicGate, Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow]
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    _ ≤ ∑' j, f j := hs.sum_le_tsum G (fun j _ => by dsimp [f]; split_ifs <;> positivity)
    _ = _ := hsum
    _ ≤ ε := by
      have h := hJ J (le_refl _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa only [one_div] using h.le

/-- For any finite odd-prime banks and compatible arbitrary remainders, the
    sieve has ordinary density at its original activation times. -/
theorem dyadic_bank_density (K : ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2)
    (hr : ∀ j p, p ∈ P j →
      r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j)) :
    ∃ β : ℝ, HasDensity (deleted (dyadicRules K P) r) β := by
  refine finite_bank_density (dyadicRules K P) r (dyadicIndex K) (dyadicGate K)
    (fun j => 2^(K+j)) (dyadicGate_pos K) ?_ ?_ (dyadic_tail K) ?_
  · rintro q ⟨j,p,hp,rfl⟩ _
    rw [dyadicIndex_rule K j p (hP j p hp).1 (hP j p hp).2]
    exact dvd_mul_right _ _
  · rintro q ⟨j,p,hp,rfl⟩ _
    rw [dyadicIndex_rule K j p (hP j p hp).1 (hP j p hp).2]
    exact hr j p hp
  · intro J
    refine ⟨(range (J+1)).biUnion (fun j => (P j).image (fun p => dyadicGate K j * p)),?_⟩
    intro q
    simp only [mem_biUnion,mem_range,mem_image,dyadicRules]
    constructor
    · rintro ⟨j,hj,p,hp,rfl⟩
      refine ⟨⟨j,p,hp,rfl⟩,Nat.mul_pos (dyadicGate_pos K j) (hP j p hp).1.pos,?_⟩
      rw [dyadicIndex_rule K j p (hP j p hp).1 (hP j p hp).2]
      omega
    · rintro ⟨⟨j,p,hp,rfl⟩,_,hj⟩
      rw [dyadicIndex_rule K j p (hP j p hp).1 (hP j p hp).2] at hj
      exact ⟨j,by omega,p,hp,rfl⟩

#print axioms large_odd_prime_pool
#print axioms dyadic_bank_density
end
end GateTransfer

namespace GateTransfer
noncomputable section
open Classical Finset

/-- Arbitrarily large sums of rule reciprocals, not of gate reciprocals. -/
theorem dyadic_rule_bill (K : ℕ) (P : ℕ → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2)
    (hPsum : ∀ j, (dyadicGate K j : ℝ) ≤ ∑ p ∈ P j, 1 / (p : ℝ)) :
    ∀ B : ℝ, ∃ F : Finset ℕ, (∀ q ∈ F, dyadicRules K P q) ∧
      B ≤ ∑ q ∈ F, 1 / (q : ℝ) := by
  intro B
  obtain ⟨N,hN⟩ := exists_nat_gt B
  let S := fun j => (P j).image (fun p => dyadicGate K j * p)
  let F := (range N).biUnion S
  have hdis : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨p,hp,he⟩ := mem_image.mp hqi
    obtain ⟨t,ht,he'⟩ := mem_image.mp hqj
    have hi' := dyadicIndex_rule K i p (hP i p hp).1 (hP i p hp).2
    have hj' := dyadicIndex_rule K j t (hP j t ht).1 (hP j t ht).2
    rw [he] at hi'
    rw [he'] at hj'
    exact hne (hi'.symm.trans hj')
  refine ⟨F, ?_, ?_⟩
  · intro q hq
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
    obtain ⟨p,hp,he⟩ := mem_image.mp hj
    exact ⟨j,p,hp,he.symm⟩
  · have hbig (j : ℕ) : (1 : ℝ) ≤ ∑ q ∈ S j, 1 / (q : ℝ) := by
      dsimp [S]
      rw [Finset.sum_image (fun p _ t _ h => Nat.eq_of_mul_eq_mul_left (dyadicGate_pos K j) h)]
      simp only [Nat.cast_mul, one_div, mul_inv_rev]
      rw [← Finset.sum_mul]
      have hd : 0 < (dyadicGate K j : ℝ) := by exact_mod_cast dyadicGate_pos K j
      have h := mul_le_mul_of_nonneg_right (hPsum j) (inv_nonneg.mpr hd.le)
      simp only [mul_inv_cancel₀ hd.ne', one_div] at h
      exact h
    calc
      B ≤ (N : ℝ) := hN.le
      _ = ∑ j ∈ range N, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ range N, ∑ q ∈ S j, 1 / (q : ℝ) := Finset.sum_le_sum fun j _ => hbig j
      _ = _ := (sum_biUnion hdis).symm

/-- All deleted points lie among positive multiples of 2^K. -/
theorem dyadic_density_bound (K : ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℕ) (β : ℝ)
    (hr : ∀ j p, p ∈ P j →
      r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j))
    (hβ : HasDensity (deleted (dyadicRules K P) r) β) :
    β ≤ 1 / (2^K : ℕ) := by
  have hp : 0 < (2^K : ℕ) := by positivity
  have hsub (X : ℕ) : points (deleted (dyadicRules K P) r) X ⊆
      points (fun n => 2^K ≤ n ∧ n % 2^K = 0) X := by
    intro n hn
    obtain ⟨hnx,q,⟨j,p,hp',rfl⟩,hqpos,hqn,hrn⟩ := mem_points.mp hn
    have hpow : (2^K : ℕ) ∣ 2^(K+j) := pow_dvd_pow _ (by omega)
    have hpow' : (2^K : ℕ) ∣ dyadicGate K j := pow_dvd_pow _ (by omega)
    have hdiv : (2^K : ℕ) ∣ dyadicGate K j * p := hpow'.trans (dvd_mul_right _ _)
    have hrem : n % (2^K) = 0 := by
      rw [← Nat.mod_mod_of_dvd n hdiv,hrn,
        ← Nat.mod_mod_of_dvd (r (dyadicGate K j * p)) hpow',hr j p hp',
        Nat.mod_eq_zero_of_dvd hpow]
    exact mem_points.mpr ⟨hnx,(Nat.le_of_dvd hqpos hdiv).trans hqn,hrem⟩
  have hb (X : ℕ) (hX : 0 < X) : fraction (deleted (dyadicRules K P) r) X ≤ 1 / (2^K : ℕ) := by
    unfold fraction
    have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
    apply (div_le_iff₀ hX').2
    rw [mul_comm]
    have hc : ((points (deleted (dyadicRules K P) r) X).card : ℝ) ≤
      ((points (fun n => 2^K ≤ n ∧ n % 2^K = 0) X).card : ℝ) := by
      exact_mod_cast card_le_card (hsub X)
    exact hc.trans (gate_cost X (2^K) 0 hp)
  by_contra! h
  obtain ⟨N,hN⟩ := hβ ((β - 1 / (2^K : ℕ))/2) (by linarith)
  have ht := abs_lt.mp (hN (max N 1) (le_max_left _ _))
  have hu := hb (max N 1) (by omega)
  linarith

/-- End-to-end existence: for every K there are finite banks with divergent
    rule sums and deletion density at most 2^-K for ANY compatible remainders. -/
theorem sparse_divergent_dyadic_sieve (K : ℕ) :
    ∃ P : ℕ → Finset ℕ,
      (∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2) ∧
      (∀ B : ℝ, ∃ F : Finset ℕ, (∀ q ∈ F, dyadicRules K P q) ∧
        B ≤ ∑ q ∈ F, 1 / (q : ℝ)) ∧
      (∀ r : ℕ → ℕ, (∀ j p, p ∈ P j →
        r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j)) →
          ∃ β : ℝ, HasDensity (deleted (dyadicRules K P) r) β ∧ β ≤ 1 / (2^K : ℕ)) := by
  choose P hP hsum using fun j : ℕ => large_odd_prime_pool (dyadicGate K j : ℝ)
  refine ⟨P,hP,dyadic_rule_bill K P hP hsum,?_⟩
  intro r hr
  obtain ⟨β,hβ⟩ := dyadic_bank_density K P r hP hr
  exact ⟨β,hβ,dyadic_density_bound K P r β hr hβ⟩

#print axioms dyadic_rule_bill
#print axioms sparse_divergent_dyadic_sieve
end
end GateTransfer

namespace GateTransfer
noncomputable section
open Classical Finset

theorem dyadic_gate_disjoint (K i j n : ℕ) (hi : n % dyadicGate K i = 2^(K+i))
    (hj : n % dyadicGate K j = 2^(K+j)) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this j i hj hi (by omega)).symm
  by_contra he
  have hd : dyadicGate K i ∣ 2^(K+j) := pow_dvd_pow _ (by omega)
  have hd' : dyadicGate K i ∣ dyadicGate K j := pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mod_of_dvd n hd',hj,Nat.mod_eq_zero_of_dvd hd] at hi
  have hp : 0 < (2^(K+i) : ℕ) := by positivity
  omega

theorem dyadic_coprime_prime (K j p : ℕ) (hp : Nat.Prime p) (hn : p ≠ 2) :
    (dyadicGate K j).Coprime p := by
  exact ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hn)).pow_left _

/-- Each normalized rule has a private positive-density residue class, all
    of whose sufficiently large integers hit this rule and no other rule. -/
theorem dyadic_private_class (K : ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2)
    (hr : ∀ j p, p ∈ P j → r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j))
    (hnorm : ∀ j p, p ∈ P j → r (dyadicGate K j * p) < dyadicGate K j * p)
    (j p : ℕ) (hp : p ∈ P j) :
    ∃ L c : ℕ, 0 < L ∧ c < L ∧ ∀ n ≥ L, n % L = c →
      (dyadicGate K j * p ≤ n ∧ n % (dyadicGate K j * p) = r (dyadicGate K j * p)) ∧
      ¬ deleted (fun q => dyadicRules K P q ∧ q ≠ dyadicGate K j * p) r n := by
  let D := dyadicGate K j
  let F := insert D (P j)
  have hD : 0 < D := dyadicGate_pos K j
  have hDnot : D ∉ P j := by
    intro h
    have hc := dyadic_coprime_prime K j D (hP j D h).1 (hP j D h).2
    change D.Coprime D at hc
    have hh : D = 1 := by simpa [Nat.Coprime] using hc
    have h2 : 2 ≤ D := by
      change 2 ≤ 2^(K+j+1)
      exact Nat.le_self_pow (by omega) _
    omega
  have hF : ∀ t ∈ F, t ≠ 0 := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact hD.ne'
    · exact (hP j t h).1.ne_zero
  have hco : Set.Pairwise (F : Set ℕ) (fun u v => Nat.Coprime u v) := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_insert.mp hv with rfl | hv
      · contradiction
      · exact dyadic_coprime_prime K j v (hP j v hv).1 (hP j v hv).2
    · rcases mem_insert.mp hv with rfl | hv
      · exact (dyadic_coprime_prime K j u (hP j u hu).1 (hP j u hu).2).symm
      · exact (Nat.coprime_primes (hP j u hu).1 (hP j v hv).1).mpr huv
  let b := fun t => if t = D then 2^(K+j) else
    if t = p then r (D*t) else r (D*t)+1
  let z := Nat.chineseRemainderOfFinset b id F hF hco
  let L := ∏ t ∈ F, t
  have hL : 0 < L := Finset.prod_pos fun t ht => Nat.pos_of_ne_zero (hF t ht)
  have hz : (z : ℕ) < L := Nat.chineseRemainderOfFinset_lt_prod b id hF hco
  refine ⟨L,z,hL,hz,?_⟩
  intro n hn hnc
  have hmod (t : ℕ) (ht : t ∈ F) : n ≡ b t [MOD t] := by
    have htL : t ∣ L := Finset.dvd_prod_of_mem id ht
    have hmodL : n ≡ (z : ℕ) [MOD L] := by
      change n % L = (z : ℕ) % L
      rw [hnc,Nat.mod_eq_of_lt hz]
    exact (hmodL.of_dvd htL).trans (z.property t ht)
  have hgate : n % D = 2^(K+j) := by
    have he := hmod D (mem_insert_self D _)
    have hs : 2^(K+j) < D := by
      change 2^(K+j) < 2^(K+j+1)
      rw [pow_succ]
      have : 0 < (2^(K+j) : ℕ) := by positivity
      omega
    simpa [b,Nat.ModEq,Nat.mod_eq_of_lt hs] using he
  have hpD : p ≠ D := fun he => hDnot (he ▸ hp)
  have hhit : n ≡ r (D*p) [MOD D*p] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (dyadic_coprime_prime K j p (hP j p hp).1 (hP j p hp).2)).mp
    refine ⟨?_,?_⟩
    · change n%D = r (D*p)%D
      exact hgate.trans (hr j p hp).symm
    · simpa [b,hpD] using hmod p (mem_insert_of_mem hp)
  have hprod : D*p ∣ L := by
    have hDdiv : D ∣ L := Finset.dvd_prod_of_mem id (mem_insert_self D _)
    have hpdiv : p ∣ L := Finset.dvd_prod_of_mem id (mem_insert_of_mem hp)
    exact (dyadic_coprime_prime K j p (hP j p hp).1 (hP j p hp).2).mul_dvd_of_dvd_of_dvd hDdiv hpdiv
  constructor
  · exact ⟨(Nat.le_of_dvd hL hprod).trans hn, by
      change n % (D*p) = r (D*p)
      change n % (D*p) = r (D*p) % (D*p) at hhit
      exact hhit.trans (Nat.mod_eq_of_lt (hnorm j p hp))⟩
  · rintro ⟨q,⟨⟨i,t,ht,rfl⟩,hne⟩,_,_,hrem⟩
    have hi : n % dyadicGate K i = 2^(K+i) := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_right (dyadicGate K i) t), hrem, hr i t ht]
    have hei := dyadic_gate_disjoint K i j n hi hgate
    subst i
    have htD : t ≠ D := fun he => hDnot (he ▸ ht)
    have htp : t ≠ p := by
      intro he
      subst t
      exact hne rfl
    have hbad := hmod t (mem_insert_of_mem ht)
    have hbad' : n % t = (r (D*t)+1)%t := by
      simpa [b,htD,htp,Nat.ModEq] using hbad
    have hgood : n % t = r (D*t)%t := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left t D), hrem]
    have hprime := (hP j t ht).1.two_le
    have he : r (D*t) + 0 ≡ r (D*t)+1 [MOD t] := by
      simpa [Nat.ModEq] using hgood.symm.trans hbad'
    have he' := Nat.ModEq.add_left_cancel' (r (D*t)) he
    have hlt : 1 < t := by omega
    simp [Nat.ModEq,Nat.mod_eq_of_lt hlt] at he'

#print axioms dyadic_private_class
end
end GateTransfer

namespace GateTransfer
noncomputable section
open Classical Finset

theorem density_disjoint_add {P Q : ℕ → Prop} {a b : ℝ}
    (hd : ∀ n, ¬(P n ∧ Q n)) (ha : HasDensity P a) (hb : HasDensity Q b) :
    HasDensity (fun n => P n ∨ Q n) (a+b) := by
  intro ε he
  obtain ⟨N,hN⟩ := ha (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := hb (ε/2) (by positivity)
  refine ⟨max N M,fun X hx => ?_⟩
  have hU : points (fun n => P n ∨ Q n) X = points P X ∪ points Q X := by
    ext n
    simp only [mem_points,mem_union]
    tauto
  have hd' : Disjoint (points P X) (points Q X) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact hd n ⟨(mem_points.mp hn).2,(mem_points.mp hm).2⟩
  have hE : fraction (fun n => P n ∨ Q n) X = fraction P X + fraction Q X := by
    unfold fraction
    rw [hU,card_union_of_disjoint hd',Nat.cast_add,add_div]
  rw [hE]
  have h1 := abs_lt.mp (hN X (le_trans (le_max_left _ _) hx))
  have h2 := abs_lt.mp (hM X (le_trans (le_max_right _ _) hx))
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The density of any residue class with an arbitrary finite activation threshold. -/
theorem class_density (L c M : ℕ) (hL : 0 < L) (hc : c < L) :
    HasDensity (fun n => M ≤ n ∧ n%L=c) (1/(L : ℝ)) := by
  let a := (c+L-1)%L
  have ha : a < L := Nat.mod_lt _ hL
  have hd := periodic_mask_density L hL {a} (by simpa using ha)
  simp only [card_singleton,Nat.cast_one] at hd
  apply density_eventually_eq (max M 1) _ hd
  intro n hn
  have hn' : 1 ≤ n := by omega
  have hM : M ≤ n := by omega
  have hshift : ((n-1)%L+1)%L = n%L := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have has : (a+1)%L = c := by
    dsimp [a]
    rw [Nat.mod_add_mod]
    have he : c+L-1+1 = c+L := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hc]
  simp only [mem_singleton,hM,true_and]
  constructor
  · intro h
    have hh : (n-1)%L < L := Nat.mod_lt _ hL
    have he : ((n-1)%L+1)%L = (a+1)%L := hshift.trans (h.trans has.symm)
    have hh' : (n-1)%L+1 ≡ a+1 [MOD L] := he
    have hr := Nat.ModEq.add_right_cancel' 1 hh'
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt ha] using hr
  · intro h
    rw [← hshift,h,has]

/-- Removing any single normalized rule strictly lowers the limiting
    deletion density, by at least the reciprocal of its private period. -/
theorem dyadic_strict_drop (K : ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2)
    (hr : ∀ j p, p ∈ P j → r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j))
    (hnorm : ∀ j p, p ∈ P j → r (dyadicGate K j * p) < dyadicGate K j * p)
    (j p : ℕ) (hp : p ∈ P j) (β : ℝ)
    (hβ : HasDensity (deleted (dyadicRules K P) r) β) :
    ∃ β' : ℝ, HasDensity (deleted (fun q => dyadicRules K P q ∧ q ≠ dyadicGate K j * p) r) β'
      ∧ β' < β := by
  let D := dyadicGate K j
  let P' := fun i => if i=j then (P i).erase p else P i
  have hsub (i t : ℕ) (ht : t ∈ P' i) : t ∈ P i := by
    dsimp [P'] at ht
    split_ifs at ht with h
    · exact (mem_erase.mp ht).2
    · exact ht
  obtain ⟨β',hβ'⟩ := dyadic_bank_density K P' r
    (fun i t ht => hP i t (hsub i t ht)) (fun i t ht => hr i t (hsub i t ht))
  have heq (q : ℕ) : dyadicRules K P' q ↔ dyadicRules K P q ∧ q ≠ D*p := by
    constructor
    · rintro ⟨i,t,ht,rfl⟩
      refine ⟨⟨i,t,hsub i t ht,rfl⟩,?_⟩
      intro he
      have hi := dyadicIndex_rule K i t (hP i t (hsub i t ht)).1 (hP i t (hsub i t ht)).2
      have hj := dyadicIndex_rule K j p (hP j p hp).1 (hP j p hp).2
      change dyadicGate K i * t = dyadicGate K j * p at he
      rw [he,hj] at hi
      subst i
      have ht' : t = p := Nat.eq_of_mul_eq_mul_left (dyadicGate_pos K j) he
      subst t
      simp [P'] at ht
    · rintro ⟨⟨i,t,ht,rfl⟩,hne⟩
      refine ⟨i,t,?_,rfl⟩
      dsimp [P']
      split_ifs with h
      · subst i
        exact mem_erase.mpr ⟨fun he => hne (by rw [he]),ht⟩
      · exact ht
  have hremoved : HasDensity (deleted (fun q => dyadicRules K P q ∧ q ≠ D*p) r) β' := by
    apply density_eventually_eq 0 _ hβ'
    intro n _
    unfold deleted
    simp only [heq]
  obtain ⟨L,c,hL,hc,hpriv⟩ := dyadic_private_class K P r hP hr hnorm j p hp
  let A := fun n => L ≤ n ∧ n%L = c
  let B := deleted (fun q => dyadicRules K P q ∧ q ≠ D*p) r
  have hA : HasDensity A (1/(L : ℝ)) := class_density L c L hL hc
  have hB : HasDensity B β' := hremoved
  have hdis : ∀ n, ¬(A n ∧ B n) := by
    rintro n ⟨⟨hn,hc'⟩,hb⟩
    exact (hpriv n hn hc').2 hb
  have hmon : ∀ n, A n ∨ B n → deleted (dyadicRules K P) r n := by
    intro n h
    rcases h with ha | ⟨q,⟨hq,_⟩,hqpos,hqn,hrn⟩
    · obtain ⟨hqn,hrn⟩ := (hpriv n ha.1 ha.2).1
      exact ⟨D*p,⟨j,p,hp,rfl⟩,Nat.mul_pos (dyadicGate_pos K j) (hP j p hp).1.pos,hqn,hrn⟩
    · exact ⟨q,hq,hqpos,hqn,hrn⟩
  have hle := density_mono hmon (density_disjoint_add hdis hA hB) hβ
  have hpos : 0 < 1/(L : ℝ) := by positivity
  exact ⟨β',hremoved,by linarith⟩

#print axioms class_density
#print axioms dyadic_strict_drop
end
end GateTransfer

namespace GateTransfer
noncomputable section
open Classical Finset
open scoped Topology

/-- The finite-sum tail condition follows from ordinary summability. -/
theorem finite_bank_density_of_summable (R : ℕ → Prop) (r g d a : ℕ → ℕ)
    (hd : ∀ j, 0 < d j)
    (hdiv : ∀ q, R q → 0 < q → d (g q) ∣ q)
    (hcompat : ∀ q, R q → 0 < q → r q % d (g q) = a (g q))
    (hs : Summable (fun j => 1 / (d j : ℝ)))
    (hfinite : ∀ J, ∃ F : Finset ℕ, ∀ q, q ∈ F ↔ R q ∧ 0 < q ∧ g q ≤ J) :
    ∃ β : ℝ, HasDensity (deleted R r) β := by
  refine finite_bank_density R r g d a hd hdiv hcompat ?_ hfinite
  intro ε hε
  obtain ⟨S,hS⟩ := hs.vanishing (Metric.ball_mem_nhds (0 : ℝ) hε)
  refine ⟨S.sup id,fun G hG => ?_⟩
  have hdis : Disjoint G S := by
    apply Finset.disjoint_left.mpr
    intro j hj hs
    have h := Finset.le_sup (f := id) hs
    exact (not_lt_of_ge h) (hG j hj)
  have h := hS G hdis
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

/-- The three conclusions of the manuscript's sparse divergent sieve theorem. -/
theorem sparse_indispensable_dyadic_sieve (K : ℕ) :
    ∃ P : ℕ → Finset ℕ,
      (∀ j p, p ∈ P j → Nat.Prime p ∧ p ≠ 2) ∧
      (∀ B : ℝ, ∃ F : Finset ℕ, (∀ q ∈ F, dyadicRules K P q) ∧
        B ≤ ∑ q ∈ F, 1 / (q : ℝ)) ∧
      (∀ r : ℕ → ℕ, (∀ j p, p ∈ P j →
        r (dyadicGate K j * p) % dyadicGate K j = 2^(K+j)) →
        (∀ j p, p ∈ P j → r (dyadicGate K j * p) < dyadicGate K j * p) →
        ∃ β : ℝ, HasDensity (deleted (dyadicRules K P) r) β ∧ β ≤ 1/(2^K : ℕ) ∧
          ∀ j p, p ∈ P j → ∃ β' : ℝ,
            HasDensity (deleted (fun q => dyadicRules K P q ∧ q ≠ dyadicGate K j * p) r) β'
            ∧ β' < β) := by
  obtain ⟨P,hP,hbill,hdensity⟩ := sparse_divergent_dyadic_sieve K
  refine ⟨P,hP,hbill,?_⟩
  intro r hr hn
  obtain ⟨β,hβ,hbound⟩ := hdensity r hr
  exact ⟨β,hβ,hbound,fun j p hp => dyadic_strict_drop K P r hP hr hn j p hp β hβ⟩

#print axioms finite_bank_density_of_summable
#print axioms sparse_indispensable_dyadic_sieve
end
end GateTransfer
