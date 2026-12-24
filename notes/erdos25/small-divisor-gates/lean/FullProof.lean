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
