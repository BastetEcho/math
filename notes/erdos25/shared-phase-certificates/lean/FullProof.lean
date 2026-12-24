import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace PhaseCertificate
noncomputable section
open Classical

variable {ι : Type*}

/-- Sum on the first n consecutive orbit points, including the start. -/
def orbitSum (T : ι → ι) (f : ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 0
  | n+1, x => f x + orbitSum T f n (T x)

/-- Largest initial partial sum, including the empty sum, through horizon n. -/
def runMax (T : ι → ι) (h : ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (h x + runMax T h n (T x))

theorem runMax_nonneg (T : ι → ι) (h : ι → ℝ) (n : ℕ) (x : ι) :
    0 ≤ runMax T h n x := by
  cases n with
  | zero => simp [runMax]
  | succ n => exact le_max_left _ _

theorem runMax_step (T : ι → ι) (h : ι → ℝ) (n : ℕ) (x : ι) :
    runMax T h n x ≤ runMax T h (n+1) x := by
  induction n generalizing x with
  | zero => exact runMax_nonneg T h 1 x
  | succ n ih =>
    simp only [runMax]
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

theorem runMax_mono (T : ι → ι) (h : ι → ℝ) (x : ι) :
    Monotone (fun n => runMax T h n x) :=
  monotone_nat_of_le_succ fun n => runMax_step T h n x

theorem orbitSum_le_runMax (T : ι → ι) (h : ι → ℝ) (n : ℕ) (x : ι) :
    orbitSum T h n x ≤ runMax T h n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [orbitSum,runMax]
    exact (add_le_add_right (ih (T x)) _).trans (le_max_right _ _)

theorem orbitSum_sub_const (T : ι → ι) (g : ι → ℝ) (lam : ℝ) (n : ℕ) (x : ι) :
    orbitSum T (fun y => g y - lam) n x =
      orbitSum T g n x - (n : ℝ) * lam := by
  induction n generalizing x with
  | zero => simp [orbitSum]
  | succ n ih =>
    simp only [orbitSum,ih,Nat.cast_succ]
    ring

variable [Fintype ι]

/-- The bad starts: at least one of the first H averages strictly exceeds λ. -/
def badStarts (T : ι → ι) (g : ι → ℝ) (lam : ℝ) (H : ℕ) : Finset ι :=
  univ.filter (fun x => ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ (n : ℝ) * lam < orbitSum T g n x)

/-- Finite maximal inequality for an arbitrary permutation.
    The right side has no factor depending on the horizon or orbit length. -/
theorem maximal_count (T : Equiv.Perm ι) (g : ι → ℝ) (lam : ℝ) (H : ℕ)
    (hg : ∀ x, 0 ≤ g x) (hlam : 0 < lam) :
    lam * ((badStarts T g lam H).card : ℝ) ≤ ∑ x, g x := by
  classical
  let h := fun x => g x - lam
  let M := fun x => runMax T h H x
  let B := univ.filter (fun x => 0 < M x)
  have hb : badStarts T g lam H ⊆ B := by
    intro x hx
    obtain ⟨n,hn,hnH,hv⟩ := (mem_filter.mp hx).2
    have hs : 0 < orbitSum T h n x := by
      dsimp [h]
      rw [orbitSum_sub_const]
      linarith
    exact mem_filter.mpr ⟨mem_univ _, hs.trans_le
      ((orbitSum_le_runMax T h n x).trans (runMax_mono T h x hnH))⟩
  have hm (x : ι) : 0 ≤ M x := runMax_nonneg T h H x
  have hp (x : ι) (hx : 0 < M x) : lam + M x ≤ g x + M (T x) := by
    cases H with
    | zero => simp [M,runMax] at hx
    | succ n =>
      have hpositive : 0 < max 0 (h x + runMax T h n (T x)) := hx
      have he : 0 < h x + runMax T h n (T x) := by
        rcases lt_max_iff.mp hpositive with h0 | h1
        · exact (lt_irrefl _ h0).elim
        · exact h1
      have hM : M x = h x + runMax T h n (T x) := by
        change max 0 _ = _
        exact max_eq_right he.le
      have hmono : runMax T h n (T x) ≤ M (T x) := runMax_step T h n (T x)
      dsimp [h] at hM
      linarith
  have hpt (x : ι) :
      (if x ∈ B then lam else 0) + M x ≤ g x + M (T x) := by
    by_cases hx : 0 < M x
    · have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _,hx⟩
      rw [if_pos hxB]
      exact hp x hx
    · have hxB : x ∉ B := fun hh => hx (mem_filter.mp hh).2
      rw [if_neg hxB,zero_add]
      have hz : M x = 0 := le_antisymm (le_of_not_gt hx) (hm x)
      rw [hz]
      exact add_nonneg (hg x) (hm (T x))
  have hs := Finset.sum_le_sum (s := (univ : Finset ι)) (fun x _ => hpt x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  have he : (∑ x, M (T x)) = ∑ x, M x := Equiv.sum_comp T M
  rw [he] at hs
  have hs' : (∑ x, if x ∈ B then lam else 0) ≤ ∑ x, g x := by linarith
  have hsum : (∑ x, if x ∈ B then lam else 0) = (B.card : ℝ) * lam := by
    rw [← Finset.sum_filter]
    simp [B]
  rw [hsum] at hs'
  have hc : ((badStarts T g lam H).card : ℝ) ≤ B.card := by
    exact_mod_cast card_le_card hb
  calc
    _ ≤ lam * (B.card : ℝ) := mul_le_mul_of_nonneg_left hc hlam.le
    _ = (B.card : ℝ) * lam := mul_comm _ _
    _ ≤ _ := hs'

/-- Count phases at which an estimator violates error ε at some cutoff in
    the entire interval [N₀,H]. The deterministic prefix error η and
    omitted periodic mass α-β are each at most ε/4. -/
def inaccurate (est : ℕ → ι → ℝ) (α ε : ℝ) (N₀ H : ℕ) : Finset ι :=
  univ.filter (fun x => ∃ n : ℕ, N₀ ≤ n ∧ n ≤ H ∧ ε < |est n x - α|)

theorem joint_error_count (T : Equiv.Perm ι) (g : ι → ℝ)
    (est : ℕ → ι → ℝ) (α β ε η : ℝ) (N₀ H : ℕ)
    (hg : ∀ x, 0 ≤ g x) (hε : 0 < ε) (hN : 0 < N₀)
    (hβ : β ≤ α) (_hη : 0 ≤ η) (hgap : α-β ≤ η) (hsmall : η ≤ ε/4)
    (hlower : ∀ n x, N₀ ≤ n → n ≤ H → β-η ≤ est n x)
    (hupper : ∀ n x, N₀ ≤ n → n ≤ H →
      est n x ≤ β+η+orbitSum T g n x / (n : ℝ)) :
    (ε/2) * ((inaccurate est α ε N₀ H).card : ℝ) ≤ ∑ x, g x := by
  classical
  have hsub : inaccurate est α ε N₀ H ⊆ badStarts T g (ε/2) H := by
    intro x hx
    obtain ⟨n,hn0,hnH,he⟩ := (mem_filter.mp hx).2
    have hlo := hlower n x hn0 hnH
    have hup := hupper n x hn0 hnH
    have hn : 0 < n := hN.trans_le hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hpos : ε < est n x - α := by
      rcases lt_abs.mp he with he' | he'
      · exact he'
      · exfalso
        linarith
    have hmean : ε/2 < orbitSum T g n x / (n : ℝ) := by linarith
    exact mem_filter.mpr ⟨mem_univ _,n,hn,hnH,by
      have hh := (lt_div_iff₀ hn').mp hmean
      simpa [mul_comm] using hh⟩
  have hc : ((inaccurate est α ε N₀ H).card : ℝ) ≤ (badStarts T g (ε/2) H).card := by
    exact_mod_cast card_le_card hsub
  calc
    _ ≤ (ε/2) * ((badStarts T g (ε/2) H).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := maximal_count T g (ε/2) H hg (by positivity)

#print axioms maximal_count
#print axioms joint_error_count
end
end PhaseCertificate

namespace PhaseCertificate
noncomputable section
open Classical Finset
variable {ι : Type*}

theorem orbitSum_add (T : ι → ι) (f : ι → ℝ) (m n : ℕ) (x : ι) :
    orbitSum T f (m+n) x =
      orbitSum T f m x + orbitSum T f n ((T^[m]) x) := by
  induction m generalizing x with
  | zero => simp [orbitSum]
  | succ m ih =>
    rw [Nat.succ_add,orbitSum,ih,orbitSum,Function.iterate_succ_apply]
    ring

theorem orbitSum_range (T : ι → ι) (f : ι → ℝ) (n : ℕ) (x : ι) :
    orbitSum T f n x = ∑ i ∈ range n, f ((T^[i]) x) := by
  induction n generalizing x with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [orbitSum,ih,Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    ring

theorem orbitSum_nonneg (T : ι → ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ι) :
    0 ≤ orbitSum T f n x := by
  rw [orbitSum_range]
  exact sum_nonneg fun i _ => hf _

theorem orbitSum_le_count (T : ι → ι) (f : ι → ℝ) (hf : ∀ x, f x ≤ 1) (n : ℕ) (x : ι) :
    orbitSum T f n x ≤ n := by
  rw [orbitSum_range]
  calc
    _ ≤ ∑ i ∈ range n, (1:ℝ) := sum_le_sum fun _ _ => hf _
    _ = _ := by simp

theorem orbitSum_blocks (T : ι → ι) (f : ι → ℝ) (L : ℕ) (m : ℝ)
    (hcycle : ∀ x, orbitSum T f L x = m) (k : ℕ) (x : ι) :
    orbitSum T f (k*L) x = (k:ℝ)*m := by
  induction k generalizing x with
  | zero => simp [orbitSum]
  | succ k ih =>
    rw [Nat.succ_mul,orbitSum_add,ih,hcycle,Nat.cast_succ]
    ring

/-- In any cycle, a bounded periodic mask's count differs from its mean
    times the length by at most one period. -/
theorem orbitSum_period_bound (T : ι → ι) (f : ι → ℝ)
    (L : ℕ) (hL : 0 < L) (m : ℝ)
    (hcycle : ∀ x, orbitSum T f L x = m)
    (hnon : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ 1) (N : ℕ) (x : ι) :
    |orbitSum T f N x - (N:ℝ)*(m/L)| ≤ L := by
  have hm0 : 0 ≤ m := by rw [← hcycle x]; exact orbitSum_nonneg T f hnon L x
  have hm1 : m ≤ L := by rw [← hcycle x]; exact orbitSum_le_count T f hle L x
  let k := N / L
  let r := N % L
  have hN : k*L+r=N := by
    dsimp [k,r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N L
  have hrlt : r < L := Nat.mod_lt N hL
  have hs : orbitSum T f N x = (k:ℝ)*m + orbitSum T f r ((T^[k*L]) x) := by
    conv_lhs => rw [← hN,orbitSum_add,orbitSum_blocks T f L m hcycle]
  have hcr : (N:ℝ) = (k:ℝ)*(L:ℝ)+(r:ℝ) := by exact_mod_cast hN.symm
  have hl' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hβ0 : 0 ≤ m/L := by positivity
  have hβ1 : m/L ≤ 1 := (div_le_iff₀ hl').2 (by simpa using hm1)
  have hr0 := orbitSum_nonneg T f hnon r ((T^[k*L]) x)
  have hr1 := orbitSum_le_count T f hle r ((T^[k*L]) x)
  have hr' : (r:ℝ) ≤ L := by exact_mod_cast hrlt.le
  have hp : 0 ≤ (r:ℝ)*(m/L) := by positivity
  have hp' : (r:ℝ)*(m/L) ≤ r := by
    simpa using mul_le_mul_of_nonneg_left hβ1 (Nat.cast_nonneg r)
  have he : (N:ℝ)*(m/L) = (k:ℝ)*m + (r:ℝ)*(m/L) := by
    rw [hcr,add_mul,mul_assoc,mul_div_cancel₀ _ hl'.ne']
  rw [hs,he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [Fintype ι]

/-- Actual delayed count along a finite orbit, with a nested mask
    selecting events available at each time i+1. -/
def activatedCount (T : ι → ι) (A : ℕ → ι → Prop) (n : ℕ) (x : ι) : ℝ :=
  ∑ i ∈ range n, if A (i+1) ((T^[i]) x) then (1:ℝ) else 0

def indicator (A : ι → Prop) (x : ι) : ℝ := if A x then 1 else 0

omit [Fintype ι] in theorem indicator_nonneg (A : ι → Prop) (x : ι) : 0 ≤ indicator A x := by
  unfold indicator; split_ifs <;> norm_num
omit [Fintype ι] in theorem indicator_le_one (A : ι → Prop) (x : ι) : indicator A x ≤ 1 := by
  unfold indicator; split_ifs <;> norm_num

omit [Fintype ι] in theorem activated_upper (T : ι → ι) (A : ℕ → ι → Prop)
    (hA : ∀ i j, i≤j → ∀ x, A i x → A j x)
    (K H n : ℕ) (hnH : n≤H) (hKH : K≤H) (x : ι) :
    activatedCount T A n x ≤ orbitSum T (indicator (A K)) n x +
      orbitSum T (indicator (fun y => A H y ∧ ¬ A K y)) n x := by
  unfold activatedCount
  rw [orbitSum_range,orbitSum_range,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hih : i+1≤H := (Nat.succ_le_of_lt (mem_range.mp hi)).trans hnH
  have hk : A K ((T^[i]) x) → A H ((T^[i]) x) := hA K H hKH _
  have ha : A (i+1) ((T^[i]) x) → A H ((T^[i]) x) := hA _ _ hih _
  unfold indicator
  by_cases h1 : A (i+1) ((T^[i]) x)
  · by_cases h2 : A K ((T^[i]) x)
    · simp [h1,h2]
    · simp [h1,h2,ha h1]
  · by_cases h2 : A K ((T^[i]) x) <;> simp [h1,h2]
    split_ifs <;> norm_num

omit [Fintype ι] in theorem activated_lower (T : ι → ι) (A : ℕ → ι → Prop)
    (hA : ∀ i j, i≤j → ∀ x, A i x → A j x)
    (K n : ℕ) (x : ι) :
    orbitSum T (indicator (A K)) n x - K ≤ activatedCount T A n x := by
  unfold activatedCount
  rw [orbitSum_range,sub_le_iff_le_add]
  have hs : (∑ i ∈ range n, indicator (A K) ((T^[i]) x)) ≤
      (∑ i ∈ range n, if A (i+1) ((T^[i]) x) then (1:ℝ) else 0) +
        (∑ i ∈ range n, if i<K then (1:ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h : i<K
    · unfold indicator
      simp only [if_pos h]
      split_ifs <;> norm_num
    · have hKA : A K ((T^[i]) x) → A (i+1) ((T^[i]) x) :=
        hA K (i+1) (by omega) _
      by_cases hh : A K ((T^[i]) x)
      · simp [indicator,h,hh,hKA hh]
      · simp [indicator,h,hh]
        split_ifs <;> norm_num
  have he : (∑ i ∈ range n, if i<K then (1:ℝ) else 0) ≤ K := by
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hc := card_le_card (show (range n).filter (fun i => i<K) ⊆ range K from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    rw [card_range] at hc
    exact_mod_cast hc
  linarith

/-- Joint finite-horizon error bound for a genuinely activated finite
    periodic sieve. Masks need only be nested. -/
theorem activated_joint_bound (T : Equiv.Perm ι) (A : ℕ → ι → Prop)
    (hA : ∀ i j, i≤j → ∀ x, A i x → A j x)
    (L K N₀ H : ℕ) (hL : 0<L) (hN : 0<N₀) (hKH : K≤H)
    (α β ε η : ℝ)
    (hcycle : ∀ x, orbitSum T (indicator (A K)) L x = β * (L:ℝ))
    (hε : 0<ε) (hη : 0≤η) (hβ : β≤α) (hgap : α-β≤η) (hsmall : η≤ε/4)
    (hprefix : (K+L:ℝ) ≤ (N₀:ℝ)*η) :
    (ε/2) * ((inaccurate (fun n x => activatedCount T A n x / (n:ℝ))
       α ε N₀ H).card : ℝ) ≤ ∑ x, indicator (fun y => A H y ∧ ¬ A K y) x := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hb (n : ℕ) (x : ι) := orbitSum_period_bound T (indicator (A K)) L hL
    (β*(L:ℝ)) hcycle (indicator_nonneg _) (indicator_le_one _) n x
  refine joint_error_count T (indicator _) _ α β ε η N₀ H (indicator_nonneg _)
    hε hN hβ hη hgap hsmall ?_ ?_
  · intro n x hn0 hnH
    have hn : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le hn0
    have hn0' : (N₀:ℝ)≤n := by exact_mod_cast hn0
    have hpn := mul_le_mul_of_nonneg_right hn0' hη
    have hcount := activated_lower T A hA K n x
    have hbound := hb n x
    rw [mul_div_cancel_right₀ _ hL'.ne'] at hbound
    have hbound' := (abs_le.mp hbound).1
    apply (le_div_iff₀ hn).2
    nlinarith
  · intro n x hn0 hnH
    have hn : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le hn0
    have hn0' : (N₀:ℝ)≤n := by exact_mod_cast hn0
    have hpn := mul_le_mul_of_nonneg_right hn0' hη
    have hcount := activated_upper T A hA K H n hnH hKH x
    have hbound := hb n x
    rw [mul_div_cancel_right₀ _ hL'.ne'] at hbound
    have hbound' := (abs_le.mp hbound).2
    apply (div_le_iff₀ hn).2
    rw [add_mul,add_mul,div_mul_cancel₀ _ hn.ne']
    nlinarith

#print axioms activated_joint_bound
end
end PhaseCertificate

namespace PhaseCertificate
noncomputable section
open Classical Finset

def cyclicStep (L : ℕ) : Equiv.Perm (ZMod L) := Equiv.addRight 1

theorem cyclic_iterate (L n : ℕ) (x : ZMod L) :
    ((cyclicStep L)^[n]) x = x + (n : ZMod L) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Nat.cast_succ]
    change x+1+(n:ZMod L) = x+((n:ZMod L)+1)
    ac_rfl

theorem cyclic_full_sum (L : ℕ) [NeZero L] (f : ZMod L → ℝ) (x : ZMod L) :
    orbitSum (cyclicStep L) f L x = ∑ y, f y := by
  rw [orbitSum_range]
  simp only [cyclic_iterate]
  apply Finset.sum_nbij (fun i : ℕ => x+(i:ZMod L))
  · intro i hi; exact mem_univ _
  · intro i hi j hj he
    have he' : (i:ZMod L) = (j:ZMod L) := add_left_cancel he
    have hv := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] at hv
    exact hv
  · intro y hy
    refine ⟨(y-x).val,mem_range.mpr (ZMod.val_lt _),?_⟩
    change x + ((y-x).val : ZMod L) = y
    rw [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
  · intro i hi; rfl

/-- Uniform phase measure of a mask. -/
def maskMass (L : ℕ) [NeZero L] (A : ZMod L → Prop) : ℝ :=
  (∑ y, indicator A y) / (L:ℝ)

theorem maskMass_nonneg (L : ℕ) [NeZero L] (A : ZMod L → Prop) :
    0 ≤ maskMass L A := by
  unfold maskMass
  exact div_nonneg (sum_nonneg fun y _ => indicator_nonneg A y) (Nat.cast_nonneg _)

theorem maskMass_mono (L : ℕ) [NeZero L] (A B : ZMod L → Prop)
    (h : ∀ x, A x → B x) : maskMass L A ≤ maskMass L B := by
  unfold maskMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  unfold indicator
  by_cases hA : A x
  · simp [hA,h x hA]
  · simp only [if_neg hA]
    split_ifs <;> norm_num

theorem maskMass_tail (L : ℕ) [NeZero L] (A B : ZMod L → Prop)
    (h : ∀ x, A x → B x) :
    (∑ y, indicator (fun x => B x ∧ ¬ A x) y) =
      (L:ℝ)*(maskMass L B-maskMass L A) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have he (x : ZMod L) : indicator (fun x => B x ∧ ¬ A x) x =
      indicator B x - indicator A x := by
    unfold indicator
    by_cases ha : A x
    · simp [ha,h x ha]
    · by_cases hb : B x <;> simp [ha,hb]
  simp_rw [he,Finset.sum_sub_distrib]
  unfold maskMass
  rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hL,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hL]

/-- Uniform phase confidence certificate for all n in [N₀,H].
    If full-mask mass exceeds prefix mass by at most εδ/8, the bad
    fraction is at most δ/4, regardless of horizon H or period L. -/
theorem cyclic_joint_certificate (L : ℕ) [NeZero L] (A : ℕ → ZMod L → Prop)
    (hA : ∀ i j, i≤j → ∀ x, A i x → A j x)
    (K N₀ H : ℕ) (hN : 0<N₀) (hKH : K≤H)
    (ε δ : ℝ) (hε : 0<ε) (_hδ : 0<δ) (hδ1 : δ≤1)
    (hgap : maskMass L (A H)-maskMass L (A K) ≤ ε*δ/8)
    (hprefix : (K+L:ℝ) ≤ (N₀:ℝ)*(ε/4)) :
    ((inaccurate (fun n x => activatedCount (cyclicStep L) A n x/(n:ℝ))
      (maskMass L (A H)) ε N₀ H).card : ℝ)/(L:ℝ) ≤ δ/4 := by
  let β := maskMass L (A K)
  let α := maskMass L (A H)
  have hL : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hβ : β≤α := maskMass_mono L (A K) (A H) (hA K H hKH)
  have hcy (x : ZMod L) :
      orbitSum (cyclicStep L) (indicator (A K)) L x = β*(L:ℝ) := by
    rw [cyclic_full_sum]
    unfold β maskMass
    rw [div_mul_cancel₀ _ hL'.ne']
  have hs : α-β ≤ ε/4 := by
    have hε' := mul_le_mul_of_nonneg_left hδ1 hε.le
    dsimp [α,β] at *
    linarith
  have hbound := activated_joint_bound (cyclicStep L) A hA L K N₀ H hL hN hKH
    α β ε (ε/4) hcy hε (by positivity) hβ hs le_rfl hprefix
  rw [maskMass_tail L (A K) (A H) (hA K H hKH)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hgap hL'.le
  apply (div_le_iff₀ hL').2
  -- Cancel the positive ε without dividing through by an unknown sign.
  have he : ε*(δ/4*(L:ℝ)) = 2*((L:ℝ)*(ε*δ/8)) := by ring
  apply (le_of_mul_le_mul_left ?_ hε)
  rw [he]
  dsimp [α,β] at hbound
  nlinarith

/-- Full classes present by cutoff N, represented on the common period L. -/
def congruenceMask (L : ℕ) (R : ℕ → Prop) (r : ℕ → ℕ) (N : ℕ) (x : ZMod L) : Prop :=
  ∃ q, R q ∧ 0<q ∧ q≤N ∧ x.val % q = r q

/-- Actual congruence count with cyclic starting offset x at n=1.
    If all moduli through H divide L, the remainder x.val+i mod q
    is precisely the ordinary shifted residue at integer i+1. -/
def shiftedCount (L : ℕ) (R : ℕ → Prop) (r : ℕ → ℕ)
    (n : ℕ) (x : ZMod L) : ℝ :=
  ∑ i ∈ range n, if (∃ q, R q ∧ 0<q ∧ q ≤ i+1 ∧ (x.val+i)%q=r q)
    then (1:ℝ) else 0

theorem congruenceMask_mono (L : ℕ) (R : ℕ → Prop) (r : ℕ → ℕ) :
    ∀ i j, i≤j → ∀ x, congruenceMask L R r i x → congruenceMask L R r j x := by
  rintro i j hij x ⟨q,hq,hp,hn,hr⟩
  exact ⟨q,hq,hp,hn.trans hij,hr⟩

theorem shiftedCount_eq_activated (L : ℕ) [NeZero L] (R : ℕ → Prop) (r : ℕ → ℕ)
    (H n : ℕ) (hn : n≤H)
    (hdiv : ∀ q, R q → 0<q → q≤H → q ∣ L) (x : ZMod L) :
    shiftedCount L R r n x =
      activatedCount (cyclicStep L) (congruenceMask L R r) n x := by
  unfold shiftedCount activatedCount
  apply sum_congr rfl
  intro i hi
  have hiH : i+1≤H := (Nat.succ_le_of_lt (mem_range.mp hi)).trans hn
  have hm (q : ℕ) (hq : R q) (hp : 0<q) (hqi : q ≤ i+1) :
      (((cyclicStep L)^[i]) x).val % q = (x.val+i)%q := by
    conv_lhs => rw [cyclic_iterate,← ZMod.natCast_zmod_val x,← Nat.cast_add,ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (hdiv q hq hp (hqi.trans hiH))
  have he : (∃ q, R q ∧ 0<q ∧ q ≤ i+1 ∧ (x.val+i)%q=r q) ↔
      congruenceMask L R r (i+1) (((cyclicStep L)^[i]) x) := by
    constructor
    · rintro ⟨q,hq,hp,hnq,hr⟩
      exact ⟨q,hq,hp,hnq,(hm q hq hp hnq).trans hr⟩
    · rintro ⟨q,hq,hp,hnq,hr⟩
      exact ⟨q,hq,hp,hnq,(hm q hq hp hnq).symm.trans hr⟩
  simp only [he]

/-- The finite-phase probability statement for actual congruences and
    original activation q≤n, with one common offset on every residue. -/
theorem congruence_joint_certificate (L : ℕ) [NeZero L] (R : ℕ → Prop) (r : ℕ → ℕ)
    (K N₀ H : ℕ) (hN : 0<N₀) (hKH : K≤H)
    (hdiv : ∀ q, R q → 0<q → q≤H → q ∣ L)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδ1 : δ≤1)
    (hgap : maskMass L (congruenceMask L R r H) -
      maskMass L (congruenceMask L R r K) ≤ ε*δ/8)
    (hprefix : (K+L:ℝ) ≤ (N₀:ℝ)*(ε/4)) :
    ((inaccurate (fun n x => shiftedCount L R r n x/(n:ℝ))
      (maskMass L (congruenceMask L R r H)) ε N₀ H).card : ℝ)/(L:ℝ) ≤ δ/4 := by
  have he : inaccurate (fun n x => shiftedCount L R r n x/(n:ℝ))
      (maskMass L (congruenceMask L R r H)) ε N₀ H =
      inaccurate (fun n x => activatedCount (cyclicStep L) (congruenceMask L R r) n x/(n:ℝ))
        (maskMass L (congruenceMask L R r H)) ε N₀ H := by
    ext x
    simp only [inaccurate,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨n,hn0,hnH,hbad⟩
      rw [shiftedCount_eq_activated L R r H n hnH hdiv x] at hbad
      exact ⟨n,hn0,hnH,hbad⟩
    · rintro ⟨n,hn0,hnH,hbad⟩
      rw [← shiftedCount_eq_activated L R r H n hnH hdiv x] at hbad
      exact ⟨n,hn0,hnH,hbad⟩
  rw [he]
  exact cyclic_joint_certificate L (congruenceMask L R r) (congruenceMask_mono L R r)
    K N₀ H hN hKH ε δ hε hδ hδ1 hgap hprefix

#print axioms cyclic_full_sum
#print axioms cyclic_joint_certificate
#print axioms congruence_joint_certificate
end
end PhaseCertificate

namespace PhaseCertificate
noncomputable section
open Classical Finset

theorem cyclic_val_mod (L q i : ℕ) [NeZero L] (hq : q ∣ L) (x : ZMod L) :
    (((cyclicStep L)^[i]) x).val % q = (x.val+i)%q := by
  conv_lhs => rw [cyclic_iterate,← ZMod.natCast_zmod_val x,← Nat.cast_add,ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ hq

/-- If every prefix modulus divides P and P divides the full horizon
    period L, the prefix has exactly the same count in each P-step orbit
    block, irrespective of the later moduli. -/
theorem prefix_cycle_sum (L P K : ℕ) [NeZero L] [NeZero P]
    (R : ℕ → Prop) (r : ℕ → ℕ) (hPL : P ∣ L)
    (hdiv : ∀ q, R q → 0<q → q≤K → q ∣ P) (x : ZMod L) :
    orbitSum (cyclicStep L) (indicator (congruenceMask L R r K)) P x =
      ∑ y : ZMod P, indicator (congruenceMask P R r K) y := by
  have he (i : ℕ) :
      congruenceMask L R r K (((cyclicStep L)^[i]) x) ↔
        congruenceMask P R r K (((cyclicStep P)^[i]) (x.val:ZMod P)) := by
    have hm (q : ℕ) (hq : R q) (hp : 0<q) (hk : q≤K) :
        (((cyclicStep L)^[i]) x).val % q =
          (((cyclicStep P)^[i]) (x.val:ZMod P)).val % q := by
      have hqP := hdiv q hq hp hk
      rw [cyclic_val_mod L q i (hqP.trans hPL),cyclic_iterate,
        ← Nat.cast_add,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hqP]
    constructor
    · rintro ⟨q,hq,hp,hk,hr⟩
      exact ⟨q,hq,hp,hk,(hm q hq hp hk).symm.trans hr⟩
    · rintro ⟨q,hq,hp,hk,hr⟩
      exact ⟨q,hq,hp,hk,(hm q hq hp hk).trans hr⟩
  rw [← cyclic_full_sum P (indicator (congruenceMask P R r K)) (x.val:ZMod P),
    orbitSum_range,orbitSum_range]
  apply sum_congr rfl
  intro i hi
  simp [indicator,he i]

theorem sum_orbitSum {ι : Type*} [Fintype ι] (T : Equiv.Perm ι)
    (f : ι → ℝ) (n : ℕ) :
    (∑ x, orbitSum T f n x) = (n:ℝ)*∑ x, f x := by
  induction n with
  | zero => simp [orbitSum]
  | succ n ih =>
    simp only [orbitSum,Finset.sum_add_distrib,Nat.cast_succ]
    rw [Equiv.sum_comp T (orbitSum T f n),ih]
    ring

theorem prefix_mass_reduce (L P K : ℕ) [NeZero L] [NeZero P]
    (R : ℕ → Prop) (r : ℕ → ℕ) (hPL : P ∣ L)
    (hdiv : ∀ q, R q → 0<q → q≤K → q ∣ P) :
    maskMass L (congruenceMask L R r K) = maskMass P (congruenceMask P R r K) := by
  have hs := sum_orbitSum (cyclicStep L) (indicator (congruenceMask L R r K)) P
  simp_rw [prefix_cycle_sum L P K R r hPL hdiv] at hs
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hs
  unfold maskMass
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hP : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  apply (div_eq_div_iff hL hP).mpr
  simpa only [mul_comm] using hs.symm

/-- Main finite confidence bound: P is the fixed prefix period, L is
    an arbitrary multiple covering the full finite horizon H. The bound
    on N₀ uses P, not L, so the certificate is uniform over H. -/
theorem fixed_prefix_phase_certificate (L P : ℕ) [NeZero L] [NeZero P]
    (R : ℕ → Prop) (r : ℕ → ℕ) (K N₀ H : ℕ)
    (hN : 0<N₀) (hKH : K≤H) (hPL : P ∣ L)
    (hdivP : ∀ q, R q → 0<q → q≤K → q ∣ P)
    (hdivL : ∀ q, R q → 0<q → q≤H → q ∣ L)
    (target ε δ : ℝ) (hε : 0<ε) (_hδ : 0<δ) (hδ1 : δ≤1)
    (htarget : maskMass L (congruenceMask L R r H) ≤ target)
    (hgap : target - maskMass P (congruenceMask P R r K) ≤ ε*δ/8)
    (hprefix : (K+P:ℝ) ≤ (N₀:ℝ)*(ε/4)) :
    ((inaccurate (fun n x => shiftedCount L R r n x/(n:ℝ))
      target ε N₀ H).card : ℝ)/(L:ℝ) ≤ δ/4 := by
  let A := congruenceMask L R r
  let β := maskMass P (congruenceMask P R r K)
  let α := target
  have hM : maskMass L (A K) = β := prefix_mass_reduce L P K R r hPL hdivP
  have hβ₀ : maskMass L (A K) ≤ maskMass L (A H) :=
    maskMass_mono L (A K) (A H) (congruenceMask_mono L R r K H hKH)
  have hβ : β≤α := hM ▸ hβ₀.trans htarget
  have hP : 0<P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hL' : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
  have hcycle (x : ZMod L) : orbitSum (cyclicStep L) (indicator (A K)) P x = β*(P:ℝ) := by
    rw [prefix_cycle_sum L P K R r hPL hdivP]
    unfold β maskMass
    rw [div_mul_cancel₀ _ hP'.ne']
  have hs : α-β ≤ ε/4 := by
    have hε' := mul_le_mul_of_nonneg_left hδ1 hε.le
    dsimp [α,β,A]
    linarith
  have hbound := activated_joint_bound (cyclicStep L) A (congruenceMask_mono L R r)
    P K N₀ H hP hN hKH α β ε (ε/4) hcycle hε (by positivity) hβ hs le_rfl hprefix
  rw [maskMass_tail L (A K) (A H) (congruenceMask_mono L R r K H hKH),hM] at hbound
  have he : inaccurate (fun n x => shiftedCount L R r n x/(n:ℝ)) α ε N₀ H =
      inaccurate (fun n x => activatedCount (cyclicStep L) A n x/(n:ℝ)) α ε N₀ H := by
    ext x
    simp only [inaccurate,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨n,hn0,hnH,hbad⟩
      rw [shiftedCount_eq_activated L R r H n hnH hdivL x] at hbad
      exact ⟨n,hn0,hnH,hbad⟩
    · rintro ⟨n,hn0,hnH,hbad⟩
      rw [← shiftedCount_eq_activated L R r H n hnH hdivL x] at hbad
      exact ⟨n,hn0,hnH,hbad⟩
  change ((inaccurate (fun n x => shiftedCount L R r n x/(n:ℝ)) α ε N₀ H).card : ℝ)/(L:ℝ) ≤ δ/4
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left hgap hL'.le
  have ht := mul_le_mul_of_nonneg_left htarget hL'.le
  apply (div_le_iff₀ hL').2
  apply (le_of_mul_le_mul_left ?_ hε)
  have hprod : ε*(δ/4*(L:ℝ)) = 2*((L:ℝ)*(ε*δ/8)) := by ring
  rw [hprod]
  dsimp [α,β,A] at hbound
  nlinarith

#print axioms prefix_mass_reduce
#print axioms fixed_prefix_phase_certificate
end
end PhaseCertificate

namespace PhaseCertificate
noncomputable section
open Classical Finset

/-- Any positive fraction of good phases suffices, given a uniform
    lower envelope. This is the finite inequality used for the
    effective converse; no median or >1/2 confidence is necessary. -/
theorem positive_confidence_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (G : Finset ι) (p t b : ℝ)
    (hp : 0<p) (_hp1 : p≤1) (hcard : p*(Fintype.card ι:ℝ) ≤ G.card)
    (hlower : ∀ x, b≤f x) (hgood : ∀ x∈G, t≤f x) :
    p*t+(1-p)*b ≤ (∑ x, f x)/(Fintype.card ι:ℝ) := by
  have hC : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ht : b≤t
  · have hpt (x : ι) : b+(if x∈G then t-b else 0) ≤ f x := by
      by_cases h : x∈G
      · simp [h]; linarith [hgood x h]
      · simpa [h] using hlower x
    have hs := sum_le_sum (s := (univ : Finset ι)) (fun x _ => hpt x)
    rw [sum_add_distrib] at hs
    have hsum : (∑ x, if x∈G then t-b else 0) = (G.card:ℝ)*(t-b) := by
      rw [← sum_filter]
      simp
      ring
    rw [hsum] at hs
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr ht)
    apply (le_div_iff₀ hC).2
    nlinarith
  · have hs := sum_le_sum (s := (univ : Finset ι)) (fun x _ => hlower x)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    have hb : b ≤ (∑ x, f x)/(Fintype.card ι:ℝ) := by
      apply (le_div_iff₀ hC).2
      simpa [mul_comm] using hs
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge ht) hp.le
    linarith

#print axioms positive_confidence_mean
end
end PhaseCertificate

namespace PhaseCertificate
noncomputable section
open Classical Finset
variable {ι : Type*} [Fintype ι]

theorem sum_iterate_perm (T : Equiv.Perm ι) (f : ι → ℝ) (n : ℕ) :
    (∑ x, f ((T^[n]) x)) = ∑ x, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [Equiv.sum_comp T (fun y => f ((T^[n]) y)),ih]

/-- Exact mean of the activated count: the sum of the one-time mask means. -/
theorem sum_activatedCount (T : Equiv.Perm ι) (A : ℕ → ι → Prop) (n : ℕ) :
    (∑ x, activatedCount T A n x) = ∑ i ∈ range n, ∑ y, indicator (A (i+1)) y := by
  unfold activatedCount
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  exact sum_iterate_perm T (indicator (A (i+1))) i

/-- Averaging over finite residue phases cannot exceed the full
    periodic-union density. -/
theorem expected_shifted_le_mass (L : ℕ) [NeZero L] (R : ℕ → Prop) (r : ℕ → ℕ)
    (n : ℕ) (hn : 0<n) (hdiv : ∀ q, R q → 0<q → q≤n → q ∣ L) :
    (∑ x : ZMod L, shiftedCount L R r n x/(n:ℝ))/(L:ℝ) ≤
      maskMass L (congruenceMask L R r n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hL' : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  simp_rw [shiftedCount_eq_activated L R r n n le_rfl hdiv]
  have hsum : (∑ x : ZMod L, activatedCount (cyclicStep L) (congruenceMask L R r) n x / (n:ℝ)) =
      (∑ x : ZMod L, activatedCount (cyclicStep L) (congruenceMask L R r) n x) / (n:ℝ) := by
    simp [div_eq_mul_inv,Finset.sum_mul]
  rw [hsum,sum_activatedCount]
  unfold maskMass
  apply div_le_div_of_nonneg_right _ hL'.le
  apply (div_le_iff₀ hn').2
  have hs (i : ℕ) (hi : i ∈ range n) :
      (∑ y : ZMod L, indicator (congruenceMask L R r (i+1)) y) ≤
      ∑ y : ZMod L, indicator (congruenceMask L R r n) y := by
    apply sum_le_sum
    intro y hy
    have he := congruenceMask_mono L R r (i+1) n (Nat.succ_le_of_lt (mem_range.mp hi)) y
    unfold indicator
    by_cases h : congruenceMask L R r (i+1) y
    · simp [h,he h]
    · simp only [if_neg h]
      split_ifs <;> norm_num
  calc
    _ ≤ ∑ i ∈ range n, ∑ y : ZMod L, indicator (congruenceMask L R r n) y :=
      sum_le_sum hs
    _ = _ := by simp [mul_comm]

#print axioms sum_activatedCount
#print axioms expected_shifted_le_mass
end
end PhaseCertificate
