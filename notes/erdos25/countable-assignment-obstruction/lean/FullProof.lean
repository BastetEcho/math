import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace DiscreteSeedObstruction
noncomputable section
open Classical

abbrev Rule := ℕ × ℕ
def modulus (q : Rule) : ℕ := 2 ^ q.1 * q.2
def Valid (q : Rule) : Prop := Nat.Prime q.2 ∧ q.2 ≠ 2
def weight (F : Finset Rule) : ℝ := ∑ q ∈ F, 1 / (modulus q : ℝ)
def Distinct (F : Finset Rule) : Prop := Set.InjOn Prod.snd (F : Set Rule)

def Rich (S : Set Rule) : Prop :=
  ∀ j n B : ℕ, ∃ F : Finset Rule, Distinct F ∧
    (∀ q ∈ F, q ∈ S ∧ j ≤ q.1 ∧ n < q.2) ∧ (B : ℝ) < weight F

theorem distinct_mono {F G : Finset Rule} (h : F ⊆ G) (hd : Distinct G) :
    Distinct F := fun _ hx _ hy e => hd (h hx) (h hy) e

theorem rich_mono {S T : Set Rule} (h : S ⊆ T) (hr : Rich S) : Rich T := by
  intro j n B
  obtain ⟨F,hd,hF,hw⟩ := hr j n B
  refine ⟨F,hd,?_,hw⟩
  intro q hq
  obtain ⟨h1,h2,h3⟩ := hF q hq
  exact ⟨h h1,h2,h3⟩

theorem rich_union {S T : Set Rule} (h : Rich (S ∪ T)) :
    Rich S ∨ Rich T := by
  by_contra hneg
  push Not at hneg
  obtain ⟨hs,ht⟩ := hneg
  unfold Rich at hs ht
  push Not at hs ht
  obtain ⟨j,n,B,hS⟩ := hs
  obtain ⟨j',n',B',hT⟩ := ht
  obtain ⟨F,hd,hF,hw⟩ := h (max j j') (max n n') (B+B')
  let G := F.filter (fun q => q ∈ S)
  let H := F.filter (fun q => q ∉ S)
  have hg : weight G ≤ (B : ℝ) := by
    apply hS G (distinct_mono (filter_subset _ _) hd)
    intro q hq
    obtain ⟨hm,hs⟩ := mem_filter.mp hq
    obtain ⟨_,h1,h2⟩ := hF q hm
    exact ⟨hs,(le_max_left _ _).trans h1,(le_max_left _ _).trans_lt h2⟩
  have hh : weight H ≤ (B' : ℝ) := by
    apply hT H (distinct_mono (filter_subset _ _) hd)
    intro q hq
    obtain ⟨hm,hs⟩ := mem_filter.mp hq
    obtain ⟨h1,h2,h3⟩ := hF q hm
    exact ⟨h1.resolve_left hs,(le_max_right _ _).trans h2,(le_max_right _ _).trans_lt h3⟩
  have he : weight G + weight H = weight F := by
    exact Finset.sum_filter_add_sum_filter_not F (fun q => q ∈ S) _
  push_cast at hw
  linarith

theorem rich_partition_finset {ι : Type} (I : Finset ι) (A : ι → Set Rule)
    (h : Rich {q | ∃ i ∈ I, q ∈ A i}) : ∃ i ∈ I, Rich (A i) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨F,_,hF,hw⟩ := h 0 0 0
    have : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨⟨i,hi,_⟩,_,_⟩ := hF q hq
      simp at hi
    simp [this,weight] at hw
  | @insert i I hi ih =>
    have he : {q | ∃ j ∈ insert i I, q ∈ A j} = A i ∪ {q | ∃ j ∈ I, q ∈ A j} := by
      ext q
      simp only [Set.mem_ofPred_eq,Set.mem_union,mem_insert]
      constructor
      · rintro ⟨j,hj,hq⟩
        rcases hj with rfl | hj
        · exact Or.inl hq
        · exact Or.inr ⟨j,hj,hq⟩
      · rintro (hq | ⟨j,hj,hq⟩)
        · exact ⟨i,Or.inl rfl,hq⟩
        · exact ⟨j,Or.inr hj,hq⟩
    rw [he] at h
    rcases rich_union h with ha | hb
    · exact ⟨i,mem_insert_self _ _,ha⟩
    · obtain ⟨j,hj,hj'⟩ := ih hb
      exact ⟨j,mem_insert_of_mem hj,hj'⟩

theorem rich_cut {S : Set Rule} (h : Rich S) (k : ℕ) :
    Rich {q | q ∈ S ∧ k ≤ q.1} := by
  intro j n B
  obtain ⟨F,hd,hF,hw⟩ := h (max j k) n B
  refine ⟨F,hd,?_,hw⟩
  intro q hq
  obtain ⟨h1,h2,h3⟩ := hF q hq
  exact ⟨⟨h1,(le_max_right _ _).trans h2⟩,(le_max_left _ _).trans h2,h3⟩

theorem rich_residue {S : Set Rule} (h : Rich S) (a : ℕ → ℕ) (k : ℕ) :
    ∃ r : ℕ, r < 2^k ∧ Rich {q | q ∈ S ∧ k ≤ q.1 ∧ a (modulus q) % (2^k) = r} := by
  let A := fun r : ℕ => {q : Rule | q ∈ S ∧ k ≤ q.1 ∧ a (modulus q) % (2^k) = r}
  have hr : Rich {q | ∃ r ∈ range (2^k), q ∈ A r} := by
    apply rich_mono _ (rich_cut h k)
    intro q hq
    refine ⟨a (modulus q) % (2^k),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    exact ⟨hq.1,hq.2,rfl⟩
  obtain ⟨r,hm,hR⟩ := rich_partition_finset (range (2^k)) A hr
  exact ⟨r,mem_range.mp hm,hR⟩

theorem finite_survivor (F : Finset Rule) (hF : ∀ q ∈ F, Valid q)
    (hd : Distinct F) (a : ℕ → ℕ) :
    ∃ t L : ℕ, 0 < L ∧ ∀ n, n ≡ t [MOD L] →
      ∀ q ∈ F, ¬ n ≡ a (modulus q) [MOD modulus q] := by
  have hn : ∀ q ∈ F, q.2 ≠ 0 := fun q hq => (hF q hq).1.ne_zero
  have hco : Set.Pairwise (F : Set Rule) (fun u v => u.2.Coprime v.2) := by
    intro u hu v hv huv
    exact (Nat.coprime_primes (hF u hu).1 (hF v hv).1).mpr
      (fun he => huv (hd hu hv he))
  let z := Nat.chineseRemainderOfFinset (fun q => a (modulus q)+1) Prod.snd F hn hco
  let L := ∏ q ∈ F, q.2
  have hL : 0 < L := Finset.prod_pos fun q hq => Nat.pos_of_ne_zero (hn q hq)
  refine ⟨z,L,hL,?_⟩
  intro n he q hq hbad
  have hp : q.2 ∣ L := Finset.dvd_prod_of_mem Prod.snd hq
  have h1 : n ≡ a (modulus q)+1 [MOD q.2] := (he.of_dvd hp).trans (z.property q hq)
  have h2 : n ≡ a (modulus q) [MOD q.2] := hbad.of_dvd (dvd_mul_left _ _)
  have hdvd : q.2 ∣ 1 := by
    have hh := (Nat.modEq_iff_dvd' (by omega : a (modulus q) ≤ a (modulus q)+1)).mp
      (h2.symm.trans h1)
    simpa using hh
  have hp1 := Nat.dvd_one.mp hdvd
  exact (hF q hq).1.ne_one hp1


/-- The full menu is rich: one dyadic exponent suffices, using the
divergence of the prime reciprocal series. -/
theorem valid_rich : Rich {q | Valid q} := by
  intro j n B
  let m := max n 2
  let C : ℝ := (B : ℝ) * (2 : ℝ)^j
  have h : ∃ S : Finset Nat.Primes, C + (m : ℝ) + 1 <
      ∑ p ∈ S, (1 / (p : ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨S,hS⟩ := h
  let Sbig := S.filter (fun p => m < p.val)
  let Ssmall := S.filter (fun p => ¬ m < p.val)
  have hsCard : Ssmall.card ≤ m+1 := by
    have hc := Finset.card_le_card_of_injOn (s := Ssmall) (t := range (m+1))
      (fun p : Nat.Primes => p.val) (by
        intro p hp
        apply mem_range.mpr
        change p.val < m+1
        have h : ¬ m < p.val := (mem_filter.mp hp).2
        omega)
      (fun _ _ _ _ h => Subtype.ext h)
    simpa using hc
  have hsSum : (∑ p ∈ Ssmall, 1 / (p : ℝ)) ≤ (m : ℝ)+1 := by
    calc
      _ ≤ ∑ _p ∈ Ssmall, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact div_le_one (by exact_mod_cast p.property.pos)
          |>.mpr (by exact_mod_cast p.property.one_lt.le)
      _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hsCard
  have hsplit : (∑ p ∈ Sbig, 1 / (p : ℝ)) +
      (∑ p ∈ Ssmall, 1 / (p : ℝ)) = ∑ p ∈ S, 1 / (p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not S (fun p : Nat.Primes => m < p.val) _
  have hbig : C < ∑ p ∈ Sbig, 1 / (p : ℝ) := by linarith
  let F := Sbig.image (fun p : Nat.Primes => (j,p.val))
  have hFi : Set.InjOn (fun p : Nat.Primes => (j,p.val)) (Sbig : Set Nat.Primes) := by
    intro x hx y hy h
    exact Subtype.ext (congrArg Prod.snd h)
  refine ⟨F,?_,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact congrArg (fun t : ℕ => (j,t)) hxy
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have hpB := (mem_filter.mp hp).2
    exact ⟨⟨p.property,by omega⟩,le_rfl,by omega⟩
  · unfold weight F
    rw [Finset.sum_image hFi]
    have he : (∑ p ∈ Sbig, 1 / (modulus (j,p.val) : ℝ)) =
        ((2 : ℝ)^j)⁻¹ * ∑ p ∈ Sbig, 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [modulus, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div]
      rw [mul_inv]
    rw [he]
    change (B : ℝ) * (2 : ℝ)^j < _ at hbig
    have hp : 0 < (2 : ℝ)^j := by positivity
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ hp).mpr hbig

structure State where
  bank : Finset Rule
  valid : ∀ q ∈ bank, Valid q
  distinct : Distinct bank
  pool : Set Rule
  pool_valid : ∀ q ∈ pool, Valid q
  rich : Rich pool

def init : State :=
  ⟨∅,by simp,by simp [Distinct,Set.InjOn],{q | Valid q},fun q hq => hq,valid_rich⟩

def Transition (a : ℕ → ℕ) (s t : State) : Prop :=
  s.bank ⊆ t.bank ∧ t.pool ⊆ s.pool ∧
  (∀ q ∈ t.bank, q ∈ s.bank ∨ q ∈ t.pool) ∧
  weight s.bank + 1 < weight t.bank ∧
  ∃ z P : ℕ, 0 < P ∧ ∀ n, n ≡ z [MOD P] →
      ∀ q : Rule, q ∈ s.bank ∨ q ∈ t.pool →
        ¬ n ≡ a (modulus q) [MOD modulus q]

theorem step_exists (a : ℕ → ℕ) (s : State) :
    ∃ t : State, Transition a s t := by
  obtain ⟨z,L,hL,hz⟩ := finite_survivor s.bank s.valid s.distinct a
  let m := 2^L
  have hm : L < m := Nat.lt_two_pow_self
  obtain ⟨r,hr,hR⟩ := rich_residue s.rich a L
  let T := {q : Rule | q ∈ s.pool ∧ L ≤ q.1 ∧ a (modulus q) % (2^L) = r}
  obtain ⟨F,hd,hF,hw⟩ := hR 0 (s.bank.sup Prod.snd) 1
  have hdis : Disjoint s.bank F := by
    apply Finset.disjoint_left.mpr
    intro q hq hqF
    have h1 : q.2 ≤ s.bank.sup Prod.snd := Finset.le_sup hq
    have h2 := (hF q hqF).2.2
    omega
  have hdu : Distinct (s.bank ∪ F) := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact s.distinct hx hy hxy
    · have h1 : x.2 ≤ s.bank.sup Prod.snd := Finset.le_sup hx
      have h2 := (hF y hy).2.2
      omega
    · have h1 := (hF x hx).2.2
      have h2 : y.2 ≤ s.bank.sup Prod.snd := Finset.le_sup hy
      omega
    · exact hd hx hy hxy
  let t : State := ⟨s.bank ∪ F,by
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · exact s.valid q hq
    · exact s.pool_valid q (hF q hq).1.1,
    hdu,T,fun q hq => s.pool_valid q hq.1,hR⟩
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · exact subset_union_left
  · exact fun q hq => hq.1
  · intro q hq
    rcases mem_union.mp hq with hq|hq
    · exact Or.inl hq
    · exact Or.inr (hF q hq).1
  · change weight s.bank + 1 < weight (s.bank ∪ F)
    unfold weight at *
    rw [Finset.sum_union hdis]
    push_cast at hw
    linarith
  · let u := if z % m = r then z + L else z
    have hmod : u ≡ z [MOD L] := by
      unfold u
      split
      · exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl z)).symm
      · exact Nat.ModEq.refl _
    have hgood : u % m ≠ r := by
      unfold u
      split
      · rename_i he
        intro he'
        have hab : z ≡ z+L [MOD m] := he.trans he'.symm
        have hdv : m ∣ L := Nat.left_modEq_add_iff.mp hab
        exact (not_le_of_gt hm) (Nat.le_of_dvd hL hdv)
      · assumption
    refine ⟨u,L*m,by positivity,?_⟩
    intro n hn q hq hbad
    rcases hq with hq|hq
    · exact hz n ((hn.of_dvd (dvd_mul_right L m)).trans hmod) q hq hbad
    · have hqm : m ∣ modulus q :=
        (pow_dvd_pow 2 hq.2.1).trans (dvd_mul_right _ _)
      have hn1 : n ≡ u [MOD m] := hn.of_dvd (dvd_mul_left m L)
      have hn2 : n ≡ a (modulus q) [MOD m] := hbad.of_dvd hqm
      have hn3 : u % m = a (modulus q) % m := hn1.symm.trans hn2
      exact hgood (hn3.trans hq.2.2)


def next (a : ℕ → ℕ) (s : State) : State :=
  Classical.choose (step_exists a s)

theorem next_spec (a : ℕ → ℕ) (s : State) : Transition a s (next a s) :=
  Classical.choose_spec (step_exists a s)

def states (a : ℕ → ℕ → ℕ) : ℕ → State
  | 0 => init
  | i+1 => next (a i) (states a i)

theorem states_step (a : ℕ → ℕ → ℕ) (i : ℕ) :
    Transition (a i) (states a i) (states a (i+1)) := next_spec _ _

theorem bank_mono (a : ℕ → ℕ → ℕ) : Monotone (fun i => (states a i).bank) :=
  monotone_nat_of_le_succ fun i => (states_step a i).1

theorem pool_anti (a : ℕ → ℕ → ℕ) : Antitone (fun i => (states a i).pool) :=
  antitone_nat_of_succ_le fun i => (states_step a i).2.1

theorem bank_weight (a : ℕ → ℕ → ℕ) (i : ℕ) : (i : ℝ) ≤ weight (states a i).bank := by
  induction i with
  | zero => simp [states,init,weight]
  | succ i hi =>
    have hs := (states_step a i).2.2.2.1
    push_cast
    linarith

def chosenRules (a : ℕ → ℕ → ℕ) : Set Rule :=
  {q | ∃ i, q ∈ (states a i).bank}

theorem chosen_tail (a : ℕ → ℕ → ℕ) (i : ℕ) (q : Rule)
    (hq : q ∈ chosenRules a) :
    q ∈ (states a i).bank ∨ q ∈ (states a (i+1)).pool := by
  obtain ⟨j,hj⟩ := hq
  by_cases hji : j ≤ i
  · exact Or.inl (bank_mono a hji hj)
  · obtain ⟨k,hk⟩ : ∃ k, j = i+1+k := ⟨j-(i+1),by omega⟩
    subst j
    induction k with
    | zero =>
      exact (states_step a i).2.2.1 q (by simpa using hj)
    | succ k ih =>
      have hstep := (states_step a (i+1+k)).2.2.1 q (by
        simpa [Nat.add_assoc] using hj)
      rcases hstep with hprev|hnew
      · exact ih hprev (by omega)
      · exact Or.inr (pool_anti a (by omega : i+1 ≤ i+1+k+1) hnew)

theorem modulus_inj_of_distinct (F : Finset Rule) (hF : ∀ q ∈ F, Valid q)
    (hd : Distinct F) : Set.InjOn modulus (F : Set Rule) := by
  intro x hx y hy he
  have hxp := (hF x hx).1
  have hyp := (hF y hy).1
  have hdiv : x.2 ∣ modulus y := by rw [← he]; exact dvd_mul_left _ _
  have hdiv' : x.2 ∣ 2^y.1 * y.2 := hdiv
  rcases hxp.dvd_mul.mp hdiv' with hbad|hgood
  · have h2 : x.2 ∣ 2 := hxp.dvd_of_dvd_pow hbad
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1|h2'
    · exact (hxp.ne_one h1).elim
    · exact ((hF x hx).2 h2').elim
  · rcases (Nat.dvd_prime hyp).mp hgood with h1|h2'
    · exact (hxp.ne_one h1).elim
    · exact hd hx hy h2'

/-- A single divergent reciprocal list defeats any countable family of
residue assignments. In fact each assignment leaves a whole infinite
arithmetic progression untouched, even with immediate activation. -/
theorem countable_assignment_obstruction (a : ℕ → ℕ → ℕ) :
    ∃ Q : Set ℕ, (∀ q ∈ Q, ∃ k p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ q = 2^k*p) ∧
      (∀ B : ℕ, ∃ F : Finset ℕ, (∀ q ∈ F, q ∈ Q) ∧
        (B : ℝ) < ∑ q ∈ F, 1/(q : ℝ)) ∧
      (∀ i : ℕ, ∃ z L : ℕ, 0 < L ∧ ∀ n, n ≡ z [MOD L] →
        ∀ q ∈ Q, ¬ n ≡ a i q [MOD q]) := by
  let Q := modulus '' chosenRules a
  refine ⟨Q,?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,⟨j,hj⟩,rfl⟩ := hq
    exact ⟨x.1,x.2,((states a j).valid x hj).1,((states a j).valid x hj).2,rfl⟩
  · intro B
    let F := (states a (B+1)).bank
    have hF : Set.InjOn modulus (F : Set Rule) :=
      modulus_inj_of_distinct F (states a (B+1)).valid (states a (B+1)).distinct
    refine ⟨F.image modulus,?_,?_⟩
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact ⟨x,⟨B+1,hx⟩,rfl⟩
    · rw [Finset.sum_image hF]
      have hw := bank_weight a (B+1)
      change ((B+1 : ℕ) : ℝ) ≤ weight F at hw
      change (B : ℝ) < weight F
      push_cast at hw
      linarith
  · intro i
    obtain ⟨z,L,hL,hprog⟩ := (states_step a i).2.2.2.2
    refine ⟨z,L,hL,?_⟩
    intro n hn q hq
    obtain ⟨x,hx,rfl⟩ := hq
    exact hprog n hn x (chosen_tail a i x hx)


/-- A protected residue class certifies a concrete lower bound for every
finite headcount, without assuming that a density limit exists. -/
theorem protected_progression_count (Q : Set ℕ) (a : ℕ → ℕ) (z L X : ℕ)
    (hL : 0 < L) (hzX : z ≤ X)
    (h : ∀ n, n ≡ z [MOD L] → ∀ q ∈ Q, ¬ n ≡ a q [MOD q]) :
    (X-z)/L+1 ≤ ((range (X+1)).filter
      (fun n => ∀ q ∈ Q, ¬ n ≡ a q [MOD q])).card := by
  classical
  let T := (range (X+1)).filter (fun n => ∀ q ∈ Q, ¬ n ≡ a q [MOD q])
  have hc := Finset.card_le_card_of_injOn
    (s := range ((X-z)/L+1)) (t := T) (fun k : ℕ => z + L*k) (by
      intro k hk
      have hk' : k ≤ (X-z)/L := by
        have h1 := mem_range.mp hk
        omega
      have hmul : L*k ≤ X-z :=
        (Nat.mul_le_mul_left L hk').trans (by
          rw [mul_comm]
          exact Nat.div_mul_le_self _ _)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change z+L*k < X+1; omega),?_⟩
      exact h _ (by
        change z+L*k ≡ z [MOD L]
        rw [mul_comm L k]
        exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl z)).symm))
    (by
      intro i hi j hj he
      have hmul : L*i = L*j := Nat.add_left_cancel he
      exact Nat.eq_of_mul_eq_mul_left hL hmul)
  simpa [T] using hc

#print axioms protected_progression_count
#print axioms rich_union
#print axioms valid_rich
#print axioms finite_survivor
#print axioms step_exists
#print axioms countable_assignment_obstruction

end
end DiscreteSeedObstruction
