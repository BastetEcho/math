import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

open Finset
namespace PrimeRefinement

def up (p k : ℕ) : ℕ := (k+p-1)/p

theorem up_bounds {p k : ℕ} (hp : 0<p) :
    k ≤ p*up p k ∧ p*up p k < k+p := by
  unfold up
  have h := Nat.mod_add_div (k+p-1) p
  have h' := Nat.mod_lt (k+p-1) hp
  omega

def prefCost (p : ℕ) : ℕ → ℕ → ℤ
  | 0,k => k
  | e+1,k => (p:ℤ)^2 * prefCost p e (up p k) - ((p:ℤ)*(up p k:ℤ)-k)

def coarse (p : ℕ) : ℕ → ℕ → ℕ
  | 0,k => k
  | a+1,k => coarse p a (up p k)

theorem prefix_zero (p e : ℕ) (hp : 0<p) : prefCost p e 0=0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hu : up p 0=0 := by
      unfold up
      simp only [zero_add]
      exact Nat.div_eq_of_lt (by omega)
    simp [prefCost, hu, ih]

theorem coarse_size (p a k : ℕ) (hp : 0<p) :
    k ≤ p^a * coarse p a k := by
  induction a generalizing k with
  | zero => simp [coarse]
  | succ a ih =>
    rw [coarse, pow_succ]
    calc
      k ≤ p * up p k := (up_bounds hp).1
      _ ≤ p * (p^a * coarse p a (up p k)) := Nat.mul_le_mul_left _ (ih _)
      _ = p^a * p * coarse p a (up p k) := by ring

theorem loss_one (p k : ℕ) (hp : 0<p) :
    ((p:ℤ)+1)*((p:ℤ)*(up p k:ℤ)-k) ≤ (p:ℤ)^2-1 := by
  have h : (p:ℤ)*(up p k:ℤ)<(k:ℤ)+p := by
    exact_mod_cast (up_bounds (k:=k) hp).2
  have hh : (p:ℤ)*(up p k:ℤ)-k ≤ (p:ℤ)-1 := by omega
  calc
    _ ≤ ((p:ℤ)+1)*((p:ℤ)-1) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem prefix_loss (p e a k : ℕ) (hp : 0<p) :
    ((p:ℤ)+1)*prefCost p (e+a) k + (p:ℤ)^(2*a)-1 ≥
    ((p:ℤ)+1)*(p:ℤ)^(2*a)*prefCost p e (coarse p a k) := by
  induction a generalizing k with
  | zero => simp [coarse]
  | succ a ih =>
    rw [Nat.add_succ, prefCost, coarse]
    have he : 2*(a+1)=2*a+2 := by omega
    rw [he, pow_add]
    have H := mul_le_mul_of_nonneg_left (ih (up p k)) (sq_nonneg (p:ℤ))
    have hL := loss_one p k hp
    linarith only [H,hL]

theorem prefix_factor (p e a k : ℕ) (hp : 0<p)
    (W : ℤ) (hW : 0≤W) (hbase : W ≤ prefCost p e (coarse p a k)) :
    ((p:ℤ)+1)*W*prefCost p (e+a) k ≥
      (((p:ℤ)+1)*W-1)*(p:ℤ)^(2*a)*prefCost p e (coarse p a k) := by
  have H := mul_le_mul_of_nonneg_left (prefix_loss p e a k hp) hW
  have HW := mul_le_mul_of_nonneg_left hbase (show 0≤(p:ℤ)^(2*a) by positivity)
  linarith only [H, HW, hW]

theorem up_succ (p k : ℕ) (hp : 0<p) :
    up p (k+1)=k/p+1 := by
  unfold up
  have H : k+1+p-1=k+p := by omega
  rw [H,Nat.add_div_right _ hp]

theorem up_eq (p k : ℕ) (hp : 0<p) :
    up p k=if p∣k then k/p else k/p+1 := by
  unfold up
  have H := Nat.mod_add_div k p
  have Hlt := Nat.mod_lt k hp
  split
  next hd =>
    have hz := Nat.mod_eq_zero_of_dvd hd
    apply (Nat.div_eq_iff hp).2
    rw [mul_comm (k/p) p]
    omega
  next hd =>
    have hn : k%p≠0 := fun hz=>hd (Nat.dvd_of_mod_eq_zero hz)
    apply (Nat.div_eq_iff hp).2
    rw [Nat.add_mul, one_mul, mul_comm (k/p) p]
    omega

def rank (p : ℕ) : ℕ → ℕ → ℤ
  | 0,_ => 1
  | e+1,i => if p∣i then (p:ℤ)^2*rank p e (i/p)-((p:ℤ)-1) else 1

theorem prefix_sum (p e k : ℕ) (hp : 0<p) :
    prefCost p e k=∑ j∈range k, rank p e j := by
  induction e generalizing k with
  | zero => simp [prefCost,rank]
  | succ e ih =>
    induction k with
    | zero => rw [prefix_zero p _ hp]; simp
    | succ k ihk =>
      rw [sum_range_succ, ←ihk, prefCost, prefCost, up_succ p k hp, up_eq p k hp]
      by_cases hd : p∣k
      · simp only [hd,if_true,rank,Nat.cast_succ]
        have hdiff : prefCost p e (k/p+1)=prefCost p e (k/p)+rank p e (k/p) := by
          rw [ih, sum_range_succ, ←ih]
        rw [hdiff]
        ring
      · simp only [hd,if_false,rank,Nat.cast_succ]
        ring

theorem rank_formula (p e i : ℕ) (hp : 0<p) :
    rank p e i=1+∑ j∈range e,
      if p^(j+1)∣i then ((p:ℤ)-1)*(p:ℤ)^(2*j+1) else 0 := by
  induction e generalizing i with
  | zero => simp [rank]
  | succ e ih =>
    rw [rank, sum_range_succ']
    by_cases hd : p∣i
    · simp only [hd,if_true,Nat.zero_add,pow_one,Nat.mul_zero]
      rw [ih, mul_add, mul_one, mul_sum]
      have hterm (j : ℕ) :
          (p:ℤ)^2*(if p^(j+1)∣i/p then ((p:ℤ)-1)*(p:ℤ)^(2*j+1) else 0)=
          (if p^((j+1)+1)∣i then ((p:ℤ)-1)*(p:ℤ)^(2*(j+1)+1) else 0) := by
        have hh : p^((j+1)+1)∣i ↔ p^(j+1)∣i/p := by
          calc
            _ ↔ p * p^(j+1) ∣ p*(i/p) := by rw [pow_succ', Nat.mul_div_cancel' hd]
            _ ↔ _ := Nat.mul_dvd_mul_iff_left hp
        by_cases hh' : p^(j+1)∣i/p
        · simp only [hh',hh.mpr hh',if_true]
          have H : 2*(j+1)+1=2+(2*j+1) := by omega
          rw [H,pow_add]
          ring
        · simp only [hh',not_congr hh |>.mpr hh',if_false,mul_zero]
      simp_rw [hterm]
      ring
    · simp only [hd,if_false,Nat.zero_add,pow_one]
      have H : (∑ j∈range e, if p^((j+1)+1)∣i then ((p:ℤ)-1)*(p:ℤ)^(2*(j+1)+1) else 0)=0 := by
        apply sum_eq_zero
        intro j hj
        rw [if_neg]
        exact fun h=>hd (Nat.dvd_of_pow_dvd (by omega) h)
      rw [H]
      ring

theorem rank_pos (p e i : ℕ) (hp : 1≤p) : 1≤rank p e i := by
  induction e generalizing i with
  | zero => rfl
  | succ e ih =>
    rw [rank]
    split
    · have H := mul_le_mul_of_nonneg_left (ih (i/p)) (sq_nonneg (p:ℤ))
      have hP : (1:ℤ)≤p := by exact_mod_cast hp
      nlinarith
    · rfl

theorem rank_zero (p e : ℕ) :
    ((p:ℤ)+1)*rank p e 0=(p:ℤ)^(2*e+1)+1 := by
  induction e with
  | zero => simp [rank]
  | succ e ih =>
    rw [rank]
    simp only [dvd_zero,if_true,Nat.zero_div]
    have H : 2*(e+1)+1=2+(2*e+1) := by omega
    rw [H,pow_add, ←sub_eq_iff_eq_add.mpr ih]
    ring

theorem coarse_zero (p a : ℕ) (hp : 0<p) : coarse p a 0=0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [coarse]
    have hu : up p 0=0 := by
      unfold up
      simp only [zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [hu,ih]

theorem uniform_prefix_factor (p e a k : ℕ) (hp : 1≤p) :
    ((p:ℤ)^(2*e+1)+1)*prefCost p (e+a) k ≥
    (p:ℤ)^(2*e+1)*(p:ℤ)^(2*a)*prefCost p e (coarse p a k) := by
  by_cases hk : k=0
  · simp [hk, prefix_zero p _ (by omega:0<p),coarse_zero p a (by omega:0<p)]
  · have hc : 0<coarse p a k := by
      by_contra hn
      have H := coarse_size p a k (by omega)
      have hc0 : coarse p a k=0 := by omega
      simp [hc0] at H
      omega
    have hbase : rank p e 0 ≤ prefCost p e (coarse p a k) := by
      rw [prefix_sum p e _ (by omega)]
      exact single_le_sum (f:=rank p e) (fun j _=>le_trans (by norm_num) (rank_pos p e j hp)) (mem_range.mpr hc)
    have H := prefix_factor p e a k (by omega) (rank p e 0) (le_trans (by norm_num) (rank_pos p e 0 hp)) hbase
    rw [rank_zero] at H
    linarith only [H]

theorem coarse_mono (p a : ℕ) : Monotone (coarse p a) := by
  induction a with
  | zero => intro x y h; exact h
  | succ a ih =>
    intro x y h
    apply ih
    unfold up
    exact Nat.div_le_div_right (by omega)

theorem coarse_pow (p e a : ℕ) (hp : 0<p) :
    coarse p a (p^(e+a))=p^e := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have hE : e+(a+1)=e+a+1 := by omega
    change coarse p (a+1) (p^(e+(a+1)))=p^e
    rw [hE,pow_succ,coarse,up_eq p _ hp]
    have hd : p∣p^(e+a)*p := dvd_mul_left p _
    rw [if_pos hd, Nat.mul_div_cancel _ hp,ih]

theorem coarse_bound (p e a k : ℕ) (hp : 0<p) (hk : k≤p^(e+a)) :
    coarse p a k≤p^e := by
  rw [←coarse_pow p e a hp]
  exact coarse_mono p a hk

theorem weighted_card {Y : Type*} [Fintype Y] (p a : ℕ) (hp : 0<p) (k : Y→ℕ) :
    ∑ y, k y ≤ p^a * ∑ y, coarse p a (k y) := by
  rw [mul_sum]
  exact sum_le_sum (fun y _=>coarse_size p a _ hp)

theorem weighted_prefix_factor {Y : Type*} [Fintype Y] (p e a : ℕ) (hp : 1≤p)
    (k : Y→ℕ) (v : Y→ℤ) (hv : ∀ y,0≤v y) :
    ((p:ℤ)^(2*e+1)+1)*(∑ y,v y*prefCost p (e+a) (k y)) ≥
    (p:ℤ)^(2*e+1)*(p:ℤ)^(2*a)*(∑ y,v y*prefCost p e (coarse p a (k y))) := by
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  have H := mul_le_mul_of_nonneg_left (uniform_prefix_factor p e a (k y) hp) (hv y)
  convert H using 1 <;> ring

theorem rank_formula_valuation (p e i : ℕ) (hp : 0<p) :
    rank p e i=1+∑ j∈range e,
      if p^(e-j)∣i then ((p^e/p^j-p^e/p^(j+1):ℕ):ℤ)*(p^(e-j):ℕ) else 0 := by
  rw [rank_formula p e i hp]
  congr 1
  rw [←sum_range_reflect (fun j => if p^(j+1)∣i then ((p:ℤ)-1)*(p:ℤ)^(2*j+1) else 0)]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have he : e-1-j+1=e-j := by omega
  rw [he, Nat.pow_div (by omega) hp, Nat.pow_div (by omega) hp]
  split
  · have H : e-j=e-(j+1)+1 := by omega
    have hle : p^(e-(j+1))≤p^(e-j) := Nat.pow_le_pow_right hp (by omega)
    rw [Int.natCast_sub hle]
    push_cast
    have H1 : e-(j+1)=e-1-j := by omega
    rw [H1]
    have H2 : e-j=(e-1-j)+1 := by omega
    rw [H2,pow_succ]
    have H3 : 2*(e-1-j)=(e-1-j)+(e-1-j) := by omega
    rw [H3,pow_add]
    simp only [pow_succ]
    ring
  · rfl

theorem sum_fin_prefix {R : Type*} [AddCommMonoid R] (n k : ℕ) (hk : k≤n) (f : ℕ→R) :
    ∑ i : Fin n, (if i.val<k then f i.val else 0) = ∑ i∈range k,f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>if i<k then f i else 0)]
  rw [←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

def mask {Y : Type*} [Fintype Y] (n : ℕ) (k : Y→ℕ) : Finset (Y × Fin n) :=
    univ.filter (fun x=>x.2.val<k x.1)

theorem mask_card {Y : Type*} [Fintype Y] (n : ℕ) (k : Y→ℕ) (hk : ∀ y,k y≤n) :
    (mask n k).card=∑ y,k y := by
  rw [card_eq_sum_ones,mask,sum_filter,←univ_product_univ,sum_product]
  apply sum_congr rfl
  intro y hy
  rw [sum_fin_prefix n (k y) (hk y) (fun _=>1)]
  simp

theorem mask_cost {Y : Type*} [Fintype Y] (p e : ℕ) (hp : 0<p)
    (k : Y→ℕ) (hk : ∀ y,k y≤p^e) (v : Y→ℤ) :
    (∑ x∈mask (p^e) k,v x.1*rank p e x.2.val)=∑ y,v y*prefCost p e (k y) := by
  rw [mask,sum_filter,←univ_product_univ,sum_product]
  apply sum_congr rfl
  intro y hy
  rw [sum_fin_prefix (p^e) (k y) (hk y) (fun i=>v y*rank p e i),←mul_sum,←prefix_sum p e _ hp]

theorem mask_down {Y : Type*} [Fintype Y] [Preorder Y] (n : ℕ) (k : Y→ℕ) (hk : Antitone k) :
    ∀ x∈mask n k, ∀ z, z≤x→z∈mask n k := by
  intro x hx z hz
  simp only [mask,mem_filter,mem_univ,true_and] at *
  exact lt_of_le_of_lt hz.2 (lt_of_lt_of_le hx (hk hz.1))

theorem down_mask_exists {Y : Type*} [Fintype Y] [DecidableEq Y] [Preorder Y]
    (n : ℕ) (S : Finset (Y×Fin n)) (hS : ∀ x∈S,∀ z,z≤x→z∈S) :
    ∃ k : Y→ℕ, (∀ y,k y≤n) ∧ Antitone k ∧ S=mask n k := by
  classical
  let F (y : Y) : Finset (Fin n) := univ.filter (fun i=>(y,i)∈S)
  let k (y : Y) : ℕ := if h : (F y).Nonempty then ((F y).max' h).val+1 else 0
  have hk : ∀ y,k y≤n := by
    intro y
    unfold k
    split
    · exact (Fin.isLt _)
    · omega
  have hmem (y : Y) (i : Fin n) : (y,i)∈S ↔ i.val<k y := by
    unfold k
    split
    next hn =>
      constructor
      · intro h
        have hm : i∈F y := by simp [F,h]
        have H := (F y).le_max' i hm
        change i.val≤((F y).max' hn).val at H
        omega
      · intro h
        have hm : (y,(F y).max' hn)∈S := by
          have H := (F y).max'_mem hn
          simpa [F] using H
        exact hS _ hm _ ⟨le_rfl,by change i.val≤((F y).max' hn).val; omega⟩
    next hn =>
      simp
      intro h
      apply hn
      exact ⟨i,by simp [F,h]⟩
  have hAnti : Antitone k := by
    intro x y hxy
    by_contra hn
    have hh : k x<k y := by omega
    let i : Fin n := ⟨k x,lt_of_lt_of_le hh (hk y)⟩
    have hm : (y,i)∈S := (hmem y i).2 hh
    have hx : (x,i)∈S := hS _ hm _ ⟨hxy,le_rfl⟩
    have := (hmem x i).1 hx
    exact (lt_irrefl (k x)) this
  refine ⟨k,hk,hAnti,?_⟩
  ext x
  simpa [mask] using hmem x.1 x.2

/-- Rounding one coordinate up never decreases the normalized protected
cardinality, and increases normalized rank cost by at most the reciprocal
of the stated factor. The other-coordinate prices can be arbitrary and
nonnegative. -/
theorem downset_refinement {Y : Type*} [Fintype Y] [DecidableEq Y] [Preorder Y]
    (p e a : ℕ) (hp : 1≤p) (v : Y→ℤ) (hv : ∀ y,0≤v y)
    (S : Finset (Y×Fin (p^(e+a)))) (hS : ∀ x∈S,∀ z,z≤x→z∈S) :
    ∃ T : Finset (Y×Fin (p^e)),
      (∀ x∈T,∀ z,z≤x→z∈T) ∧ S.card≤p^a*T.card ∧
      ((p:ℤ)^(2*e+1)+1)*(∑ x∈S,v x.1*rank p (e+a) x.2.val) ≥
      (p:ℤ)^(2*e+1)*(p:ℤ)^(2*a)*(∑ x∈T,v x.1*rank p e x.2.val) := by
  obtain ⟨k,hk,hkAnti,rfl⟩ := down_mask_exists _ S hS
  let k' := fun y=>coarse p a (k y)
  have hk' : ∀ y,k' y≤p^e := fun y=>coarse_bound p e a _ (by omega) (hk y)
  have hAnti' : Antitone k' := fun _ _ h=>coarse_mono p a (hkAnti h)
  refine ⟨mask (p^e) k', mask_down _ _ hAnti',?_,?_⟩
  · rw [mask_card _ k hk,mask_card _ k' hk']
    exact weighted_card p a (by omega) k
  · rw [mask_cost p (e+a) (by omega) k hk v, mask_cost p e (by omega) k' hk' v]
    exact weighted_prefix_factor p e a hp k v hv

/-- If a finite coarse board has a positive cost gap just above a
protected-cardinality threshold, arbitrary higher powers of p preserve
the threshold whenever the gap pays for the rounding factor. -/
theorem gap_transfer {Y : Type*} [Fintype Y] [DecidableEq Y] [Preorder Y]
    (p e a m : ℕ) (hp : 1≤p) (v : Y→ℤ) (hv : ∀ y,0≤v y)
    (H B : ℤ)
    (hGap : ∀ T : Finset (Y×Fin (p^e)), (∀ x∈T,∀ z,z≤x→z∈T) →
      m<T.card → H≤∑ x∈T,v x.1*rank p e x.2.val)
    (hSlack : ((p:ℤ)^(2*e+1)+1)*B < (p:ℤ)^(2*e+1)*H)
    (S : Finset (Y×Fin (p^(e+a)))) (hS : ∀ x∈S,∀ z,z≤x→z∈S)
    (hBudget : (∑ x∈S,v x.1*rank p (e+a) x.2.val)≤(p:ℤ)^(2*a)*B) :
    S.card≤p^a*m := by
  obtain ⟨T,hT,hcard,hcost⟩ := downset_refinement p e a hp v hv S hS
  by_contra hn
  have hcard' : m<T.card := by
    by_contra hn'
    push Not at hn'
    exact hn (le_trans hcard (Nat.mul_le_mul_left _ hn'))
  have hpZ : (0:ℤ)<p := by exact_mod_cast (by omega : 0<p)
  have H1 := mul_le_mul_of_nonneg_left (hGap T hT hcard') (show 0≤(p:ℤ)^(2*e+1)*(p:ℤ)^(2*a) by positivity)
  have H2 := mul_le_mul_of_nonneg_left hBudget (show 0≤(p:ℤ)^(2*e+1)+1 by positivity)
  have H3 := mul_lt_mul_of_pos_left hSlack (show 0<(p:ℤ)^(2*a) by positivity)
  linarith only [hcost,H1,H2,H3]

#print axioms gap_transfer
#print axioms downset_refinement
#print axioms mask_card
#print axioms mask_cost
#print axioms mask_down
#print axioms down_mask_exists
#print axioms rank_formula_valuation
#print axioms coarse_bound
#print axioms weighted_card
#print axioms weighted_prefix_factor
#print axioms uniform_prefix_factor
#print axioms rank_formula
#print axioms prefix_sum
#print axioms coarse_size
#print axioms prefix_loss
#print axioms prefix_factor
end PrimeRefinement

