import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

open BigOperators Finset
namespace CommonCore
noncomputable section
variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I]

def mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

lemma card_pos (X : Type*) [Fintype X] [Nonempty X] : 0 < (Fintype.card X : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma mean_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    mean (fun _ : X => c) = c := by
  simp [mean, Finset.sum_const, nsmul_eq_mul, ne_of_gt (card_pos X)]

lemma mean_mono {X : Type*} [Fintype X] [Nonempty X] {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (card_pos X).le

lemma mean_nonneg {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f := by
  rw [← mean_const 0 (X := X)]
  exact mean_mono h

lemma mean_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

lemma mean_mul {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

lemma mean_sum {X J : Type*} [Fintype X] [Fintype J] (f : J → X → ℝ) :
    mean (fun x => ∑ j, f j x) = ∑ j, mean (f j) := by
  simp only [mean, Finset.sum_div]
  exact Finset.sum_comm

lemma mean_zero_point {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) (hz : mean f = 0) (x : X) : f x = 0 := by
  have hs : ∑ x, f x = 0 := (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt (card_pos X))
  have hle : f x ≤ ∑ y, f y :=
    Finset.single_le_sum (fun y _ => h y) (mem_univ x)
  linarith [h x]

lemma amgm_sub (w z : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ^ w i ≤ (1 - ∑ i, w i) + ∑ i, w i * z i := by
  let w' : Option I → ℝ := fun o => o.elim (1 - ∑ i, w i) w
  let z' : Option I → ℝ := fun o => o.elim 1 z
  have h1 : ∀ o ∈ (univ : Finset (Option I)), 0 ≤ w' o := by
    intro o _
    cases o <;> simp [w', hw, sub_nonneg.mpr hs]
  have h2 : ∑ o, w' o = 1 := by simp [w', Fintype.sum_option]
  have h3 : ∀ o ∈ (univ : Finset (Option I)), 0 ≤ z' o := by
    intro o _
    cases o <;> simp [z', hz]
  simpa [w', z', Fintype.prod_option, Fintype.sum_option] using
    Real.geom_mean_le_arith_mean_weighted (univ : Finset (Option I)) w' z' h1 h2 h3

/-- One independent coordinate, with arbitrary weights on its active gates. -/
lemma mean_step (w : I → ℝ) (active : I → Prop) [DecidablePred active]
    (f : I → A → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i x, 0 ≤ f i x)
    (hs : ∑ i, (if active i then w i else 0) ≤ 1)
    (hc : ∀ i, ¬ active i → ∀ x y, f i x = f i y) :
    mean (fun x => ∏ i, (f i x) ^ w i) ≤ ∏ i, (mean (f i)) ^ w i := by
  classical
  by_cases hz : ∃ i, mean (f i) = 0 ∧ w i ≠ 0
  · obtain ⟨i, hi, hwi⟩ := hz
    have hleft : ∀ x, (∏ j, f j x ^ w j) = 0 := by
      intro x
      apply Finset.prod_eq_zero (mem_univ i)
      rw [mean_zero_point (hf i) hi x, Real.zero_rpow hwi]
    simp_rw [hleft]
    rw [mean_const]
    exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (mean_nonneg (hf j)) _
  push Not at hz
  let r : I → A → ℝ := fun i x => if w i = 0 then 1 else f i x / mean (f i)
  let v : I → ℝ := fun i => if active i then w i else 0
  let C : ℝ := ∏ i, mean (f i) ^ w i
  have Cr : 0 ≤ C := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mean_nonneg (hf i)) _
  have hr : ∀ i x, 0 ≤ r i x := by
    intro i x
    simp only [r]
    split
    · norm_num
    · exact div_nonneg (hf i x) (mean_nonneg (hf i))
  have hv : ∀ i, 0 ≤ v i := by intro i; simp [v, apply_ite, hw]
  have hn : ∀ i, w i ≠ 0 → mean (f i) ≠ 0 := by
    intro i hwi heq
    exact hwi (hz i heq)
  have hm : ∀ i, mean (r i) = 1 := by
    intro i
    by_cases hi : w i = 0
    · simp [r, hi, mean_const]
    · have hneq := hn i hi
      simp only [r, hi, if_false, div_eq_inv_mul]
      rw [mean_mul]
      exact inv_mul_cancel₀ hneq
  have heqprod : ∀ x, (∏ i, f i x ^ w i) = C * ∏ i, r i x ^ v i := by
    intro x
    dsimp only [C]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hw0 : w i = 0
    · simp [hw0, v]
    · by_cases ha : active i
      · simp only [v, ha, if_true, r, hw0, if_false]
        rw [Real.div_rpow (hf i x) (mean_nonneg (hf i))]
        have hpos : 0 < mean (f i) := lt_of_le_of_ne (mean_nonneg (hf i)) (Ne.symm (hn i hw0))
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hpos (w i))]
      · simp only [v, ha, if_false, Real.rpow_zero, mul_one]
        congr 1
        have hfun : f i = fun _ => f i x := funext fun y => hc i ha y x
        rw [hfun, mean_const]
  simp_rw [heqprod]
  rw [mean_mul]
  suffices h : mean (fun x => ∏ i, r i x ^ v i) ≤ 1 by
    simpa [C] using mul_le_mul_of_nonneg_left h Cr
  have hb : ∀ x, (∏ i, r i x ^ v i) ≤ (1 - ∑ i, v i) + ∑ i, v i * r i x :=
    fun x => amgm_sub v (fun i => r i x) hv hs (fun i => hr i x)
  calc
    mean (fun x => ∏ i, r i x ^ v i) ≤ mean (fun x => (1 - ∑ i, v i) + ∑ i, v i * r i x) :=
      mean_mono hb
    _ = 1 := by
      rw [mean_add, mean_const, mean_sum]
      simp_rw [mean_mul, hm, mul_one]
      ring


def consE (n : ℕ) (B : Fin (n+1) → Type*) :
    B 0 × (∀ j : Fin n, B j.succ) ≃ (∀ j : Fin (n+1), B j) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0, fun j => x j.succ)
  left_inv x := by simp
  right_inv x := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

lemma mean_cons (n : ℕ) (B : Fin (n+1) → Type*) [∀ j, Fintype (B j)]
    (f : (∀ j, B j) → ℝ) :
    mean f = mean (fun y : ∀ j : Fin n, B j.succ => mean (fun x : B 0 => f (Fin.cons x y))) := by
  classical
  have hsum : ∑ z : ∀ j, B j, f z =
      ∑ y : ∀ j : Fin n, B j.succ, ∑ x : B 0, f (Fin.cons x y) := by
    calc
      _ = ∑ z : B 0 × (∀ j : Fin n, B j.succ), f (Fin.cons z.1 z.2) :=
        (Equiv.sum_comp (consE n B) f).symm
      _ = ∑ x : B 0, ∑ y : ∀ j : Fin n, B j.succ, f (Fin.cons x y) := Fintype.sum_prod_type _
      _ = _ := Finset.sum_comm
  have hcard := Fintype.card_congr (consE n B)
  rw [Fintype.card_prod] at hcard
  simp only [mean, hsum, hcard.symm, Nat.cast_mul, ← Finset.sum_div]
  ring

/-- Finite Finner inequality, with different alphabets and arbitrary overlapping masks. -/
theorem finite_finner (n : ℕ) (B : Fin n → Type*) [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (S : I → Finset (Fin n)) (w : I → ℝ)
    (f : I → (∀ j, B j) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i x, 0 ≤ f i x)
    (hs : ∀ j, ∑ i, (if j ∈ S i then w i else 0) ≤ 1)
    (hdep : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y) :
    mean (fun x => ∏ i, f i x ^ w i) ≤ ∏ i, mean (f i) ^ w i := by
  classical
  induction n with
  | zero =>
    let z : ∀ j : Fin 0, B j := fun j => Fin.elim0 j
    have he : ∀ i, f i = fun _ => f i z := by
      intro i
      funext x
      exact hdep i x _ fun j _ => Fin.elim0 j
    have hm0 : ∀ i, mean (f i) = f i z := by
      intro i
      calc
        _ = mean (fun _ : ∀ j : Fin 0, B j => f i z) := congrArg mean (he i)
        _ = _ := mean_const _
    have hfun : (fun x => ∏ i, f i x ^ w i) = (fun _ : ∀ j : Fin 0, B j => ∏ i, f i z ^ w i) := by
      funext x
      exact Finset.prod_congr rfl fun i _ => congrArg (fun z : ℝ => z ^ w i) (congrFun (he i) x)
    rw [hfun, mean_const]
    simp only [hm0]
    exact le_rfl
  | succ n ih =>
    let S' : I → Finset (Fin n) := fun i => univ.filter (fun j => j.succ ∈ S i)
    let f' : I → (∀ j : Fin n, B j.succ) → ℝ := fun i y => mean (fun x : B 0 => f i (Fin.cons x y))
    have hf' : ∀ i y, 0 ≤ f' i y := fun i y => mean_nonneg (fun x => hf i _)
    have hs' : ∀ j, ∑ i, (if j ∈ S' i then w i else 0) ≤ 1 := by
      intro j
      simpa [S'] using hs j.succ
    have hd' : ∀ i y z, (∀ j ∈ S' i, y j = z j) → f' i y = f' i z := by
      intro i y z h
      unfold f'
      congr 1
      funext x
      apply hdep i
      intro j hj
      refine Fin.cases ?_ (fun k => ?_) j hj
      · intro _
        simp
      · intro hk
        simpa using h k (by simp [S', hk])
    rw [mean_cons]
    calc
      mean (fun y : ∀ j : Fin n, B j.succ => mean (fun x : B 0 => ∏ i, f i (Fin.cons x y) ^ w i))
          ≤ mean (fun y => ∏ i, f' i y ^ w i) := by
            apply mean_mono
            intro y
            apply mean_step w (fun i => (0 : Fin (n+1)) ∈ S i)
            · exact hw
            · exact fun i x => hf i _
            · exact hs 0
            · intro i hi x z
              apply hdep i
              intro j hj
              refine Fin.cases ?_ (fun k => ?_) j hj
              · intro hj0
                exact (hi hj0).elim
              · intro _
                simp
      _ ≤ ∏ i, mean (f' i) ^ w i := ih (fun j => B j.succ) S' f' hf' hs' hd'
      _ = ∏ i, mean (f i) ^ w i := by
        apply Finset.prod_congr rfl
        intro i _
        rw [mean_cons n B (f i)]


def indicator (b : Bool) : ℝ := if b then 1 else 0

def density {X : Type*} [Fintype X] (T : X → Bool) : ℝ :=
  mean (fun x => indicator (T x))

lemma indicator_nonneg (b : Bool) : 0 ≤ indicator b := by cases b <;> norm_num [indicator]

lemma density_nonneg {X : Type*} [Fintype X] [Nonempty X] (T : X → Bool) :
    0 ≤ density T := mean_nonneg (fun x => indicator_nonneg (T x))

lemma product_rpow {J : Type*} (s : Finset J) (a : J → ℝ) (c : ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    (∏ j ∈ s, a j) ^ c = ∏ j ∈ s, a j ^ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    rw [Real.mul_rpow (ha j) (Finset.prod_nonneg fun k _ => ha k), ih]

/-- Capacity bound: each gate contains the survivor region and reads only its mask.
    No coordinate can be seen by more than weight c. -/
theorem finite_capacity (n : ℕ) (B : Fin n → Type*) [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (S : I → Finset (Fin n)) (w : I → ℝ) (c : ℝ) (hc : 0 < c)
    (T : (∀ j, B j) → Bool) (G : I → (∀ j, B j) → Bool)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ j, ∑ i, (if j ∈ S i then w i else 0) ≤ c)
    (hdep : ∀ i x y, (∀ j ∈ S i, x j = y j) → G i x = G i y)
    (hcover : ∀ i x, T x = true → G i x = true) :
    density T ^ c ≤ ∑ i, w i * density (G i) := by
  classical
  let v : I → ℝ := fun i => w i / c
  have hv : ∀ i, 0 ≤ v i := fun i => div_nonneg (hw i) hc.le
  have hvs : ∀ j, ∑ i, (if j ∈ S i then v i else 0) ≤ 1 := by
    intro j
    have heq : (∑ i, if j ∈ S i then v i else 0) =
        (∑ i, if j ∈ S i then w i else 0) / c := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : j ∈ S i <;> simp [v, hi]
    rw [heq, div_le_iff₀ hc]
    simpa using hs j
  have hF := finite_finner n B S v (fun i x => indicator (G i x)) hv
    (fun i x => indicator_nonneg (G i x)) hvs
    (fun i x y h => congrArg indicator (hdep i x y h))
  have hT : density T ≤ ∏ i, density (G i) ^ v i := by
    apply le_trans _ hF
    apply mean_mono
    intro x
    by_cases ht : T x = true
    · have hG : ∀ i, G i x = true := fun i => hcover i x ht
      simp [indicator, ht, hG]
    · have hf : T x = false := by cases h : T x <;> simp_all
      simp only [indicator, hf, Bool.false_eq_true, if_false]
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (indicator_nonneg (G i x)) _
  calc
    density T ^ c ≤ (∏ i, density (G i) ^ v i) ^ c :=
      Real.rpow_le_rpow (density_nonneg T) hT hc.le
    _ = ∏ i, density (G i) ^ w i := by
      rw [product_rpow univ _ c (fun i => Real.rpow_nonneg (density_nonneg (G i)) _)]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_mul (density_nonneg (G i))]
      congr 1
      exact div_mul_cancel₀ (w i) (ne_of_gt hc)
    _ ≤ ∑ i, w i * density (G i) :=
      Real.geom_mean_le_arith_mean_weighted univ w (fun i => density (G i))
        (fun i _ => hw i) hw1 (fun i _ => density_nonneg (G i))

/-- If missing gate fibers provide retained share t, deletion is at least
    1-(1-t)^(1/c). -/
theorem deletion_bound (n : ℕ) (B : Fin n → Type*) [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (S : I → Finset (Fin n)) (w : I → ℝ) (c t : ℝ) (hc : 0 < c)
    (T : (∀ j, B j) → Bool) (G : I → (∀ j, B j) → Bool)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ j, ∑ i, (if j ∈ S i then w i else 0) ≤ c)
    (hdep : ∀ i x y, (∀ j ∈ S i, x j = y j) → G i x = G i y)
    (hcover : ∀ i x, T x = true → G i x = true)
    (ht : ∑ i, w i * density (G i) ≤ 1 - t) :
    1 - (1 - t) ^ (1 / c) ≤ 1 - density T := by
  have h := (finite_capacity n B S w c hc T G hw hw1 hs hdep hcover).trans ht
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (density_nonneg T) c) h
    (div_nonneg zero_le_one hc.le)
  rw [← Real.rpow_mul (density_nonneg T)] at h'
  rw [show c * (1 / c) = 1 by field_simp, Real.rpow_one] at h'
  linarith

/-- Cost for a single fixed common residue class. -/
def cost (c b : ℝ) : ℝ := 1 - (1 - b) ^ (1 / c)

lemma cost_concave (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (cost c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
  have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
  have hp : 1 ≤ 1 / c := (le_div_iff₀ hc).2 (by linarith)
  have h := (convexOn_rpow hp).2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold cost
  rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linarith]
  nlinarith

lemma cost_zero (c : ℝ) : cost c 0 = 0 := by simp [cost]
lemma cost_one (c : ℝ) (hc : 0 < c) : cost c 1 = 1 := by
  simp [cost, Real.zero_rpow (inv_ne_zero (ne_of_gt hc))]
lemma cost_mono (c : ℝ) (hc : 0 < c) {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    cost c x ≤ cost c y := by
  unfold cost
  have hh := Real.rpow_le_rpow (sub_nonneg.mpr hy) (show 1-y ≤ 1-x by linarith)
    (div_nonneg zero_le_one hc.le)
  linarith

/-- Moving two entries outwards without changing their sum cannot increase concave cost. -/
lemma chord_pair (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
    (L H x y : ℝ) (hL : 0 ≤ L) (hH : H ≤ 1)
    (hxL : L ≤ x) (hxH : x ≤ H) (hyL : L ≤ y) (hyH : y ≤ H)
    (hs : x + y = L + H) :
    f L + f H ≤ f x + f y := by
  by_cases h : H = L
  · have hx : x = L := by linarith
    have hy : y = L := by linarith
    simp [h, hx, hy]
  have hgap : 0 < H - L := by
    exact sub_pos.mpr (lt_of_le_of_ne (hxL.trans hxH) (Ne.symm h))
  let a := (H-x)/(H-L)
  let b := (x-L)/(H-L)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxH) hgap.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxL) hgap.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hax : a*L+b*H=x := by dsimp [a,b]; field_simp; ring
  have hay : b*L+a*H=y := by
    have hsum : (a*L+b*H)+(b*L+a*H)=L+H := by nlinarith [hab, congrArg (fun z : ℝ => z*L) hab, congrArg (fun z : ℝ => z*H) hab]
    linarith
  have hLmem : L ∈ Set.Icc (0:ℝ) 1 := ⟨hL, hxL.trans (hxH.trans hH)⟩
  have hHmem : H ∈ Set.Icc (0:ℝ) 1 := ⟨hL.trans (hxL.trans hxH), hH⟩
  have h1 := hf.2 hLmem hHmem ha hb hab
  have h2 := hf.2 hLmem hHmem hb ha (by linarith : b+a=1)
  simp only [smul_eq_mul] at h1 h2
  rw [hax] at h1
  rw [hay] at h2
  nlinarith [congrArg (fun z : ℝ => z*f L) hab, congrArg (fun z : ℝ => z*f H) hab]

/-- Exact packing lower bound for any concave cost with endpoints zero and one. -/
lemma concave_pack {J : Type*} (A : Finset J) (f : ℝ → ℝ) (v : J → ℝ)
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hv : ∀ j ∈ A, 0 ≤ v j ∧ v j ≤ 1) :
    ∃ k : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧
      (∑ j ∈ A, v j) = k+s ∧ k+f s ≤ ∑ j ∈ A, f (v j) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, 0, by norm_num [h0]⟩
  | insert j A hj ih =>
    obtain ⟨k,s,hs0,hs1,hks,hbound⟩ := ih (fun j' hj' => hv j' (mem_insert_of_mem hj'))
    obtain ⟨hx0,hx1⟩ := hv j (mem_insert_self j A)
    simp only [Finset.sum_insert hj]
    by_cases h : s+v j < 1
    · have hpair := chord_pair f hf 0 (s+v j) s (v j) (by norm_num) h.le hs0
         (by linarith) hx0 (by linarith) (by ring)
      refine ⟨k,s+v j,by linarith,h,by linarith,?_⟩
      linarith
    · have hpair := chord_pair f hf (s+v j-1) 1 s (v j) (by linarith) (by norm_num)
         (by linarith) hs1.le (by linarith) hx1 (by ring)
      refine ⟨k+1,s+v j-1,by linarith,by linarith,?_ ,?_⟩
      · push_cast
        linarith
      · push_cast
        linarith

/-- Common-cell piecewise curve, for a target total k+s across the cells. -/
theorem common_cells_bound {J : Type*} [Fintype J] (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (b a : J → ℝ) (k : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (ha : ∀ j, cost c (b j) ≤ a j)
    (ht : (k:ℝ)+s ≤ ∑ j, b j) :
    (k:ℝ)+cost c s ≤ ∑ j, a j := by
  classical
  obtain ⟨l,r,hr0,hr1,heq,hpack⟩ :=
    concave_pack univ (cost c) b (cost_concave c hc hc1) (cost_zero c)
      (cost_one c hc) (fun j _ => hb j)
  have hkl : k ≤ l := by
    by_contra! h
    have h' : (l:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith
  have hsle : cost c s ≤ 1 := by
    rw [← cost_one c hc]
    exact cost_mono c hc hs0 hs1.le le_rfl
  have hrge : 0 ≤ cost c r := by
    rw [← cost_zero c]
    exact cost_mono c hc le_rfl hr0 hr1.le
  have htarget : (k:ℝ)+cost c s ≤ (l:ℝ)+cost c r := by
    by_cases h : k=l
    · subst l
      have hsr : s ≤ r := by linarith
      have := cost_mono c hc hs0 hsr hr1.le
      linarith
    · have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast lt_of_le_of_ne hkl h
      linarith
  exact htarget.trans (hpack.trans (Finset.sum_le_sum fun j _ => ha j))


lemma density_le_one {X : Type*} [Fintype X] [Nonempty X] (T : X → Bool) :
    density T ≤ 1 := by
  rw [← mean_const 1 (X := X)]
  apply mean_mono
  intro x
  cases T x <;> norm_num [indicator]

/-- All common residue cells, with a weighted family of remaining masks in each cell. -/
theorem finite_common_capacity {J : Type*} [Fintype J]
    (n : ℕ) (B : Fin n → Type*) [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (S : I → Finset (Fin n)) (w : I → ℝ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (T : J → (∀ j, B j) → Bool) (G : J → I → (∀ j, B j) → Bool)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ j, ∑ i, (if j ∈ S i then w i else 0) ≤ c)
    (hdep : ∀ r i x y, (∀ j ∈ S i, x j = y j) → G r i x = G r i y)
    (hcover : ∀ r i x, T r x = true → G r i x = true)
    (k : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht : (k:ℝ)+s ≤ ∑ r, (1 - ∑ i, w i * density (G r i))) :
    (k:ℝ)+cost c s ≤ ∑ r, (1-density (T r)) := by
  let b : J → ℝ := fun r => 1 - ∑ i, w i * density (G r i)
  have hb : ∀ r, 0 ≤ b r ∧ b r ≤ 1 := by
    intro r
    have h0 : 0 ≤ ∑ i, w i * density (G r i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (density_nonneg (G r i))
    have h1 : ∑ i, w i * density (G r i) ≤ 1 := by
      rw [← hw1]
      exact Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (density_le_one (G r i)) (hw i)
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have ha : ∀ r, cost c (b r) ≤ 1-density (T r) := by
    intro r
    exact deletion_bound n B S w c (b r) hc (T r) (G r) hw hw1 hs
      (hdep r) (hcover r) (by dsimp [b]; linarith)
  exact common_cells_bound c hc hc1 b (fun r => 1-density (T r)) k s hs0 hs1 hb ha ht


lemma mean_two_binary (f : (Fin 2 → Fin 2) → ℝ) :
    mean f = (f ![0,0] + f ![0,1] + f ![1,0] + f ![1,1])/4 := by
  classical
  have h := Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f
  change (∑ z : Fin 2 × Fin 2, f ![z.1,z.2]) = ∑ z, f z at h
  rw [Fintype.sum_prod_type] at h
  rw [mean, ← h]
  simp [Fin.sum_univ_two]
  ring

/-- Two disjoint half-weight binary gates attain the 3/4 deletion bound. -/
theorem half_weight_sharp :
    let T : (Fin 2 → Fin 2) → Bool := fun x => decide (x 0 = 0 ∧ x 1 = 0)
    let G : Fin 2 → (Fin 2 → Fin 2) → Bool := fun i x => decide (x i = 0)
    (1-density T = 3/4) ∧ (∑ i : Fin 2, (1/2:ℝ)*density (G i) = 1/2) ∧
    (∀ (i : Fin 2) x y, x i = y i → G i x = G i y) ∧
    (∀ i x, T x = true → G i x = true) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold density
    rw [mean_two_binary]
    norm_num [indicator]
  · simp only [Fin.sum_univ_two, density]
    rw [mean_two_binary, mean_two_binary]
    norm_num [indicator]
  · intro i x y h
    simp [h]
  · intro i x hx
    simp at hx
    fin_cases i <;> simp [hx]

#print axioms finite_finner
#print axioms finite_capacity
#print axioms deletion_bound
#print axioms common_cells_bound
#print axioms finite_common_capacity
#print axioms half_weight_sharp

end
end CommonCore
