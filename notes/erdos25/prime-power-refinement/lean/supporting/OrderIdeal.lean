import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-
  Shrinking-window congruence sieves: exact qualitative density dichotomy.
  Both branches verified in finiteTypeBandDensityDichotomy below.
  Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/


/-! ## RotationDiscrepancy -/

open Finset
namespace ShrinkingBands

noncomputable def rotationCount (N : ℕ) (α φ a b : ℝ) : ℕ :=
  ((Finset.range N).filter (fun j : ℕ => a ≤ Int.fract (φ + (j : ℝ) * α) ∧
    Int.fract (φ + (j : ℝ) * α) < b)).card

private theorem gridIndexInj (q : ℕ) (p : ℤ) (hcop : Int.gcd (q : ℤ) p = 1)
    (f : ℕ → ℤ) : Set.InjOn (fun j : ℕ => (j : ℤ) * p - (q : ℤ) * f j)
      {j | j < q} := by
  intro i hi j hj he
  have hdiv : (q : ℤ) ∣ ((j : ℤ) - (i : ℤ)) * p := by
    refine ⟨f j - f i, ?_⟩
    linear_combination -he
  have hdiv2 := Int.dvd_of_dvd_mul_left_of_gcd_one hdiv hcop
  have hm : (i : ℤ) ≡ (j : ℤ) [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr hdiv2
  have hi' : (i : ℤ) < (q : ℤ) := by exact_mod_cast hi
  have hj' : (j : ℤ) < (q : ℤ) := by exact_mod_cast hj
  change (i : ℤ) % (q : ℤ) = (j : ℤ) % (q : ℤ) at hm
  rw [Int.emod_eq_of_lt (by positivity) hi', Int.emod_eq_of_lt (by positivity) hj'] at hm
  exact_mod_cast hm

theorem blockUpper (q : ℕ) (p : ℤ) (α φ a b : ℝ)
    (hq : 0 < q) (hcop : Int.gcd (q : ℤ) p = 1)
    (herr : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / (q : ℝ))
    (hab : a ≤ b) :
    (rotationCount q α φ a b : ℝ) ≤ (q : ℝ) * (b-a) + 3 := by
  classical
  let f : ℕ → ℤ := fun j => ⌊φ + (j : ℝ) * α⌋
  let idx : ℕ → ℤ := fun j => (j : ℤ) * p - (q : ℤ) * f j
  let A : ℝ := (q : ℝ) * (a-φ) - 1
  let B : ℝ := (q : ℝ) * (b-φ) + 1
  let S := (range q).filter (fun j : ℕ => a ≤ Int.fract (φ + (j : ℝ) * α) ∧
                                    Int.fract (φ + (j : ℝ) * α) < b)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hmap : Set.MapsTo idx (S : Set ℕ) (Finset.Ico ⌈A⌉ ⌈B⌉ : Set ℤ) := by
    intro j hj
    have hm : j ∈ S := hj
    have hj' := (mem_filter.mp hm)
    have hjq : j < q := mem_range.mp hj'.1
    have hjR : (j : ℝ) ≤ q := by exact_mod_cast hjq.le
    have h1 : |(j : ℝ) * ((q : ℝ)*α-(p : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)]
      calc
        (j : ℝ) * |(q : ℝ)*α-(p : ℝ)| ≤ (q : ℝ) * (1/(q : ℝ)) :=
          mul_le_mul hjR herr (abs_nonneg _) hqR.le
        _ = 1 := by field_simp
    have h2 := abs_le.mp h1
    have hy := hj'.2
    have heq : (idx j : ℝ) =
        (q : ℝ) * (Int.fract (φ + (j : ℝ)*α)-φ) -
        (j : ℝ)*((q : ℝ)*α-(p : ℝ)) := by
      simp only [idx, f, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.fract]
      ring
    have hlo : A ≤ (idx j : ℝ) := by
      dsimp [A]
      rw [heq]
      nlinarith only [mul_le_mul_of_nonneg_left hy.1 hqR.le, h2.2]
    have hhi : (idx j : ℝ) < B := by
      dsimp [B]
      rw [heq]
      nlinarith only [mul_lt_mul_of_pos_left hy.2 hqR, h2.1]
    change idx j ∈ Finset.Ico ⌈A⌉ ⌈B⌉
    exact Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr hlo, Int.lt_ceil.mpr hhi⟩
  have hinj : Set.InjOn idx (S : Set ℕ) := by
    apply (gridIndexInj q p hcop f).mono
    intro j hj
    exact mem_range.mp (mem_filter.mp hj).1
  have hcard := Finset.card_le_card_of_injOn idx hmap hinj
  have hAB : A ≤ B := by
    dsimp [A,B]
    nlinarith only [mul_le_mul_of_nonneg_left hab hqR.le]
  have hceil : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_mono hAB
  have he : ((Finset.Ico ⌈A⌉ ⌈B⌉).card : ℤ) = ⌈B⌉ - ⌈A⌉ :=
    Int.card_Ico_of_le _ _ hceil
  have heR : ((Finset.Ico ⌈A⌉ ⌈B⌉).card : ℝ) =
      (⌈B⌉ : ℝ) - (⌈A⌉ : ℝ) := by exact_mod_cast he
  have hcardR : (S.card : ℝ) ≤ (Finset.Ico ⌈A⌉ ⌈B⌉).card := by exact_mod_cast hcard
  change (S.card : ℝ) ≤ (q : ℝ)*(b-a)+3
  rw [heR] at hcardR
  have hAl := Int.le_ceil A
  have hBu := Int.ceil_lt_add_one B
  dsimp [A,B] at hAl hBu
  linarith only [hcardR,hAl,hBu]


private theorem countAsSum (N : ℕ) (α φ a b : ℝ) :
    rotationCount N α φ a b =
      ∑ j ∈ range N, if a ≤ Int.fract (φ + (j : ℝ)*α) ∧
        Int.fract (φ + (j : ℝ)*α) < b then (1 : ℕ) else 0 := by
  classical
  simp [rotationCount, Finset.sum_boole]

private theorem countPartition (N : ℕ) (α φ a b : ℝ)
    (_ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) :
    rotationCount N α φ 0 a + rotationCount N α φ a b +
      rotationCount N α φ b 1 = N := by
  classical
  simp only [countAsSum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ range N, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h0 := Int.fract_nonneg (φ+(j : ℝ)*α)
      have h1 := Int.fract_lt_one (φ+(j : ℝ)*α)
      by_cases hja : Int.fract (φ+(j : ℝ)*α) < a
      · have hjb : Int.fract (φ+(j : ℝ)*α) < b := hja.trans_le hab
        have hna : ¬ a ≤ Int.fract (φ+(j : ℝ)*α) := not_le.mpr hja
        have hnb : ¬ b ≤ Int.fract (φ+(j : ℝ)*α) := not_le.mpr hjb
        simp [hja, h0, hna, hnb]
      · have hja' := le_of_not_gt hja
        by_cases hjb : Int.fract (φ+(j : ℝ)*α) < b
        · have hnb : ¬ b ≤ Int.fract (φ+(j : ℝ)*α) := not_le.mpr hjb
          simp [hja, hja', hjb, hnb]
        · have hjb' := le_of_not_gt hjb
          simp [hja, hjb, hjb', h1]
    _ = N := by simp

theorem blockDiscrepancy (q : ℕ) (p : ℤ) (α φ a b : ℝ)
    (hq : 0 < q) (hcop : Int.gcd (q : ℤ) p = 1)
    (herr : |(q : ℝ)*α-(p : ℝ)| ≤ 1/(q : ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(rotationCount q α φ a b : ℝ)-(q : ℝ)*(b-a)| ≤ 6 := by
  rw [abs_le]
  have hA := blockUpper q p α φ 0 a hq hcop herr ha
  have hB := blockUpper q p α φ b 1 hq hcop herr hb
  have hC := blockUpper q p α φ a b hq hcop herr hab
  have hs : (rotationCount q α φ 0 a : ℝ) + (rotationCount q α φ a b : ℝ) +
      (rotationCount q α φ b 1 : ℝ) = q := by exact_mod_cast countPartition q α φ a b ha hab hb
  constructor <;> linarith

private theorem countAdd (N M : ℕ) (α φ a b : ℝ) :
    rotationCount (N+M) α φ a b =
      rotationCount N α φ a b + rotationCount M α (φ + (N : ℝ)*α) a b := by
  classical
  simp only [countAsSum, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : φ + ((N+j : ℕ) : ℝ)*α = φ+(N : ℝ)*α+(j : ℝ)*α := by push_cast; ring
  rw [he]

private theorem countLe (N : ℕ) (α φ a b : ℝ) : rotationCount N α φ a b ≤ N := by
  classical
  unfold rotationCount
  simpa using (Finset.card_filter_le (s := range N)
    (p := fun j : ℕ => a ≤ Int.fract (φ + (j : ℝ)*α) ∧ Int.fract (φ + (j : ℝ)*α) < b))

theorem fullBlocks (q K : ℕ) (p : ℤ) (α φ a b : ℝ)
    (hq : 0 < q) (hcop : Int.gcd (q : ℤ) p = 1)
    (herr : |(q : ℝ)*α-(p : ℝ)| ≤ 1/(q : ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(rotationCount (K*q) α φ a b : ℝ)-((K*q : ℕ) : ℝ)*(b-a)| ≤ 6*(K : ℝ) := by
  induction K with
  | zero =>
    simp [rotationCount]
  | succ K ih =>
    have hh := blockDiscrepancy q p α (φ + ((K*q : ℕ) : ℝ)*α) a b hq hcop herr ha hab hb
    rw [Nat.succ_mul, countAdd]
    push_cast
    calc
      _ = |((rotationCount (K*q) α φ a b : ℝ)-((K*q : ℕ) : ℝ)*(b-a)) +
            ((rotationCount q α (φ + ((K*q : ℕ) : ℝ)*α) a b : ℝ)-(q : ℝ)*(b-a))| := by
              congr 1
              push_cast
              ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by push_cast at ih hh ⊢; linarith)

theorem arbitraryLength (N q : ℕ) (p : ℤ) (α φ a b : ℝ)
    (hq : 0 < q) (hcop : Int.gcd (q : ℤ) p = 1)
    (herr : |(q : ℝ)*α-(p : ℝ)| ≤ 1/(q : ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(rotationCount N α φ a b : ℝ)-(N : ℝ)*(b-a)| ≤
      6*(N : ℝ)/(q : ℝ)+(q : ℝ) := by
  let K := N/q
  let r := N%q
  have hN : K*q+r = N := by
    dsimp [K,r]
    simpa [Nat.mul_comm] using Nat.div_add_mod N q
  have hr : r < q := Nat.mod_lt N hq
  have hh := fullBlocks q K p α φ a b hq hcop herr ha hab hb
  have hrem : |(rotationCount r α (φ + ((K*q : ℕ) : ℝ)*α) a b : ℝ)-
        (r : ℝ)*(b-a)| ≤ (r : ℝ) := by
    have hmax : (rotationCount r α (φ + ((K*q : ℕ) : ℝ)*α) a b : ℝ) ≤ r := by
      exact_mod_cast countLe r α (φ + ((K*q : ℕ) : ℝ)*α) a b
    have hmin : 0 ≤ (rotationCount r α (φ + ((K*q : ℕ) : ℝ)*α) a b : ℝ) := by positivity
    have hwidth : 0 ≤ b-a := sub_nonneg.mpr hab
    have hwidth1 : b-a ≤ 1 := by linarith
    have hrR : 0 ≤ (r : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [hmax,hmin,mul_nonneg hrR hwidth,mul_le_mul_of_nonneg_left hwidth1 hrR]
  have hKq : K*q ≤ N := by omega
  have hK : (K : ℝ) ≤ (N : ℝ)/(q : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ)<q)).2
    exact_mod_cast hKq
  have hrR : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  conv_lhs => rw [←hN, countAdd]
  push_cast
  calc
    _ = |((rotationCount (K*q) α φ a b : ℝ)-((K*q : ℕ) : ℝ)*(b-a)) +
          ((rotationCount r α (φ + ((K*q : ℕ) : ℝ)*α) a b : ℝ)-(r : ℝ)*(b-a))| := by
            congr 1
            push_cast
            ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by rw [mul_div_assoc]; linarith)


/-- Elementary quantitative rotation discrepancy from a finite Diophantine
lower bound, with a user-chosen Dirichlet denominator scale. -/
theorem finiteTypeDiscrepancy (θ φ a b c : ℝ) (h τ T M N : ℕ)
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c / (d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1 / ((T : ℝ)+1) < c / ((h*M : ℕ) : ℝ)^τ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(rotationCount N ((h : ℝ)*θ) φ a b : ℝ) - (N : ℝ)*(b-a)| ≤
      6*(N : ℝ)/(M : ℝ)+(T : ℝ) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ((h : ℝ)*θ) hT
  let q := r.den
  let p := r.num
  have hq : 0 < q := r.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hTr : (0 : ℝ) < (T : ℝ)+1 := by positivity
  have hcop : Int.gcd (q : ℤ) p = 1 := by
    rw [Int.gcd_comm, Int.gcd_def]
    simpa [q,p] using r.reduced
  have hr' : |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| ≤ 1/((T : ℝ)+1) := by
    rw [Rat.cast_def] at hr
    have e : (q : ℝ)*((h : ℝ)*θ)-(p : ℝ) =
        (q : ℝ)*((h : ℝ)*θ-(p : ℝ)/(q : ℝ)) := by field_simp
    rw [e,abs_mul,abs_of_pos hqr]
    calc
      _ ≤ (q : ℝ)*(1/(((T : ℝ)+1)*(q : ℝ))) :=
        mul_le_mul_of_nonneg_left hr hqr.le
      _ = 1/((T : ℝ)+1) := by field_simp
  have hqT : q ≤ T := hden
  have hqM : M ≤ q := by
    by_contra! hcq
    have hlow := lower (h*q) p (Nat.mul_pos hh hq)
    have hpow : ((h*q : ℕ) : ℝ)^τ ≤ ((h*M : ℕ) : ℝ)^τ :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left h hcq.le) τ
    have hpos : 0 < ((h*q : ℕ) : ℝ)^τ := by positivity
    have hle := div_le_div_of_nonneg_left hc.le hpos hpow
    have he : |((h*q : ℕ) : ℝ)*θ-(p : ℝ)| =
        |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| := by push_cast; ring_nf
    rw [he] at hlow
    exact (not_lt_of_ge (hle.trans (hlow.trans hr'))) scale
  have hsmall : |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| ≤ 1/(q : ℝ) :=
    hr'.trans (div_le_div_of_nonneg_left (by norm_num) hqr (by exact_mod_cast (Nat.le_succ_of_le hqT)))
  have H := arbitraryLength N q p ((h : ℝ)*θ) φ a b hq hcop hsmall ha hab hb
  apply H.trans
  apply add_le_add
  · apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast hM
    · exact_mod_cast hqM
  · exact_mod_cast hqT


def prefixSum (x : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ range N, x i

private theorem prefixSucc (x : ℕ → ℝ) (N : ℕ) :
    prefixSum x (N+1) = prefixSum x N + x N := by simp [prefixSum, Finset.sum_range_succ]

theorem abelFinite (x w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, w i * x i) =
      w N * prefixSum x N +
        ∑ i ∈ range N, (w i - w (i+1)) * prefixSum x (i+1) := by
  induction N with
  | zero => simp [prefixSum]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, prefixSucc]
    ring

private theorem telescopeWeights (w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, (w i - w (i+1))) = w 0 - w N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem weightedDiscrepancy (x w : ℕ → ℝ) (N : ℕ) (D : ℝ)
    (_hD : 0 ≤ D) (hw : ∀ i, 0 ≤ w i) (hmono : Antitone w)
    (hprefix : ∀ n ≤ N, |prefixSum x n| ≤ D) :
    |∑ i ∈ range N, w i*x i| ≤ D*w 0 := by
  rw [abelFinite]
  calc
    _ ≤ |w N * prefixSum x N| +
        |∑ i ∈ range N, (w i - w (i+1))*prefixSum x (i+1)| := abs_add_le _ _
    _ ≤ w N*D + ∑ i ∈ range N, (w i - w (i+1))*D := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hw N)]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw N)
      · calc
          _ ≤ ∑ i ∈ range N, |(w i-w (i+1))*prefixSum x (i+1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i hi
            have hw' : 0 ≤ w i-w (i+1) := sub_nonneg.mpr (hmono (Nat.le_succ i))
            rw [abs_mul, abs_of_nonneg hw']
            exact mul_le_mul_of_nonneg_left (hprefix (i+1) (Nat.succ_le_of_lt (mem_range.mp hi))) hw'
    _ = D*w 0 := by
      rw [← Finset.sum_mul, telescopeWeights]
      ring

private theorem prefixIndicator (N : ℕ) (α φ a b : ℝ) :
    prefixSum (fun j => (if a ≤ Int.fract (φ + (j : ℝ)*α) ∧
        Int.fract (φ + (j : ℝ)*α) < b then (1 : ℝ) else 0) - (b-a)) N =
      (rotationCount N α φ a b : ℝ) - (N : ℝ)*(b-a) := by
  classical
  simp only [prefixSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, countAsSum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- The weighted reciprocal or other decreasing-weight form of the
finite rotation discrepancy theorem. The scale bound is uniform in
all prefixes, so use the full length to bound their discrepancies. -/
theorem weightedFiniteType (θ φ a b c : ℝ) (h τ T M N : ℕ) (w : ℕ → ℝ)
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c / (d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1 / ((T : ℝ)+1) < c / ((h*M : ℕ) : ℝ)^τ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hmono : Antitone w) :
    |(∑ i ∈ range N, w i * (if a ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
      Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b then (1:ℝ) else 0)) -
      (b-a)*(∑ i ∈ range N, w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 := by
  classical
  let D := 6*(N : ℝ)/(M : ℝ)+(T : ℝ)
  let x : ℕ → ℝ := fun i => (if a ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
    Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b then (1 : ℝ) else 0) - (b-a)
  have hprefix : ∀ n ≤ N, |prefixSum x n| ≤ D := by
    intro n hn
    dsimp [x,D]
    rw [prefixIndicator]
    apply (finiteTypeDiscrepancy θ φ a b c h τ T M n hc hh hT hM lower scale ha hab hb).trans
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
    gcongr
  have H := weightedDiscrepancy x w N D (by dsimp [D]; positivity) hw hmono hprefix
  dsimp [x,D] at H
  convert H using 1
  congr 1
  simp_rw [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (b-a)]
  ring


theorem fractProfileIdentity (x : ℝ) (m : ℕ) (hm : 0 < m) :
    (m : ℝ)*Int.fract (x/(m : ℝ)) =
      ((⌊x⌋ % (m : ℤ) : ℤ) : ℝ) + Int.fract x := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Int.emod_add_mul_ediv ⌊x⌋ (m : ℤ)
  have hR : ((⌊x⌋ % (m : ℤ) : ℤ) : ℝ) +
      (m : ℝ)*((⌊x⌋ / (m : ℤ) : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast h
  unfold Int.fract
  rw [Int.floor_div_natCast]
  field_simp
  linarith only [hR]

/-- Exact encoding of a floor-remainder profile and a fractional band as
one interval in a rescaled rotation. -/
theorem profileInterval (x : ℝ) (m : ℕ) (s : ℤ) (a b : ℝ)
    (hm : 0 < m) (_hs0 : 0 ≤ s) (_hsm : s < (m : ℤ))
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    (⌊x⌋ % (m : ℤ) = s ∧ a ≤ Int.fract x ∧ Int.fract x < b) ↔
      ((s : ℝ)+a)/(m : ℝ) ≤ Int.fract (x/(m : ℝ)) ∧
        Int.fract (x/(m : ℝ)) < ((s : ℝ)+b)/(m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h := fractProfileIdentity x m hm
  rw [div_le_iff₀ hmR, lt_div_iff₀ hmR, mul_comm (Int.fract (x/(m : ℝ))) (m : ℝ), h]
  constructor
  · rintro ⟨he,hlo,hhi⟩
    rw [he]
    constructor <;> linarith
  · intro H
    have hf0 := Int.fract_nonneg x
    have hf1 := Int.fract_lt_one x
    have he : ⌊x⌋ % (m : ℤ) = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : ⌊x⌋ % (m : ℤ) + 1 ≤ s := by omega
        have hltR : ((⌊x⌋ % (m : ℤ) : ℤ) : ℝ)+1 ≤ (s : ℝ) := by exact_mod_cast hlt'
        linarith only [H.1,hf1,hltR,ha]
      · have hgt' : s+1 ≤ ⌊x⌋ % (m : ℤ) := by omega
        have hgtR : (s : ℝ)+1 ≤ ((⌊x⌋ % (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hgt'
        linarith only [H.2,hf0,hgtR,hb]
    rw [he] at H
    exact ⟨he,by linarith only [H.1],by linarith only [H.2]⟩

/-- Weighted count on a progression of step m*h, filtered by the floor
residue s mod m and fractional band [a,b). The main term is exactly the
harmonic weight of the unfiltered progression times (b-a)/m. -/
theorem weightedProfileProgression (θ a b c : ℝ) (m h τ T M N u : ℕ) (s : ℤ)
    (hm : 0 < m) (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c / (d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1 / ((T : ℝ)+1) < c / ((h*M : ℕ) : ℝ)^τ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hmono : Antitone w) :
    |(∑ i ∈ range N, w i * (if
      ⌊((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ⌋ % (m : ℤ) = s ∧
      a ≤ Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) < b then (1 : ℝ) else 0)) -
      ((b-a)/(m : ℝ))*(∑ i ∈ range N, w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 := by
  let φ := (u : ℝ)*θ/(m : ℝ)
  let a' := ((s : ℝ)+a)/(m : ℝ)
  let b' := ((s : ℝ)+b)/(m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hsm' : s+1 ≤ (m : ℤ) := by omega
  have hsmR : (s : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hsm'
  have ha' : 0 ≤ a' := by dsimp [a']; positivity
  have hab' : a' ≤ b' := by dsimp [a',b']; gcongr
  have hb' : b' ≤ 1 := by dsimp [b']; apply (div_le_iff₀ hmR).2; linarith
  have H := weightedFiniteType θ φ a' b' c h τ T M N w hc hh hT hM lower scale ha' hab' hb' hw hmono
  have hsum : (∑ i ∈ range N, w i * (if
      ⌊((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ⌋ % (m : ℤ) = s ∧
      a ≤ Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) < b then (1 : ℝ) else 0)) =
      ∑ i ∈ range N, w i * (if a' ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
        Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b' then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have e : (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ)/(m : ℝ) =
        φ+(i : ℝ)*((h : ℝ)*θ) := by dsimp [φ]; field_simp
    have he := profileInterval (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) m s a b hm hs0 hsm ha hab hb
    rw [e] at he
    rw [if_congr he rfl rfl]
  rw [hsum]
  have el : b'-a' = (b-a)/(m : ℝ) := by dsimp [a',b']; ring
  rwa [el] at H

#print axioms weightedProfileProgression
#print axioms profileInterval
#print axioms fractProfileIdentity
#print axioms weightedFiniteType
#print axioms weightedDiscrepancy
#print axioms abelFinite
#print axioms finiteTypeDiscrepancy
#print axioms blockUpper
#print axioms blockDiscrepancy
#print axioms arbitraryLength
end ShrinkingBands

/-! ## CovarianceCore -/
open Finset
namespace ShrinkingBands

/-- Exact cancellation of a common main term in the paired residue sums. -/
theorem residueCancellation {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (a b : ℝ) :
    (Fintype.card ι : ℝ) * (∑ i, A i * B i) -
      (∑ i, A i) * (∑ i, B i) =
    (Fintype.card ι : ℝ) * (∑ i, (A i-a)*(B i-b)) -
      (∑ i, (A i-a))*(∑ i, (B i-b)) := by
  classical
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem residueCovarianceBound {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (a b E F : ℝ)
    (hE : 0 ≤ E) (_hF : 0 ≤ F)
    (hA : ∀ i, |A i-a| ≤ E) (hB : ∀ i, |B i-b| ≤ F) :
    |(Fintype.card ι : ℝ) * (∑ i, A i * B i) -
      (∑ i, A i) * (∑ i, B i)| ≤ 2*(Fintype.card ι : ℝ)^2*E*F := by
  classical
  rw [residueCancellation A B a b]
  have hN : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have sumA : |∑ i, (A i-a)| ≤ (Fintype.card ι : ℝ)*E := by
    calc
      _ ≤ ∑ i, |A i-a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, E := Finset.sum_le_sum (fun i _ => hA i)
      _ = _ := by simp
  have sumB : |∑ i, (B i-b)| ≤ (Fintype.card ι : ℝ)*F := by
    calc
      _ ≤ ∑ i, |B i-b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, F := Finset.sum_le_sum (fun i _ => hB i)
      _ = _ := by simp
  have sumAB : |∑ i, (A i-a)*(B i-b)| ≤ (Fintype.card ι : ℝ)*(E*F) := by
    calc
      _ ≤ ∑ i, |(A i-a)*(B i-b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, E*F := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i) (hB i) (abs_nonneg _) hE
      _ = _ := by simp
  calc
    _ ≤ |(Fintype.card ι : ℝ)*(∑ i,(A i-a)*(B i-b))| +
        |(∑ i, (A i-a))*(∑ i, (B i-b))| := abs_sub _ _
    _ = (Fintype.card ι : ℝ)*|∑ i,(A i-a)*(B i-b)| +
        |∑ i, (A i-a)| * |∑ i, (B i-b)| := by rw [abs_mul, abs_of_nonneg hN, abs_mul]
    _ ≤ (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)*(E*F)) +
        ((Fintype.card ι : ℝ)*E)*((Fintype.card ι : ℝ)*F) := by
      exact add_le_add (mul_le_mul_of_nonneg_left sumAB hN)
        (mul_le_mul sumA sumB (abs_nonneg _) (mul_nonneg hN hE))
    _ = _ := by ring

/-- The exact conditional CRT expression in the paper (g=g₀*N).
This gives a bilinear error bound with no first-order terms. -/
theorem conditionalResidueBound {ι : Type*} [Fintype ι]
    (g g₀ : ℝ) (A B : ι → ℝ) (a b E F : ℝ)
    (hG : g = g₀*(Fintype.card ι : ℝ))
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hA : ∀ i, |A i-a| ≤ E) (hB : ∀ i, |B i-b| ≤ F) :
    |g₀*g*(∑ i,A i*B i) - g₀^2*(∑ i,A i)*(∑ i,B i)| ≤
      2*g^2*E*F := by
  rw [hG]
  have e : g₀*(g₀*(Fintype.card ι : ℝ))*(∑ i,A i*B i) -
      g₀^2*(∑ i,A i)*(∑ i,B i) =
      g₀^2*((Fintype.card ι : ℝ)*(∑ i,A i*B i) - (∑ i,A i)*(∑ i,B i)) := by ring
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg g₀)]
  calc
    _ ≤ g₀^2*(2*(Fintype.card ι : ℝ)^2*E*F) :=
      mul_le_mul_of_nonneg_left (residueCovarianceBound A B a b E F hE hF hA hB) (sq_nonneg _)
    _ = _ := by ring

/-- The far-block version: a single joint main term cancels a marginal. -/
theorem farCancellation (g g₀ A B a b E F : ℝ)
    (ha : g₀*g*a = g₀^2*b)
    (hA : |A-a| ≤ E) (hB : |B-b| ≤ F) :
    |g₀*g*A-g₀^2*B| ≤ |g₀*g| * E+g₀^2*F := by
  have e : g₀*g*A-g₀^2*B = (g₀*g)*(A-a)-g₀^2*(B-b) := by linarith only [ha]
  rw [e]
  calc
    _ ≤ |g₀*g*(A-a)| + |g₀^2*(B-b)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul (g₀*g) (A-a),abs_mul (g₀^2) (B-b),abs_of_nonneg (sq_nonneg g₀)]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hB (sq_nonneg _))

#print axioms residueCancellation
#print axioms residueCovarianceBound
#print axioms conditionalResidueBound
#print axioms farCancellation
end ShrinkingBands

/-! ## IntegerHeadcount -/

open Finset
namespace ShrinkingBands

noncomputable def modCount (N q a : ℕ) : ℕ :=
  ((range N).filter (fun n => n ≡ a [MOD q])).card

theorem singleCountError (N q a : ℕ) (hq : 0 < q) :
    |(modCount N q a : ℝ)-(N : ℝ)/(q : ℝ)| ≤ 1 := by
  classical
  unfold modCount
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hq]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hN : (N / q)*q + N%q = N := by simpa [Nat.mul_comm] using Nat.div_add_mod N q
  have hNr : ((N/q : ℕ) : ℝ)*(q : ℝ)+((N%q : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN
  have hmod : ((N%q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt N hq
  have hnon : (0 : ℝ) ≤ ((N%q : ℕ) : ℝ) := by positivity
  have e : (N : ℝ)/(q : ℝ) = ((N/q : ℕ) : ℝ)+((N%q : ℕ) : ℝ)/(q : ℝ) := by
    apply (div_eq_iff hqR.ne').mpr
    field_simp
    nlinarith only [hNr, congrArg (fun x : ℝ => x*(q : ℝ)) hNr]
  rw [e]
  by_cases h : a%q < N%q
  · rw [if_pos h,Nat.cast_add,Nat.cast_one]
    rw [abs_le]
    have h0 : 0 ≤ ((N%q : ℕ) : ℝ)/(q : ℝ) := div_nonneg hnon hqR.le
    have h1 : ((N%q : ℕ) : ℝ)/(q : ℝ) ≤ 1 := (div_le_iff₀ hqR).mpr (by simpa using hmod.le)
    constructor <;> linarith
  · rw [if_neg h,Nat.add_zero]
    rw [abs_le]
    have h0 : 0 ≤ ((N%q : ℕ) : ℝ)/(q : ℝ) := div_nonneg hnon hqR.le
    have h1 : ((N%q : ℕ) : ℝ)/(q : ℝ) ≤ 1 := (div_le_iff₀ hqR).mpr (by simpa using hmod.le)
    constructor <;> linarith

noncomputable def jointCount (N q r a b : ℕ) : ℕ :=
  ((range N).filter (fun n => n ≡ a [MOD q] ∧ n ≡ b [MOD r])).card

theorem jointCountError (N q r a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    |(jointCount N q r a b : ℝ) -
      (if a ≡ b [MOD q.gcd r] then (N : ℝ)/(q.lcm r : ℝ) else 0)| ≤ 1 := by
  classical
  by_cases h : a ≡ b [MOD q.gcd r]
  · rw [if_pos h]
    let z := Nat.chineseRemainder' h
    have he : jointCount N q r a b = modCount N (q.lcm r) z := by
      unfold jointCount modCount
      congr 1
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨hn,ha,hb⟩
        exact ⟨hn,Nat.mod_lcm (ha.trans z.property.1.symm) (hb.trans z.property.2.symm)⟩
      · rintro ⟨hn,hz⟩
        exact ⟨hn,(hz.of_dvd (Nat.dvd_lcm_left _ _)).trans z.property.1,
          (hz.of_dvd (Nat.dvd_lcm_right _ _)).trans z.property.2⟩
    rw [he]
    exact singleCountError N (q.lcm r) z (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq.ne' hr.ne'))
  · rw [if_neg h]
    have he : jointCount N q r a b = 0 := by
      unfold jointCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have H := (mem_filter.mp hn).2
      exact h ((H.1.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (H.2.of_dvd (Nat.gcd_dvd_right _ _)))
    simp [he]


noncomputable def hit (q a n : ℕ) : ℝ := if n ≡ a [MOD q] then 1 else 0
noncomputable def pSingle (q : ℕ) : ℝ := 1/(q : ℝ)
noncomputable def pJoint (q r a b : ℕ) : ℝ :=
    if a ≡ b [MOD q.gcd r] then 1/(q.lcm r : ℝ) else 0

private theorem sumHit (N q a : ℕ) :
    (∑ n ∈ range N, hit q a n) = (modCount N q a : ℝ) := by
  classical
  simp [hit,modCount,Finset.sum_boole]

private theorem sumJoint (N q r a b : ℕ) :
    (∑ n ∈ range N, hit q a n*hit r b n) = (jointCount N q r a b : ℝ) := by
  classical
  unfold jointCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n hn
  unfold hit
  split_ifs <;> simp_all

theorem empiricalSingle (N q a : ℕ) (hN : 0 < N) (hq : 0 < q) :
    |(∑ n ∈ range N, hit q a n)/(N : ℝ)-pSingle q| ≤ 1/(N : ℝ) := by
  rw [sumHit,pSingle]
  have hh := singleCountError N q a hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (modCount N q a : ℝ)/(N : ℝ)-1/(q : ℝ) =
      ((modCount N q a : ℝ)-(N : ℝ)/(q : ℝ))/(N : ℝ) := by field_simp
  rw [e,abs_div,abs_of_pos hNr]
  exact div_le_div_of_nonneg_right hh hNr.le

theorem empiricalJoint (N q r a b : ℕ) (hN : 0 < N) (hq : 0 < q) (hr : 0 < r) :
    |(∑ n ∈ range N, hit q a n*hit r b n)/(N : ℝ)-pJoint q r a b| ≤ 1/(N : ℝ) := by
  rw [sumJoint,pJoint]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have H := jointCountError N q r a b hq hr
  by_cases h : a ≡ b [MOD q.gcd r]
  · rw [if_pos h] at H ⊢
    have e : (jointCount N q r a b : ℝ)/(N : ℝ)-1/(q.lcm r : ℝ) =
        ((jointCount N q r a b : ℝ)-(N : ℝ)/(q.lcm r : ℝ))/(N : ℝ) := by
      field_simp
    rw [e,abs_div,abs_of_pos hNr]
    exact div_le_div_of_nonneg_right H hNr.le
  · rw [if_neg h] at H ⊢
    rw [sub_zero,abs_div,abs_of_pos hNr]
    simpa using (div_le_div_of_nonneg_right H hNr.le)

noncomputable def hitSum {ι : Type*} [Fintype ι] (q a : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i, hit (q i) (a i) n
noncomputable def meanSum {ι : Type*} [Fintype ι] (q : ι → ℕ) : ℝ :=
  ∑ i, pSingle (q i)

noncomputable def periodicVariance {ι : Type*} [Fintype ι] (q a : ι → ℕ) : ℝ :=
  ∑ i, ∑ j, (pJoint (q i) (q j) (a i) (a j) - pSingle (q i)*pSingle (q j))

private theorem expandCentered {ι : Type*} [Fintype ι] (q a : ι → ℕ) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ range N, (hitSum q a n-meanSum q)^2)/(N : ℝ) =
    (∑ i, ∑ j, (∑ n ∈ range N, hit (q i) (a i) n * hit (q j) (a j) n)/(N : ℝ)) -
    2*meanSum q*(∑ i, (∑ n ∈ range N, hit (q i) (a i) n)/(N : ℝ)) +
      (meanSum q)^2 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ n, (hitSum q a n)^2 =
      ∑ i, ∑ j, hit (q i) (a i) n*hit (q j) (a j) n := by
    intro n
    unfold hitSum
    rw [pow_two,Finset.sum_mul]
    congr 1
    ext i
    rw [Finset.mul_sum]
  have H : (∑ n ∈ range N, (hitSum q a n-meanSum q)^2) =
      (∑ n ∈ range N, (hitSum q a n)^2) -
      2*meanSum q*(∑ n ∈ range N, hitSum q a n) + (N : ℝ)*(meanSum q)^2 := by
    calc
      _ = ∑ n ∈ range N, ((hitSum q a n)^2-(2*meanSum q)*hitSum q a n+(meanSum q)^2) := by
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [H]
  simp_rw [h1]
  have h2 : (∑ n ∈ range N, ∑ i, ∑ j, hit (q i) (a i) n * hit (q j) (a j) n) =
      ∑ i, ∑ j, ∑ n ∈ range N, hit (q i) (a i) n * hit (q j) (a j) n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have h3 : (∑ n ∈ range N, hitSum q a n) =
      ∑ i, ∑ n ∈ range N, hit (q i) (a i) n := by
    unfold hitSum
    rw [Finset.sum_comm]
  rw [h2,h3]
  simp_rw [← Finset.sum_div]
  field_simp

/-- Transfer the entire centered second moment from the periodic CRT
model to a finite integer headcount. No lcm enters the error. -/
theorem empiricalVarianceUpper {ι : Type*} [Fintype ι] (q a : ι → ℕ) (N : ℕ)
    (hN : 0 < N) (hq : ∀ i, 0 < q i) :
    (∑ n ∈ range N, (hitSum q a n-meanSum q)^2)/(N : ℝ) ≤
      periodicVariance q a + ((Fintype.card ι : ℝ)^2 +
      2*meanSum q*(Fintype.card ι : ℝ))/(N : ℝ) := by
  classical
  rw [expandCentered q a N hN]
  have hmean : 0 ≤ meanSum q := by unfold meanSum pSingle; positivity
  have hx : (∑ i, ∑ j, (∑ n ∈ range N, hit (q i) (a i) n*hit (q j) (a j) n)/(N : ℝ)) ≤
      (∑ i, ∑ j, pJoint (q i) (q j) (a i) (a j)) + (Fintype.card ι : ℝ)^2/(N : ℝ) := by
    calc
      _ ≤ ∑ i, ∑ j, (pJoint (q i) (q j) (a i) (a j)+1/(N : ℝ)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have hp := (abs_le.mp (empiricalJoint N (q i) (q j) (a i) (a j) hN (hq i) (hq j))).2
          linarith
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hy : meanSum q-(Fintype.card ι : ℝ)/(N : ℝ) ≤
      ∑ i, (∑ n ∈ range N, hit (q i) (a i) n)/(N : ℝ) := by
    calc
      _ = ∑ i, (pSingle (q i)-1/(N : ℝ)) := by simp [meanSum,Finset.sum_sub_distrib]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have hp := (abs_le.mp (empiricalSingle N (q i) (a i) hN (hq i))).1
        linarith
  have hz : periodicVariance q a =
      (∑ i, ∑ j, pJoint (q i) (q j) (a i) (a j)) - (meanSum q)^2 := by
    unfold periodicVariance meanSum
    simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,pow_two]
  rw [hz]
  have hh := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*meanSum q)
  rw [add_div]
  ring_nf at hh hx ⊢
  linarith only [hx,hh]


noncomputable def activatedSurvivorCount {ι : Type*} [Fintype ι]
    (q a T : ι → ℕ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n => ∀ i, n < T i ∨ ¬ n ≡ a i [MOD q i])).card

/-- An actual headcount for a bank of size-activated congruences.
The variance bound can be supplied by the analytic covariance proof.
The exceptional prefix contains at most Y integers. -/
theorem activatedHeadcountBound {ι : Type*} [Fintype ι]
    (q a T : ι → ℕ) (N Y : ℕ) (hN : 0 < N) (hq : ∀ i, 0 < q i)
    (hT : ∀ i, T i ≤ Y) (hA : 0 < meanSum q) :
    (activatedSurvivorCount q a T N : ℝ)/(N : ℝ) ≤
      (Y : ℝ)/(N : ℝ) +
      (periodicVariance q a + ((Fintype.card ι : ℝ)^2+
      2*meanSum q*(Fintype.card ι : ℝ))/(N : ℝ))/(meanSum q)^2 := by
  classical
  let S := (range N).filter (fun n => ∀ i, n < T i ∨ ¬ n ≡ a i [MOD q i])
  let L := S.filter (fun n => Y ≤ n)
  have hsub : S ⊆ range Y ∪ L := by
    intro n hn
    by_cases h : n < Y
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,le_of_not_gt h⟩)
  have hc : S.card ≤ Y+L.card := (Finset.card_le_card hsub).trans (by
    simpa using (Finset.card_union_le (range Y) L))
  have hzero : ∀ n ∈ L, hitSum q a n = 0 := by
    intro n hn
    have hs : n ∈ S := (mem_filter.mp hn).1
    have hY : Y ≤ n := (mem_filter.mp hn).2
    have hc := (mem_filter.mp hs).2
    unfold hitSum
    apply Finset.sum_eq_zero
    intro i hi
    have hni : ¬ n ≡ a i [MOD q i] := (hc i).resolve_left (not_lt_of_ge ((hT i).trans hY))
    simp [hit,hni]
  have hL : L ⊆ range N := (filter_subset _ _).trans (filter_subset _ _)
  have hsum : (L.card : ℝ)*(meanSum q)^2 ≤
      ∑ n ∈ range N, (hitSum q a n-meanSum q)^2 := by
    calc
      _ = ∑ n ∈ L, (hitSum q a n-meanSum q)^2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro n hn
        rw [hzero n hn]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => sq_nonneg _)
  have hv := empiricalVarianceUpper q a N hN hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hA2 : 0 < (meanSum q)^2 := sq_pos_of_pos hA
  have hfinal : (L.card : ℝ)/(N : ℝ) ≤
      (periodicVariance q a + ((Fintype.card ι : ℝ)^2+
      2*meanSum q*(Fintype.card ι : ℝ))/(N : ℝ))/(meanSum q)^2 := by
    apply (le_div_iff₀ hA2).mpr
    have h := div_le_div_of_nonneg_right hsum hNr.le
    calc
      _ = ((L.card : ℝ)*(meanSum q)^2)/(N : ℝ) := by ring
      _ ≤ _ := h.trans hv
  have hcr : (S.card : ℝ) ≤ (Y : ℝ)+(L.card : ℝ) := by exact_mod_cast hc
  change (S.card : ℝ)/(N : ℝ) ≤ _
  calc
    _ ≤ ((Y : ℝ)+(L.card : ℝ))/(N : ℝ) := div_le_div_of_nonneg_right hcr hNr.le
    _ = (Y : ℝ)/(N : ℝ)+(L.card : ℝ)/(N : ℝ) := add_div _ _ _
    _ ≤ _ := add_le_add le_rfl hfinal

/-- Reduce a fixed common congruence class to unrestricted headcounts. -/
theorem scaleModEq (g q a n s : ℕ) (hg : 0 < g) :
    (g*n+s ≡ g*a+s [MOD g*q]) ↔ (n ≡ a [MOD q]) := by
  constructor
  · intro h
    exact Nat.ModEq.mul_left_cancel' hg.ne' (Nat.ModEq.add_right_cancel (Nat.ModEq.refl s) h)
  · intro h
    exact (h.mul_left' g).add_right s

#print axioms scaleModEq
#print axioms activatedHeadcountBound
#print axioms empiricalVarianceUpper
#print axioms singleCountError
#print axioms jointCountError
noncomputable def infiniteSurvivorCount (q a T : ℕ → ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter (fun n => ∀ i, n < T i ∨ ¬ n ≡ a i [MOD q i])).card

/-- A full ordinary-density limit, conditional on the uniform periodic variance
estimate and divergence of the accumulated reciprocal mass. The bank is fixed
first, then the headcount grows; hence no moving-lcm issue. -/
theorem densityZeroFromVariance (q a T : ℕ → ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hq : ∀ i, 0 < q i)
    (diverges : ∀ R : ℝ, ∃ k : ℕ, R ≤ meanSum (fun i : Fin k => q i))
    (variance : ∀ k : ℕ, periodicVariance (fun i : Fin k => q i)
      (fun i : Fin k => a i) ≤ meanSum (fun i : Fin k => q i) + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (infiniteSurvivorCount q a T N : ℝ)/(N : ℝ) ≤ ε := by
  classical
  intro ε he
  obtain ⟨k,hk⟩ := diverges (max 1 (2*(1+C)/ε))
  let A := meanSum (fun i : Fin k => q i)
  let Y : ℕ := ∑ i : Fin k, T i
  let D : ℝ := (Y : ℝ)+((k : ℝ)^2+2*A*(k : ℝ))/A^2
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hk
  have hA : 0 < A := by linarith
  have hA' : 2*(1+C)/ε ≤ A := (le_max_right _ _).trans hk
  have hA2 : 0 < A^2 := sq_pos_of_pos hA
  have hbase : (A+C)/A^2 ≤ ε/2 := by
    have h1 : (A+C)/A^2 ≤ (1+C)/A := by
      apply (div_le_div_iff₀ hA2 hA).2
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hA1), hA1,
        mul_nonneg (mul_nonneg hC hA.le) (sub_nonneg.mpr hA1)]
    apply h1.trans
    have hA'' := (div_le_iff₀ he).1 hA'
    apply (div_le_iff₀ hA).2
    nlinarith only [hA'']
  have hY : ∀ i : Fin k, T i ≤ Y := by
    intro i
    dsimp [Y]
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin k => T j) (fun j _ => Nat.zero_le (T j)) (mem_univ i)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (2*D/ε))
  refine ⟨N₀,?_⟩
  intro N hN
  have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hNposR : (0 : ℝ) < N := lt_of_lt_of_le (by linarith [le_max_left (1:ℝ) (2*D/ε)]) hNr
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hDNonneg : 0 ≤ D := by dsimp [D]; positivity
  have hsmall : D/(N : ℝ) ≤ ε/2 := by
    have hN' : 2*D/ε ≤ (N : ℝ) :=
      (le_max_right _ _).trans (hN₀.le.trans hNr)
    have hh := (div_le_iff₀ he).1 hN'
    apply (div_le_iff₀ hNposR).2
    nlinarith only [hh]
  have hsub : infiniteSurvivorCount q a T N ≤
      activatedSurvivorCount (fun i : Fin k => q i) (fun i : Fin k => a i)
        (fun i : Fin k => T i) N := by
    unfold infiniteSurvivorCount activatedSurvivorCount
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1,fun i => hn.2 i⟩
  have hs : (infiniteSurvivorCount q a T N : ℝ) ≤
      (activatedSurvivorCount (fun i : Fin k => q i) (fun i : Fin k => a i)
        (fun i : Fin k => T i) N : ℝ) := by exact_mod_cast hsub
  have H := activatedHeadcountBound (fun i : Fin k => q i) (fun i : Fin k => a i)
    (fun i : Fin k => T i) N Y hNpos (fun i => hq i) hY hA
  simp only [Fintype.card_fin] at H
  have hv := variance k
  change periodicVariance (fun i : Fin k => q i) (fun i : Fin k => a i) ≤ A+C at hv
  change (activatedSurvivorCount (fun i : Fin k => q i) (fun i : Fin k => a i)
    (fun i : Fin k => T i) N : ℝ)/(N : ℝ) ≤
      (Y : ℝ)/(N : ℝ)+(periodicVariance (fun i : Fin k => q i) (fun i : Fin k => a i)+
        ((k : ℝ)^2+2*A*(k : ℝ))/(N : ℝ))/A^2 at H
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hs hNposR.le
    _ ≤ _ := H
    _ ≤ (Y : ℝ)/(N : ℝ)+(A+C+((k : ℝ)^2+2*A*(k : ℝ))/(N : ℝ))/A^2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hv le_rfl) hA2.le)
    _ = (A+C)/A^2+D/(N : ℝ) := by dsimp [D]; ring
    _ ≤ ε := by linarith only [hbase,hsmall]

#print axioms densityZeroFromVariance

end ShrinkingBands


open Finset
namespace ShrinkingBands

private theorem geoUpper (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    (∑ j ∈ range n, a^j) ≤ 1/(1-a) := by
  apply (le_div_iff₀ (sub_pos.mpr ha1)).2
  rw [geom_sum_mul_neg]
  have : 0 ≤ a^n := pow_nonneg ha0 _
  linarith

private theorem weightedGeoIdentity (a : ℝ) (n : ℕ) :
    (∑ j ∈ range n, ((j : ℝ)+1)*a^j)*(1-a) =
      (∑ j ∈ range n, a^j)-(n : ℝ)*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
    rw [add_mul, ih]
    ring

private theorem weightedGeoUpper (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    (∑ j ∈ range n, ((j : ℝ)+1)*a^j) ≤ 1/(1-a)^2 := by
  have hp : 0 < 1-a := sub_pos.mpr ha1
  apply (le_div_iff₀ (sq_pos_of_pos hp)).2
  rw [pow_two, ← mul_assoc, weightedGeoIdentity]
  have h : (∑ j ∈ range n, a^j)-(n : ℝ)*a^n ≤ 1/(1-a) := by
    have hgeo := geoUpper a ha0 ha1 n
    have hn : 0 ≤ (n : ℝ)*a^n := by positivity
    linarith
  calc
    _ ≤ (1/(1-a))*(1-a) := mul_le_mul_of_nonneg_right h hp.le
    _ = 1 := by field_simp

private theorem geoTail (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (L N : ℕ) :
    (∑ k ∈ Ico L N, b^k) ≤ b^L/(1-b) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  have h := geoUpper b hb0 hb1 (N-L)
  simpa [one_div] using mul_le_mul_of_nonneg_left h (pow_nonneg hb0 L)

theorem uniformBlockSummation (C : ℕ → ℕ → ℝ)
    (α β c : ℝ) (B N : ℕ)
    (ha0 : 0 ≤ α) (ha1 : α < 1)
    (hb0 : 0 ≤ β) (hb1 : β < 1) (hc : 0 ≤ c) (hB : 1 ≤ B)
    (hd : 2*β^B < 1)
    (near : ∀ j k, j ≤ k → k ≤ B*j → |C j k| ≤ c*α^j)
    (far : ∀ j k, j ≤ k → B*j < k → |C j k| ≤ c*(2:ℝ)^j*β^k) :
    |∑ j ∈ range N, ∑ k ∈ Ico j N, C j k| ≤
      c*((B : ℝ)+1)/(1-α)^2+c/((1-β)*(1-2*β^B)) := by
  classical
  have row : ∀ j : ℕ, (∑ k ∈ Ico j N, |C j k|) ≤
      c*((B : ℝ)+1)*(((j : ℝ)+1)*α^j) + c/(1-β)*(2*β^B)^j := by
    intro j
    let S := (Ico j N).filter (fun k => k ≤ B*j)
    let T := (Ico j N).filter (fun k => B*j < k)
    have hST : Disjoint S T := Finset.disjoint_left.mpr (by
      intro k hs ht
      exact (not_lt_of_ge (mem_filter.mp hs).2) (mem_filter.mp ht).2)
    have hU : S ∪ T = Ico j N := by
      ext k
      simp [S,T]
      omega
    rw [← hU, Finset.sum_union hST]
    have hsize : S.card ≤ B*j+1 := by
      have hsub : S ⊆ range (B*j+1) := by
        intro k hk
        exact mem_range.mpr (by have H := (mem_filter.mp hk).2; omega)
      simpa using Finset.card_le_card hsub
    have hS : (∑ k ∈ S, |C j k|) ≤ c*((B : ℝ)+1)*(((j : ℝ)+1)*α^j) := by
      calc
        _ ≤ ∑ _k ∈ S, c*α^j := Finset.sum_le_sum fun k hk =>
          near j k (mem_Ico.mp (mem_filter.mp hk).1).1 (mem_filter.mp hk).2
        _ = (S.card : ℝ)*(c*α^j) := by simp
        _ ≤ ((B : ℝ)*(j : ℝ)+1)*(c*α^j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hsize
        _ ≤ _ := by
          have hBr : (0:ℝ) ≤ B := by positivity
          have hjr : (0:ℝ) ≤ j := by positivity
          have hm : (B : ℝ)*(j : ℝ)+1 ≤ ((B : ℝ)+1)*((j : ℝ)+1) := by nlinarith only [hBr,hjr]
          calc
            _ ≤ (((B : ℝ)+1)*((j : ℝ)+1))*(c*α^j) :=
              mul_le_mul_of_nonneg_right hm (by positivity)
            _ = _ := by ring
    have hT : (∑ k ∈ T, |C j k|) ≤ c/(1-β)*(2*β^B)^j := by
      calc
        _ ≤ ∑ k ∈ T, c*(2:ℝ)^j*β^k := Finset.sum_le_sum fun k hk =>
          far j k (mem_Ico.mp (mem_filter.mp hk).1).1 (mem_filter.mp hk).2
        _ = c*(2:ℝ)^j*(∑ k ∈ T, β^k) := by rw [Finset.mul_sum]
        _ ≤ c*(2:ℝ)^j*(∑ k ∈ Ico (B*j) N, β^k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact mem_Ico.mpr ⟨(mem_filter.mp hk).2.le,(mem_Ico.mp (mem_filter.mp hk).1).2⟩
          · intro k hk hn
            positivity
        _ ≤ c*(2:ℝ)^j*(β^(B*j)/(1-β)) :=
          mul_le_mul_of_nonneg_left (geoTail β hb0 hb1 (B*j) N) (by positivity)
        _ = _ := by rw [pow_mul,mul_pow]; ring
    exact add_le_add hS hT
  have hδ : 0 ≤ 2*β^B := by positivity
  calc
    _ ≤ ∑ j ∈ range N, |∑ k ∈ Ico j N, C j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, ∑ k ∈ Ico j N, |C j k| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, (c*((B : ℝ)+1)*(((j : ℝ)+1)*α^j) + c/(1-β)*(2*β^B)^j) :=
      Finset.sum_le_sum fun j _ => row j
    _ = c*((B : ℝ)+1)*(∑ j ∈ range N, ((j : ℝ)+1)*α^j) +
        c/(1-β)*(∑ j ∈ range N, (2*β^B)^j) := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ c*((B : ℝ)+1)*(1/(1-α)^2)+c/(1-β)*(1/(1-2*β^B)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (weightedGeoUpper α ha0 ha1 N) (by positivity))
        (mul_le_mul_of_nonneg_left (geoUpper (2*β^B) hδ hd N) (by positivity))
    _ = _ := by rw [mul_one_div, mul_one_div, div_div]

#print axioms uniformBlockSummation
end ShrinkingBands



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace ShrinkingBands

theorem moebiusIndicator (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n=1 then 1 else 0 := by
  have h : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = (1 : ArithmeticFunction ℤ) n := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  have hr : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((1 : ArithmeticFunction ℤ) n : ℝ) := by exact_mod_cast h
  rw [hr]
  simp [ArithmeticFunction.one_apply]

theorem moebiusTruncation (n D : ℕ) (w : ℝ) :
    |(if n=1 then w else 0) -
      ∑ d ∈ n.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)*w| ≤
      ∑ d ∈ n.divisors.filter (fun d => D < d), |w| := by
  classical
  let S := n.divisors.filter (fun d => d ≤ D)
  let T := n.divisors.filter (fun d => D < d)
  have hu : S ∪ T = n.divisors := by
    ext d
    simp [S,T]
    omega
  have hd : Disjoint S T := Finset.disjoint_left.mpr (by
    intro d hs ht
    exact (not_lt_of_ge (mem_filter.mp hs).2) (mem_filter.mp ht).2)
  have he : (if n=1 then w else 0) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)*w := by
    rw [← Finset.sum_mul,moebiusIndicator]
    split_ifs <;> ring
  have hsum : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)*w) =
      (∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)*w) +
      (∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ)*w) := by rw [← hu, Finset.sum_union hd]
  rw [he,hsum]
  change |(∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)*w)+
    (∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ)*w)-
    (∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)*w)| ≤ ∑ d ∈ T, |w|
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ T, |(ArithmeticFunction.moebius d : ℝ)*w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have ha : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (abs_nonneg w)

/-- A weighted finite coprimality expansion with its entire truncation
error charged only to the omitted common divisors. -/
theorem weightedMoebiusTruncation {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (u : ι → ℕ) (v : κ → ℕ) (w : ι → κ → ℝ) (D : ℕ) :
    |(∑ i ∈ P, ∑ j ∈ Q, if (u i).Coprime (v j) then w i j else 0) -
      (∑ i ∈ P, ∑ j ∈ Q, ∑ d ∈ ((u i).gcd (v j)).divisors.filter (fun d => d ≤ D),
        (ArithmeticFunction.moebius d : ℝ)*w i j)| ≤
      ∑ i ∈ P, ∑ j ∈ Q, ∑ d ∈ ((u i).gcd (v j)).divisors.filter (fun d => D < d), |w i j| := by
  simp only [Nat.Coprime, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ P, |∑ j ∈ Q,
        ((if (u i).gcd (v j)=1 then w i j else 0) -
        ∑ d ∈ ((u i).gcd (v j)).divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)*w i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, ∑ j ∈ Q, |(if (u i).gcd (v j)=1 then w i j else 0) -
        ∑ d ∈ ((u i).gcd (v j)).divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)*w i j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      moebiusTruncation ((u i).gcd (v j)) D (w i j)

#print axioms weightedMoebiusTruncation
end ShrinkingBands


/-! ## LargeGcd -/
namespace ShrinkingBands

/-- For a compatible pair of distinct slope residues, the difference
of their rescaled indices is an unusually good return of the rotation. -/
theorem compatibleDifference (θ : ℝ) (g u v : ℕ) (hg : 0 < g)
    (hcompat : (g : ℤ) ∣ (⌊((g*v : ℕ) : ℝ)*θ⌋ - ⌊((g*u : ℕ) : ℝ)*θ⌋)) :
    ∃ z : ℤ, |(((v : ℝ)-(u : ℝ))*θ)-(z : ℝ)| < 1/(g : ℝ) := by
  obtain ⟨z,hz⟩ := hcompat
  refine ⟨z,?_⟩
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have he : (g : ℝ)*(((v : ℝ)-(u : ℝ))*θ-(z : ℝ)) =
      Int.fract (((g*v : ℕ) : ℝ)*θ) - Int.fract (((g*u : ℕ) : ℝ)*θ) := by
    simp only [Int.fract]
    have hzr : (⌊((g*v : ℕ) : ℝ)*θ⌋ : ℝ) -
        (⌊((g*u : ℕ) : ℝ)*θ⌋ : ℝ) = (g : ℝ)*(z : ℝ) := by exact_mod_cast hz
    push_cast
    push_cast at hzr
    linarith only [hzr]
  have hfr1 := Int.fract_nonneg (((g*v : ℕ) : ℝ)*θ)
  have hfr2 := Int.fract_nonneg (((g*u : ℕ) : ℝ)*θ)
  have hfr3 := Int.fract_lt_one (((g*v : ℕ) : ℝ)*θ)
  have hfr4 := Int.fract_lt_one (((g*u : ℕ) : ℝ)*θ)
  have hh : |(g : ℝ)*(((v : ℝ)-(u : ℝ))*θ-(z : ℝ))| < 1 := by
    rw [he, abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hgr] at hh
  apply (lt_div_iff₀ hgr).2
  simpa only [mul_comm] using hh

/-- The large common divisor is bounded solely by the size of the
later modulus and the finite-type constants. -/
theorem compatibleGcdPower (θ c : ℝ) (τ g u v R : ℕ)
    (hg : 0 < g) (huv : u < v) (hR : g*v ≤ 2*R) (_hc : 0 < c)
    (htype : ∀ k : ℕ, 0 < k → ∀ z : ℤ,
      c/(k : ℝ)^τ ≤ |(k : ℝ)*θ-(z : ℝ)|)
    (hcompat : (g : ℤ) ∣ (⌊((g*v : ℕ) : ℝ)*θ⌋ - ⌊((g*u : ℕ) : ℝ)*θ⌋)) :
    c*(g : ℝ)^(τ+1) ≤ (2*(R : ℝ))^τ := by
  obtain ⟨z,hz⟩ := compatibleDifference θ g u v hg hcompat
  have hd : 0 < v-u := Nat.sub_pos_of_lt huv
  have hcast : ((v-u : ℕ) : ℝ) = (v : ℝ)-(u : ℝ) := by simp [Nat.cast_sub huv.le]
  have hgt : (0:ℝ) < g := by exact_mod_cast hg
  have hdt : (0:ℝ) < ((v-u : ℕ) : ℝ) := by exact_mod_cast hd
  have hstep := htype (v-u) hd z
  rw [← hcast] at hz
  have hlt := hstep.trans hz.le
  have hmain : c*(g : ℝ) ≤ ((v-u : ℕ) : ℝ)^τ := by
    simpa only [one_mul] using (div_le_div_iff₀ (pow_pos hdt _) hgt).1 hlt
  have hgD : (g : ℝ)*((v-u : ℕ) : ℝ) ≤ 2*(R : ℝ) := by
    have h1 : g*(v-u) ≤ 2*R := (Nat.mul_le_mul_left g (Nat.sub_le _ _)).trans hR
    exact_mod_cast h1
  calc
    c*(g : ℝ)^(τ+1) = (g : ℝ)^τ*(c*(g : ℝ)) := by rw [pow_succ]; ring
    _ ≤ (g : ℝ)^τ*((v-u : ℕ) : ℝ)^τ :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ((g : ℝ)*((v-u : ℕ) : ℝ))^τ := by rw [mul_pow]
    _ ≤ (2*(R : ℝ))^τ := pow_le_pow_left₀ (by positivity) hgD _

#print axioms compatibleDifference
#print axioms compatibleGcdPower
end ShrinkingBands


/-! ## LiouvilleComb -/
open Finset
namespace ShrinkingBands

/-- The exact rational grid remains unwrapped when the positive drift is
less than one tooth spacing. This is the mechanism in the Liouville example. -/
theorem rationalComb (a b q : ℕ) (δ : ℝ) (hb : 0 < b) (hd : 0 ≤ δ)
    (hsmall : (q : ℝ)*δ < 1/(b : ℝ)) :
    Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) =
      (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+(q : ℝ)*δ ∧
    ⌊(q : ℝ)*((a : ℝ)/(b : ℝ)+δ)⌋ = ((q*a/b : ℕ) : ℤ) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hm : (((q*a)%b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (q*a) hb)
  have hdiv : ((q*a/b : ℕ) : ℝ)*(b : ℝ)+(((q*a)%b : ℕ) : ℝ) =
      (q : ℝ)*(a : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod (q*a) b)
  let z : ℝ := (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+(q : ℝ)*δ
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := by
    dsimp [z]
    have h : (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+1/(b : ℝ) ≤ 1 := by
      rw [← add_div, div_le_iff₀ hbr]
      linarith
    linarith
  have he : (q : ℝ)*((a : ℝ)/(b : ℝ)+δ) = ((q*a/b : ℕ) : ℝ)+z := by
    dsimp [z]
    field_simp
    nlinarith only [hdiv]
  rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hz0,hz1⟩, Int.floor_natCast_add]
  have hzFloor : ⌊z⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hz0,hz1⟩
  simp [hzFloor,z]

/-- A band separated from both the zero tooth and every positive tooth
is empty. Closed endpoints are covered by the strict inequalities. -/
theorem combMisses (a b q : ℕ) (δ v : ℝ) (hb : 0 < b) (hd : 0 ≤ δ)
    (hv : 0 < v) (hsmall : (q : ℝ)*δ < v) (hgap : 2*v < 1/(b : ℝ)) :
    ¬ (v ≤ Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ∧
        Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ≤ 2*v) := by
  have h : (q : ℝ)*δ < 1/(b : ℝ) := by linarith
  rw [(rationalComb a b q δ hb hd h).1]
  intro hI
  by_cases hz : (q*a)%b=0
  · simp [hz] at hI
    linarith [hI.1]
  · have hpos : (1:ℝ) ≤ (((q*a)%b : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hbr : (0:ℝ) < b := by exact_mod_cast hb
    have htooth := div_le_div_of_nonneg_right hpos hbr.le
    have hδ : 0 ≤ (q : ℝ)*δ := by positivity
    linarith [hI.2]

/-- Multiples of the rational denominator hit even very thin fixed-origin
bands when the drift is smaller than their width. Parity is exact. -/
theorem combBank (a b h : ℕ) (δ w : ℝ) (hb : 0 < b) (hd : 0 ≤ δ)
    (hsmall : ((2*b*h : ℕ) : ℝ)*δ < 1/(b : ℝ))
    (hw : ((2*b*h : ℕ) : ℝ)*δ < w) :
    0 ≤ Int.fract (((2*b*h : ℕ) : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ∧
    Int.fract (((2*b*h : ℕ) : ℝ)*((a : ℝ)/(b : ℝ)+δ)) < w ∧
    ⌊((2*b*h : ℕ) : ℝ)*((a : ℝ)/(b : ℝ)+δ)⌋ = ((2*a*h : ℕ) : ℤ) := by
  have hdvd : b ∣ (2*b*h)*a := ⟨2*a*h, by ring⟩
  have hm : ((2*b*h)*a)%b=0 := Nat.mod_eq_zero_of_dvd hdvd
  have hdiv : ((2*b*h)*a)/b=2*a*h := by
    have he : (2*b*h)*a=(2*a*h)*b := by ring
    rw [he,Nat.mul_div_cancel _ hb]
  obtain ⟨hf,hf2⟩ := rationalComb a b (2*b*h) δ hb hd hsmall
  rw [hm] at hf
  simp only [Nat.cast_zero, zero_div, zero_add] at hf
  rw [hf,hf2,hdiv]
  exact ⟨by positivity,hw,rfl⟩

#print axioms rationalComb
#print axioms combMisses
#print axioms combBank
end ShrinkingBands

open Finset
namespace ShrinkingBands

noncomputable def harmonicBandMass (θ a b : ℝ) (m N u : ℕ) (s : ℤ) : ℝ := by
  classical
  exact ∑ i ∈ range N, (1/((u : ℝ)+(m : ℝ)*(i : ℝ))) * (if
    ⌊((u : ℝ)+(m : ℝ)*(i : ℝ))*θ⌋ % (m : ℤ) = s ∧
    a ≤ Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ) ∧
    Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ) < b then (1 : ℝ) else 0)

/-- In one dyadic block the unfiltered harmonic mass of a complete
progression is comparable to 1/m; exact log(2) asymptotics are unnecessary
for the width test. -/
theorem harmonicProgressionBounds (Q m N u : ℕ)
    (hm : 0 < m) (hQ : 2*m ≤ Q)
    (hstart : Q ≤ u) (hfirst : u < Q+m)
    (hcover : 2*Q ≤ u+m*N)
    (hlast : ∀ i < N, u+m*i < 2*Q) :
    1/(4*(m : ℝ)) ≤ (∑ i ∈ range N, 1/((u : ℝ)+(m : ℝ)*(i : ℝ))) ∧
    (∑ i ∈ range N, 1/((u : ℝ)+(m : ℝ)*(i : ℝ))) ≤ 2/(m : ℝ) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hQp : 0 < Q := by omega
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQp
  have hNR : (0:ℝ) ≤ N := by positivity
  have hQR' : 2*(m : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hstartR : (Q : ℝ) ≤ (u : ℝ) := by exact_mod_cast hstart
  have huR : (0:ℝ) < u := hQR.trans_le hstartR
  have hfirstR : (u : ℝ) < (Q : ℝ)+(m : ℝ) := by exact_mod_cast hfirst
  have hcoverR : 2*(Q : ℝ) ≤ (u : ℝ)+(m : ℝ)*(N : ℝ) := by exact_mod_cast hcover
  have hNlow : (Q : ℝ) ≤ 2*(m : ℝ)*(N : ℝ) := by linarith only [hQR',hfirstR,hcoverR]
  have hN0 : 0 < N := by
    by_contra! hbad
    have hn : N=0 := by omega
    simp [hn] at hNlow
    linarith
  have hh := hlast (N-1) (by omega)
  have hhR : (u : ℝ)+(m : ℝ)*((N : ℝ)-1) < 2*(Q : ℝ) := by
    have H : (u : ℝ)+(m : ℝ)*((N-1 : ℕ) : ℝ) < 2*(Q : ℝ) := by exact_mod_cast hh
    rwa [Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at H
  have hNhigh : (m : ℝ)*(N : ℝ) ≤ 2*(Q : ℝ) := by linarith only [hQR',hstartR,hhR,hQR]
  have hlow : (N : ℝ)/(2*(Q : ℝ)) ≤ ∑ i ∈ range N, 1/((u : ℝ)+(m : ℝ)*(i : ℝ)) := by
    calc
      _ = ∑ _i ∈ range N, 1/(2*(Q : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hr : (u : ℝ)+(m : ℝ)*(i : ℝ) < 2*(Q : ℝ) := by exact_mod_cast hlast i (mem_range.mp hi)
        have hp : 0 < (u : ℝ)+(m : ℝ)*(i : ℝ) := by positivity
        exact one_div_le_one_div_of_le hp hr.le
  have hupp : (∑ i ∈ range N, 1/((u : ℝ)+(m : ℝ)*(i : ℝ))) ≤ (N : ℝ)/(Q : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range N, 1/(Q : ℝ) := by
        apply sum_le_sum
        intro i hi
        apply one_div_le_one_div_of_le hQR
        have hiR : (0:ℝ) ≤ i := by positivity
        nlinarith only [hstartR, mul_nonneg hmR.le hiR]
      _ = _ := by simp [div_eq_mul_inv]
  constructor
  · apply le_trans _ hlow
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hNlow]
  · apply hupp.trans
    apply (div_le_div_iff₀ hQR hmR).2
    linarith only [hNhigh]

/-- Explicit dyadic band mass bounds, including finite discrepancy error.
The main term need only be comparable to band width for the density test. -/
theorem harmonicBandMassBounds (θ a b c : ℝ) (Q m τ T M N u : ℕ) (s : ℤ)
    (hm : 0 < m) (hQ : 2*m ≤ Q)
    (hstart : Q ≤ u) (hfirst : u < Q+m)
    (hcover : 2*Q ≤ u+m*N)
    (hlast : ∀ i < N, u+m*i < 2*Q)
    (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1/((T : ℝ)+1) < c/(M : ℝ)^τ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)/(4*(m : ℝ)^2)-(6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) ≤
       harmonicBandMass θ a b m N u s ∧
    harmonicBandMass θ a b m N u s ≤
       2*(b-a)/(m : ℝ)^2+(6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) := by
  let w := fun i : ℕ => 1/((u : ℝ)+(m : ℝ)*(i : ℝ))
  have hu : 0 < u := by omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hw : ∀ i, 0 ≤ w i := by intro i; dsimp [w]; positivity
  have hwm : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have H := weightedProfileProgression θ a b c m 1 τ T M N u s hm hs0 hsm hc (by omega) hT hM lower (by simpa using scale) ha hab hb w hw hwm
  simp only [Nat.cast_one,mul_one] at H
  change |harmonicBandMass θ a b m N u s - ((b-a)/(m : ℝ))*(∑ i ∈ range N,w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 at H
  have hE : (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) := by
    calc
      _ ≤ (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*(1/(Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [w,Nat.cast_zero,mul_zero,add_zero]
        have hs : (Q : ℝ) ≤ (u : ℝ) := by exact_mod_cast hstart
        exact one_div_le_one_div_of_le hQr hs
      _ = _ := by ring
  have H' := abs_le.mp (H.trans hE)
  have hmass := harmonicProgressionBounds Q m N u hm hQ hstart hfirst hcover hlast
  have hcoef : 0 ≤ (b-a)/(m : ℝ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left hmass.1 hcoef
  have hhi := mul_le_mul_of_nonneg_left hmass.2 hcoef
  have he1 : (b-a)/(m : ℝ)*(1/(4*(m : ℝ))) = (b-a)/(4*(m : ℝ)^2) := by field_simp
  have he2 : (b-a)/(m : ℝ)*(2/(m : ℝ)) = 2*(b-a)/(m : ℝ)^2 := by field_simp
  rw [he1] at hlo
  rw [he2] at hhi
  change (b-a)/(4*(m : ℝ)^2) ≤ (b-a)/(m : ℝ)*(∑ i ∈ range N,w i) at hlo
  change (b-a)/(m : ℝ)*(∑ i ∈ range N,w i) ≤ 2*(b-a)/(m : ℝ)^2 at hhi
  constructor <;> linarith only [H'.1,H'.2,hlo,hhi]

#print axioms harmonicProgressionBounds
#print axioms harmonicBandMassBounds
end ShrinkingBands

open Finset
namespace ShrinkingBands

/-- Explicit integer choices of scales for the width-to-mass estimate:
T = 2^(2τk) and M = 2^k where j≥4τk. No fractional powers needed. -/
theorem unitStepScale (c : ℝ) (τ k j : ℕ) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hj : 4*τ*k ≤ j)
    (hcut : 1 ≤ c*(2 : ℝ)^(τ*k)) :
    let Q : ℕ := 2^j
    let T : ℕ := 2^(2*τ*k)
    let M : ℕ := 2^k
    0 < Q ∧ 0 < T ∧ 0 < M ∧
    1/((T : ℝ)+1) < c/(M : ℝ)^τ ∧
    (T : ℝ)/(Q : ℝ) ≤ 1/(M : ℝ) := by
  dsimp
  push_cast
  refine ⟨by positivity,by positivity,by positivity,?_,?_⟩
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul,show 2*τ*k=(τ*k)*2 by ring,pow_mul]
    have he : ((2 : ℝ)^k)^τ = (2 : ℝ)^(τ*k) := by rw [← pow_mul,Nat.mul_comm k τ]
    rw [he]
    have hpos : 0 < (2 : ℝ)^(τ*k) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcut hpos.le
    nlinarith only [hmul,hc]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul,← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    have htk : 2*τ*k+k ≤ 4*τ*k := by
      nlinarith [Nat.mul_le_mul_right k hτ]
    exact htk.trans hj

/-- The geometric error in the harmonic band estimate is explicit at
the unit step, once the ordinary progression length is bounded. -/
theorem unitStepMassError (c : ℝ) (τ k j N : ℕ) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hj : 4*τ*k ≤ j)
    (hcut : 1 ≤ c*(2 : ℝ)^(τ*k))
    (hN : N ≤ 2*2^j) :
    (6*(N : ℝ)/(2 : ℝ)^k+(2 : ℝ)^(2*τ*k))/(2 : ℝ)^j ≤ 13/(2 : ℝ)^k := by
  have H := unitStepScale c τ k j hc hτ hj hcut
  have hT := H.2.2.2.2
  push_cast at hT
  have hNr : (N : ℝ) ≤ 2*(2 : ℝ)^j := by exact_mod_cast hN
  have hQ : 0 < (2 : ℝ)^j := by positivity
  have hM : 0 < (2 : ℝ)^k := by positivity
  have h1 : (6*(N : ℝ)/(2 : ℝ)^k)/(2 : ℝ)^j ≤ 12/(2 : ℝ)^k := by
    apply (div_le_div_iff₀ hQ hM).2
    field_simp
    linarith only [hNr]
  rw [add_div]
  calc
    _ ≤ 12/(2 : ℝ)^k+1/(2 : ℝ)^k := add_le_add h1 hT
    _ = _ := by ring

#print axioms unitStepScale
#print axioms unitStepMassError
end ShrinkingBands

open Finset
namespace ShrinkingBands

/-- A complete arithmetic progression in a sufficiently large dyadic
block, with exact enumeration and bounds used in the width test. -/
theorem completeDyadicProgression (Q m r : ℕ) (hm : 0 < m)
    (hr : r < m) (hQ : 2*m ≤ Q) :
    ∃ u N : ℕ,
      Q ≤ u ∧ u < Q+m ∧ u%m=r ∧
      2*Q ≤ u+m*N ∧ (∀ i < N, u+m*i < 2*Q) ∧ N ≤ 2*Q ∧
      (∀ q : ℕ, (Q ≤ q ∧ q < 2*Q ∧ q%m=r) ↔
        ∃ i < N, q=u+m*i) := by
  let v := Q%m
  let z := Q/m
  have hv : v < m := Nat.mod_lt Q hm
  have hQz : m*z+v=Q := Nat.div_add_mod Q m
  let u := if v≤r then m*z+r else m*(z+1)+r
  have hu : Q ≤ u ∧ u<Q+m ∧ u%m=r := by
    dsimp [u]
    split
    · rename_i H
      refine ⟨by omega,by omega,?_⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    · rename_i H
      rw [Nat.mul_add, Nat.mul_one]
      refine ⟨by omega,by omega,?_⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hu2 : u<2*Q := by omega
  let L := 2*Q-u-1
  let N := L/m+1
  have hL : u+L+1=2*Q := by dsimp [L]; omega
  have hdiv : m*(L/m)+L%m=L := Nat.div_add_mod L m
  have hmod : L%m<m := Nat.mod_lt L hm
  have hcover : 2*Q≤u+m*N := by
    dsimp [N]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hlast : ∀ i<N, u+m*i<2*Q := by
    intro i hi
    have hi' : i≤L/m := by dsimp [N] at hi; omega
    have H := Nat.mul_le_mul_left m hi'
    omega
  have hN : N≤2*Q := by
    have H := hlast (N-1) (by dsimp [N]; omega)
    have hM : N-1≤m*(N-1) := by
      have H := Nat.mul_le_mul_right (N-1) (Nat.one_le_iff_ne_zero.mpr hm.ne')
      simpa using H
    omega
  refine ⟨u,N,hu.1,hu.2.1,hu.2.2,hcover,hlast,hN,?_⟩
  intro q
  constructor
  · rintro ⟨hq1,hq2,hqr⟩
    have hqu : q ≡ u [MOD m] := by
      unfold Nat.ModEq
      rw [hqr,hu.2.2]
    have hqU : u≤q := by
      by_contra! hh
      obtain ⟨k,hk⟩ := hqu.dvd'
      have hk0 : 0<k := by
        by_contra! hbad
        have he : k=0 := by omega
        simp [he] at hk
        omega
      have hmul : m≤m*k := by simpa using Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr hk0.ne')
      omega
    obtain ⟨i,hi⟩ := hqu.symm.dvd'
    have hiq : q=u+m*i := by omega
    have hiN : i<N := by
      by_contra! hbad
      have H := Nat.mul_le_mul_left m hbad
      omega
    exact ⟨i,hiN,hiq⟩
  · rintro ⟨i,hi,hq⟩
    refine ⟨by omega, hq ▸ hlast i hi,?_⟩
    rw [hq]
    simp [Nat.add_mod,hu.2.2,Nat.mod_eq_of_lt hr]

#print axioms completeDyadicProgression
end ShrinkingBands

open Finset
namespace ShrinkingBands

noncomputable def dyadicBandMass (θ a b : ℝ) (Q m r : ℕ) (s : ℤ) : ℝ := by
  classical
  exact ∑ q ∈ (Ico Q (2*Q)).filter (fun q=>q%m=r), (1/(q : ℝ))*(if
      ⌊(q : ℝ)*θ⌋%(m : ℤ)=s ∧
      a ≤ Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<b then (1:ℝ) else 0)

theorem blockMassTransfer (θ a b : ℝ) (Q m r u N : ℕ) (s : ℤ) (hm : 0 < m)
    (hexact : ∀ q : ℕ, (Q≤q ∧ q<2*Q ∧ q%m=r) ↔ ∃ i<N, q=u+m*i) :
    harmonicBandMass θ a b m N u s = dyadicBandMass θ a b Q m r s := by
  classical
  unfold harmonicBandMass dyadicBandMass
  refine sum_bij (fun i _=>u+m*i) ?_ ?_ ?_ ?_
  · intro i hi
    have H := (hexact (u+m*i)).mpr ⟨i,mem_range.mp hi,rfl⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨H.1,H.2.1⟩,H.2.2⟩
  · intro i hi j hj he
    have he' : m*i=m*j := Nat.add_left_cancel he
    exact Nat.eq_of_mul_eq_mul_left hm he'
  · intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨i,hi,he⟩ := (hexact q).mp ⟨(mem_Ico.mp h1).1,(mem_Ico.mp h1).2,h2⟩
    exact ⟨i,mem_range.mpr hi,he.symm⟩
  · intro i hi
    push_cast
    rfl

/-- A genuine per-dyadic-block width bound for the original selected moduli,
with explicit scale-dependent geometric error. -/
theorem dyadicBandWidthBound (θ a b c : ℝ) (m r τ k j : ℕ) (s : ℤ)
    (hm : 0 < m) (hr : r<m) (hQ : 2*m ≤ 2^j)
    (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hτ : 1 ≤ τ) (hj : 4*τ*k ≤ j)
    (hcut : 1 ≤ c*(2 : ℝ)^(τ*k))
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)/(4*(m : ℝ)^2)-13/(2 : ℝ)^k ≤ dyadicBandMass θ a b (2^j) m r s ∧
    dyadicBandMass θ a b (2^j) m r s ≤
      2*(b-a)/(m : ℝ)^2+13/(2 : ℝ)^k := by
  obtain ⟨u,N,hstart,hfirst,hmod,hcover,hlast,hN,hexact⟩ := completeDyadicProgression (2^j) m r hm hr hQ
  have hScale := unitStepScale c τ k j hc hτ hj hcut
  dsimp at hScale
  have H := harmonicBandMassBounds θ a b c (2^j) m τ (2^(2*τ*k)) (2^k) N u s
    hm hQ hstart hfirst hcover hlast hs0 hsm hc hScale.2.1 hScale.2.2.1 lower hScale.2.2.2.1 ha hab hb
  rw [blockMassTransfer θ a b (2^j) m r u N s hm hexact] at H
  push_cast at H
  have hE := unitStepMassError c τ k j N hc hτ hj hcut hN
  constructor <;> linarith only [H.1,H.2,hE]

#print axioms blockMassTransfer
#print axioms dyadicBandWidthBound
end ShrinkingBands
open Finset
namespace ShrinkingBands

theorem groupedGeoIdentity (K n : ℕ) (hK : 0 < K) (α : ℝ) :
    ∑ j ∈ range (K*n), α^(j/K) = (K : ℝ)*(∑ i ∈ range n, α^i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ range K, α^n := by
        apply sum_congr rfl
        intro i hi
        have he : (K*n+i)/K=n := by
          rw [Nat.add_comm,Nat.add_mul_div_left _ _ hK,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
        rw [he]
      _ = _ := by simp

theorem summableGroupedHalf (K : ℕ) (hK : 0 < K) :
    Summable fun j : ℕ => (1/2 : ℝ)^(j/K) := by
  apply summable_of_sum_range_le (c := 2*(K : ℝ)) (fun _ => by positivity)
  intro n
  have hn : n≤K*n := by
    simpa using Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr hK.ne')
  calc
    _ ≤ ∑ j ∈ range (K*n), (1/2 : ℝ)^(j/K) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => by positivity)
    _ = (K : ℝ)*(∑ i ∈ range n, (1/2 : ℝ)^i) := groupedGeoIdentity K n hK _
    _ ≤ (K : ℝ)*(1/(1-(1/2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (geoUpper _ (by norm_num) (by norm_num) n) (by positivity)
    _ = _ := by ring

theorem dyadicBandMassNonneg (θ a b : ℝ) (Q m r : ℕ) (s : ℤ) :
    0 ≤ dyadicBandMass θ a b Q m r s := by
  unfold dyadicBandMass
  apply sum_nonneg
  intro q hq
  positivity

/-- The width/reciprocal-mass summability equivalence for the actual dyadic
blocks, under finite type. This is the divergent-mass input to the variance
method, not yet the variance bound or ordinary density theorem. -/
theorem dyadicWidthMassSummableIff (θ c : ℝ) (τ m r : ℕ) (s : ℤ)
    (a b : ℕ → ℝ) (hm : 0 < m) (hr : r<m)
    (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hτ : 1 ≤ τ)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (hi : ∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) :
    Summable (fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) ↔
    Summable (fun j => b j-a j) := by
  let K := 4*τ
  have hK : 0<K := by dsimp [K]; omega
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ)<2)
  let J := max (2*m) (K*L)
  have H : ∀ n : ℕ, let j := J+n
    let w := b j-a j
    let d := dyadicBandMass θ (a j) (b j) (2^j) m r s
    let E := 13*(1/2 : ℝ)^(n/K)
    w/(4*(m : ℝ)^2) - E ≤ d ∧ d ≤ 2*w/(m : ℝ)^2+E := by
    intro n
    dsimp
    let j := J+n
    let k := j/K
    have hj₁ : 2*m≤j := (le_max_left _ _).trans (Nat.le_add_right _ _)
    have hj₂ : K*L≤j := (le_max_right _ _).trans (Nat.le_add_right _ _)
    have hkL : L≤k := (Nat.le_div_iff_mul_le hK).mpr (by simpa [Nat.mul_comm] using hj₂)
    have hjk : 4*τ*k≤j := by
      change K*(j/K)≤j
      simpa [Nat.mul_comm] using Nat.div_mul_le_self j K
    have hQ : 2*m≤2^j := hj₁.trans j.lt_two_pow_self.le
    have hcut : 1≤c*(2 : ℝ)^(τ*k) := by
      have h₁ : 1<c*(2 : ℝ)^L := by
        have H := (div_lt_iff₀ hc).mp hL
        simpa [mul_comm] using H
      have hτk : L≤τ*k := hkL.trans (by simpa using Nat.mul_le_mul_right k hτ)
      exact h₁.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hτk) hc.le)
    have hB := dyadicBandWidthBound θ (a j) (b j) c m r τ k j s hm hr hQ hs0 hsm hc hτ hjk hcut lower (hi j).1 (hi j).2.1 (hi j).2.2
    have hk : n/K≤k := Nat.div_le_div_right (by dsimp [k,j]; omega)
    have hE : 13/(2 : ℝ)^k≤13*(1/2 : ℝ)^(n/K) := by
      rw [div_eq_mul_one_div,← one_div_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)
    change (b j-a j)/(4*(m : ℝ)^2)-13*(1/2 : ℝ)^(n/K) ≤ dyadicBandMass θ (a j) (b j) (2^j) m r s ∧
      dyadicBandMass θ (a j) (b j) (2^j) m r s ≤ 2*(b j-a j)/(m : ℝ)^2+13*(1/2 : ℝ)^(n/K)
    constructor <;> linarith only [hB.1,hB.2,hE]
  let w := fun n : ℕ => b (J+n)-a (J+n)
  let d := fun n : ℕ => dyadicBandMass θ (a (J+n)) (b (J+n)) (2^(J+n)) m r s
  let E := fun n : ℕ => 13*(1/2 : ℝ)^(n/K)
  have hE : Summable E := (summableGroupedHalf K hK).mul_left 13
  have hW : ∀ n, 0 ≤ w n := fun n => sub_nonneg.mpr (hi _).2.1
  have hD : ∀ n, 0 ≤ d n := fun n => dyadicBandMassNonneg _ _ _ _ _ _ _
  have hLocal : ∀ n, w n/(4*(m : ℝ)^2)-E n ≤ d n ∧
    d n≤2*w n/(m : ℝ)^2+E n := H
  have hds : Summable (fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) ↔ Summable d := by
    simpa [d,Nat.add_comm] using (summable_nat_add_iff (f := fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) J).symm
  have hws : Summable (fun j => b j-a j) ↔ Summable w := by
    simpa [w,Nat.add_comm] using (summable_nat_add_iff (f := fun j => b j-a j) J).symm
  rw [hds,hws]
  constructor
  · intro hd
    have hx : Summable (fun n => (4*(m : ℝ)^2)*(d n+E n)) := (hd.add hE).mul_left _
    apply hx.of_nonneg_of_le hW
    intro n
    have h := (hLocal n).1
    have he : w n/(4*(m : ℝ)^2) ≤ d n+E n := by linarith
    rw [div_le_iff₀ (by positivity)] at he
    simpa [mul_comm] using he
  · intro hw
    have hx : Summable (fun n => 2*w n/(m : ℝ)^2+E n) :=
      ((hw.mul_left 2).div_const _).add hE
    exact hx.of_nonneg_of_le hD (fun n => (hLocal n).2)

#print axioms groupedGeoIdentity
#print axioms summableGroupedHalf
#print axioms dyadicWidthMassSummableIff
end ShrinkingBands
open Finset
namespace ShrinkingBands

noncomputable def selectedReciprocal (θ : ℝ) (a b : ℕ→ℝ)
    (m r : ℕ) (s : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if q%m=r ∧ ⌊(q : ℝ)*θ⌋%(m : ℤ)=s ∧
    a q.log2≤Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<b q.log2
    then 1/(q : ℝ) else 0

theorem selectedReciprocalNonneg (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) (q : ℕ) :
    0 ≤ selectedReciprocal θ a b m r s q := by unfold selectedReciprocal; positivity

theorem selectedReciprocalZero (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) :
    selectedReciprocal θ a b m r s 0 = 0 := by simp [selectedReciprocal]

theorem actualBlockMass (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) (j : ℕ) :
    dyadicBandMass θ (a j) (b j) (2^j) m r s =
      ∑ q ∈ Ico (2^j) (2^(j+1)), selectedReciprocal θ a b m r s q := by
  classical
  unfold dyadicBandMass
  rw [Finset.sum_filter, pow_succ, mul_comm (2^j) 2]
  apply sum_congr rfl
  intro q hq
  have h0 : 0<q := (by positivity : 0<2^j).trans_le (mem_Ico.mp hq).1
  have hlog : q.log2=j := (Nat.log2_eq_iff h0.ne').mpr ⟨(mem_Ico.mp hq).1,by simpa [pow_succ,mul_comm] using (mem_Ico.mp hq).2⟩
  unfold selectedReciprocal
  rw [hlog]
  by_cases h : q%m=r <;> simp [h]

theorem actualPrefixMass (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) (n : ℕ) :
    ∑ j ∈ range n, dyadicBandMass θ (a j) (b j) (2^j) m r s =
      ∑ q ∈ range (2^n), selectedReciprocal θ a b m r s q := by
  induction n with
  | zero => simp [selectedReciprocalZero]
  | succ n ih =>
    rw [sum_range_succ,ih,actualBlockMass]
    rw [sum_Ico_eq_sub _ (pow_le_pow_right' (by decide : (1:ℕ)≤2) (Nat.le_succ n))]
    ring

/-- Grouping the actual reciprocal series by dyadic blocks preserves
summability, with the modulus 0 carrying zero weight. -/
theorem actualReciprocalBlocksIff (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) :
    Summable (selectedReciprocal θ a b m r s) ↔
    Summable (fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) := by
  constructor
  · intro h
    apply summable_of_sum_range_le (fun _ => dyadicBandMassNonneg _ _ _ _ _ _ _)
    intro n
    rw [actualPrefixMass]
    exact h.sum_le_tsum _ (fun q _ => selectedReciprocalNonneg θ a b m r s q)
  · intro h
    apply summable_of_sum_range_le (selectedReciprocalNonneg θ a b m r s)
    intro n
    calc
      _ ≤ ∑ q ∈ range (2^n), selectedReciprocal θ a b m r s q :=
        sum_le_sum_of_subset_of_nonneg (range_mono n.lt_two_pow_self.le)
          (fun q _ _=>selectedReciprocalNonneg θ a b m r s q)
      _ = _ := (actualPrefixMass θ a b m r s n).symm
      _ ≤ _ := h.sum_le_tsum _ (fun j _=>dyadicBandMassNonneg _ _ _ _ _ _ _)

/-- Width criterion for absolute reciprocal summability, with arbitrary
half-open windows and a fixed congruence profile, directly on the moduli.
No unproved covariance assertion is used. -/
theorem finiteTypeReciprocalCriterion (θ c : ℝ) (τ m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (hm : 0 < m) (hr : r<m) (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hτ : 1 ≤ τ)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d → c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (hi : ∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) :
    Summable (selectedReciprocal θ a b m r s) ↔ Summable (fun j => b j-a j) :=
  (actualReciprocalBlocksIff θ a b m r s).trans
    (dyadicWidthMassSummableIff θ c τ m r s a b hm hr hs0 hsm hc hτ lower hi)

#print axioms actualPrefixMass
#print axioms actualReciprocalBlocksIff
#print axioms finiteTypeReciprocalCriterion
end ShrinkingBands
open Finset Filter Topology
namespace ShrinkingBands

noncomputable def countPred (P : ℕ→Prop) (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter P).card

noncomputable def countFraction (P : ℕ→Prop) (N : ℕ) : ℝ := (countPred P N : ℝ)/(N : ℝ)

theorem predicateDiscrepancy (P Q : ℕ→Prop) (N M : ℕ)
    (h : ∀ n≥M, P n ↔ Q n) :
    |(countPred P N : ℝ)-(countPred Q N : ℝ)|≤(M : ℝ) := by
  classical
  unfold countPred
  have hpq : (range N).filter P ⊆ ((range N).filter Q) ∪ range M := by
    intro n hn
    rcases lt_or_ge n M with ht|ht
    · exact mem_union_right _ (mem_range.mpr ht)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1,(h n ht).mp (mem_filter.mp hn).2⟩)
  have hqp : (range N).filter Q ⊆ ((range N).filter P) ∪ range M := by
    intro n hn
    rcases lt_or_ge n M with ht|ht
    · exact mem_union_right _ (mem_range.mpr ht)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1,(h n ht).mpr (mem_filter.mp hn).2⟩)
  have H₁ := (card_le_card hpq).trans (card_union_le _ _)
  have H₂ := (card_le_card hqp).trans (card_union_le _ _)
  rw [card_range] at H₁ H₂
  have H₁r : (((range N).filter P).card : ℝ) ≤ (((range N).filter Q).card : ℝ)+(M : ℝ) := by exact_mod_cast H₁
  have H₂r : (((range N).filter Q).card : ℝ) ≤ (((range N).filter P).card : ℝ)+(M : ℝ) := by exact_mod_cast H₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem periodicCountError (P : ℕ→Prop) (N M : ℕ) (hM : 0<M) :
    |(countPred (fun n=>P (n%M)) N : ℝ) -
         (N : ℝ)*((countPred P M : ℝ)/(M : ℝ))|≤(M : ℝ) := by
  classical
  let S := (range M).filter P
  have hsum : (countPred (fun n=>P (n%M)) N : ℝ) =
      ∑ a ∈ S, (modCount N M a : ℝ) := by
    simp_rw [← sumHit]
    rw [sum_comm]
    unfold countPred
    rw [← Finset.sum_boole]
    apply sum_congr rfl
    intro n hn
    have hmod : n%M<M := Nat.mod_lt n hM
    have heq : ∑ a ∈ S, hit M a n = ∑ a ∈ S, if a=n%M then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro a ha
      have haM := mem_range.mp (mem_filter.mp ha).1
      simp only [hit,Nat.ModEq,Nat.mod_eq_of_lt haM,eq_comm]
    rw [heq,Finset.sum_ite_eq']
    simp [S,hmod]
  have he : (N : ℝ)*((countPred P M : ℝ)/(M : ℝ)) =
      ∑ _a ∈ S, (N : ℝ)/(M : ℝ) := by
    simp [countPred,S,div_eq_mul_inv]
    ring
  rw [hsum,he,←sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ S, |(modCount N M a : ℝ)-(N : ℝ)/(M : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, (1:ℝ) := sum_le_sum (fun a _=>singleCountError N M a hM)
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by
      have hS : S.card≤M := by simpa [S] using (card_filter_le (s:=range M) (p:=P))
      exact_mod_cast hS

def deletedBy (R : ℕ→Prop) (a T : ℕ→ℕ) (n : ℕ) : Prop :=
    ∃ q, R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]

def prefixDeletedBy (R : ℕ→Prop) (a T : ℕ→ℕ) (J n : ℕ) : Prop :=
    ∃ q≤J, R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]

def periodicPrefix (R : ℕ→Prop) (a : ℕ→ℕ) (J n : ℕ) : Prop :=
    ∃ q≤J, R q ∧ 0<q ∧ n≡a q [MOD q]

noncomputable def prefixDensityValue (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ) : ℝ :=
  (countPred (periodicPrefix R a J) J.factorial : ℝ)/(J.factorial : ℝ)

theorem finitePrefixDensity (R : ℕ→Prop) (a T : ℕ→ℕ) (J : ℕ) :
   Tendsto (countFraction (prefixDeletedBy R a T J)) atTop
     (𝓝 (prefixDensityValue R a J)) := by
  classical
  let M := ∑ q ∈ range (J+1),T q
  let L := J.factorial
  have hL : 0<L := Nat.factorial_pos J
  have hT : ∀ q≤J,T q≤M := by
    intro q hq
    exact single_le_sum (s:=range (J+1)) (fun i _=>Nat.zero_le (T i)) (mem_range.mpr (by omega))
  have hP : ∀ n≥M, prefixDeletedBy R a T J n ↔ periodicPrefix R a J (n%L) := by
    intro n hn
    constructor
    · rintro ⟨q,hq,hR,hq0,ht,hmod⟩
      have hdiv := Nat.dvd_factorial hq0 hq
      refine ⟨q,hq,hR,hq0,?_⟩
      unfold Nat.ModEq at hmod ⊢
      rw [Nat.mod_mod_of_dvd _ hdiv]
      exact hmod
    · rintro ⟨q,hq,hR,hq0,hmod⟩
      have hdiv := Nat.dvd_factorial hq0 hq
      refine ⟨q,hq,hR,hq0,(hT q hq).trans hn,?_⟩
      unfold Nat.ModEq at hmod ⊢
      rwa [Nat.mod_mod_of_dvd _ hdiv] at hmod
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (((M+L : ℕ) : ℝ)/ε))
  refine ⟨N₀,?_⟩
  intro N hN
  have hNr : (N₀ : ℝ)≤N := by exact_mod_cast hN
  have hpos : (0:ℝ)<N := by linarith [le_max_left (1:ℝ) (((M+L : ℕ) : ℝ)/ε)]
  have hB1 := predicateDiscrepancy (prefixDeletedBy R a T J) (fun n=>periodicPrefix R a J (n%L)) N M hP
  have hB2 := periodicCountError (periodicPrefix R a J) N L hL
  have hB : |(countPred (prefixDeletedBy R a T J) N : ℝ)-(N : ℝ)*prefixDensityValue R a J|≤(M:ℝ)+(L:ℝ) := by
    have hE : (countPred (prefixDeletedBy R a T J) N : ℝ)-(N : ℝ)*prefixDensityValue R a J =
       ((countPred (prefixDeletedBy R a T J) N : ℝ)-countPred (fun n=>periodicPrefix R a J (n%L)) N)+
       ((countPred (fun n=>periodicPrefix R a J (n%L)) N : ℝ)-(N : ℝ)*((countPred (periodicPrefix R a J) L : ℝ)/(L : ℝ))) := by
      dsimp [prefixDensityValue,L]
      ring
    rw [hE]
    exact (abs_add_le _ _).trans (add_le_add hB1 hB2)
  rw [Real.dist_eq,countFraction]
  have e : (countPred (prefixDeletedBy R a T J) N : ℝ)/(N : ℝ)-prefixDensityValue R a J =
      ((countPred (prefixDeletedBy R a T J) N : ℝ)-(N : ℝ)*prefixDensityValue R a J)/(N : ℝ) := by
    field_simp
  rw [e,abs_div,abs_of_pos hpos]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hB hpos.le)
  apply (div_lt_iff₀ hpos).2
  have H := (lt_of_le_of_lt (le_max_right (1:ℝ) (((M+L : ℕ) : ℝ)/ε)) hN₀).trans_le hNr
  push_cast at H
  exact (div_lt_iff₀ hε).mp H |>.trans_le (by ring_nf; exact le_rfl)

#print axioms predicateDiscrepancy
#print axioms periodicCountError
#print axioms finitePrefixDensity
end ShrinkingBands
open Finset Filter Topology
namespace ShrinkingBands

noncomputable def reciprocalRule (R : ℕ→Prop) (q : ℕ) : ℝ := by
  classical
  exact if R q then 1/(q : ℝ) else 0

theorem reciprocalRuleNonneg (R : ℕ→Prop) (q : ℕ) : 0≤reciprocalRule R q := by
  unfold reciprocalRule
  positivity

theorem activatedSingleCost (R : ℕ→Prop) (a T : ℕ→ℕ) (q N : ℕ)
    (hT : q≤T q) :
    (countPred (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) N : ℝ) ≤
      (N : ℝ)*reciprocalRule R q := by
  classical
  by_cases hc : R q ∧ 0<q
  · have hq := hc.2
    let S := (range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q])
    have hcard : S.card ≤ (Icc 1 (N/q)).card := by
      apply card_le_card_of_injOn (fun n : ℕ=>n/q)
      · intro n hn
        have H : n∈(range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) := hn
        obtain ⟨hN,_,_,ht,hm⟩ := mem_filter.mp H
        exact mem_Icc.mpr ⟨Nat.div_pos (hT.trans ht) hq,Nat.div_le_div_right (mem_range.mp hN).le⟩
      · intro x hx y hy hxy
        have hx' : x∈(range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) := hx
        have hy' : y∈(range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) := hy
        have hxM := (mem_filter.mp hx').2.2.2.2
        have hyM := (mem_filter.mp hy').2.2.2.2
        unfold Nat.ModEq at hxM hyM
        have h₁ := Nat.div_add_mod x q
        have h₂ := Nat.div_add_mod y q
        change x/q=y/q at hxy
        rw [hxy,hxM] at h₁
        rw [hyM] at h₂
        omega
    have hS : S.card*q≤N := by
      have hh : S.card≤N/q := by simpa using hcard
      exact (Nat.mul_le_mul_right q hh).trans (Nat.div_mul_le_self N q)
    have hSR : (S.card : ℝ)*(q : ℝ)≤(N : ℝ) := by exact_mod_cast hS
    unfold reciprocalRule
    rw [if_pos hc.1,mul_one_div]
    have hEq : countPred (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) N = S.card := by
      unfold countPred
      congr 1
      ext n
      simp [S]
    rw [hEq]
    exact (le_div_iff₀ (by exact_mod_cast hq)).mpr hSR
  · have hzero : countPred (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) N=0 := by
      have he : ∀ n, ¬(R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) := by
        intro n hn
        exact hc ⟨hn.1,hn.2.1⟩
      simp [countPred,he]
    rw [hzero,Nat.cast_zero]
    exact mul_nonneg (by positivity) (reciprocalRuleNonneg R q)

/-- With activation no earlier than the modulus, the tail costs at most its
reciprocal mass, uniformly in the headcount, without any extra counting error. -/
theorem activatedTailCost (R : ℕ→Prop) (a T : ℕ→ℕ) (J N : ℕ)
    (hT : ∀ q,q≤T q) :
    (countPred (deletedBy R a T) N : ℝ) ≤
      (countPred (prefixDeletedBy R a T J) N : ℝ)+
      (N : ℝ)*(∑ q∈Ico (J+1) N,reciprocalRule R q) := by
  classical
  let F := (range N).filter (deletedBy R a T)
  let P := (range N).filter (prefixDeletedBy R a T J)
  let S := Ico (J+1) N
  let U := S.biUnion (fun q=>(range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]))
  have hsub : F⊆P∪U := by
    intro n hn
    obtain ⟨hnN,q,hR,hq,ht,hmod⟩ := mem_filter.mp (show n∈(range N).filter (deletedBy R a T) from hn)
    by_cases hj : q≤J
    · exact mem_union_left U (mem_filter.mpr ⟨hnN,q,hj,hR,hq,ht,hmod⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨q,mem_Ico.mpr ⟨by omega,lt_of_le_of_lt ((hT q).trans ht) (mem_range.mp hnN)⟩,
        mem_filter.mpr ⟨hnN,hR,hq,ht,hmod⟩⟩
  have hcard : F.card≤P.card+U.card := (card_le_card hsub).trans (card_union_le _ _)
  have hcardR : (F.card : ℝ)≤(P.card : ℝ)+(U.card : ℝ) := by exact_mod_cast hcard
  have hU : (U.card : ℝ)≤(N : ℝ)*(∑ q∈S,reciprocalRule R q) := by
    calc
      _ ≤ ∑ q∈S,(countPred (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q]) N : ℝ) := by
        calc
          _ ≤ ∑ q∈S,(((range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q])).card : ℝ) := by
            rw [←Nat.cast_sum]
            exact_mod_cast (card_biUnion_le (s:=S) (t:=fun q=>(range N).filter (fun n=>R q ∧ 0<q ∧ T q≤n ∧ n≡a q [MOD q])))
          _ = _ := by
            apply sum_congr rfl
            intro q hq
            unfold countPred
            congr 2
            ext n
            simp
      _ ≤ ∑ q∈S,(N : ℝ)*reciprocalRule R q :=
        sum_le_sum (fun q _=>activatedSingleCost R a T q N (hT q))
      _ = _ := by rw [mul_sum]
  exact hcardR.trans (add_le_add le_rfl hU)

theorem reciprocalTailSmall (R : ℕ→Prop) (hS : Summable (reciprocalRule R))
    (ε : ℝ) (he : 0<ε) :
    ∃ J : ℕ, ∀ N : ℕ, ∑ q∈Ico (J+1) N,reciprocalRule R q ≤ ε := by
  have H := Metric.tendsto_atTop.mp (tendsto_sum_nat_add (reciprocalRule R)) ε he
  obtain ⟨J,hJ⟩ := H
  refine ⟨J,?_⟩
  intro N
  rw [sum_Ico_eq_sum_range]
  have hsum : Summable (fun k => reciprocalRule R (k+(J+1))) := (summable_nat_add_iff (J+1)).mpr hS
  have hBound := hsum.sum_le_tsum (range (N-(J+1))) (fun i _=>reciprocalRuleNonneg R _)
  have hsmall := hJ (J+1) (by omega)
  rw [Real.dist_eq,sub_zero] at hsmall
  simp_rw [Nat.add_comm (J+1)]
  exact hBound.trans (le_trans (le_abs_self _) hsmall.le)

theorem prefixDeletedFractionLE (R : ℕ→Prop) (a T : ℕ→ℕ) (J N : ℕ) :
    countFraction (prefixDeletedBy R a T J) N ≤ countFraction (deletedBy R a T) N := by
  classical
  unfold countFraction countPred
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card (show (range N).filter (prefixDeletedBy R a T J) ⊆
    (range N).filter (deletedBy R a T) from by
      intro n hn
      obtain ⟨hnN,q,hj,hR,hq,ht,hmod⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnN,q,hR,hq,ht,hmod⟩))

theorem summableActivatedDensity (R : ℕ→Prop) (a T : ℕ→ℕ)
    (hT : ∀ q,q≤T q) (hS : Summable (reciprocalRule R)) :
    ∃ β : ℝ, Tendsto (countFraction (deletedBy R a T)) atTop (𝓝 β) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨J,hJ⟩ := reciprocalTailSmall R hS (ε/4) (by positivity)
  obtain ⟨N₀,hN₀⟩ := Metric.tendsto_atTop.mp (finitePrefixDensity R a T J) (ε/4) (by positivity)
  refine ⟨max N₀ 1,?_⟩
  intro X hX Y hY
  have htail : ∀ N≥max N₀ 1, countFraction (deletedBy R a T) N ≤
      countFraction (prefixDeletedBy R a T J) N+ε/4 := by
    intro N hn
    have hpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
    unfold countFraction
    apply (div_le_iff₀ hpos).mpr
    rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    have H := activatedTailCost R a T J N hT
    exact H.trans (add_le_add le_rfl (by
      rw [mul_comm (ε/4)]
      exact mul_le_mul_of_nonneg_left (hJ N) hpos.le))
  have hx := hN₀ X (le_of_max_le_left hX)
  have hy := hN₀ Y (le_of_max_le_left hY)
  rw [Real.dist_eq,abs_lt] at hx hy
  rw [Real.dist_eq,abs_lt]
  have hX₁ := prefixDeletedFractionLE R a T J X
  have hY₁ := prefixDeletedFractionLE R a T J Y
  exact ⟨by linarith only [hx.1,hy.2,hX₁,htail Y hY,he],by linarith only [hx.2,hy.1,htail X hX,hY₁,he]⟩

#print axioms activatedTailCost
#print axioms reciprocalTailSmall
#print axioms summableActivatedDensity
end ShrinkingBands
open Finset Filter Topology
namespace ShrinkingBands

theorem prefixDensityConvergence (R : ℕ→Prop) (a T : ℕ→ℕ) (hT : ∀ q,q≤T q)
    (hS : Summable (reciprocalRule R)) (β : ℝ)
    (hDensity : Tendsto (countFraction (deletedBy R a T)) atTop (𝓝 β)) :
    Tendsto (prefixDensityValue R a) atTop (𝓝 β) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨J₀,hJ₀⟩ := reciprocalTailSmall R hS (ε/3) (by positivity)
  refine ⟨J₀,?_⟩
  intro J hJ
  obtain ⟨N₀,hN₀⟩ := Metric.tendsto_atTop.mp hDensity (ε/3) (by positivity)
  obtain ⟨N₁,hN₁⟩ := Metric.tendsto_atTop.mp (finitePrefixDensity R a T J) (ε/3) (by positivity)
  let N := max 1 (max N₀ N₁)
  have hN : 0<N := by dsimp [N]; omega
  have hpos : (0:ℝ)<N := by exact_mod_cast hN
  have hMass : ∑ q∈Ico (J+1) N,reciprocalRule R q ≤ ε/3 := by
    apply le_trans _ (hJ₀ N)
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      have hq' := mem_Ico.mp hq
      exact mem_Ico.mpr ⟨by omega,hq'.2⟩
    · intro q _ _
      exact reciprocalRuleNonneg R q
  have hlow := prefixDeletedFractionLE R a T J N
  have hup : countFraction (deletedBy R a T) N ≤
       countFraction (prefixDeletedBy R a T J) N+ε/3 := by
    unfold countFraction
    apply (div_le_iff₀ hpos).mpr
    rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    have H := activatedTailCost R a T J N hT
    exact H.trans (add_le_add le_rfl (by
      rw [mul_comm (ε/3)]
      exact mul_le_mul_of_nonneg_left hMass hpos.le))
  have hx := hN₀ N (by dsimp [N]; omega)
  have hy := hN₁ N (by dsimp [N]; omega)
  rw [Real.dist_eq,abs_lt] at hx hy
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hx.1,hy.2,hup,he],by linarith only [hx.2,hy.1,hlow,he]⟩

def slopeSelected (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) (q : ℕ) : Prop :=
    q%m=r ∧ ⌊(q : ℝ)*θ⌋%(m : ℤ)=s ∧
    a q.log2≤Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<b q.log2

noncomputable def slopeRemainder (θ : ℝ) (q : ℕ) : ℕ := (⌊(q : ℝ)*θ⌋ : ℤ).toNat

theorem slopeRemainderExact (θ : ℝ) (q : ℕ) (hθ : 0≤θ) :
    (slopeRemainder θ q : ℤ)=⌊(q : ℝ)*θ⌋ := by
  unfold slopeRemainder
  rw [Int.toNat_of_nonneg]
  exact Int.floor_nonneg.mpr (by positivity)

theorem slopeReciprocalEq (θ : ℝ) (a b : ℕ→ℝ) (m r : ℕ) (s : ℤ) :
    reciprocalRule (slopeSelected θ a b m r s) = selectedReciprocal θ a b m r s := by
  funext q
  simp only [reciprocalRule,selectedReciprocal,slopeSelected]
  split_ifs with h <;> simp [h]

/-- The complete CONVERGENT-width implication: the actual activated sieve
has ordinary density equal to the limit of its finite periodic prefixes.
The activation may be any finite threshold T(q)≥q. The divergent-width
density conclusion is proved in finiteTypeDivergentBandDensity below. -/
theorem finiteTypeSummableBandDensity (θ c : ℝ) (τ m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hm : 0<m) (hr : r<m)
    (hs0 : 0≤s) (hsm : s < (m : ℤ))
    (hc : 0<c) (hτ : 1≤τ) (_hθ : 0≤θ) (_hθ1 : θ<1)
    (lower : ∀ d : ℕ, ∀ p : ℤ, 0<d → c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (hi : ∀ j, 0≤a j ∧ a j≤b j ∧ b j≤1)
    (hT : ∀ q,q≤T q) (hW : Summable (fun j=>b j-a j)) :
    let R := slopeSelected θ a b m r s
    let rem := slopeRemainder θ
    Summable (reciprocalRule R) ∧ ∃ β : ℝ,
      Tendsto (countFraction (deletedBy R rem T)) atTop (𝓝 β) ∧
      Tendsto (prefixDensityValue R rem) atTop (𝓝 β) := by
  dsimp
  have hS := (finiteTypeReciprocalCriterion θ c τ m r s a b hm hr hs0 hsm hc hτ lower hi).mpr hW
  rw [←slopeReciprocalEq] at hS
  refine ⟨hS,?_⟩
  obtain ⟨β,hDensity⟩ := summableActivatedDensity (slopeSelected θ a b m r s) (slopeRemainder θ) T hT hS
  exact ⟨β,hDensity,prefixDensityConvergence _ _ _ hT hS β hDensity⟩

#print axioms prefixDensityConvergence
#print axioms slopeRemainderExact
#print axioms finiteTypeSummableBandDensity
end ShrinkingBands

namespace ShrinkingBands

/-- The activated late-rule union itself, rather than just the increment
over a finite prefix, has arbitrarily small uniform normalized size. -/
theorem summableTailUnionSmall (R : ℕ→Prop) (a T : ℕ→ℕ) (hT : ∀ q,q≤T q)
    (hS : Summable (reciprocalRule R)) (ε : ℝ) (he : 0<ε) :
    ∃ J : ℕ, ∀ N : ℕ, countFraction (deletedBy (fun q=>R q ∧ J<q) a T) N ≤ ε := by
  classical
  obtain ⟨J,hJ⟩ := reciprocalTailSmall R hS ε he
  refine ⟨J,?_⟩
  intro N
  by_cases hn : N=0
  · simp [hn,countFraction,he.le]
  have hNr : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  let R' := fun q=>R q ∧ J<q
  have hp : countPred (prefixDeletedBy R' a T J) N=0 := by
    have hfalse : ∀ n, ¬prefixDeletedBy R' a T J n := by
      intro n h
      obtain ⟨q,hq,hR,_,_,_⟩ := h
      exact (not_lt_of_ge hq) hR.2
    simp [countPred,hfalse]
  have hcost := activatedTailCost R' a T J N hT
  rw [hp,Nat.cast_zero,zero_add] at hcost
  have heq : ∑ q∈Ico (J+1) N,reciprocalRule R' q =
      ∑ q∈Ico (J+1) N,reciprocalRule R q := by
    apply sum_congr rfl
    intro q hq
    have H : J<q := by have := (mem_Ico.mp hq).1; omega
    by_cases hr : R q <;> simp [reciprocalRule,R',H,hr]
  rw [heq] at hcost
  change (countPred (deletedBy R' a T) N : ℝ)/(N : ℝ)≤ε
  apply (div_le_iff₀ hNr).2
  exact hcost.trans (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hJ N) hNr.le)

#print axioms summableTailUnionSmall
end ShrinkingBands


/-! ## ReturnCounting -/
open Finset
namespace ShrinkingBands

/-- A return within radius r of an integer lies in one of two short
half-open intervals in fractional-part coordinates. -/
theorem nearReturnBands (x r : ℝ) (hr : r ≤ 1)
    (h : ∃ z : ℤ, |x-(z : ℝ)| < r) :
    Int.fract x < r ∨ 1-r ≤ Int.fract x := by
  obtain ⟨z,hz⟩ := h
  have hfa := Int.floor_le x
  have hfb := Int.lt_floor_add_one x
  have hz' := abs_lt.mp hz
  have h1 : ⌊x⌋ ≤ z := by
    by_contra! hbad
    have hbad' : z+1 ≤ ⌊x⌋ := by omega
    have hbadR : (z : ℝ)+1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hbad'
    linarith only [hfa,hz'.2,hr,hbadR]
  have h2 : z ≤ ⌊x⌋+1 := by
    by_contra! hbad
    have hbad' : ⌊x⌋+2 ≤ z := by omega
    have hbadR : (⌊x⌋ : ℝ)+2 ≤ (z : ℝ) := by exact_mod_cast hbad'
    linarith only [hfb,hz'.1,hr,hbadR]
  have he : z=⌊x⌋ ∨ z=⌊x⌋+1 := by omega
  rcases he with he|he
  · left
    rw [Int.fract]
    rw [he] at hz'
    linarith only [hz'.2]
  · right
    rw [Int.fract]
    rw [he] at hz'
    push_cast at hz'
    linarith only [hz'.1]

noncomputable def returnIndices (N : ℕ) (θ r : ℝ) : Finset ℕ := by
  classical
  exact (range N).filter (fun k => ∃ z : ℤ, |(k : ℝ)*θ-(z : ℝ)| < r)

/-- The finite-type discrepancy turns compatible differences into
an explicit count bound, including both ends of the unit interval. -/
theorem returnCountBound (θ r c : ℝ) (τ T M N : ℕ)
    (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c / (d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1/((T : ℝ)+1) < c/(M : ℝ)^τ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((returnIndices N θ r).card : ℝ) ≤ 2*(N : ℝ)*r+12*(N : ℝ)/(M : ℝ)+2*(T : ℝ) := by
  classical
  let A := (range N).filter (fun k : ℕ => 0 ≤ Int.fract ((k : ℝ)*θ) ∧
    Int.fract ((k : ℝ)*θ) < r)
  let B := (range N).filter (fun k : ℕ => 1-r ≤ Int.fract ((k : ℝ)*θ) ∧
    Int.fract ((k : ℝ)*θ) < 1)
  have hsub : returnIndices N θ r ⊆ A ∪ B := by
    intro k hk
    rw [returnIndices,mem_filter] at hk
    have h := nearReturnBands ((k : ℝ)*θ) r hr1 hk.2
    rcases h with h|h
    · exact mem_union_left B (mem_filter.mpr ⟨hk.1,Int.fract_nonneg _,h⟩)
    · exact mem_union_right A (mem_filter.mpr ⟨hk.1,h,Int.fract_lt_one _⟩)
  have hcards := (card_le_card hsub).trans (card_union_le A B)
  have hcardr : ((returnIndices N θ r).card : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ) := by exact_mod_cast hcards
  have HA := finiteTypeDiscrepancy θ 0 0 r c 1 τ T M N hc (by omega) hT hM lower (by simpa using scale) (by norm_num) hr0 hr1
  have HB := finiteTypeDiscrepancy θ 0 (1-r) 1 c 1 τ T M N hc (by omega) hT hM lower (by simpa using scale) (by linarith) (by linarith) (by norm_num)
  simp only [Nat.cast_one,one_mul,zero_add,sub_zero] at HA HB
  have heA : rotationCount N θ 0 0 r = A.card := by simp [rotationCount,A]
  have heB : rotationCount N θ 0 (1-r) 1 = B.card := by simp [rotationCount,B]
  rw [heA] at HA
  rw [heB] at HB
  rw [show 1-(1-r)=r by ring] at HB
  have hE : 12*(N : ℝ)/(M : ℝ) = 2*(6*(N : ℝ)/(M : ℝ)) := by ring
  rw [hE]
  linarith only [hcardr, (abs_le.mp HA).2, (abs_le.mp HB).2]

#print axioms nearReturnBands
#print axioms returnCountBound
end ShrinkingBands
namespace ShrinkingBands

noncomputable def compatiblePositivePairs (K N g : ℕ) (θ : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range K).product (range N)).filter (fun p =>
    p.1 < p.2 ∧ (g : ℤ) ∣
      (⌊((g*p.2 : ℕ) : ℝ)*θ⌋-⌊((g*p.1 : ℕ) : ℝ)*θ⌋))

/-- Each compatible increasing pair injects into a choice of its first
index and one near-return difference. This is the large-gcd pair count. -/
theorem compatiblePairCard (K N g : ℕ) (θ : ℝ) (hg : 0 < g) :
    (compatiblePositivePairs K N g θ).card ≤ K*(returnIndices N θ (1/(g : ℝ))).card := by
  classical
  let S := compatiblePositivePairs K N g θ
  let U := (range K).product (returnIndices N θ (1/(g : ℝ)))
  have hcard : S.card ≤ U.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.2-p.1))
    · intro p hp
      have H : p ∈ ((range K).product (range N)).filter (fun p =>
        p.1 < p.2 ∧ (g : ℤ) ∣
          (⌊((g*p.2 : ℕ) : ℝ)*θ⌋-⌊((g*p.1 : ℕ) : ℝ)*θ⌋)) := hp
      rw [mem_filter] at H
      have hmem := mem_product.mp H.1
      have hpK := mem_range.mp hmem.1
      have hpN := mem_range.mp hmem.2
      obtain ⟨z,hz⟩ := compatibleDifference θ g p.1 p.2 hg H.2.2
      have hz' : |(((p.2-p.1 : ℕ) : ℝ))*θ-(z : ℝ)| < 1/(g : ℝ) := by
        rw [Nat.cast_sub H.2.1.le]
        exact hz
      change (p.1,p.2-p.1) ∈ (range K).product (returnIndices N θ (1/(g : ℝ)))
      apply mem_product.mpr
      refine ⟨mem_range.mpr hpK,?_⟩
      unfold returnIndices
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hpN),⟨z,hz'⟩⟩
    · intro p hp q hq he
      have hp' : p.1 < p.2 := ((mem_filter.mp (show p ∈ compatiblePositivePairs K N g θ from hp)).2).1
      have hq' : q.1 < q.2 := ((mem_filter.mp (show q ∈ compatiblePositivePairs K N g θ from hq)).2).1
      have he' : (p.1,p.2-p.1) = (q.1,q.2-q.1) := he
      have h1 := congrArg Prod.fst he'
      have h2 := congrArg Prod.snd he'
      simp only at h1 h2
      exact Prod.ext h1 (by omega)
  simpa [S,U] using hcard

theorem compatiblePairBound (θ c : ℝ) (τ T M K N g : ℕ)
    (hg : 0 < g) (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : ∀ (d : ℕ) (p : ℤ), 0 < d →
      c/(d : ℝ)^τ ≤ |(d : ℝ)*θ-(p : ℝ)|)
    (scale : 1/((T : ℝ)+1) < c/(M : ℝ)^τ) :
    ((compatiblePositivePairs K N g θ).card : ℝ) ≤
       (K : ℝ)*(2*(N : ℝ)/(g : ℝ)+12*(N : ℝ)/(M : ℝ)+2*(T : ℝ)) := by
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have H := returnCountBound θ (1/(g : ℝ)) c τ T M N hc hT hM lower scale (by positivity)
    (by apply (div_le_iff₀ (by positivity : (0:ℝ)<g)).2; simpa using hgR)
  have hC := compatiblePairCard K N g θ hg
  have hCR : ((compatiblePositivePairs K N g θ).card : ℝ) ≤
     (K : ℝ)*((returnIndices N θ (1/(g : ℝ))).card : ℝ) := by exact_mod_cast hC
  rw [mul_one_div] at H
  exact hCR.trans (mul_le_mul_of_nonneg_left H (by positivity))

#print axioms compatiblePairCard
#print axioms compatiblePairBound
end ShrinkingBands


/-! ## SmallGcdSummation -/
open Finset
namespace ShrinkingBands

theorem sumInverseSquares (D : ℕ) :
    ∑ d ∈ range (D+1), 1/((d : ℝ)+1)^2 ≤ 2-1/((D : ℝ)+1) := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have h : 0 < (D : ℝ)+1 := by positivity
    have h' : 0 < (D : ℝ)+1+1 := by positivity
    have hstep : 1/((D : ℝ)+1+1)^2 ≤
        1/((D : ℝ)+1)-1/((D : ℝ)+1+1) := by
      field_simp
      nlinarith only [h,h']
    linarith only [ih,hstep]

/-- Sum the small-gcd errors after signed residue cancellation, with
the actual Möbius weights. There is no harmonic loss in d. -/
theorem smallGcdAggregate (C : ℕ → ℕ → ℝ) (G D : ℕ) (ε : ℝ)
    (hC : ∀ g d, g < G → d < D →
      |C (g+1) (d+1)| ≤ 2*ε^2/((d : ℝ)+1)^2) :
    |∑ g ∈ range G, ∑ d ∈ range D,
        (ArithmeticFunction.moebius (d+1) : ℝ)*C (g+1) (d+1)| ≤ 4*(G : ℝ)*ε^2 := by
  classical
  have hsum : ∑ d ∈ range D, 1/((d : ℝ)+1)^2 ≤ 2 := by
    cases D with
    | zero => simp
    | succ D =>
      have H := sumInverseSquares D
      have h₀ : 0 ≤ 1/((D : ℝ)+1) := by positivity
      linarith
  calc
    _ ≤ ∑ g ∈ range G, |∑ d ∈ range D,
        (ArithmeticFunction.moebius (d+1) : ℝ)*C (g+1) (d+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ range G, ∑ d ∈ range D, |(ArithmeticFunction.moebius (d+1) : ℝ)*C (g+1) (d+1)| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ g ∈ range G, ∑ d ∈ range D, 2*ε^2/((d : ℝ)+1)^2 := by
      apply sum_le_sum
      intro g hg
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hm : |(ArithmeticFunction.moebius (d+1) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d+1))
      calc
        _ ≤ 1*|C (g+1) (d+1)| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ ≤ _ := by simpa using hC g d (mem_range.mp hg) (mem_range.mp hd)
    _ = (G : ℝ)*(2*ε^2*(∑ d ∈ range D, 1/((d : ℝ)+1)^2)) := by
      simp only [div_eq_mul_inv, one_mul, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ (G : ℝ)*(2*ε^2*2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms sumInverseSquares
#print axioms smallGcdAggregate
end ShrinkingBands
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ShrinkingBands

/-- Full Möbius inversion, with no discarded divisors. -/
theorem weightedMoebiusFull {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (u : ι → ℕ) (v : κ → ℕ) (w : ι → κ → ℝ) (D : ℕ)
    (hu : ∀ i ∈ P, 0 < u i ∧ u i ≤ D)
    (_hv : ∀ j ∈ Q, 0 < v j) :
    (∑ i ∈ P, ∑ j ∈ Q, if (u i).Coprime (v j) then w i j else 0) =
      ∑ d ∈ range D, (ArithmeticFunction.moebius (d+1) : ℝ) *
        (∑ i ∈ P.filter (fun i => d+1 ∣ u i),
          ∑ j ∈ Q.filter (fun j => d+1 ∣ v j), w i j) := by
  classical
  have he : ∀ i ∈ P, ∀ j ∈ Q,
      (if (u i).Coprime (v j) then w i j else 0) =
      ∑ d ∈ range D, if d+1 ∣ u i ∧ d+1 ∣ v j
        then (ArithmeticFunction.moebius (d+1) : ℝ)*w i j else 0 := by
    intro i hi j hj
    have hp : 0 < (u i).gcd (v j) := Nat.gcd_pos_of_pos_left _ (hu i hi).1
    simp only [Nat.Coprime]
    have hdiv : ((u i).gcd (v j)).divisors =
      (Ico 1 (D+1)).filter (fun d => d ∣ u i ∧ d ∣ v j) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdu,hdv⟩,_⟩
        exact ⟨⟨Nat.pos_of_ne_zero (by intro h; subst d; simp at hdu; exact (hu i hi).1.ne' hdu),
          Nat.lt_succ_of_le ((Nat.le_of_dvd (hu i hi).1 hdu).trans (hu i hi).2)⟩,hdu,hdv⟩
      · rintro ⟨_,hdu,hdv⟩
        exact ⟨⟨hdu,hdv⟩,hp.ne'⟩
    have hsum : (∑ d ∈ ((u i).gcd (v j)).divisors,
        (ArithmeticFunction.moebius d : ℝ)*w i j) =
      if (u i).gcd (v j)=1 then w i j else 0 := by
      rw [← Finset.sum_mul,moebiusIndicator]
      split_ifs <;> ring
    rw [← hsum,hdiv,Finset.sum_filter]
    rw [Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  calc
    _ = ∑ i ∈ P, ∑ j ∈ Q, ∑ d ∈ range D,
      if d+1 ∣ u i ∧ d+1 ∣ v j then
        (ArithmeticFunction.moebius (d+1) : ℝ)*w i j else 0 := by
          apply sum_congr rfl
          intro i hi
          exact sum_congr rfl (he i hi)
    _ = ∑ i ∈ P, ∑ d ∈ range D, ∑ j ∈ Q,
      if d+1 ∣ u i ∧ d+1 ∣ v j then
        (ArithmeticFunction.moebius (d+1) : ℝ)*w i j else 0 := by
          apply sum_congr rfl
          intro i hi
          exact sum_comm
    _ = ∑ d ∈ range D, ∑ i ∈ P, ∑ j ∈ Q,
      if d+1 ∣ u i ∧ d+1 ∣ v j then
        (ArithmeticFunction.moebius (d+1) : ℝ)*w i j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      simp only [Finset.sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases hdu : d+1 ∣ u i
      · simp only [hdu, true_and, if_true, Finset.mul_sum]
        apply sum_congr rfl
        intro j hj
        by_cases hdv : d+1 ∣ v j <;> simp [hdv]
      · simp [hdu]

/-- Full expansion of an exact common-divisor fibre. In particular,
diagonals in the rectangular expansion cancel unless their true gcd is g. -/
theorem exactGcdWeightedExpansion (P Q : Finset ℕ) (g D : ℕ)
    (w : ℕ → ℕ → ℝ) (hg : 0<g)
    (hP : ∀ q ∈ P, 0<q ∧ q≤D) (hQ : ∀ t ∈ Q, 0<t) :
    (∑ q ∈ P, ∑ t ∈ Q, if q.gcd t=g then w q t else 0) =
      ∑ d ∈ range D, (ArithmeticFunction.moebius (d+1) : ℝ) *
        (∑ q ∈ P.filter (fun q => g*(d+1) ∣ q),
          ∑ t ∈ Q.filter (fun t => g*(d+1) ∣ t), w q t) := by
  classical
  let Pg := P.filter (fun q=>g∣q)
  let Qg := Q.filter (fun t=>g∣t)
  have hreduce : ∀ q t, g∣q → g∣t →
      (q.gcd t=g ↔ (q/g).Coprime (t/g)) := by
    intro q t hq ht
    have he : q.gcd t=g*((q/g).gcd (t/g)) := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hq, Nat.mul_div_cancel' ht]
    rw [he]
    simp only [Nat.Coprime]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hg (by simpa using h : g*((q/g).gcd (t/g))=g*1)
    · intro h
      simp [h]
  have hleft :
      (∑ q ∈ P, ∑ t ∈ Q, if q.gcd t=g then w q t else 0) =
      ∑ q ∈ Pg, ∑ t ∈ Qg, if (q/g).Coprime (t/g) then w q t else 0 := by
    simp only [Pg,Qg,Finset.sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hdiv : g∣q
    · simp only [hdiv,if_true]
      apply sum_congr rfl
      intro t ht
      by_cases hdt : g∣t
      · simp [hdt,hreduce q t hdiv hdt]
      · have hne : q.gcd t≠g := by
          intro he
          exact hdt (he ▸ Nat.gcd_dvd_right q t)
        simp [hdt,hne]
    · have hne : ∀ t, q.gcd t≠g := by
        intro t he
        exact hdiv (he ▸ Nat.gcd_dvd_left q t)
      simp [hdiv,hne]
  rw [hleft,weightedMoebiusFull Pg Qg (fun q=>q/g) (fun t=>t/g) w D]
  · apply sum_congr rfl
    intro d hd
    congr 1
    have hfilter (S : Finset ℕ) :
        (S.filter (fun q=>g∣q)).filter (fun q=>d+1∣q/g) =
          S.filter (fun q=>g*(d+1)∣q) := by
      ext q
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hq,hgq⟩,hdq⟩
        refine ⟨hq,?_⟩
        obtain ⟨z,hz⟩:=hdq
        exact ⟨z,by rw [ Nat.mul_assoc,← hz,Nat.mul_div_cancel' hgq]⟩
      · rintro ⟨hq,hdq⟩
        have hgq : g∣q := (dvd_mul_right g (d+1)).trans hdq
        obtain ⟨z,hz⟩:=hdq
        exact ⟨⟨hq,hgq⟩,⟨z,by rw [hz,Nat.mul_assoc,Nat.mul_div_cancel_left _ hg]⟩⟩
    change ∑ q ∈ (P.filter (fun q=>g∣q)).filter (fun q=>d+1∣q/g),
        ∑ t ∈ (Q.filter (fun t=>g∣t)).filter (fun t=>d+1∣t/g),w q t = _
    rw [hfilter P,hfilter Q]
  · intro q hq
    have H := mem_filter.mp (show q∈P.filter (fun q=>g∣q) from hq)
    exact ⟨Nat.div_pos (Nat.le_of_dvd (hP q H.1).1 H.2) hg,
      (Nat.div_le_self _ _).trans (hP q H.1).2⟩
  · intro t ht
    have H := mem_filter.mp (show t∈Q.filter (fun t=>g∣t) from ht)
    exact Nat.div_pos (Nat.le_of_dvd (hQ t H.1) H.2) hg

/-- Regroup compatibility by the finite residue label, without assuming independence. -/
theorem rectangleCompatibility {ι κ σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : Finset ι) (Q : Finset κ) (f : ι → σ) (h : κ → σ)
    (A : ι → ℝ) (B : κ → ℝ) :
    (∑ i ∈ P, ∑ j ∈ Q, if f i=h j then A i*B j else 0) =
      ∑ u : σ, (∑ i ∈ P, if f i=u then A i else 0) *
        (∑ j ∈ Q, if h j=u then B j else 0) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=P)]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Q)]
  apply sum_congr rfl
  intro j hj
  by_cases he : f i=h j
  · rw [if_pos he]
    simp_rw [← he]
    have hterm : ∀ u : σ, (if f i=u then A i else 0)*(if f i=u then B j else 0)
        = if f i=u then A i*B j else 0 := by
      intro u
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  · have hz : ∀ u : σ, (if f i=u then A i else 0)*(if h j=u then B j else 0)=0 := by
      intro u
      by_cases hu : f i=u
      · have hv : h j≠u := by intro hh; exact he (hu.trans hh.symm)
        simp [hu,hv]
      · simp [hu]
    simp [he,hz]

/-- The unconditioned product of rectangle masses, written as a sum over labels. -/
theorem rectangleMarginal {ι κ σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : Finset ι) (Q : Finset κ) (f : ι → σ) (h : κ → σ)
    (A : ι → ℝ) (B : κ → ℝ) :
    (∑ i ∈ P, ∑ j ∈ Q,A i*B j) =
      (∑ u : σ, ∑ i ∈ P, if f i=u then A i else 0) *
      (∑ u : σ, ∑ j ∈ Q, if h j=u then B j else 0) := by
  classical
  rw [Finset.sum_comm (s:=Finset.univ) (t:=P)]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Q)]
  simp [Finset.sum_mul, Finset.mul_sum]
  exact sum_comm

/-- The simultaneous input conditions give either no candidate or a
single residue class modulo lcm(g*d,m). -/
theorem witnessedInputCRT (g d m r z : ℕ)
    (hz : g*d∣z) (hzm : z≡r [MOD m]) :
    ∀ q : ℕ, (g*d∣q ∧ q≡r [MOD m]) ↔
      q≡z [MOD (g*d).lcm m] := by
  intro q
  constructor
  · rintro ⟨hq,hr⟩
    have h1 : q≡z [MOD g*d] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_zero_of_dvd hq,Nat.mod_eq_zero_of_dvd hz]
    exact Nat.mod_lcm h1 (hr.trans hzm.symm)
  · intro h
    have h1 := h.of_dvd (Nat.dvd_lcm_left (g*d) m)
    have h2 := h.of_dvd (Nat.dvd_lcm_right (g*d) m)
    unfold Nat.ModEq at h1
    rw [Nat.mod_eq_zero_of_dvd hz] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero h1,h2.trans hzm⟩

/-- For each compatible output residue, CRT gives one floor class.
This works for integer floor values, without positivity of the value. -/
theorem outputCRT (g m t s : ℕ) (hg : 0<g) (hm : 0<m)
    (hcompat : t≡s [MOD g.gcd m]) :
    ∃ v : ℕ, v<g.lcm m ∧
      ∀ z : ℤ, (z≡(t:ℤ) [ZMOD (g:ℤ)] ∧ z≡(s:ℤ) [ZMOD (m:ℤ)]) ↔
        z≡(v:ℤ) [ZMOD ((g.lcm m : ℕ):ℤ)] := by
  let v := Nat.chineseRemainder' hcompat
  have hv := Nat.chineseRemainder'_lt_lcm hcompat hg.ne' hm.ne'
  refine ⟨v,hv,?_⟩
  intro z
  have hvg : (v:ℕ)≡t [MOD g] := v.prop.1
  have hvm : (v:ℕ)≡s [MOD m] := v.prop.2
  have hg' : ((v:ℕ):ℤ)≡(t:ℤ) [ZMOD (g:ℤ)] := Int.natCast_modEq_iff.mpr hvg
  have hm' : ((v:ℕ):ℤ)≡(s:ℤ) [ZMOD (m:ℤ)] := Int.natCast_modEq_iff.mpr hvm
  constructor
  · rintro ⟨hz,hw⟩
    have h := Int.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨hz.trans hg'.symm, hw.trans hm'.symm⟩
    exact_mod_cast h
  · intro hz
    have h1 : z≡((v:ℕ):ℤ) [ZMOD (g:ℤ)] :=
      hz.of_dvd (by exact_mod_cast Nat.dvd_lcm_left g m)
    have h2 : z≡((v:ℕ):ℤ) [ZMOD (m:ℤ)] :=
      hz.of_dvd (by exact_mod_cast Nat.dvd_lcm_right g m)
    exact ⟨h1.trans hg',h2.trans hm'⟩

/-- The multiplier of the rotation on a refined input progression divides d. -/
theorem lcmRefinedStep (g d m : ℕ) (hg : 0<g) (hd : 0<d) (hm : 0<m) :
    ∃ h : ℕ, 0<h ∧ h≤d ∧ (g*d).lcm m=(g.lcm m)*h := by
  have hdiv : g.lcm m ∣ (g*d).lcm m :=
    Nat.lcm_dvd_lcm_of_dvd_left _ (dvd_mul_right g d)
  obtain ⟨h,he⟩ := hdiv
  have hL : 0<g.lcm m := Nat.lcm_pos hg hm
  have hL' : 0<(g*d).lcm m := Nat.lcm_pos (Nat.mul_pos hg hd) hm
  have hpos : 0<h := by
    by_contra! hn
    have hz : h=0 := by omega
    simp [hz] at he
    omega
  have hh : (g.lcm m)*h≤(g.lcm m)*d := by
    rw [← he]
    exact Nat.le_of_dvd (Nat.mul_pos hL hd) (Nat.lcm_dvd (Nat.mul_dvd_mul (Nat.dvd_lcm_left g m) (dvd_refl d)) (dvd_mul_of_dvd_left (Nat.dvd_lcm_right g m) d))
  exact ⟨h,hpos,Nat.le_of_mul_le_mul_left hh hL,he⟩

/-- Count and enumerate a residue class in an arbitrary half-open
integer interval, including the empty case and steps larger than the interval. -/
theorem generalBlockProgression (Q R m r : ℕ) (hm : 0<m) (hr : r<m) :
    ∃ u N : ℕ, Q≤u ∧ u%m=r ∧ m*N≤R-Q+m ∧
      (∀ q : ℕ, (Q≤q ∧ q<R ∧ q%m=r) ↔ ∃ i<N,q=u+m*i) := by
  let v := Q%m
  let z := Q/m
  have hv : v<m := Nat.mod_lt Q hm
  have hQz : m*z+v=Q := Nat.div_add_mod Q m
  let u := if v≤r then m*z+r else m*(z+1)+r
  have hu : Q≤u ∧ u<Q+m ∧ u%m=r := by
    dsimp [u]
    split
    · rename_i H
      refine ⟨by omega,by omega,?_⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    · rename_i H
      rw [Nat.mul_add,Nat.mul_one]
      refine ⟨by omega,by omega,?_⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  have hmin : ∀ q, Q≤q → q%m=r → u≤q := by
    intro q hq hqr
    have hqu : q≡u [MOD m] := by unfold Nat.ModEq; rw [hqr,hu.2.2]
    by_contra! hh
    obtain ⟨k,hk⟩ := hqu.dvd'
    have hk0 : 0<k := by
      by_contra! hbad
      have he : k=0 := by omega
      simp [he] at hk
      omega
    have hmul : m≤m*k := by simpa using Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr hk0.ne')
    omega
  by_cases hue : R≤u
  · refine ⟨u,0,hu.1,hu.2.2,by simp,?_⟩
    intro q
    constructor
    · rintro ⟨hq,hqR,hqr⟩
      have H := hmin q hq hqr
      omega
    · rintro ⟨i,hi,_⟩
      omega
  · have huR : u<R := by omega
    let L := R-u-1
    let N := L/m+1
    have hL : u+L+1=R := by dsimp [L]; omega
    have hdiv : m*(L/m)+L%m=L := Nat.div_add_mod L m
    have hmod : L%m<m := Nat.mod_lt L hm
    have hcover : R≤u+m*N := by
      dsimp [N]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hlast : ∀ i<N, u+m*i<R := by
      intro i hi
      have hi' : i≤L/m := by dsimp [N] at hi; omega
      have H := Nat.mul_le_mul_left m hi'
      omega
    have hN : m*N≤R-Q+m := by
      dsimp [N]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    refine ⟨u,N,hu.1,hu.2.2,hN,?_⟩
    intro q
    constructor
    · rintro ⟨hq,hqr,hqmod⟩
      have hqu : q≡u [MOD m] := by unfold Nat.ModEq; rw [hqmod,hu.2.2]
      have hqu' := hmin q hq hqmod
      obtain ⟨i,hi⟩ := hqu.symm.dvd'
      have hiq : q=u+m*i := by omega
      have hiN : i<N := by
        by_contra! hbad
        have H := Nat.mul_le_mul_left m hbad
        omega
      exact ⟨i,hiN,hiq⟩
    · rintro ⟨i,hi,hq⟩
      refine ⟨by omega,hq ▸ hlast i hi,?_⟩
      rw [hq]
      simp [Nat.add_mod,hu.2.2,Nat.mod_eq_of_lt hr]

def refinedInputs (Q R g d m r : ℕ) : Finset ℕ :=
  (Ico Q R).filter (fun q=>(g*d∣q) ∧ q%m=r)

noncomputable def refinedInputMass (Q R g d m r : ℕ) : ℝ :=
  ∑ q ∈ refinedInputs Q R g d m r,1/(q:ℝ)

noncomputable def refinedOutputMass (θ a b : ℝ) (Q R g d m r t s : ℕ) : ℝ :=
  ∑ q ∈ refinedInputs Q R g d m r, (1/(q:ℝ))*(if
      ⌊(q:ℝ)*θ⌋%(g:ℤ)=t ∧ ⌊(q:ℝ)*θ⌋%(m:ℤ)=s ∧
      a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b then 1 else 0)

/-- One refined input/output CRT cell is exactly a progression of
step L = lcm(g*d,m), with a single floor residue modulo lcm(g,m).
This supplies the actual sums to the already-checked weighted discrepancy. -/
theorem refinedCellProgression (θ a b : ℝ) (Q R g d m r t s : ℕ)
    (_hQ : 0<Q) (hg : 0<g) (hd : 0<d) (hm : 0<m)
    (hcompat : t≡s [MOD g.gcd m]) (ht : t<g) (hs : s<m)
    (hne : (refinedInputs Q R g d m r).Nonempty) :
    ∃ u N h v : ℕ, Q≤u ∧ 0<h ∧ h≤d ∧ v<g.lcm m ∧
      (g*d).lcm m=(g.lcm m)*h ∧
      ((g*d).lcm m)*N≤R-Q+(g*d).lcm m ∧
      refinedInputMass Q R g d m r =
        ∑ i ∈ range N,1/((u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ)) ∧
      refinedOutputMass θ a b Q R g d m r t s =
        ∑ i ∈ range N, (1/((u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ)))*(if
          ⌊((u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(g.lcm m:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then 1 else 0) := by
  classical
  obtain ⟨z,hz⟩ := hne
  obtain ⟨hzrange,hzdiv,hzmod⟩ := mem_filter.mp (show z∈(Ico Q R).filter
    (fun q=>(g*d∣q) ∧ q%m=r) from hz)
  let L := (g*d).lcm m
  have hL : 0<L := Nat.lcm_pos (Nat.mul_pos hg hd) hm
  obtain ⟨h,hh,hhd,hLe⟩ := lcmRefinedStep g d m hg hd hm
  obtain ⟨v,hv,hvcrt⟩ := outputCRT g m t s hg hm hcompat
  obtain ⟨u,N,hu,hur,hN,henum⟩ := generalBlockProgression Q R L (z%L) hL (Nat.mod_lt z hL)
  have hpoint : ∀ q, q∈refinedInputs Q R g d m r ↔ ∃ i<N,q=u+L*i := by
    intro q
    rw [refinedInputs,mem_filter,mem_Ico,← henum]
    have hr : r<m := hzmod ▸ Nat.mod_lt z hm
    have hzm : z≡r [MOD m] := by unfold Nat.ModEq; simpa [Nat.mod_eq_of_lt hr] using hzmod
    have he := witnessedInputCRT g d m r z hzdiv hzm q
    unfold Nat.ModEq at he
    rw [Nat.mod_eq_of_lt hr] at he
    change (Q≤q ∧ q<R) ∧ (g*d∣q ∧ q%m=r) ↔ Q≤q ∧ q<R ∧ q%L=z%L
    rw [and_assoc,he]
  have hsum (F : ℕ→ℝ) :
      (∑ q ∈ refinedInputs Q R g d m r,F q) = ∑ i ∈ range N,F (u+L*i) := by
    symm
    refine sum_bij (fun i _=>u+L*i) ?_ ?_ ?_ ?_
    · intro i hi
      exact (hpoint _).mpr ⟨i,mem_range.mp hi,rfl⟩
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel he)
    · intro q hq
      obtain ⟨i,hi,he⟩ := (hpoint q).mp hq
      exact ⟨i,mem_range.mpr hi,he.symm⟩
    · intros
      rfl
  have hcast : ∀ i : ℕ, ((u+L*i : ℕ):ℝ) = (u:ℝ)+(g.lcm m:ℝ)*(h:ℝ)*(i:ℝ) := by
    intro i
    change ((u+(g*d).lcm m*i : ℕ):ℝ)=_
    rw [hLe]
    push_cast
    ring
  refine ⟨u,N,h,v,hu,hh,hhd,hv,hLe,hN,?_,?_⟩
  · rw [refinedInputMass,hsum]
    apply sum_congr rfl
    intro i hi
    rw [hcast]
  · rw [refinedOutputMass,hsum]
    apply sum_congr rfl
    intro i hi
    rw [hcast]
    have he (z : ℤ) : (z%(g:ℤ)=t ∧ z%(m:ℤ)=s) ↔ z%(g.lcm m:ℤ)=v := by
      have ht' : (t:ℤ)%(g:ℤ)=t := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)
      have hs' : (s:ℤ)%(m:ℤ)=s := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)
      have hv' : (v:ℤ)%(g.lcm m:ℤ)=v := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)
      have H := hvcrt z
      unfold Int.ModEq at H
      simpa only [ht',hs',hv'] using H
    simp only [← and_assoc,he]

/-- Trivial smaller-block harmonic bound, independent of the output
residue and of the interval location. -/
theorem refinedCellTrivialBound (θ a b : ℝ) (Q g d m r t s : ℕ)
    (hQ : 0<Q) (hg : 0<g) (hd : 0<d) (hm : 0<m)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    |refinedOutputMass θ a b Q (2*Q) g d m r t s -
      ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r|
      ≤ 3/((g:ℝ)*(d:ℝ)) := by
  classical
  let P := refinedInputs Q (2*Q) g d m r
  let L := g*d
  have hL : 0<L := Nat.mul_pos hg hd
  have hcard : P.card≤2*Q/L := by
    have H : P.card≤(Icc 1 (2*Q/L)).card := by
      apply card_le_card_of_injOn (fun q : ℕ=>q/L)
      · intro q hq
        obtain ⟨hqR,hqdiv,hqmod⟩ := mem_filter.mp
          (show q∈(Ico Q (2*Q)).filter (fun q=>L∣q ∧ q%m=r) from hq)
        have hq0 : 0<q := hQ.trans_le (mem_Ico.mp hqR).1
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq0 hqdiv) hL,
          Nat.div_le_div_right (mem_Ico.mp hqR).2.le⟩
      · intro x hx y hy hxy
        have hxdiv := (mem_filter.mp (show x∈(Ico Q (2*Q)).filter (fun q=>L∣q ∧ q%m=r) from hx)).2.1
        have hydiv := (mem_filter.mp (show y∈(Ico Q (2*Q)).filter (fun q=>L∣q ∧ q%m=r) from hy)).2.1
        have hx' := Nat.mul_div_cancel' hxdiv
        have hy' := Nat.mul_div_cancel' hydiv
        change x/L=y/L at hxy
        rw [hxy] at hx'
        omega
    simpa using H
  have hmass : refinedInputMass Q (2*Q) g d m r≤2/(L:ℝ) := by
    have hcard' : (P.card:ℝ)*(L:ℝ)≤2*(Q:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right L hcard).trans (Nat.div_mul_le_self (2*Q) L)
    change ∑ q ∈ P, 1/(q:ℝ)≤_
    calc
      _ ≤ ∑ _q∈P,1/(Q:ℝ) := by
        apply sum_le_sum
        intro q hq
        have H := mem_Ico.mp (mem_filter.mp (show q∈(Ico Q (2*Q)).filter
          (fun q=>L∣q ∧ q%m=r) from hq)).1
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast H.1
      _ = (P.card:ℝ)/(Q:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcard'
  have hI0 : 0≤refinedInputMass Q (2*Q) g d m r := by
    unfold refinedInputMass
    exact sum_nonneg (fun _ _=>by positivity)
  have hO0 : 0≤refinedOutputMass θ a b Q (2*Q) g d m r t s := by
    unfold refinedOutputMass
    apply sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have hO1 : refinedOutputMass θ a b Q (2*Q) g d m r t s≤refinedInputMass Q (2*Q) g d m r := by
    unfold refinedInputMass refinedOutputMass
    apply sum_le_sum
    intro q hq
    calc
      _ ≤ (1/(q:ℝ))*1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)
      _ = _ := by ring
  have hW0 : 0≤(b-a)/(g.lcm m:ℝ) := by positivity
  have hW1 : (b-a)/(g.lcm m:ℝ)≤1 := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.lcm_pos hg hm)).2
    have H : (1:ℝ)≤g.lcm m := by exact_mod_cast Nat.lcm_pos hg hm
    linarith
  have hdiff : |refinedOutputMass θ a b Q (2*Q) g d m r t s -
      ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r|
      ≤ refinedInputMass Q (2*Q) g d m r := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hW0 hI0,mul_le_mul_of_nonneg_right hW1 hI0]
  refine hdiff.trans (hmass.trans ?_)
  dsimp [L]
  push_cast
  gcongr
  norm_num

/-- A refined CRT cell in any dyadic block. No smallness assumption
on the progression step is needed; K is a free discrepancy scale. -/
theorem refinedCellError (θ a b c : ℝ) (Q g d m r t s τ T K : ℕ)
    (hQ : 0<Q) (hg : 0<g) (hd : 0<d) (hm : 0<m)
    (hgd : g*d≤2*Q) (hcompat : t≡s [MOD g.gcd m]) (ht : t<g) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ ≤ |(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(K:ℝ)^τ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    |refinedOutputMass θ a b Q (2*Q) g d m r t s -
      ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r|
      ≤ 36/((g:ℝ)*(K:ℝ))+(T:ℝ)/(Q:ℝ) := by
  classical
  by_cases hne : (refinedInputs Q (2*Q) g d m r).Nonempty
  · obtain ⟨u,N,h,v,hu,hh,hhd,hv,hL,hN,hI,hO⟩ :=
      refinedCellProgression θ a b Q (2*Q) g d m r t s hQ hg hd hm hcompat ht hs hne
    let l := g.lcm m
    have hl : 0<l := Nat.lcm_pos hg hm
    have hgl : g≤l := Nat.le_of_dvd hl (Nat.dvd_lcm_left g m)
    have hNh : g*(N*h)≤3*Q := by
      have hN' : l*h*N≤Q+l*h := by
        rw [hL] at hN
        change l*h*N≤2*Q-Q+l*h at hN
        omega
      have he : l*(h*N-h)≤Q := by
        rw [Nat.mul_sub,← Nat.mul_assoc]
        omega
      have hgh : g*h≤2*Q := (Nat.mul_le_mul_left g hhd).trans hgd
      have hgdif := Nat.mul_le_mul_right (h*N-h) hgl
      have hsum : h*N=(h*N-h)+min (h*N) h := by omega
      have hbound : g*(h*N) ≤ g*(h*N-h)+g*h := by
        conv_lhs => rw [hsum,Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _
      rw [Nat.mul_comm N h]
      omega
    have hNhR : (N:ℝ)*(h:ℝ)≤3*(Q:ℝ)/(g:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<g)).2
      have H : (g:ℝ)*((N:ℝ)*(h:ℝ))≤3*(Q:ℝ) := by exact_mod_cast hNh
      linarith only [H]
    let w : ℕ→ℝ := fun i=>1/((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))
    have huR : (0:ℝ)<u := by exact_mod_cast hQ.trans_le hu
    have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
    have hw : ∀ i,0≤w i := by intro i; dsimp [w]; positivity
    have hmono : Antitone w := by
      intro i j hij
      dsimp [w]
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    have hwQ : ∀ i,w i≤1/(Q:ℝ) := by
      intro i
      dsimp [w]
      apply one_div_le_one_div_of_le hQ'
      have H : (Q:ℝ)≤u := by exact_mod_cast hu
      linarith [show 0≤(l:ℝ)*(h:ℝ)*(i:ℝ) by positivity]
    by_cases hsmall : h≤K
    · let M := K/h
      have hM : 0<M := Nat.div_pos hsmall hh
      have hMul : h*M≤K := by simpa [M,Nat.mul_comm] using Nat.div_mul_le_self K h
      have hKM : (K:ℝ)≤2*(h:ℝ)*(M:ℝ) := by
        have hdiv : h*M+K%h=K := Nat.div_add_mod K h
        have hrem := Nat.mod_lt K hh
        have hm1 : h≤h*M := by simpa using Nat.mul_le_mul_left h (Nat.one_le_iff_ne_zero.mpr hM.ne')
        have H : K≤2*(h*M) := by omega
        have H' : K≤2*h*M := by simpa [Nat.mul_assoc] using H
        exact_mod_cast H'
      have hscale : 1/((T:ℝ)+1)<c/((h*M:ℕ):ℝ)^τ := by
        apply scale.trans_le
        have hpow : ((h*M:ℕ):ℝ)^τ≤(K:ℝ)^τ := by gcongr
        exact div_le_div_of_nonneg_left hc.le (by positivity) hpow
      have H := weightedProfileProgression θ a b c l h τ T M N u (v:ℤ)
        hl (by positivity) (by exact_mod_cast hv) hc hh hT hM lower hscale
        ha hab hb w hw hmono
      rw [hO,hI]
      have H' : |(∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then 1 else 0)) -
          ((b-a)/(l:ℝ))*(∑ i∈range N,w i)| ≤
          (6*(N:ℝ)/(M:ℝ)+(T:ℝ))*w 0 := H
      change _ ≤ _
      apply H'.trans
      have h1 : 6*(N:ℝ)/(M:ℝ)≤12*(N:ℝ)*(h:ℝ)/(K:ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hKM (show 0≤(N:ℝ) by positivity)]
      have h2 : 12*(N:ℝ)*(h:ℝ)/(K:ℝ)≤36*(Q:ℝ)/((g:ℝ)*(K:ℝ)) := by
        have hh' := mul_le_mul_of_nonneg_left hNhR (show (0:ℝ)≤12 by norm_num)
        have h3 : 12*(N:ℝ)*(h:ℝ)≤36*(Q:ℝ)/(g:ℝ) := by
          calc
            _ = 12*((N:ℝ)*(h:ℝ)) := by ring
            _ ≤ 12*(3*(Q:ℝ)/(g:ℝ)) := hh'
            _ = _ := by ring
        calc
          _ ≤ (36*(Q:ℝ)/(g:ℝ))/(K:ℝ) := div_le_div_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
      calc
        _ ≤ (6*(N:ℝ)/(M:ℝ)+(T:ℝ))*(1/(Q:ℝ)) :=
          mul_le_mul_of_nonneg_left (hwQ 0) (by positivity)
        _ ≤ (36*(Q:ℝ)/((g:ℝ)*(K:ℝ))+(T:ℝ))*(1/(Q:ℝ)) :=
          mul_le_mul_of_nonneg_right (add_le_add (h1.trans h2) le_rfl) (by positivity)
        _ = _ := by field_simp
    · rw [hI,hO]
      have hmass : ∑ i∈range N,w i≤(N:ℝ)/(Q:ℝ) := by
        calc
          _ ≤ ∑ _i∈range N,1/(Q:ℝ) := sum_le_sum (fun i _=>hwQ i)
          _ = _ := by simp [div_eq_mul_inv]
      have hO0 : 0≤∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0) := by
        apply sum_nonneg
        intro i hi
        exact mul_nonneg (hw i) (by split_ifs <;> norm_num)
      have hO1 : (∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0))
          ≤ ∑ i∈range N,w i := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ w i*1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw i)
          _ = _ := by ring
      have hW0 : 0≤(b-a)/(l:ℝ) := by positivity
      have hW1 : (b-a)/(l:ℝ)≤1 := by
        apply (div_le_iff₀ (by positivity)).2
        have h : (1:ℝ)≤l := by exact_mod_cast hl
        linarith
      have hM0 : 0≤∑ i∈range N,w i := sum_nonneg (fun i _=>hw i)
      have hB : (N:ℝ)/(Q:ℝ)≤3/((g:ℝ)*(K:ℝ)) := by
        have hhK : (K:ℝ)≤h := by exact_mod_cast (not_le.mp hsmall).le
        have hnK : (N:ℝ)*(K:ℝ)≤3*(Q:ℝ)/(g:ℝ) :=
          (mul_le_mul_of_nonneg_left hhK (by positivity)).trans hNhR
        apply (div_le_div_iff₀ hQ' (by positivity)).2
        have H := (le_div_iff₀ (show (0:ℝ)<g by positivity)).mp hnK
        linarith only [H]
      change |(∑ i∈range N,w i*_) - ((b-a)/(l:ℝ))*(∑ i∈range N,w i)|≤_
      have hC : |(∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0)) -
          ((b-a)/(l:ℝ))*(∑ i∈range N,w i)|≤∑ i∈range N,w i := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hW0 hM0,mul_le_mul_of_nonneg_right hW1 hM0]
      apply hC.trans (hmass.trans (hB.trans _))
      have H : (3:ℝ)/((g:ℝ)*(K:ℝ))≤36/((g:ℝ)*(K:ℝ)) := by gcongr; norm_num
      exact H.trans (le_add_of_nonneg_right (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [refinedInputMass,refinedOutputMass,hne]
    positivity

/-- One-sided Fourier-free discrepancy is sufficient for exact signed
residue cancellation. Only the larger block's error enters. -/
theorem asymmetricResidueBound {ι : Type*} [Fintype ι]
    (g g₀ d u v : ℝ) (A B : ι → ℝ) (a b : ℝ)
    (hg : 0<g) (hd : 0<d) (hu : 0≤u) (hv : 0≤v)
    (hG : g=g₀*(Fintype.card ι : ℝ))
    (hA : ∀ i, |A i-a|≤3/(g*d))
    (hB : ∀ i, |B i-b|≤u/g+v) :
    |g₀*g*(∑ i,A i*B i) - g₀^2*(∑ i,A i)*(∑ i,B i)| ≤
      6*(u+g*v)/d := by
  have H := conditionalResidueBound g g₀ A B a b (3/(g*d)) (u/g+v)
    hG (by positivity) (by positivity) hA hB
  calc
    _ ≤ 2*g^2*(3/(g*d))*(u/g+v) := H
    _ = _ := by field_simp; ring

/-- A dyadic bound for a finite harmonic sum. -/
theorem harmonicDyadicBound (k : ℕ) :
    ∑ d ∈ range (2^k-1), 1/((d : ℝ)+1) ≤ (k : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 0 < (2:ℕ)^k := by positivity
    have hre : (2:ℕ)^(k+1)-1 = (2^k-1)+2^k := by
      rw [pow_succ]; omega
    rw [hre,sum_range_add]
    have htail : ∑ d ∈ range (2^k : ℕ),
        1/(((2^k-1+d : ℕ) : ℝ)+1) ≤ 1 := by
      calc
        _ ≤ ∑ _d ∈ range (2^k : ℕ), 1/((2^k : ℕ) : ℝ) := by
          apply sum_le_sum
          intro d hd
          apply one_div_le_one_div_of_le (by positivity)
          have h : (2^k : ℕ) ≤ (2^k-1+d)+1 := by omega
          exact_mod_cast h
        _ = _ := by simp
    push_cast at htail ⊢
    linarith only [ih,htail]

/-- Asymmetric residue cancellation summed with the full Möbius weights;
the harmonic factor, rather than a truncated divisor range, is allowed. -/
theorem asymmetricSmallGcdAggregate (C : ℕ → ℕ → ℝ) (G D k : ℕ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : D ≤ 2^k-1)
    (hC : ∀ g d, g < G → d < D →
      |C (g+1) (d+1)| ≤ (A+B*((g:ℝ)+1))/((d:ℝ)+1)) :
    |∑ g ∈ range G, ∑ d ∈ range D,
        (ArithmeticFunction.moebius (d+1) : ℝ)*C (g+1) (d+1)| ≤
      (k:ℝ)*((G:ℝ)*A+(G:ℝ)^2*B) := by
  have hsum : ∑ d ∈ range D, 1/((d:ℝ)+1) ≤ (k:ℝ) := by
    apply le_trans _ (harmonicDyadicBound k)
    apply sum_le_sum_of_subset_of_nonneg
    · exact range_mono hD
    · intro i hi hn
      positivity
  calc
    _ ≤ ∑ g ∈ range G, ∑ d ∈ range D,
      |(ArithmeticFunction.moebius (d+1) : ℝ)*C (g+1) (d+1)| := by
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ g ∈ range G, ∑ d ∈ range D,
        (A+B*(G:ℝ))/((d:ℝ)+1) := by
      apply sum_le_sum
      intro g hg
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hm : |(ArithmeticFunction.moebius (d+1) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d+1)
      have hg' : (g:ℝ)+1 ≤ (G:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hg))
      calc
        _ ≤ 1*|C (g+1) (d+1)| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ ≤ (A+B*((g:ℝ)+1))/((d:ℝ)+1) := by
          simpa using hC g d (mem_range.mp hg) (mem_range.mp hd)
        _ ≤ _ := by gcongr
    _ = (G:ℝ)*(A+B*(G:ℝ))*(∑ d ∈ range D,1/((d:ℝ)+1)) := by
      simp only [div_eq_mul_inv, ← mul_sum, sum_const, card_range,nsmul_eq_mul]
      ring
    _ ≤ (G:ℝ)*(A+B*(G:ℝ))*(k:ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

#print axioms weightedMoebiusFull
#print axioms exactGcdWeightedExpansion
#print axioms rectangleCompatibility
#print axioms rectangleMarginal
#print axioms witnessedInputCRT
#print axioms outputCRT
#print axioms lcmRefinedStep
#print axioms generalBlockProgression
#print axioms refinedCellProgression
#print axioms refinedCellTrivialBound
#print axioms refinedCellError
#print axioms asymmetricResidueBound
#print axioms harmonicDyadicBound
#print axioms asymmetricSmallGcdAggregate
end ShrinkingBands

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ShrinkingBands

/-- The normalized common divisor of two selected input residues. -/
theorem gcdProfile (q t m r : ℕ) (hq : q%m=r) (ht : t%m=r) :
    (q.gcd t).gcd m=r.gcd m := by
  have hq' : q.gcd m=r.gcd m := by
    rw [Nat.gcd_comm q m,Nat.gcd_rec,hq]
  have ht' : t.gcd m=r.gcd m := by
    rw [Nat.gcd_comm t m,Nat.gcd_rec,ht]
  rw [Nat.gcd_assoc,ht']
  rw [← hq',← Nat.gcd_assoc,Nat.gcd_self]

/-- Label each residue modulo g by its quotient after dividing by g0.
The label is in Fin(g/g0) when g0 divides g. -/
def relativeResidueLabel (g g0 : ℕ) (hg : 0<g) (h0 : 0<g0)
    (hdiv : g0∣g) (x : ℕ) : Fin (g/g0) :=
  ⟨(x%g)/g0,by
    apply (Nat.div_lt_iff_lt_mul h0).mpr
    rw [← Nat.mul_comm,Nat.mul_div_cancel' hdiv]
    exact Nat.mod_lt x hg⟩

theorem relativeResidueLabel_eq_iff (g g0 : ℕ) (hg : 0<g) (h0 : 0<g0)
    (hdiv : g0∣g) (x y : ℕ) (hxy : x%g0=y%g0) :
    relativeResidueLabel g g0 hg h0 hdiv x=relativeResidueLabel g g0 hg h0 hdiv y ↔
      x%g=y%g := by
  constructor
  · intro h
    have hq := congrArg Fin.val h
    change (x%g)/g0=(y%g)/g0 at hq
    have hx := Nat.div_add_mod (x%g) g0
    have hy := Nat.div_add_mod (y%g) g0
    rw [Nat.mod_mod_of_dvd _ hdiv,hq,hxy] at hx
    rw [Nat.mod_mod_of_dvd _ hdiv] at hy
    omega
  · intro h
    apply Fin.ext
    simp [relativeResidueLabel,h]

def outputResidue (g0 s : ℕ) {N : ℕ} (i : Fin N) : ℕ :=
  s%g0+g0*i.val

theorem outputResidue_lt (g g0 s : ℕ) (h0 : 0<g0) (hdiv : g0∣g)
    (i : Fin (g/g0)) : outputResidue g0 s i<g := by
  have h1 := Nat.mod_lt s h0
  have h2 := Nat.mul_le_mul_left g0 (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_div_cancel' hdiv,Nat.mul_succ] at h2
  unfold outputResidue
  omega

theorem outputResidue_mod (g0 s : ℕ) {N : ℕ} (i : Fin N) :
    outputResidue g0 s i≡s [MOD g0] := by
  unfold outputResidue Nat.ModEq
  simp [Nat.add_mod]

theorem relativeResidueLabel_eq_index (g g0 s x : ℕ) (hg : 0<g) (h0 : 0<g0)
    (hdiv : g0∣g) (hx : x%g0=s%g0) (i : Fin (g/g0)) :
    relativeResidueLabel g g0 hg h0 hdiv x=i ↔ x%g=outputResidue g0 s i := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change (x%g)/g0=i.val at he
    have H := Nat.div_add_mod (x%g) g0
    rw [Nat.mod_mod_of_dvd _ hdiv,hx,he] at H
    unfold outputResidue
    omega
  · intro h
    apply Fin.ext
    change (x%g)/g0=i.val
    rw [h]
    unfold outputResidue
    rw [Nat.mul_comm g0 i.val,Nat.add_mul_div_right _ _ h0]
    rw [Nat.div_eq_of_lt (Nat.mod_lt s h0)]
    simp

/-- Conditional covariance with compatibility labels, as one rectangle. -/
theorem rectangleConditionalCovariance {ι κ σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : Finset ι) (Q : Finset κ) (f : ι→σ) (h : κ→σ) (A : ι→ℝ) (B : κ→ℝ)
    (g g0 : ℝ) :
    (∑ i∈P,∑ j∈Q, ((if f i=h j then g0*g else 0)-g0^2)*A i*B j) =
      g0*g*(∑ u:σ,(∑ i∈P,if f i=u then A i else 0)*
                   (∑ j∈Q,if h j=u then B j else 0)) -
      g0^2*(∑ u:σ,∑ i∈P,if f i=u then A i else 0)*
           (∑ u:σ,∑ j∈Q,if h j=u then B j else 0) := by
  classical
  have he : ∀ i j, ((if f i=h j then g0*g else 0)-g0^2)*A i*B j =
      (g0*g)*(if f i=h j then A i*B j else 0)-g0^2*(A i*B j) := by
    intro i j
    split_ifs <;> ring
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hA : (∑ u:σ,∑ i∈P,if f i=u then A i else 0)=∑ i∈P,A i := by rw [sum_comm]; simp
  have hB : (∑ u:σ,∑ j∈Q,if h j=u then B j else 0)=∑ j∈Q,B j := by rw [sum_comm]; simp
  rw [rectangleCompatibility,hA,hB,← Finset.sum_mul]
  ring

noncomputable def selectedBand (θ a b : ℝ) (Q m r s : ℕ) : Finset ℕ :=
  (Ico Q (2*Q)).filter (fun q=>q%m=r ∧ slopeRemainder θ q%m=s ∧
    a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b)

theorem selectedBand_mem (θ a b : ℝ) (Q m r s q : ℕ) :
    q∈selectedBand θ a b Q m r s ↔
    (Q≤q ∧ q<2*Q) ∧ q%m=r ∧ slopeRemainder θ q%m=s ∧
       a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b := by
  classical
  simp [selectedBand]

theorem natFloorModEq (θ : ℝ) (q m s : ℕ) (hθ : 0≤θ) :
    slopeRemainder θ q%m=s ↔ ⌊(q:ℝ)*θ⌋%(m:ℤ)=s := by
  rw [← slopeRemainderExact θ q hθ,← Int.natCast_emod]
  exact_mod_cast Iff.rfl

/-- The actual residue-label sum is exactly the CRT-refined cell mass. -/
theorem labelCellMass (θ a b : ℝ) (Q g d m r s g0 : ℕ)
    (hθ : 0≤θ) (hg : 0<g) (h0 : 0<g0) (hgm : g.gcd m=g0)
    (i : Fin (g/g0)) :
    (∑ q∈(selectedBand θ a b Q m r s).filter (fun q=>g*d∣q),
      if relativeResidueLabel g g0 hg h0
          (hgm ▸ Nat.gcd_dvd_left g m) (slopeRemainder θ q)=i
      then 1/(q:ℝ) else 0) =
      refinedOutputMass θ a b Q (2*Q) g d m r (outputResidue g0 s i) s := by
  classical
  let hdv : g0∣g := hgm ▸ Nat.gcd_dvd_left g m
  have hdm : g0∣m := hgm ▸ Nat.gcd_dvd_right g m
  unfold selectedBand refinedOutputMass refinedInputs
  simp only [Finset.sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hdiv : g*d∣q
  · by_cases hqr : q%m=r
    · by_cases hrem : slopeRemainder θ q%m=s
      · have hrem0 : slopeRemainder θ q%g0=s%g0 := by
          rw [← Nat.mod_mod_of_dvd (slopeRemainder θ q) hdm,hrem]
        have hlabel := relativeResidueLabel_eq_index g g0 s (slopeRemainder θ q)
          hg h0 hdv hrem0 i
        have hlabel' := hlabel.trans (natFloorModEq θ q g (outputResidue g0 s i) hθ)
        have hrem' := (natFloorModEq θ q m s hθ).mp hrem
        by_cases hw : a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b
        · simp [hdiv,hqr,hrem,hrem',hw,hlabel']
        · simp [hdiv,hqr,hrem,hrem',hw]
      · have hrem' := (natFloorModEq θ q m s hθ).not.mp hrem
        simp [hdiv,hqr,hrem,hrem']
    · simp [hdiv,hqr]
  · simp [hdiv]

noncomputable def cellCovariance (θ a b a' b' : ℝ) (Q R g d m r s g0 : ℕ) : ℝ :=
  ∑ q∈(selectedBand θ a b Q m r s).filter (fun q=>g*d∣q),
    ∑ t∈(selectedBand θ a' b' R m r s).filter (fun t=>g*d∣t),
      ((if slopeRemainder θ q%g=slopeRemainder θ t%g then (g0:ℝ)*(g:ℝ) else 0)
        -(g0:ℝ)^2)*(1/(q:ℝ))*(1/(t:ℝ))

/-- Actual signed conditional covariance of a full Möbius rectangle,
using the larger block's discrepancy alone. -/
theorem cellCovarianceBound (θ a b a' b' c : ℝ)
    (Q R g d m r s g0 τ T K : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hg : 0<g) (hd : 0<d)
    (hm : 0<m) (hs : s<m) (h0 : 0<g0) (hgm : g.gcd m=g0)
    (hc : 0<c) (hT : 0<T) (hK : 0<K)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ ≤ |(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(K:ℝ)^τ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |cellCovariance θ a b a' b' Q R g d m r s g0| ≤
      (216/(K:ℝ)+6*(g:ℝ)*(T:ℝ)/(R:ℝ))/(d:ℝ) := by
  classical
  let P := (selectedBand θ a b Q m r s).filter (fun q=>g*d∣q)
  let S := (selectedBand θ a' b' R m r s).filter (fun q=>g*d∣q)
  by_cases hgd : g*d≤2*Q
  · have hdiv : g0∣g := hgm ▸ Nat.gcd_dvd_left g m
    have hdm : g0∣m := hgm ▸ Nat.gcd_dvd_right g m
    let f := fun q=>relativeResidueLabel g g0 hg h0 hdiv (slopeRemainder θ q)
    have hrect : cellCovariance θ a b a' b' Q R g d m r s g0 =
        ∑ q∈P,∑ t∈S, ((if f q=f t then (g0:ℝ)*(g:ℝ) else 0)-(g0:ℝ)^2)*
          (1/(q:ℝ))*(1/(t:ℝ)) := by
      unfold cellCovariance
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro t ht
      have hqmod := ((selectedBand_mem θ a b Q m r s q).mp (mem_filter.mp hq).1).2.2.1
      have htmod := ((selectedBand_mem θ a' b' R m r s t).mp (mem_filter.mp ht).1).2.2.1
      have hx : slopeRemainder θ q%g0=slopeRemainder θ t%g0 := by
        rw [← Nat.mod_mod_of_dvd (slopeRemainder θ q) hdm,
            ← Nat.mod_mod_of_dvd (slopeRemainder θ t) hdm,hqmod,htmod]
      have H := relativeResidueLabel_eq_iff g g0 hg h0 hdiv
          (slopeRemainder θ q) (slopeRemainder θ t) hx
      have H' : f q=f t ↔ slopeRemainder θ q%g=slopeRemainder θ t%g := H
      simp only [H']
    let A := fun i : Fin (g/g0)=>∑ q∈P,if f q=i then 1/(q:ℝ) else 0
    let B := fun i : Fin (g/g0)=>∑ t∈S,if f t=i then 1/(t:ℝ) else 0
    let Abar := ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r
    let Bbar := ((b'-a')/(g.lcm m:ℝ))*refinedInputMass R (2*R) g d m r
    have hG : (g:ℝ)=(g0:ℝ)*(Fintype.card (Fin (g/g0)):ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
    have hA : ∀ i, |A i-Abar|≤3/((g:ℝ)*(d:ℝ)) := by
      intro i
      have H := labelCellMass θ a b Q g d m r s g0 hθ hg h0 hgm i
      change A i=refinedOutputMass θ a b Q (2*Q) g d m r (outputResidue g0 s i) s at H
      rw [H]
      exact refinedCellTrivialBound θ a b Q g d m r (outputResidue g0 s i) s hQ hg hd hm ha hab hb
    have hB : ∀ i, |B i-Bbar|≤(36/(K:ℝ))/(g:ℝ)+(T:ℝ)/(R:ℝ) := by
      intro i
      have H := labelCellMass θ a' b' R g d m r s g0 hθ hg h0 hgm i
      change B i=refinedOutputMass θ a' b' R (2*R) g d m r (outputResidue g0 s i) s at H
      rw [H]
      have hi := outputResidue_lt g g0 s h0 hdiv i
      have hmod := outputResidue_mod g0 s i
      have hmod' : outputResidue g0 s i≡s [MOD g.gcd m] := by simpa only [hgm] using hmod
      have H' := refinedCellError θ a' b' c R g d m r (outputResidue g0 s i) s τ T K
        (hQ.trans_le hQR) hg hd hm (hgd.trans (Nat.mul_le_mul_left 2 hQR)) hmod' hi hs
        hc hT hK lower scale ha' hab' hb'
      exact H'.trans (by ring_nf; rfl)
    rw [hrect,rectangleConditionalCovariance]
    change |(g0:ℝ)*(g:ℝ)*(∑ i,A i*B i)-(g0:ℝ)^2*(∑ i,A i)*(∑ i,B i)|≤_
    calc
      _ ≤ 6*(36/(K:ℝ)+(g:ℝ)*((T:ℝ)/(R:ℝ)))/(d:ℝ) :=
        asymmetricResidueBound (g:ℝ) (g0:ℝ) (d:ℝ) (36/(K:ℝ)) ((T:ℝ)/(R:ℝ))
          A B Abar Bbar (by positivity) (by positivity) (by positivity) (by positivity) hG hA hB
      _ = _ := by ring
  · have hP : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have H := mem_filter.mp (show q∈(selectedBand θ a b Q m r s).filter (fun q=>g*d∣q) from hq)
      have H' := (selectedBand_mem θ a b Q m r s q).mp H.1
      have hq0 := hQ.trans_le H'.1.1
      have hle := Nat.le_of_dvd hq0 H.2
      omega
    unfold cellCovariance
    change |∑ q∈P, _|≤_
    rw [hP]
    simp
    positivity

noncomputable def pairCovAt (θ : ℝ) (g g0 q t : ℕ) : ℝ :=
  ((if slopeRemainder θ q%g=slopeRemainder θ t%g then (g0:ℝ)*(g:ℝ) else 0)
    -(g0:ℝ)^2)*(1/(q:ℝ))*(1/(t:ℝ))

noncomputable def smallBlockCovariance (θ a b a' b' : ℝ)
    (Q R G m r s : ℕ) : ℝ :=
  ∑ q∈selectedBand θ a b Q m r s,∑ t∈selectedBand θ a' b' R m r s,
    if q.gcd t≤G then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0

/-- Exact small-common-divisor part of the actual block-pair sum, not
an approximation or assumed cancellation. -/
theorem smallBlockCovarianceExpansion (θ a b a' b' : ℝ)
    (Q R G m r s : ℕ) (hQ : 0<Q) (hR : 0<R) :
    smallBlockCovariance θ a b a' b' Q R G m r s =
      ∑ i∈range G,∑ j∈range (2*Q),
        (ArithmeticFunction.moebius (j+1):ℝ)*
          (if (i+1).gcd m=r.gcd m then
            cellCovariance θ a b a' b' Q R (i+1) (j+1) m r s (r.gcd m) else 0) := by
  classical
  let P := selectedBand θ a b Q m r s
  let S := selectedBand θ a' b' R m r s
  have hP : ∀ q∈P,0<q ∧ q≤2*Q := by
    intro q hq
    have H := (selectedBand_mem θ a b Q m r s q).mp hq
    exact ⟨hQ.trans_le H.1.1,H.1.2.le⟩
  have hS : ∀ t∈S,0<t := by
    intro t ht
    exact hR.trans_le ((selectedBand_mem θ a' b' R m r s t).mp ht).1.1
  unfold smallBlockCovariance
  change (∑ q∈P,∑ t∈S,if q.gcd t≤G then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0)=_
  calc
    _ = ∑ q∈P,∑ t∈S,∑ i∈range G,
      if q.gcd t=i+1 then pairCovAt θ (i+1) (r.gcd m) q t else 0 := by
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro t ht
      have hg : 0<q.gcd t := Nat.gcd_pos_of_pos_left _ (hP q hq).1
      by_cases h : q.gcd t≤G
      · rw [if_pos h]
        have hidx : q.gcd t-1 ∈ range G := mem_range.mpr (by omega)
        rw [sum_eq_single (q.gcd t-1)]
        · have he : q.gcd t-1+1=q.gcd t := by omega
          simp [he]
        · intro i hi hne
          have H : q.gcd t≠i+1 := by omega
          simp [H]
        · intro H
          exact (H hidx).elim
      · rw [if_neg h]
        symm
        apply sum_eq_zero
        intro i hi
        have H : q.gcd t≠i+1 := by have hi' := mem_range.mp hi; omega
        simp [H]
    _ = ∑ q∈P,∑ i∈range G,∑ t∈S,
      if q.gcd t=i+1 then pairCovAt θ (i+1) (r.gcd m) q t else 0 :=
      sum_congr rfl (fun q hq=>sum_comm)
    _ = ∑ i∈range G,∑ q∈P,∑ t∈S,
      if q.gcd t=i+1 then pairCovAt θ (i+1) (r.gcd m) q t else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      by_cases hprofile : (i+1).gcd m=r.gcd m
      · simp only [hprofile,if_true]
        rw [exactGcdWeightedExpansion P S (i+1) (2*Q)
          (pairCovAt θ (i+1) (r.gcd m)) (by positivity) hP hS]
        rfl
      · have H : ∀ q∈P,∀ t∈S,q.gcd t≠i+1 := by
          intro q hq t ht he
          have hqr := ((selectedBand_mem θ a b Q m r s q).mp hq).2.1
          have htr := ((selectedBand_mem θ a' b' R m r s t).mp ht).2.1
          have H := gcdProfile q t m r hqr htr
          rw [he] at H
          exact hprofile H
        simp only [hprofile,if_false,mul_zero,sum_const_zero]
        apply sum_eq_zero
        intro q hq
        apply sum_eq_zero
        intro t ht
        simp [H q hq t ht]

/-- The actual small-gcd block sum has decay controlled by R alone.
No near/far case split, no truncation error. -/
theorem smallBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s τ T K k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K) (hD : 2*Q≤2^k-1)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ ≤ |(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(K:ℝ)^τ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |smallBlockCovariance θ a b a' b' Q R G m r s| ≤
      (k:ℝ)*((G:ℝ)*(216/(K:ℝ))+(G:ℝ)^2*(6*(T:ℝ)/(R:ℝ))) := by
  have h0 : 0<r.gcd m := Nat.gcd_pos_of_pos_right _ hm
  rw [smallBlockCovarianceExpansion θ a b a' b' Q R G m r s hQ (hQ.trans_le hQR)]
  let C := fun g d => if g.gcd m=r.gcd m then
      cellCovariance θ a b a' b' Q R g d m r s (r.gcd m) else 0
  apply asymmetricSmallGcdAggregate C G (2*Q) k (216/(K:ℝ)) (6*(T:ℝ)/(R:ℝ))
    (by positivity) (by positivity) hD
  intro g d hg hd
  dsimp [C]
  by_cases hgm : (g+1).gcd m=r.gcd m
  · rw [if_pos hgm]
    have H := cellCovarianceBound θ a b a' b' c Q R (g+1) (d+1) m r s (r.gcd m)
      τ T K hθ hQ hQR (by positivity) (by positivity) hm hs h0 hgm hc hT hK lower scale
      ha hab hb ha' hab' hb'
    push_cast at H
    exact H.trans (by ring_nf; rfl)
  · rw [if_neg hgm,abs_zero]
    positivity

noncomputable def blockPairs (θ a b a' b' : ℝ) (Q R m r s g : ℕ) : Finset (ℕ×ℕ) :=
  ((selectedBand θ a b Q m r s).product (selectedBand θ a' b' R m r s)).filter
    (fun p=>p.1≠p.2 ∧ p.1.gcd p.2=g)

noncomputable def compatibleBlockPairs (θ a b a' b' : ℝ) (Q R m r s g : ℕ) : Finset (ℕ×ℕ) :=
  (blockPairs θ a b a' b' Q R m r s g).filter
    (fun p=>slopeRemainder θ p.1%g=slopeRemainder θ p.2%g)

theorem compatiblePairDiv (θ : ℝ) (q t g : ℕ) (hθ : 0≤θ)
    (h : slopeRemainder θ q%g=slopeRemainder θ t%g) :
    (g:ℤ)∣(⌊(t:ℝ)*θ⌋-⌊(q:ℝ)*θ⌋) := by
  have H : slopeRemainder θ q≡slopeRemainder θ t [MOD g] := h
  have H' := Int.natCast_modEq_iff.mpr H
  rw [slopeRemainderExact θ q hθ,slopeRemainderExact θ t hθ] at H'
  exact Int.modEq_iff_dvd.mp H'

/-- The actual block-pair family has no more pairs than the product
of the two quotient ranges. -/
theorem blockPairCard (θ a b a' b' : ℝ) (Q R m r s g : ℕ)
    (hg : 0<g) :
    (blockPairs θ a b a' b' Q R m r s g).card≤
      ((2*Q-1)/g+1)*((2*R-1)/g+1) := by
  classical
  let P := blockPairs θ a b a' b' Q R m r s g
  let U := (range ((2*Q-1)/g+1)).product (range ((2*R-1)/g+1))
  have H : P.card≤U.card := by
    apply card_le_card_of_injOn (fun p : ℕ×ℕ=>(p.1/g,p.2/g))
    · intro p hp
      obtain ⟨hpp,hne,hgcd⟩ := mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp)
      have Hq := (selectedBand_mem θ a b Q m r s p.1).mp (mem_product.mp hpp).1
      have Ht := (selectedBand_mem θ a' b' R m r s p.2).mp (mem_product.mp hpp).2
      apply mem_product.mpr
      constructor <;> apply mem_range.mpr
      · change p.1/g < (2*Q-1)/g+1
        have h := Nat.div_le_div_right (c:=g) (show p.1≤2*Q-1 by omega : p.1≤2*Q-1)
        omega
      · change p.2/g < (2*R-1)/g+1
        have h := Nat.div_le_div_right (c:=g) (show p.2≤2*R-1 by omega : p.2≤2*R-1)
        omega
    · intro p hp v hv he
      have hpG := (mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp)).2.2
      have hvG := (mem_filter.mp (show v∈blockPairs θ a b a' b' Q R m r s g from hv)).2.2
      have hdq : g∣p.1 := hpG ▸ Nat.gcd_dvd_left p.1 p.2
      have hdt : g∣p.2 := hpG ▸ Nat.gcd_dvd_right p.1 p.2
      have hdq' : g∣v.1 := hvG ▸ Nat.gcd_dvd_left v.1 v.2
      have hdt' : g∣v.2 := hvG ▸ Nat.gcd_dvd_right v.1 v.2
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      change p.1/g=v.1/g at he1
      change p.2/g=v.2/g at he2
      apply Prod.ext
      · rw [← Nat.mul_div_cancel' hdq,← Nat.mul_div_cancel' hdq',he1]
      · rw [← Nat.mul_div_cancel' hdt,← Nat.mul_div_cancel' hdt',he2]
  simpa [P,U] using H

/-- Every genuine compatible pair embeds, after ordering its two
moduli, into the existing positive-pair return count. -/
theorem compatibleBlockPairCard (θ a b a' b' : ℝ) (Q R m r s g : ℕ)
    (hθ : 0≤θ) (hQR : Q≤R) (hg : 0<g) :
    (compatibleBlockPairs θ a b a' b' Q R m r s g).card ≤
      2*(compatiblePositivePairs ((2*Q-1)/g+1) ((2*R-1)/g+1) g θ).card := by
  classical
  let P := compatibleBlockPairs θ a b a' b' Q R m r s g
  let U := compatiblePositivePairs ((2*Q-1)/g+1) ((2*R-1)/g+1) g θ
  let f := fun p : ℕ×ℕ=> ((min p.1 p.2/g,max p.1 p.2/g),if p.1<p.2 then 0 else 1)
  have H : P.card≤(U.product (range 2)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp',hcompat⟩ := mem_filter.mp (show p∈compatibleBlockPairs θ a b a' b' Q R m r s g from hp)
      obtain ⟨hpp,hne,hgcd⟩ := mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp')
      have Hq := (selectedBand_mem θ a b Q m r s p.1).mp (mem_product.mp hpp).1
      have Ht := (selectedBand_mem θ a' b' R m r s p.2).mp (mem_product.mp hpp).2
      have hdq : g∣p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
      have hdt : g∣p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
      have hmin : min p.1 p.2<2*Q := (min_le_left _ _).trans_lt Hq.1.2
      have hmax : max p.1 p.2<2*R := max_lt (Hq.1.2.trans_le (Nat.mul_le_mul_left 2 hQR)) Ht.1.2
      have hminD : g∣min p.1 p.2 := by
        rcases le_total p.1 p.2 with H|H
        · simpa [min_eq_left H] using hdq
        · simpa [min_eq_right H] using hdt
      have hmaxD : g∣max p.1 p.2 := by
        rcases le_total p.1 p.2 with H|H
        · simpa [max_eq_right H] using hdt
        · simpa [max_eq_left H] using hdq
      have hlt : min p.1 p.2/g<max p.1 p.2/g := by
        by_contra! H
        have H' := Nat.mul_le_mul_left g H
        rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD] at H'
        omega
      have hminK : min p.1 p.2/g<(2*Q-1)/g+1 := by
        have H := Nat.div_le_div_right (c:=g) (show min p.1 p.2≤2*Q-1 by omega : min p.1 p.2≤2*Q-1)
        omega
      have hmaxN : max p.1 p.2/g<(2*R-1)/g+1 := by
        have H := Nat.div_le_div_right (c:=g) (show max p.1 p.2≤2*R-1 by omega : max p.1 p.2≤2*R-1)
        omega
      have hcomp : (g:ℤ)∣(⌊(((g*(max p.1 p.2/g):ℕ):ℝ))*θ⌋-
          ⌊(((g*(min p.1 p.2/g):ℕ):ℝ))*θ⌋) := by
        rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD]
        rcases le_total p.1 p.2 with H|H
        · rw [min_eq_left H,max_eq_right H]
          exact compatiblePairDiv θ p.1 p.2 g hθ hcompat
        · rw [min_eq_right H,max_eq_left H]
          exact compatiblePairDiv θ p.2 p.1 g hθ hcompat.symm
      apply mem_product.mpr
      refine ⟨?_,?_⟩
      · unfold f U compatiblePositivePairs
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hminK,mem_range.mpr hmaxN⟩,hlt,hcomp⟩
      · unfold f
        split_ifs <;> simp
    · intro p hp v hv he
      have hpG := (mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from (mem_filter.mp hp).1)).2.2
      have hvG := (mem_filter.mp (show v∈blockPairs θ a b a' b' Q R m r s g from (mem_filter.mp hv).1)).2.2
      have hdq : g∣p.1 := hpG ▸ Nat.gcd_dvd_left p.1 p.2
      have hdt : g∣p.2 := hpG ▸ Nat.gcd_dvd_right p.1 p.2
      have hdq' : g∣v.1 := hvG ▸ Nat.gcd_dvd_left v.1 v.2
      have hdt' : g∣v.2 := hvG ▸ Nat.gcd_dvd_right v.1 v.2
      have he1 := congrArg (fun z : (ℕ×ℕ)×ℕ=>z.1.1) he
      have he2 := congrArg (fun z : (ℕ×ℕ)×ℕ=>z.1.2) he
      have he3 := congrArg Prod.snd he
      change min p.1 p.2/g=min v.1 v.2/g at he1
      change max p.1 p.2/g=max v.1 v.2/g at he2
      change (if p.1<p.2 then (0:ℕ) else 1)=(if v.1<v.2 then (0:ℕ) else 1) at he3
      by_cases hpv : p.1<p.2
      · have hvv : v.1<v.2 := by by_contra! H; simp [hpv,not_lt.mpr H] at he3
        rw [min_eq_left hpv.le,min_eq_left hvv.le] at he1
        rw [max_eq_right hpv.le,max_eq_right hvv.le] at he2
        apply Prod.ext
        · rw [← Nat.mul_div_cancel' hdq,← Nat.mul_div_cancel' hdq',he1]
        · rw [← Nat.mul_div_cancel' hdt,← Nat.mul_div_cancel' hdt',he2]
      · have hvv : ¬v.1<v.2 := by by_contra! H; simp [hpv,H] at he3
        rw [min_eq_right (not_lt.mp hpv),min_eq_right (not_lt.mp hvv)] at he1
        rw [max_eq_left (not_lt.mp hpv),max_eq_left (not_lt.mp hvv)] at he2
        apply Prod.ext
        · rw [← Nat.mul_div_cancel' hdq,← Nat.mul_div_cancel' hdq',he2]
        · rw [← Nat.mul_div_cancel' hdt,← Nat.mul_div_cancel' hdt',he1]
  simpa [P,U,Nat.mul_comm] using H

/-- Compatibility forces an arithmetic upper bound on a nonempty
gcd fibre, including pairs in either order. -/
theorem compatibleBlockGcdPower (θ a b a' b' c : ℝ) (Q R m r s g τ : ℕ)
    (hθ : 0≤θ) (hQR : Q≤R) (hg : 0<g) (hc : 0<c)
    (lower : ∀ (d : ℕ) (p : ℤ), 0<d → c/(d:ℝ)^τ≤|(d:ℝ)*θ-(p:ℝ)|)
    (hne : (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty) :
    c*(g:ℝ)^(τ+1)≤(2*(R:ℝ))^τ := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp',hcompat⟩ := mem_filter.mp (show p∈compatibleBlockPairs θ a b a' b' Q R m r s g from hp)
  obtain ⟨hpp,hne',hgcd⟩ := mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp')
  have Hq := (selectedBand_mem θ a b Q m r s p.1).mp (mem_product.mp hpp).1
  have Ht := (selectedBand_mem θ a' b' R m r s p.2).mp (mem_product.mp hpp).2
  have hdq : g∣p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
  have hdt : g∣p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
  have hminD : g∣min p.1 p.2 := by
    rcases le_total p.1 p.2 with H|H
    · simpa [min_eq_left H] using hdq
    · simpa [min_eq_right H] using hdt
  have hmaxD : g∣max p.1 p.2 := by
    rcases le_total p.1 p.2 with H|H
    · simpa [max_eq_right H] using hdt
    · simpa [max_eq_left H] using hdq
  have hlt : min p.1 p.2/g<max p.1 p.2/g := by
    by_contra! H
    have H' := Nat.mul_le_mul_left g H
    rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD] at H'
    omega
  have hR : g*(max p.1 p.2/g)≤2*R := by
    rw [Nat.mul_div_cancel' hmaxD]
    exact max_le (Hq.1.2.le.trans (Nat.mul_le_mul_left 2 hQR)) Ht.1.2.le
  apply compatibleGcdPower θ c τ g (min p.1 p.2/g) (max p.1 p.2/g) R hg hlt hR hc
    (fun d hd p=>lower d p hd)
  rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD]
  rcases le_total p.1 p.2 with H|H
  · rw [min_eq_left H,max_eq_right H]
    exact compatiblePairDiv θ p.1 p.2 g hθ hcompat
  · rw [min_eq_right H,max_eq_left H]
    exact compatiblePairDiv θ p.2 p.1 g hθ hcompat.symm

theorem quotientRangeBound (Q g : ℕ) (hg : 0<g) (hgd : g≤2*Q) :
    (((2*Q-1)/g+1 : ℕ):ℝ)≤4*(Q:ℝ)/(g:ℝ) := by
  apply (le_div_iff₀ (by positivity)).2
  have H : ((2*Q-1)/g+1)*g≤4*Q := by
    rw [Nat.add_mul,Nat.one_mul]
    have H := Nat.div_mul_le_self (2*Q-1) g
    omega
  exact_mod_cast H

noncomputable def gcdJointMass (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ) : ℝ :=
  ∑ p∈compatibleBlockPairs θ a b a' b' Q R m r s g,
    (g0:ℝ)*(g:ℝ)/((p.1:ℝ)*(p.2:ℝ))

noncomputable def gcdProductMass (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ) : ℝ :=
  ∑ p∈blockPairs θ a b a' b' Q R m r s g,
    (g0:ℝ)^2/((p.1:ℝ)*(p.2:ℝ))

theorem gcdJointMassNonneg (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ) :
    0≤gcdJointMass θ a b a' b' Q R m r s g g0 := by
  unfold gcdJointMass
  exact sum_nonneg (fun _ _=>by positivity)

theorem gcdProductMassNonneg (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ) :
    0≤gcdProductMass θ a b a' b' Q R m r s g g0 := by
  unfold gcdProductMass
  exact sum_nonneg (fun _ _=>by positivity)

/-- Count the compatible joint term using the actual integer pair set,
with a single global discrepancy cutoff T,M. -/
theorem gcdJointMassBound (θ a b a' b' c : ℝ)
    (Q R m r s g g0 τ T M : ℕ) (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R)
    (hg : 0<g) (hgd : g≤2*Q) (hc : 0<c) (hT : 0<T) (hM : 0<M)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(M:ℝ)^τ) :
    gcdJointMass θ a b a' b' Q R m r s g g0 ≤
      64*(g0:ℝ)/(g:ℝ)^2+384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
        16*(g0:ℝ)*(T:ℝ)/(R:ℝ) := by
  classical
  have hR : 0<R := hQ.trans_le hQR
  let K := (2*Q-1)/g+1
  let N := (2*R-1)/g+1
  let P := compatibleBlockPairs θ a b a' b' Q R m r s g
  have hk := quotientRangeBound Q g hg hgd
  have hn := quotientRangeBound R g hg (hgd.trans (Nat.mul_le_mul_left 2 hQR))
  have hcard : (P.card:ℝ)≤2*((compatiblePositivePairs K N g θ).card:ℝ) := by
    exact_mod_cast compatibleBlockPairCard θ a b a' b' Q R m r s g hθ hQR hg
  have hcount := compatiblePairBound θ c τ T M K N g hg hc hT hM lower scale
  have hbound : (P.card:ℝ)≤2*(4*(Q:ℝ)/(g:ℝ))*
      (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ)) := by
    change (K:ℝ)≤4*(Q:ℝ)/(g:ℝ) at hk
    change (N:ℝ)≤4*(R:ℝ)/(g:ℝ) at hn
    calc
      _ ≤ 2*((K:ℝ)*(2*(N:ℝ)/(g:ℝ)+12*(N:ℝ)/(M:ℝ)+2*(T:ℝ))) :=
        hcard.trans (mul_le_mul_of_nonneg_left hcount (by norm_num))
      _ ≤ 2*((4*(Q:ℝ)/(g:ℝ))*
          (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul hk _ (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  change ∑ p∈P,(g0:ℝ)*(g:ℝ)/((p.1:ℝ)*(p.2:ℝ))≤_
  calc
    _ ≤ ∑ _p∈P,(g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have H := (mem_filter.mp (show p∈compatibleBlockPairs θ a b a' b' Q R m r s g from hp)).1
      have Hp := mem_product.mp (mem_filter.mp H).1
      have hq := ((selectedBand_mem θ a b Q m r s p.1).mp Hp.1).1.1
      have ht := ((selectedBand_mem θ a' b' R m r s p.2).mp Hp.2).1.1
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr <;> exact_mod_cast (by assumption)
    _ = (P.card:ℝ)*((g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ))) := by simp
    _ ≤ (2*(4*(Q:ℝ)/(g:ℝ))*
      (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ)))*
        ((g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ))) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by
      have hg' : (g:ℝ)≠0 := by positivity
      have hM' : (M:ℝ)≠0 := by positivity
      have hQ' : (Q:ℝ)≠0 := by positivity
      have hR' : (R:ℝ)≠0 := by positivity
      field_simp
      ring

theorem gcdProductMassBound (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ)
    (hQ : 0<Q) (hQR : Q≤R) (hg : 0<g) (hgd : g≤2*Q) :
    gcdProductMass θ a b a' b' Q R m r s g g0 ≤16*(g0:ℝ)^2/(g:ℝ)^2 := by
  classical
  have hR : 0<R := hQ.trans_le hQR
  let P := blockPairs θ a b a' b' Q R m r s g
  have hcard : (P.card:ℝ)≤(((2*Q-1)/g+1:ℕ):ℝ)*(((2*R-1)/g+1:ℕ):ℝ) := by
    exact_mod_cast blockPairCard θ a b a' b' Q R m r s g hg
  have hk := quotientRangeBound Q g hg hgd
  have hn := quotientRangeBound R g hg (hgd.trans (Nat.mul_le_mul_left 2 hQR))
  have hbound := hcard.trans (mul_le_mul hk hn (by positivity) (by positivity))
  change ∑ p∈P,(g0:ℝ)^2/((p.1:ℝ)*(p.2:ℝ))≤_
  calc
    _ ≤ ∑ _p∈P,(g0:ℝ)^2/((Q:ℝ)*(R:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have Hp := mem_product.mp (mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp)).1
      have hq := ((selectedBand_mem θ a b Q m r s p.1).mp Hp.1).1.1
      have ht := ((selectedBand_mem θ a' b' R m r s p.2).mp Hp.2).1.1
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr <;> exact_mod_cast (by assumption)
    _ = (P.card:ℝ)*((g0:ℝ)^2/((Q:ℝ)*(R:ℝ))) := by simp
    _ ≤ (4*(Q:ℝ)/(g:ℝ))*(4*(R:ℝ)/(g:ℝ))*((g0:ℝ)^2/((Q:ℝ)*(R:ℝ))) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by
      have hg' : (g:ℝ)≠0 := by positivity
      have hQ' : (Q:ℝ)≠0 := by positivity
      have hR' : (R:ℝ)≠0 := by positivity
      field_simp
      ring

/-- At each exact gcd, the joint and marginal masses reconstruct the
off-diagonal signed covariance, with no absolute-value loss yet. -/
theorem gcdPairMassIdentity (θ a b a' b' : ℝ) (Q R m r s g g0 : ℕ) :
    (∑ p∈blockPairs θ a b a' b' Q R m r s g,pairCovAt θ g g0 p.1 p.2) =
      gcdJointMass θ a b a' b' Q R m r s g g0 -
      gcdProductMass θ a b a' b' Q R m r s g g0 := by
  classical
  unfold gcdJointMass gcdProductMass compatibleBlockPairs
  rw [Finset.sum_filter,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  unfold pairCovAt
  split_ifs <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring

noncomputable def offBlockCovariance (θ a b a' b' : ℝ) (Q R m r s : ℕ) : ℝ :=
  ∑ q∈selectedBand θ a b Q m r s,∑ t∈selectedBand θ a' b' R m r s,
    if q≠t then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0

/-- Exact decomposition into the small-gcd sum plus all large fibres.
The hypothesis on diagonals holds for distinct dyadic blocks and for
a same-block cutoff G<Q. -/
theorem offBlockCovarianceSplit (θ a b a' b' : ℝ) (Q R m r s G : ℕ)
    (hQ : 0<Q) (hR : 0<R)
    (hdiag : ∀ q∈selectedBand θ a b Q m r s,
      q∈selectedBand θ a' b' R m r s → G<q) :
    offBlockCovariance θ a b a' b' Q R m r s =
      smallBlockCovariance θ a b a' b' Q R G m r s+
      ∑ g∈Ico (G+1) (2*Q+1),
        (gcdJointMass θ a b a' b' Q R m r s g (r.gcd m)-
         gcdProductMass θ a b a' b' Q R m r s g (r.gcd m)) := by
  classical
  let P := selectedBand θ a b Q m r s
  let S := selectedBand θ a' b' R m r s
  let D := Ico (G+1) (2*Q+1)
  have he : ∀ q∈P,∀ t∈S,
      (if q≠t then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0) =
      (if q.gcd t≤G then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0)+
      ∑ g∈D, if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0 := by
    intro q hq t ht
    have hq0 := hQ.trans_le ((selectedBand_mem θ a b Q m r s q).mp hq).1.1
    have hq2 := ((selectedBand_mem θ a b Q m r s q).mp hq).1.2
    have hgd := Nat.le_of_dvd hq0 (Nat.gcd_dvd_left q t)
    by_cases hqt : q=t
    · subst t
      have H := hdiag q hq ht
      have hbad : ¬q≤G := not_le.mpr H
      simp [hbad]
    · rw [if_pos hqt]
      by_cases hsmall : q.gcd t≤G
      · rw [if_pos hsmall]
        have hzero : ∑ g∈D, (if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0)=0 := by
          apply sum_eq_zero
          intro g hg
          have hg' := (mem_Ico.mp hg).1
          have he' : q.gcd t≠g := by omega
          simp [he']
        rw [hzero,add_zero]
      · rw [if_neg hsmall,zero_add]
        have hmem : q.gcd t∈D := mem_Ico.mpr ⟨by omega,by omega⟩
        rw [sum_eq_single (q.gcd t)]
        · simp [hqt]
        · intro g hg hne
          have he' : q.gcd t≠g := Ne.symm hne
          simp [he']
        · intro hn
          exact (hn hmem).elim
  unfold offBlockCovariance smallBlockCovariance
  change (∑ q∈P,∑ t∈S,_)=(∑ q∈P,∑ t∈S,_)+_
  calc
    _ = ∑ q∈P,∑ t∈S,
      ((if q.gcd t≤G then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0)+
      ∑ g∈D,if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0) :=
      sum_congr rfl (fun q hq=>sum_congr rfl (he q hq))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      have hswap : (∑ q∈P,∑ t∈S,∑ g∈D,
        if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0) =
        ∑ g∈D,∑ q∈P,∑ t∈S,
          if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0 := by
        calc
          _ = ∑ q∈P,∑ g∈D,∑ t∈S,
            if q≠t ∧ q.gcd t=g then pairCovAt θ g (r.gcd m) q t else 0 :=
              sum_congr rfl (fun _ _=>sum_comm)
          _ = _ := sum_comm
      rw [hswap]
      apply sum_congr rfl
      intro g hg
      rw [← gcdPairMassIdentity]
      unfold blockPairs
      rw [Finset.sum_filter]
      exact (Finset.sum_product' P S _).symm

/-- A telescoping bound for the tail of reciprocal squares. -/
theorem inverseSquareTailBound (G N : ℕ) (hG : 0<G) :
    ∑ i∈range N,1/((G:ℝ)+(i:ℝ)+1)^2 ≤ 1/(G:ℝ)-1/((G:ℝ)+(N:ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have hpos : 0<(G:ℝ)+(N:ℝ) := by positivity
    have hstep : 1/((G:ℝ)+(N:ℝ)+1)^2≤
      1/((G:ℝ)+(N:ℝ))-1/((G:ℝ)+(N:ℝ)+1) := by
        field_simp
        nlinarith only [hpos]
    rw [show (G:ℝ)+((N:ℝ)+1)=(G:ℝ)+(N:ℝ)+1 by ring]
    linarith only [ih,hstep]

theorem inverseSquareIcoBound (G D : ℕ) (hG : 0<G) :
    ∑ g∈Ico (G+1) (D+1),1/(g:ℝ)^2≤1/(G:ℝ) := by
  rw [sum_Ico_eq_sum_range]
  have H := inverseSquareTailBound G (D+1-(G+1)) hG
  calc
    _ = ∑ i∈range (D+1-(G+1)),1/((G:ℝ)+(i:ℝ)+1)^2 := by
      apply sum_congr rfl
      intro i hi
      push_cast
      ring
    _ ≤ _ := H.trans (sub_le_self _ (by positivity))

/-- Harmonic weights on any subinterval of [1,2^k) are bounded by k. -/
theorem harmonicIcoBound (G D k : ℕ) (hD : D≤2^k-1) :
    ∑ g∈Ico (G+1) (D+1),1/(g:ℝ)≤(k:ℝ) := by
  calc
    _ ≤ ∑ g∈Ico (1:ℕ) (2^k),1/(g:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro g hg
        have H := mem_Ico.mp hg
        apply mem_Ico.mpr
        omega
      · intros
        positivity
    _ = ∑ d∈range (2^k-1),1/((d:ℝ)+1) := by
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro i hi
      push_cast
      ring
    _ ≤ _ := harmonicDyadicBound k

/-- Sum the large-gcd remainder on the actual selected blocks. A
uniform large-gcd cutoff B suffices, with only harmonic cost in g. -/
theorem largeBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s g0 τ T M B k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hG : 0<G)
    (hc : 0<c) (hT : 0<T) (hM : 0<M) (hD : 2*Q≤2^k-1)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(M:ℝ)^τ)
    (hcap : ∀ g : ℕ, c*(g:ℝ)^(τ+1)≤(2*(R:ℝ))^τ → g≤B) :
    |∑ g∈Ico (G+1) (2*Q+1),
        (gcdJointMass θ a b a' b' Q R m r s g g0-
         gcdProductMass θ a b a' b' Q R m r s g g0)| ≤
      (64*(g0:ℝ)+16*(g0:ℝ)^2)/(G:ℝ)+384*(g0:ℝ)*(k:ℝ)/(M:ℝ)+
        16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) := by
  classical
  let D := Ico (G+1) (2*Q+1)
  let J := fun g=>gcdJointMass θ a b a' b' Q R m r s g g0
  let V := fun g=>gcdProductMass θ a b a' b' Q R m r s g g0
  have hJ : ∀ g∈D,J g≤64*(g0:ℝ)/(g:ℝ)^2+
      384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
      (if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0) := by
    intro g hg
    have H := mem_Ico.mp hg
    have hg0 : 0<g := by omega
    have hgd : g≤2*Q := by omega
    by_cases hB : g≤B
    · rw [if_pos hB]
      exact gcdJointMassBound θ a b a' b' c Q R m r s g g0 τ T M hθ hQ hQR hg0 hgd hc hT hM lower scale
    · have hz : ¬ (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty := by
        intro hn
        exact hB (hcap g (compatibleBlockGcdPower θ a b a' b' c Q R m r s g τ hθ hQR hg0 hc lower hn))
      rw [Finset.not_nonempty_iff_eq_empty] at hz
      simp [J,gcdJointMass,hz,hB]
      positivity
  have hV : ∀ g∈D,V g≤16*(g0:ℝ)^2/(g:ℝ)^2 := by
    intro g hg
    have H := mem_Ico.mp hg
    exact gcdProductMassBound θ a b a' b' Q R m r s g g0 hQ hQR (by omega) (by omega)
  have hSq := inverseSquareIcoBound G (2*Q) hG
  have hH := harmonicIcoBound G (2*Q) k hD
  have hcount : (D.filter (fun g=>g≤B)).card≤B := by
    have H : D.filter (fun g=>g≤B)⊆Icc 1 B := by
      intro g hg
      have H := mem_filter.mp hg
      have H' := mem_Ico.mp H.1
      exact mem_Icc.mpr ⟨by omega,H.2⟩
    simpa using card_le_card H
  have hcountR : ((D.filter (fun g=>g≤B)).card:ℝ)≤B := by exact_mod_cast hcount
  have hsum : (∑ g∈D,if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0)≤
      16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) := by
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (B:ℝ)*(16*(g0:ℝ)*(T:ℝ)/(R:ℝ)) :=
        mul_le_mul_of_nonneg_right hcountR (by positivity)
      _ = _ := by ring
  change |∑ g∈D,(J g-V g)|≤_
  calc
    _ ≤ ∑ g∈D,|J g-V g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g∈D,(J g+V g) := by
      apply sum_le_sum
      intro g hg
      rw [abs_le]
      constructor <;>
        linarith [gcdJointMassNonneg θ a b a' b' Q R m r s g g0,
          gcdProductMassNonneg θ a b a' b' Q R m r s g g0]
    _ ≤ ∑ g∈D, ((64*(g0:ℝ)/(g:ℝ)^2+
      384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
      (if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0))+16*(g0:ℝ)^2/(g:ℝ)^2) :=
      sum_le_sum (fun g hg=>add_le_add (hJ g hg) (hV g hg))
    _ = (64*(g0:ℝ)+16*(g0:ℝ)^2)*(∑ g∈D,1/(g:ℝ)^2)+
      (384*(g0:ℝ)/(M:ℝ))*(∑ g∈D,1/(g:ℝ))+
      (∑ g∈D,if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0) := by
        simp only [div_eq_mul_inv,mul_inv_rev,one_mul,Finset.sum_add_distrib,← Finset.mul_sum]
        ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hSq (show 0≤64*(g0:ℝ)+16*(g0:ℝ)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hH (show 0≤384*(g0:ℝ)/(M:ℝ) by positivity)
      change _ ≤ _
      calc
        _ ≤ (64*(g0:ℝ)+16*(g0:ℝ)^2)*(1/(G:ℝ))+
          (384*(g0:ℝ)/(M:ℝ))*(k:ℝ)+16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) :=
            add_le_add (add_le_add h1 h2) hsum
        _ = _ := by ring

/-- Combined quantitative off-diagonal block covariance theorem. -/
theorem unifiedOffBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s τ T K T' M B k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hG : 0<G) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K) (hT' : 0<T') (hM : 0<M) (hD : 2*Q≤2^k-1)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (scale : 1/((T:ℝ)+1)<c/(K:ℝ)^τ)
    (scale' : 1/((T':ℝ)+1)<c/(M:ℝ)^τ)
    (hcap : ∀ g : ℕ, c*(g:ℝ)^(τ+1)≤(2*(R:ℝ))^τ → g≤B)
    (hdiag : ∀ q∈selectedBand θ a b Q m r s,
      q∈selectedBand θ a' b' R m r s → G<q)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |offBlockCovariance θ a b a' b' Q R m r s|≤
      (k:ℝ)*((G:ℝ)*(216/(K:ℝ))+(G:ℝ)^2*(6*(T:ℝ)/(R:ℝ)))+
      ((64*(r.gcd m:ℝ)+16*(r.gcd m:ℝ)^2)/(G:ℝ)+
        384*(r.gcd m:ℝ)*(k:ℝ)/(M:ℝ)+
        16*(r.gcd m:ℝ)*(T':ℝ)*(B:ℝ)/(R:ℝ)) := by
  rw [offBlockCovarianceSplit θ a b a' b' Q R m r s G hQ (hQ.trans_le hQR) hdiag]
  exact (abs_add_le _ _).trans (add_le_add
    (smallBlockCovarianceBound θ a b a' b' c Q R G m r s τ T K k
      hθ hQ hQR hm hs hc hT hK hD lower scale ha hab hb ha' hab' hb')
    (largeBlockCovarianceBound θ a b a' b' c Q R G m r s (r.gcd m) τ T' M B k
      hθ hQ hQR hG hc hT' hM hD lower scale' hcap))

#print axioms largeBlockCovarianceBound
#print axioms unifiedOffBlockCovarianceBound

#print axioms gcdPairMassIdentity
#print axioms offBlockCovarianceSplit
#print axioms inverseSquareTailBound
#print axioms inverseSquareIcoBound
#print axioms harmonicIcoBound

#print axioms compatibleBlockGcdPower
#print axioms quotientRangeBound
#print axioms gcdJointMassBound
#print axioms gcdProductMassBound

#print axioms compatiblePairDiv
#print axioms blockPairCard
#print axioms compatibleBlockPairCard

#print axioms gcdProfile
#print axioms relativeResidueLabel_eq_iff
#print axioms outputResidue_lt
#print axioms outputResidue_mod
#print axioms relativeResidueLabel_eq_index
#print axioms rectangleConditionalCovariance
#print axioms labelCellMass
#print axioms cellCovarianceBound
#print axioms smallBlockCovarianceExpansion
#print axioms smallBlockCovarianceBound
end ShrinkingBands

open Finset Filter Topology
namespace ShrinkingBands

theorem dyadicOffBlockCovarianceBound (θ a b a' b' c : ℝ)
    (j k u m r s τ : ℕ)
    (hθ : 0≤θ) (hjk : j≤k) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hτ : 1≤τ) (hu : 1≤u) (hku : 16*τ*(τ+1)*u≤k)
    (hcut : 1≤c*(2:ℝ)^u)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |offBlockCovariance θ a b a' b' (2^j) (2^k) m r s|≤
      ((k:ℝ)+2)*(222+464*(m:ℝ)+16*(m:ℝ)^2)/(2:ℝ)^u := by
  let Q : ℕ := 2^j
  let R : ℕ := 2^k
  let G : ℕ := 2^u
  let K : ℕ := 2^(4*u)
  let T : ℕ := 2^(8*τ*u)
  let M : ℕ := 2^u
  let T' : ℕ := 2^(2*τ*u)
  let B : ℕ := 2^(k-4*τ*u)
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hQR : Q≤R := by dsimp [Q,R]; exact Nat.pow_le_pow_right (by norm_num) hjk
  have hG : 0<G := by dsimp [G]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hT' : 0<T' := by dsimp [T']; positivity
  have hprodτ : τ≤τ*(τ+1)*u := by
    calc
      _ ≤ τ*(τ+1) := by nlinarith
      _ ≤ _ := by simpa using Nat.mul_le_mul_left (τ*(τ+1)) hu
  have hprodu : u≤τ*(τ+1)*u := by
    have H : 1≤τ*(τ+1) := by
      have hp : 0<τ*(τ+1) := by positivity
      omega
    simpa using Nat.mul_le_mul_right u H
  have h4 : 4*τ*u*(τ+1)+τ+u≤k := by nlinarith only [hprodτ,hprodu,hku]
  have hsmallScale : 4*τ*(4*u)≤k := by
    have H := Nat.mul_le_mul_right (16*τ*u) (show 1≤τ+1 by omega)
    nlinarith only [H,hku]
  have hlargeScale : 4*τ*u≤k := by nlinarith only [hsmallScale]
  have hk0 : u<k := by nlinarith only [hlargeScale,hτ,hu]
  have huτ : u≤τ*u := by simpa using Nat.mul_le_mul_right u hτ
  have hcutSmall : 1≤c*(2:ℝ)^(τ*(4*u)) := by
    apply hcut.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply pow_le_pow_right₀ (by norm_num)
    exact huτ.trans (Nat.mul_le_mul_left τ (by omega))
  have hcutLarge : 1≤c*(2:ℝ)^(τ*u) := by
    apply hcut.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) huτ) hc.le
  have hS := unitStepScale c τ (4*u) k hc hτ hsmallScale hcutSmall
  have hS' := unitStepScale c τ u k hc hτ hlargeScale hcutLarge
  have hscale : 1/((T:ℝ)+1)<c/(K:ℝ)^τ := by
    dsimp [T,K]
    have H := hS.2.2.2.1
    simpa [show 2*τ*(4*u)=8*τ*u by ring] using H
  have hscale' : 1/((T':ℝ)+1)<c/(M:ℝ)^τ := hS'.2.2.2.1
  have hD : 2*Q≤2^(k+2)-1 := by
    have H : 2^(k+2)=4*R := by dsimp [R]; rw [pow_add]; norm_num; ring
    rw [H]
    have hR : 0<R := hQ.trans_le hQR
    omega
  have hcap : ∀ g : ℕ, c*(g:ℝ)^(τ+1)≤(2*(R:ℝ))^τ → g≤B := by
    intro g hg
    have hexp : τ*(k+1)+u≤(k-4*τ*u)*(τ+1) := by
      rw [Nat.sub_mul]
      apply Nat.le_sub_of_add_le
      calc
        _ = τ*k+(4*τ*u*(τ+1)+τ+u) := by ring
        _ ≤ τ*k+k := Nat.add_le_add_left h4 _
        _ = _ := by ring
    have hBR : (2*(R:ℝ))^τ≤c*(B:ℝ)^(τ+1) := by
      dsimp [R,B]
      push_cast
      rw [← pow_succ' (2:ℝ) k,← pow_mul,← pow_mul]
      calc
        _ ≤ (2:ℝ)^((k+1)*τ)*(c*(2:ℝ)^u) := by
          nth_rw 1 [← mul_one ((2:ℝ)^((k+1)*τ))]
          gcongr
        _ = c*(2:ℝ)^((k+1)*τ+u) := by rw [pow_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          apply pow_le_pow_right₀ (by norm_num)
          simpa [Nat.mul_comm (k+1) τ] using hexp
    by_contra! h
    have hgB : (B:ℝ)<g := by exact_mod_cast h
    have hpow := pow_lt_pow_left₀ hgB (by positivity) (by omega : τ+1≠0)
    exact (not_lt_of_ge (hg.trans hBR)) (mul_lt_mul_of_pos_left hpow hc)
  have hdiag : ∀ q∈selectedBand θ a b Q m r s,
      q∈selectedBand θ a' b' R m r s → G<q := by
    intro q hq ht
    have Hq := (selectedBand_mem θ a b Q m r s q).mp hq
    have Ht := (selectedBand_mem θ a' b' R m r s q).mp ht
    by_cases he : j=k
    · have hGR : G<R := by dsimp [G,R]; exact Nat.pow_lt_pow_right (by norm_num) hk0
      exact hGR.trans_le Ht.1.1
    · have H : 2*Q≤R := by
        dsimp [Q,R]
        rw [← pow_succ' (2:ℕ) j]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have H := unifiedOffBlockCovarianceBound θ a b a' b' c Q R G m r s τ T K T' M B (k+2)
    hθ hQ hQR hG hm hs hc hT hK hT' hM hD lower hscale hscale' hcap hdiag ha hab hb ha' hab' hb'
  apply H.trans
  have hGK : (G:ℝ)/(K:ℝ)≤1/(G:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    dsimp [G,K]
    push_cast
    rw [← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hGTR : (G:ℝ)^2*(T:ℝ)/(R:ℝ)≤1/(G:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    dsimp [G,T,R]
    push_cast
    rw [← pow_mul,← pow_add,← pow_add,one_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith only [hku,hτ,hu,hprodu]
  have hTBR : (T':ℝ)*(B:ℝ)/(R:ℝ)≤1/(G:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    dsimp [T',B,R,G]
    push_cast
    rw [← pow_add,← pow_add,one_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have H := Nat.sub_add_cancel hlargeScale
    nlinarith only [H,huτ]
  have hm0 : (r.gcd m:ℝ)≤m := by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_right r m)
  have h1 : (G:ℝ)*(216/(K:ℝ))≤216/(G:ℝ) := by
    calc
      _ = 216*((G:ℝ)/(K:ℝ)) := by ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hGK (show (0:ℝ)≤216 by norm_num)
  have h2 : (G:ℝ)^2*(6*(T:ℝ)/(R:ℝ))≤6/(G:ℝ) := by
    calc
      _ = 6*((G:ℝ)^2*(T:ℝ)/(R:ℝ)) := by ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hGTR (show (0:ℝ)≤6 by norm_num)
  have h3 : (64*(r.gcd m:ℝ)+16*(r.gcd m:ℝ)^2)/(G:ℝ)
      ≤ (64*(m:ℝ)+16*(m:ℝ)^2)/(G:ℝ) := by gcongr
  have h4' : 384*(r.gcd m:ℝ)*((k+2:ℕ):ℝ)/(M:ℝ)
      ≤384*(m:ℝ)*((k:ℝ)+2)/(G:ℝ) := by
    have he : (M:ℝ)=(G:ℝ) := rfl
    rw [he]
    push_cast
    gcongr
  have h5 : 16*(r.gcd m:ℝ)*(T':ℝ)*(B:ℝ)/(R:ℝ)≤16*(m:ℝ)/(G:ℝ) := by
    calc
      _ = (16*(r.gcd m:ℝ))*((T':ℝ)*(B:ℝ)/(R:ℝ)) := by ring
      _ ≤ (16*(m:ℝ))*(1/(G:ℝ)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ((k+2:ℕ):ℝ)*(216/(G:ℝ)+6/(G:ℝ))+
      ((64*(m:ℝ)+16*(m:ℝ)^2)/(G:ℝ)+384*(m:ℝ)*((k:ℝ)+2)/(G:ℝ)+16*(m:ℝ)/(G:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
        (add_le_add (add_le_add h3 h4') h5)
    _ ≤ _ := by
      dsimp [G]
      push_cast
      field_simp
      nlinarith

theorem groupedSeqIdentity (L n : ℕ) (hL : 0<L) (f : ℕ→ℝ) :
    ∑ j∈range (L*n),f (j/L)=(L:ℝ)*(∑ i∈range n,f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _i∈range L,f n := by
        apply sum_congr rfl
        intro i hi
        have he : (L*n+i)/L=n := by
          rw [Nat.add_comm,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
        rw [he]
      _ = _ := by simp

theorem summableGroupedSeq (L : ℕ) (hL : 0<L) (f : ℕ→ℝ)
    (hf : Summable f) (hn : ∀ i,0≤f i) : Summable (fun i=>f (i/L)) := by
  apply summable_of_sum_range_le (c:=(L:ℝ)*∑' i,f i) (fun i=>hn _)
  intro n
  have hle : n≤L*n := by simpa using Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr hL.ne')
  calc
    _ ≤ ∑ i∈range (L*n),f (i/L) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun i _ _=>hn _)
    _ = (L:ℝ)*(∑ i∈range n,f i) := groupedSeqIdentity L n hL f
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun i _=>hn i)) (by positivity)

theorem summableGroupedQuadratic (L : ℕ) (hL : 0<L) :
    Summable (fun k : ℕ=>((k:ℝ)+2)^2*(1/2:ℝ)^(k/L)) := by
  let f := fun u : ℕ=>((u:ℝ)+1)^2*(1/2:ℝ)^u
  have hf : Summable f := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 0 (r:=(1/2:ℝ)) (by norm_num)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=(1/2:ℝ)) (by norm_num)
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 (r:=(1/2:ℝ)) (by norm_num)
    have H := (h2.add (h1.mul_left 2)).add h0
    apply H.congr
    intro i
    dsimp [f]
    ring
  have hg := (summableGroupedSeq L hL f hf (fun _=>by dsimp [f]; positivity)).mul_left (((L:ℝ)+2)^2)
  apply hg.of_nonneg_of_le (fun _=>by positivity)
  intro k
  let u := k/L
  have H := Nat.div_add_mod k L
  have Hr := Nat.mod_lt k hL
  have hku : k+2≤(L+2)*(u+1) := by
    change L*u+k%L=k at H
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  have hkuR : (k:ℝ)+2≤((L:ℝ)+2)*((u:ℝ)+1) := by exact_mod_cast hku
  dsimp [f]
  change ((k:ℝ)+2)^2*(1/2:ℝ)^u≤((L:ℝ)+2)^2*(((u:ℝ)+1)^2*(1/2:ℝ)^u)
  calc
    _ ≤ (((L:ℝ)+2)*((u:ℝ)+1))^2*(1/2:ℝ)^u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkuR _) (by positivity)
    _ = _ := by ring

/-- The absolute sum of the actual upper-triangular off-diagonal block
covariances is finite. Only the finite-type assumption is used here. -/
theorem summableOffBlockRows (θ c : ℝ) (τ m r s : ℕ)
    (a b : ℕ→ℝ) (hθ : 0≤θ) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    Summable (fun k : ℕ=>∑ j∈range (k+1),
      |offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s|) := by
  let L := 16*τ*(τ+1)
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨u0,hu0⟩ := pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ)<2)
  let J := L*max 1 u0
  let row := fun k=>∑ j∈range (k+1),
      |offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s|
  let E := fun k : ℕ=> (222+464*(m:ℝ)+16*(m:ℝ)^2)*(((k:ℝ)+2)^2*(1/2:ℝ)^(k/L))
  have hE : Summable E := (summableGroupedQuadratic L hL).mul_left _
  have htail : ∀ k≥J, row k≤E k := by
    intro k hk
    let u := k/L
    have hu : max 1 u0≤u := (Nat.le_div_iff_mul_le hL).mpr (by simpa [J,u,Nat.mul_comm] using hk)
    have hku : L*u≤k := by simpa [u,Nat.mul_comm] using Nat.div_mul_le_self k L
    have hcut : 1≤c*(2:ℝ)^u := by
      have hc0 : 1<c*(2:ℝ)^u0 := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hu0
      exact hc0.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hu)) hc.le)
    change ∑ j∈range (k+1),_≤E k
    calc
      _ ≤ ∑ _j∈range (k+1),((k:ℝ)+2)*(222+464*(m:ℝ)+16*(m:ℝ)^2)/(2:ℝ)^u := by
        apply sum_le_sum
        intro j hj
        exact dyadicOffBlockCovarianceBound θ (a j) (b j) (a k) (b k) c j k u m r s τ
          hθ (by have H := mem_range.mp hj; omega) hm hs hc hτ ((le_max_left _ _).trans hu)
          hku hcut lower (hi j).1 (hi j).2.1 (hi j).2.2 (hi k).1 (hi k).2.1 (hi k).2.2
      _ = ((k:ℝ)+1)*(((k:ℝ)+2)*(222+464*(m:ℝ)+16*(m:ℝ)^2)/(2:ℝ)^u) := by simp [nsmul_eq_mul]
      _ ≤ ((k:ℝ)+2)*(((k:ℝ)+2)*(222+464*(m:ℝ)+16*(m:ℝ)^2)/(2:ℝ)^u) := by gcongr; linarith
      _ = E k := by
        dsimp [E,u]
        rw [one_div_pow]
        ring
  have hshift : Summable (fun n=>row (n+J)) := by
    apply ((summable_nat_add_iff J).mpr hE).of_nonneg_of_le
    · intro i
      exact sum_nonneg (fun _ _=>abs_nonneg _)
    · intro i
      exact htail (i+J) (by omega)
  exact (summable_nat_add_iff J).mp hshift

theorem pairCovAt_symm (θ : ℝ) (g g0 q t : ℕ) :
    pairCovAt θ g g0 q t=pairCovAt θ g g0 t q := by
  unfold pairCovAt
  by_cases h : slopeRemainder θ q%g=slopeRemainder θ t%g
  · rw [if_pos h,if_pos h.symm]; ring
  · have h' : slopeRemainder θ t%g≠slopeRemainder θ q%g := Ne.symm h
    rw [if_neg h,if_neg h']; ring

theorem offBlockCovariance_symm (θ a b a' b' : ℝ) (Q R m r s : ℕ) :
    offBlockCovariance θ a b a' b' Q R m r s=
    offBlockCovariance θ a' b' a b R Q m r s := by
  unfold offBlockCovariance
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro q hq
  rw [Nat.gcd_comm q t,pairCovAt_symm]
  by_cases h : q=t
  · simp [h]
  · have h' : t≠q := Ne.symm h
    simp [h,h']

/-- Summability of the absolute upper triangle gives one uniform bound
on the whole square, without requiring pairwise absolute covariance. -/
theorem summableRowsUniform (C : ℕ→ℕ→ℝ) (hs : ∀ j k,C j k=C k j)
    (hsum : Summable (fun k=>∑ j∈range (k+1),|C j k|)) :
    ∃ A : ℝ,0≤A ∧ ∀ N,
      |∑ j∈range N,∑ k∈range N,C j k|≤A := by
  classical
  let row := fun k=>∑ j∈range (k+1),|C j k|
  let A := 2*∑' k,row k
  have hrow : ∀ k,0≤row k := fun k=>sum_nonneg (fun _ _=>abs_nonneg _)
  refine ⟨A,by dsimp [A]; exact mul_nonneg (by norm_num) (tsum_nonneg hrow),?_⟩
  intro N
  have hupper : (∑ k∈range N,∑ j∈range N,if j≤k then |C j k| else 0)≤
      ∑ k∈range N,row k := by
    apply sum_le_sum
    intro k hk
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_range.mpr (by have H := (mem_filter.mp hj).2; omega)
    · intros
      exact abs_nonneg _
  have hlower : (∑ k∈range N,∑ j∈range N,if k<j then |C j k| else 0)≤
      ∑ k∈range N,row k := by
    simp_rw [hs]
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_range.mpr (by have H := (mem_filter.mp hk).2; omega)
    · intros
      exact abs_nonneg _
  calc
    _ ≤ ∑ j∈range N,∑ k∈range N,|C j k| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _=>abs_sum_le_sum_abs _ _)
    _ = ∑ k∈range N,∑ j∈range N,|C j k| := sum_comm
    _ = (∑ k∈range N,∑ j∈range N,if j≤k then |C j k| else 0)+
        (∑ k∈range N,∑ j∈range N,if k<j then |C j k| else 0) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro k hk
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j hj
          by_cases h : j≤k
          · simp [h,not_lt.mpr h]
          · simp [h,not_le.mp h]
    _ ≤ _ := by
      have ht : ∑ k∈range N,row k≤∑' k,row k := hsum.sum_le_tsum _ (fun k _=>hrow k)
      dsimp [A]
      linarith only [hupper,hlower,ht]

/-- Uniform actual off-diagonal covariance for all dyadic prefixes. -/
theorem uniformSlopeOffCovariance (θ c : ℝ) (τ m r s : ℕ)
    (a b : ℕ→ℝ) (hθ : 0≤θ) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    ∃ A : ℝ,0≤A ∧ ∀ N,
      |∑ j∈range N,∑ k∈range N,
        offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s|≤A := by
  exact summableRowsUniform _
    (fun j k=>offBlockCovariance_symm θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s)
    (summableOffBlockRows θ c τ m r s a b hθ hm hs hc hτ lower hi)

#print axioms pairCovAt_symm
#print axioms offBlockCovariance_symm
#print axioms summableRowsUniform
#print axioms uniformSlopeOffCovariance
#print axioms groupedSeqIdentity
#print axioms summableGroupedSeq
#print axioms summableGroupedQuadratic
#print axioms summableOffBlockRows
#print axioms dyadicOffBlockCovarianceBound
end ShrinkingBands

open Finset Filter Topology
namespace ShrinkingBands

noncomputable def prefixBands (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) : Finset ℕ :=
  (range N).biUnion (fun j=>selectedBand θ (a j) (b j) (2^j) m r s)

theorem selectedBand_log2 (θ a b : ℝ) (j m r s q : ℕ)
    (hq : q∈selectedBand θ a b (2^j) m r s) :
    q.log2=j := by
  have H := (selectedBand_mem θ a b (2^j) m r s q).mp hq
  have hq0 : 0<q := (by positivity : 0<2^j).trans_le H.1.1
  apply (Nat.log2_eq_iff hq0.ne').mpr
  exact ⟨H.1.1,by simpa [pow_succ,mul_comm] using H.1.2⟩

theorem prefixBands_sum (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) (f : ℕ→ℝ) :
    (∑ q∈prefixBands θ a b m r s N,f q)=
    ∑ j∈range N,∑ q∈selectedBand θ (a j) (b j) (2^j) m r s,f q := by
  classical
  unfold prefixBands
  apply sum_biUnion
  intro j hj k hk hne
  apply disjoint_left.mpr
  intro q hq hq'
  have H := selectedBand_log2 θ (a j) (b j) j m r s q hq
  have H' := selectedBand_log2 θ (a k) (b k) k m r s q hq'
  exact hne (H.symm.trans H')

theorem prefixBands_mem (θ : ℝ) (a b : ℕ→ℝ) (m r s N q : ℕ) :
    q∈prefixBands θ a b m r s N ↔
    0<q ∧ q<2^N ∧ q%m=r ∧ slopeRemainder θ q%m=s ∧
      a q.log2≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b q.log2 := by
  classical
  unfold prefixBands
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,hj,hq⟩
    have H := (selectedBand_mem θ (a j) (b j) (2^j) m r s q).mp hq
    have Hlog := selectedBand_log2 θ (a j) (b j) j m r s q hq
    have hq0 : 0<q := (by positivity : 0<2^j).trans_le H.1.1
    have hqN : q<2^N := by
      have he : 2*2^j≤2^N := by
        rw [← pow_succ' (2:ℕ) j]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt (mem_range.mp hj))
      exact H.1.2.trans_le he
    exact ⟨hq0,hqN,H.2.1,H.2.2.1,by simpa [Hlog] using H.2.2.2⟩
  · rintro ⟨hq0,hqN,hr,hs,ha,hb⟩
    let j := q.log2
    have H := (Nat.log2_eq_iff hq0.ne').mp (show q.log2=j from rfl)
    have hj : j<N := by
      by_contra! hh
      have H' := Nat.pow_le_pow_right (by norm_num : 0<2) hh
      omega
    exact ⟨j,mem_range.mpr hj,(selectedBand_mem θ (a j) (b j) (2^j) m r s q).mpr
      ⟨⟨H.1,by simpa [pow_succ,mul_comm] using H.2⟩,hr,hs,ha,hb⟩⟩

theorem prefixBandSumReciprocal (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) (hθ : 0≤θ) :
    ∑ q∈prefixBands θ a b m r s N,1/(q:ℝ)=
      ∑ q∈range (2^N),selectedReciprocal θ a b m r (s:ℤ) q := by
  classical
  have he : prefixBands θ a b m r s N =
    (range (2^N)).filter (fun q=>0<q ∧ q%m=r ∧ slopeRemainder θ q%m=s ∧
      a q.log2≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b q.log2) := by
    ext q
    rw [prefixBands_mem,mem_filter,mem_range]
    tauto
  rw [he,sum_filter]
  apply sum_congr rfl
  intro q hq
  unfold selectedReciprocal
  by_cases hq0 : 0<q
  · simp [hq0,natFloorModEq θ q m s hθ]
  · have H : q=0 := by omega
    subst q
    simp

/-- Conditional mean of the scaled congruence family. -/
theorem scaledSingle (q g : ℕ) (hq : 0<q) (hg : 0<g) (hd : g∣q) :
    pSingle (q/g)=(g:ℝ)/(q:ℝ) := by
  have hqd : 0<q/g := Nat.div_pos (Nat.le_of_dvd hq hd) hg
  have H : (g:ℝ)*((q/g:ℕ):ℝ)=q := by exact_mod_cast Nat.mul_div_cancel' hd
  unfold pSingle
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linarith [H]

theorem scaledJoint (q t g a b s : ℕ) (hq : 0<q) (ht : 0<t) (hg : 0<g)
    (hdq : g∣q) (hdt : g∣t) (ha : a%g=s) (hb : b%g=s) :
    pJoint (q/g) (t/g) (a/g) (b/g) =
      if a%q.gcd t=b%q.gcd t then (g:ℝ)*(q.gcd t:ℝ)/((q:ℝ)*(t:ℝ)) else 0 := by
  have heG : q.gcd t=g*((q/g).gcd (t/g)) := by
    rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' hdq,Nat.mul_div_cancel' hdt]
  have heL : q.lcm t=g*((q/g).lcm (t/g)) := by
    rw [← Nat.lcm_mul_left,Nat.mul_div_cancel' hdq,Nat.mul_div_cancel' hdt]
  have ha' : a=g*(a/g)+s := by
    have H := Nat.div_add_mod a g
    omega
  have hb' : b=g*(b/g)+s := by
    have H := Nat.div_add_mod b g
    omega
  have hcompat : (a/g)≡(b/g) [MOD (q/g).gcd (t/g)] ↔ a≡b [MOD q.gcd t] := by
    rw [heG]
    have H := scaleModEq g ((q/g).gcd (t/g)) (b/g) (a/g) s hg
    -- Substitute only on the right-hand congruence, avoiding recursive a/g.
    exact H.symm.trans (by rw [← ha',← hb'])
  unfold pJoint
  have hcompat' : ((a/g)≡(b/g) [MOD (q/g).gcd (t/g)]) ↔ a%q.gcd t=b%q.gcd t := hcompat
  by_cases h : a%q.gcd t=b%q.gcd t
  · rw [if_pos (hcompat'.mpr h),if_pos h]
    have hgL : (q.lcm t:ℝ)=(g:ℝ)*(((q/g).lcm (t/g):ℕ):ℝ) := by exact_mod_cast heL
    have hL0 : 0<(q/g).lcm (t/g) := Nat.lcm_pos (Nat.div_pos (Nat.le_of_dvd hq hdq) hg)
      (Nat.div_pos (Nat.le_of_dvd ht hdt) hg)
    have hGL : (q.gcd t:ℝ)*(q.lcm t:ℝ)=(q:ℝ)*(t:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm q t
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← hGL,hgL]
    ring
  · rw [if_neg (hcompat'.not.mpr h),if_neg h]

theorem prefixProfileDvd (θ : ℝ) (a b : ℕ→ℝ) (m r s N q : ℕ)
    (hq : q∈prefixBands θ a b m r s N) :
    r.gcd m∣q ∧ slopeRemainder θ q%(r.gcd m)=s%(r.gcd m) := by
  obtain ⟨_,_,hr,hs,_,_⟩ := (prefixBands_mem θ a b m r s N q).mp hq
  have hd := Nat.gcd_dvd_right r m
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd q hd,hr,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left r m)]
  · rw [← Nat.mod_mod_of_dvd (slopeRemainder θ q) hd,hs]

theorem prefixMean (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) (hm : 0<m) :
    meanSum (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m)) =
    (r.gcd m:ℝ)*(∑ q∈prefixBands θ a b m r s N,1/(q:ℝ)) := by
  classical
  let P := prefixBands θ a b m r s N
  have hg : 0<r.gcd m := Nat.gcd_pos_of_pos_right _ hm
  unfold meanSum
  change (∑ q : ↥P,pSingle (q.val/(r.gcd m)))=_
  rw [← Finset.sum_subtype (p:=fun q=>q∈P) P (fun _=>Iff.rfl) (fun q=>pSingle (q/(r.gcd m)))]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro q hq
  have hq0 := ((prefixBands_mem θ a b m r s N q).mp hq).1
  rw [scaledSingle q (r.gcd m) hq0 hg (prefixProfileDvd θ a b m r s N q hq).1]
  ring

theorem prefixScaledPair (θ : ℝ) (a b : ℕ→ℝ) (m r s N q t : ℕ)
    (hm : 0<m) (hq : q∈prefixBands θ a b m r s N) (ht : t∈prefixBands θ a b m r s N) :
    pJoint (q/(r.gcd m)) (t/(r.gcd m))
      (slopeRemainder θ q/(r.gcd m)) (slopeRemainder θ t/(r.gcd m)) -
      pSingle (q/(r.gcd m))*pSingle (t/(r.gcd m)) =
    pairCovAt θ (q.gcd t) (r.gcd m) q t := by
  have hg : 0<r.gcd m := Nat.gcd_pos_of_pos_right _ hm
  have hq0 := ((prefixBands_mem θ a b m r s N q).mp hq).1
  have ht0 := ((prefixBands_mem θ a b m r s N t).mp ht).1
  have Hq := prefixProfileDvd θ a b m r s N q hq
  have Ht := prefixProfileDvd θ a b m r s N t ht
  rw [scaledJoint q t (r.gcd m) (slopeRemainder θ q) (slopeRemainder θ t)
    (s%(r.gcd m)) hq0 ht0 hg Hq.1 Ht.1 Hq.2 Ht.2,
    scaledSingle q (r.gcd m) hq0 hg Hq.1,
    scaledSingle t (r.gcd m) ht0 hg Ht.1]
  unfold pairCovAt
  split_ifs <;> simp [div_eq_mul_inv,mul_inv_rev] <;> ring

theorem prefixOffCovarianceEq (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) :
    (∑ q∈prefixBands θ a b m r s N,∑ t∈prefixBands θ a b m r s N,
      if q≠t then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0) =
      ∑ j∈range N,∑ k∈range N,
        offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s := by
  classical
  rw [prefixBands_sum]
  apply sum_congr rfl
  intro j hj
  simp_rw [prefixBands_sum]
  rw [sum_comm]
  rfl

theorem prefixVarianceBound (θ : ℝ) (a b : ℕ→ℝ) (m r s N : ℕ) (hm : 0<m) (C : ℝ)
    (hC : |∑ j∈range N,∑ k∈range N,
        offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s|≤C) :
    periodicVariance (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m))
       (fun q : ↥(prefixBands θ a b m r s N)=>slopeRemainder θ q.val/(r.gcd m)) ≤
    meanSum (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m))+C := by
  classical
  let P := prefixBands θ a b m r s N
  unfold periodicVariance
  change (∑ q : ↥P,∑ t : ↥P,_ )≤_
  let f := fun q t : ℕ=>pJoint (q/(r.gcd m)) (t/(r.gcd m))
      (slopeRemainder θ q/(r.gcd m)) (slopeRemainder θ t/(r.gcd m)) -
      pSingle (q/(r.gcd m))*pSingle (t/(r.gcd m))
  change (∑ q : ↥P,∑ t : ↥P,f q.val t.val)≤_
  rw [← Finset.sum_subtype (p:=fun q=>q∈P) P (fun _=>Iff.rfl) (fun q=>∑ t : ↥P,f q t.val)]
  have Hinner (q:ℕ) : (∑ t : ↥P,f q t.val)=∑ t∈P,f q t :=
    (Finset.sum_subtype (p:=fun q=>q∈P) P (fun _=>Iff.rfl) (f q)).symm
  simp_rw [Hinner]
  dsimp [f]
  rw [prefixMean θ a b m r s N hm]
  have hsum : (∑ q∈P,∑ t∈P,
        (pJoint (q/(r.gcd m)) (t/(r.gcd m))
          (slopeRemainder θ q/(r.gcd m)) (slopeRemainder θ t/(r.gcd m)) -
          pSingle (q/(r.gcd m))*pSingle (t/(r.gcd m)))) =
        ∑ q∈P,∑ t∈P,pairCovAt θ (q.gcd t) (r.gcd m) q t := by
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro t ht
    exact prefixScaledPair θ a b m r s N q t hm hq ht
  rw [hsum]
  have hsplit : (∑ q∈P,∑ t∈P,pairCovAt θ (q.gcd t) (r.gcd m) q t) =
      (∑ q∈P,∑ t∈P,if q≠t then pairCovAt θ (q.gcd t) (r.gcd m) q t else 0)+
        ∑ q∈P,pairCovAt θ q (r.gcd m) q q := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    have hdiag : (∑ t∈P,if t=q then pairCovAt θ q (r.gcd m) q q else 0)=pairCovAt θ q (r.gcd m) q q := by
      rw [sum_ite_eq',if_pos hq]
    rw [← hdiag,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    by_cases h : q=t
    · subst t
      simp
    · have h' : t≠q := Ne.symm h
      simp [h,h']
  rw [hsplit,prefixOffCovarianceEq]
  have hs := (abs_le.mp hC).2
  have hd : (∑ q∈P,pairCovAt θ q (r.gcd m) q q)≤
      (r.gcd m:ℝ)*(∑ q∈P,1/(q:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hq0 := ((prefixBands_mem θ a b m r s N q).mp hq).1
    have hqR : (q:ℝ)≠0 := by positivity
    unfold pairCovAt
    simp only [if_true]
    have he : ((r.gcd m:ℝ)*(q:ℝ)-(r.gcd m:ℝ)^2)*(1/(q:ℝ))*(1/(q:ℝ)) =
      (r.gcd m:ℝ)*(1/(q:ℝ))-((r.gcd m:ℝ)/(q:ℝ))^2 := by
        field_simp
    rw [he]
    linarith [sq_nonneg ((r.gcd m:ℝ)/(q:ℝ))]
  linarith only [hs,hd]

theorem divergentPrefixMean (θ c : ℝ) (τ m r s : ℕ) (a b : ℕ→ℝ)
    (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m) (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    ∀ M : ℝ, ∃ N : ℕ, M≤meanSum
      (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m)) := by
  intro M
  by_contra! h
  apply hW
  apply (finiteTypeReciprocalCriterion θ c τ m r (s:ℤ) a b hm hr (by positivity)
    (by exact_mod_cast hs) hc hτ lower hi).mp
  apply summable_of_sum_range_le (c:=M) (selectedReciprocalNonneg θ a b m r (s:ℤ))
  intro n
  have H := h n
  rw [prefixMean θ a b m r s n hm,prefixBandSumReciprocal θ a b m r s n hθ] at H
  have h0 : (1:ℝ)≤r.gcd m := by exact_mod_cast Nat.gcd_pos_of_pos_right r hm
  have hmass : 0≤∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q :=
    sum_nonneg (fun q _=>selectedReciprocalNonneg θ a b m r (s:ℤ) q)
  calc
    _ ≤ ∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q :=
      sum_le_sum_of_subset_of_nonneg (range_mono n.lt_two_pow_self.le)
        (fun q _ _=>selectedReciprocalNonneg θ a b m r (s:ℤ) q)
    _ ≤ (r.gcd m:ℝ)*(∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q) := by
      simpa using mul_le_mul_of_nonneg_right h0 hmass
    _ ≤ M := H.le

noncomputable def accessibleSurvivorCount (θ : ℝ) (a b : ℕ→ℝ)
    (m r s : ℕ) (T : ℕ→ℕ) (X : ℕ) : ℕ :=
  countPred (fun n=>n%(r.gcd m)=s%(r.gcd m) ∧
      ¬deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T n) X

/-- Every survivor in the accessible residue class maps injectively
to a survivor of the scaled finite prefix. Delaying the scaled activation
to T(q) only makes the upper comparison more conservative. -/
theorem accessibleSurvivorLeBank (θ : ℝ) (a b : ℕ→ℝ)
    (m r s N X : ℕ) (T : ℕ→ℕ) (hθ : 0≤θ) (hm : 0<m) :
    accessibleSurvivorCount θ a b m r s T X≤
      activatedSurvivorCount
        (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m))
        (fun q : ↥(prefixBands θ a b m r s N)=>slopeRemainder θ q.val/(r.gcd m))
        (fun q : ↥(prefixBands θ a b m r s N)=>T q.val) X := by
  classical
  let g := r.gcd m
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  let pred := fun n : ℕ => n%(r.gcd m)=s%(r.gcd m) ∧
      ¬deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T n
  have hmem (n : ℕ) : n ∈ @Finset.filter ℕ pred (fun x=>Classical.propDecidable (pred x)) (range X)
      ↔ n∈range X ∧ pred n := @Finset.mem_filter ℕ pred (fun x=>Classical.propDecidable (pred x)) (range X) n
  unfold accessibleSurvivorCount countPred activatedSurvivorCount
  apply card_le_card_of_injOn (fun n : ℕ=>n/g)
  · intro n hn
    obtain ⟨hnX,hnmod,hnd⟩ := (hmem n).mp hn
    change n%g=s%g at hnmod
    have hnX' : n/g<X := (Nat.div_le_self _ _).trans_lt (mem_range.mp hnX)
    refine mem_filter.mpr ⟨mem_range.mpr hnX',?_⟩
    intro q
    by_contra! h
    obtain ⟨hq0,hqN,hqr,hs,ha,hb⟩ :=
      (prefixBands_mem θ a b m r s N q.val).mp q.property
    have hqdiv := (prefixProfileDvd θ a b m r s N q.val q.property).1
    have haq := (prefixProfileDvd θ a b m r s N q.val q.property).2
    change slopeRemainder θ q.val%g=s%g at haq
    have hqS : slopeSelected θ a b m r (s:ℤ) q.val := by
      exact ⟨hqr,(natFloorModEq θ q.val m s hθ).mp hs,ha,hb⟩
    have hnq : n≡slopeRemainder θ q.val [MOD q.val] := by
      have H := scaleModEq g (q.val/g) (slopeRemainder θ q.val/g) (n/g) (s%g) hg
      have H' := H.mpr h.2
      have hn' : g*(n/g)+s%g=n := by
        have Hn := Nat.div_add_mod n g
        exact (by omega)
      have ha' : g*(slopeRemainder θ q.val/g)+s%g=slopeRemainder θ q.val := by
        have Ha := Nat.div_add_mod (slopeRemainder θ q.val) g
        exact (by omega)
      rwa [hn',ha',Nat.mul_div_cancel' hqdiv] at H'
    exact hnd ⟨q.val,hqS,hq0,h.1.trans (Nat.div_le_self _ _),hnq⟩
  · intro n hn t ht he
    have hnmod := ((hmem n).mp hn).2.1
    have htmod := ((hmem t).mp ht).2.1
    change n%g=s%g at hnmod
    change t%g=s%g at htmod
    have Hn := Nat.div_add_mod n g
    have Ht := Nat.div_add_mod t g
    change n/g=t/g at he
    rw [he,hnmod] at Hn
    rw [htmod] at Ht
    omega

theorem accessibleSurvivorSmall (θ c : ℝ) (τ m r s : ℕ) (a b : ℕ→ℝ)
    (T : ℕ→ℕ) (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m)
    (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    ∀ ε : ℝ,0<ε → ∃ X0 : ℕ,∀ X≥X0,
      (accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ)≤ε := by
  classical
  intro ε he
  obtain ⟨C,hC,hcov⟩ := uniformSlopeOffCovariance θ c τ m r s a b hθ hm hs hc hτ lower hi
  obtain ⟨N,hN⟩ := divergentPrefixMean θ c τ m r s a b hθ hm hr hs hc hτ lower hi hW
    (max 1 (2*(1+C)/ε))
  let P := prefixBands θ a b m r s N
  let g := r.gcd m
  let q := fun i : ↥P=>i.val/g
  let rem := fun i : ↥P=>slopeRemainder θ i.val/g
  let act := fun i : ↥P=>T i.val
  let A := meanSum q
  let Y : ℕ := ∑ i : ↥P,act i
  let D : ℝ := (Y:ℝ)+((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/A^2
  have hA1 : 1≤A := (le_max_left _ _).trans hN
  have hA : 0<A := by linarith
  have hA' : 2*(1+C)/ε≤A := (le_max_right _ _).trans hN
  have hA2 : 0<A^2 := sq_pos_of_pos hA
  have hbase : (A+C)/A^2≤ε/2 := by
    have h1 : (A+C)/A^2≤(1+C)/A := by
      apply (div_le_div_iff₀ hA2 hA).2
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hA1),hA1,
        mul_nonneg (mul_nonneg hC hA.le) (sub_nonneg.mpr hA1)]
    apply h1.trans
    have H := (div_le_iff₀ he).1 hA'
    apply (div_le_iff₀ hA).2
    nlinarith only [H]
  have hq : ∀ i : ↥P,0<q i := by
    intro i
    have hi0 := ((prefixBands_mem θ a b m r s N i.val).mp i.property).1
    have hd := (prefixProfileDvd θ a b m r s N i.val i.property).1
    exact Nat.div_pos (Nat.le_of_dvd hi0 hd) (Nat.gcd_pos_of_pos_right _ hm)
  have hY : ∀ i : ↥P,act i≤Y := by
    intro i
    exact single_le_sum (s:=Finset.univ) (fun j _=>Nat.zero_le (act j)) (mem_univ i)
  have hvar : periodicVariance q rem≤A+C :=
    prefixVarianceBound θ a b m r s N hm C (hcov N)
  obtain ⟨X0,hX0⟩ := exists_nat_gt (max 1 (2*D/ε))
  refine ⟨X0,?_⟩
  intro X hX
  have hXr : (X0:ℝ)≤X := by exact_mod_cast hX
  have hXposR : (0:ℝ)<X := lt_of_lt_of_le (by linarith [le_max_left (1:ℝ) (2*D/ε)]) hXr
  have hXpos : 0<X := by exact_mod_cast hXposR
  have hsmall : D/(X:ℝ)≤ε/2 := by
    have H : 2*D/ε≤(X:ℝ) := (le_max_right _ _).trans (hX0.le.trans hXr)
    have H' := (div_le_iff₀ he).1 H
    apply (div_le_iff₀ hXposR).2
    nlinarith only [H']
  have hsub := accessibleSurvivorLeBank θ a b m r s N X T hθ hm
  have H := activatedHeadcountBound q rem act X Y hXpos hq hY hA
  calc
    _ ≤ (activatedSurvivorCount q rem act X:ℝ)/(X:ℝ) := by
      apply div_le_div_of_nonneg_right _ hXposR.le
      exact_mod_cast hsub
    _ ≤ (Y:ℝ)/(X:ℝ)+(periodicVariance q rem+
      ((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/(X:ℝ))/A^2 := H
    _ ≤ (A+C)/A^2+D/(X:ℝ) := by
      dsimp [D]
      calc
        _ ≤ (Y:ℝ)/(X:ℝ)+(A+C+
          ((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/(X:ℝ))/A^2 := by gcongr
        _ = _ := by ring
    _ ≤ ε := by linarith only [hbase,hsmall]

theorem deletedImpliesAccessible (θ : ℝ) (a b : ℕ→ℝ)
    (m r s : ℕ) (T : ℕ→ℕ) (hθ : 0≤θ) (n : ℕ)
    (hn : deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T n) :
    n≡s [MOD r.gcd m] := by
  obtain ⟨q,hq,_,_,hmod⟩ := hn
  obtain ⟨hqr,hqs,_,_⟩ := hq
  have hdm := Nat.gcd_dvd_right r m
  have hdq : r.gcd m∣q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd q hdm,hqr,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left r m)]
  have hrem := (natFloorModEq θ q m s hθ).mpr hqs
  have H := hmod.of_dvd hdq
  unfold Nat.ModEq at H ⊢
  rw [H,← Nat.mod_mod_of_dvd (slopeRemainder θ q) hdm,hrem]

theorem countPredPartition (P Q : ℕ→Prop) (X : ℕ)
    (h : ∀ n,P n→Q n) :
    countPred Q X=countPred P X+countPred (fun n=>Q n ∧ ¬P n) X := by
  classical
  have hc (F : ℕ→Prop) : countPred F X=∑ n∈range X,if F n then (1:ℕ) else 0 := by
    unfold countPred
    exact (@Finset.sum_boole ℕ ℕ _ F (fun n=>Classical.propDecidable (F n)) (range X)).symm
  rw [hc,hc,hc,← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hp : P n
  · have hq := h n hp
    simp [hp,hq]
  · by_cases hq : Q n <;> simp [hp,hq]

/-- The divergent-width branch: the exact ordinary deletion density is
1/gcd(r,m), at the actual original (or any delayed finite) activation. -/
theorem finiteTypeDivergentBandDensity (θ c : ℝ) (τ m r s : ℕ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m)
    (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
      atTop (𝓝 (1/(r.gcd m:ℝ))) := by
  classical
  let P := deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T
  let g := r.gcd m
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have hpart : ∀ X, modCount X g s=countPred P X+accessibleSurvivorCount θ a b m r s T X := by
    intro X
    have H := countPredPartition P (fun n=>n≡s [MOD g]) X
      (fun n hn=>deletedImpliesAccessible θ a b m r s T hθ n hn)
    have hmod : modCount X g s=countPred (fun n=>n≡s [MOD g]) X := by
      unfold modCount countPred
      apply congrArg Finset.card
      exact @Finset.filter_congr_decidable ℕ (range X) (fun n=>n≡s [MOD g])
        (fun n=>@Nat.instDecidableModEq g n s) (fun n=>Classical.propDecidable _)
    rw [hmod]
    exact H
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨X0,hX0⟩ := accessibleSurvivorSmall θ c τ m r s a b T hθ hm hr hs hc hτ lower hi hW
    (ε/3) (by positivity)
  obtain ⟨Y,hY⟩ := exists_nat_gt (max 1 (3/ε))
  refine ⟨max X0 Y,?_⟩
  intro X hX
  have hX1 : X0≤X := (le_max_left _ _).trans hX
  have hX2 : Y≤X := (le_max_right _ _).trans hX
  have hXR : (Y:ℝ)≤X := by exact_mod_cast hX2
  have hXpos : (0:ℝ)<X := by linarith [le_max_left (1:ℝ) (3/ε)]
  have hfrac : 1/(X:ℝ)<ε/3 := by
    apply (div_lt_iff₀ hXpos).mpr
    have H := (le_max_right (1:ℝ) (3/ε)).trans_lt (hY.trans_le hXR)
    have H' := (div_lt_iff₀ he).mp H
    nlinarith only [H']
  have hS := hX0 X hX1
  have hM : |(modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ)|≤1/(X:ℝ) := by
    have H := singleCountError X g s hg
    have heq : (modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ) =
        ((modCount X g s:ℝ)-(X:ℝ)/(g:ℝ))/(X:ℝ) := by
          field_simp
    rw [heq,abs_div,abs_of_pos hXpos]
    exact div_le_div_of_nonneg_right H hXpos.le
  change dist (countFraction P X) (1/(g:ℝ))<ε
  rw [Real.dist_eq]
  have heq : countFraction P X-1/(g:ℝ) =
      ((modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ))-
      (accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ) := by
    unfold countFraction
    rw [hpart X,Nat.cast_add,add_div]
    ring
  rw [heq]
  calc
    _ ≤ |(modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ)|+
        |(accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ)| := abs_sub _ _
    _ ≤ 1/(X:ℝ)+ε/3 := by
      have hnon : 0≤(accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ) := by positivity
      rw [abs_of_nonneg hnon]
      exact add_le_add hM hS
    _ < _ := by linarith only [hfrac,he]

/-- Full qualitative density dichotomy for finite-type irrational
slopes and arbitrary dyadic bands, with any fixed modular profile. -/
theorem finiteTypeBandDensityDichotomy (θ c : ℝ) (τ m r s : ℕ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hθ : 0≤θ) (hθ1 : θ<1)
    (hm : 0<m) (hr : r<m) (hs : s<m) (hc : 0<c) (hτ : 1≤τ)
    (lower : ∀ (n : ℕ) (p : ℤ), 0<n → c/(n:ℝ)^τ≤|(n:ℝ)*θ-(p:ℝ)|)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) (hT : ∀ q,q≤T q) :
    (Summable (fun j=>b j-a j) →
      Summable (reciprocalRule (slopeSelected θ a b m r (s:ℤ))) ∧
      ∃ β : ℝ,
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 β) ∧
        Tendsto (prefixDensityValue (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ))
          atTop (𝓝 β)) ∧
    (¬Summable (fun j=>b j-a j) →
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 (1/(r.gcd m:ℝ)))) := by
  constructor
  · intro h
    exact finiteTypeSummableBandDensity θ c τ m r (s:ℤ) a b T hm hr (by positivity)
      (by exact_mod_cast hs) hc hτ hθ hθ1 lower hi hT h
  · exact finiteTypeDivergentBandDensity θ c τ m r s a b T hθ hm hr hs hc hτ lower hi

#print axioms deletedImpliesAccessible
#print axioms countPredPartition
#print axioms finiteTypeDivergentBandDensity
#print axioms finiteTypeBandDensityDichotomy
#print axioms divergentPrefixMean
#print axioms accessibleSurvivorLeBank
#print axioms accessibleSurvivorSmall
#print axioms prefixProfileDvd
#print axioms prefixMean
#print axioms prefixScaledPair
#print axioms prefixOffCovarianceEq
#print axioms prefixVarianceBound
#print axioms prefixBands_sum
#print axioms prefixBands_mem
#print axioms prefixBandSumReciprocal
#print axioms scaledSingle
#print axioms scaledJoint
end ShrinkingBands


open Finset Filter Topology

namespace ShrinkingBands

/-- Explicit finite separation at denominator cutoffs. -/
def LocalSeparation (θ : ℝ) (T K : ℕ) : Prop :=
  ∀ (n : ℕ) (p : ℤ), 0<n → n≤K → 1/((T:ℝ)+1) < |(n:ℝ)*θ-(p:ℝ)|

theorem localSepMono (θ : ℝ) (T K L : ℕ)
    (h : LocalSeparation θ T K) (hLK : L≤K) : LocalSeparation θ T L :=
  fun n p hn hnL => h n p hn (hnL.trans hLK)


theorem localRotationDiscrepancy (θ φ a b c : ℝ) (h τ T M N : ℕ)
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T (h*M))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(rotationCount N ((h : ℝ)*θ) φ a b : ℝ) - (N : ℝ)*(b-a)| ≤
      6*(N : ℝ)/(M : ℝ)+(T : ℝ) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ((h : ℝ)*θ) hT
  let q := r.den
  let p := r.num
  have hq : 0 < q := r.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hTr : (0 : ℝ) < (T : ℝ)+1 := by positivity
  have hcop : Int.gcd (q : ℤ) p = 1 := by
    rw [Int.gcd_comm, Int.gcd_def]
    simpa [q,p] using r.reduced
  have hr' : |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| ≤ 1/((T : ℝ)+1) := by
    rw [Rat.cast_def] at hr
    have e : (q : ℝ)*((h : ℝ)*θ)-(p : ℝ) =
        (q : ℝ)*((h : ℝ)*θ-(p : ℝ)/(q : ℝ)) := by field_simp
    rw [e,abs_mul,abs_of_pos hqr]
    calc
      _ ≤ (q : ℝ)*(1/(((T : ℝ)+1)*(q : ℝ))) :=
        mul_le_mul_of_nonneg_left hr hqr.le
      _ = 1/((T : ℝ)+1) := by field_simp
  have hqT : q ≤ T := hden
  have hqM : M ≤ q := by
    by_contra! hcq
    have hlow := lower (h*q) p (Nat.mul_pos hh hq)
      (Nat.mul_le_mul_left h hcq.le)
    have he : |((h*q : ℕ) : ℝ)*θ-(p : ℝ)| =
        |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| := by push_cast; ring_nf
    rw [he] at hlow
    exact (not_lt_of_ge hr') hlow
  have hsmall : |(q : ℝ)*((h : ℝ)*θ)-(p : ℝ)| ≤ 1/(q : ℝ) :=
    hr'.trans (div_le_div_of_nonneg_left (by norm_num) hqr (by exact_mod_cast (Nat.le_succ_of_le hqT)))
  have H := arbitraryLength N q p ((h : ℝ)*θ) φ a b hq hcop hsmall ha hab hb
  apply H.trans
  apply add_le_add
  · apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast hM
    · exact_mod_cast hqM
  · exact_mod_cast hqT

theorem localWeightedRotation (θ φ a b c : ℝ) (h τ T M N : ℕ) (w : ℕ → ℝ)
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T (h*M))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hmono : Antitone w) :
    |(∑ i ∈ range N, w i * (if a ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
      Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b then (1:ℝ) else 0)) -
      (b-a)*(∑ i ∈ range N, w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 := by
  classical
  let D := 6*(N : ℝ)/(M : ℝ)+(T : ℝ)
  let x : ℕ → ℝ := fun i => (if a ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
    Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b then (1 : ℝ) else 0) - (b-a)
  have hprefix : ∀ n ≤ N, |prefixSum x n| ≤ D := by
    intro n hn
    dsimp [x,D]
    rw [prefixIndicator]
    apply (localRotationDiscrepancy θ φ a b c h τ T M n hc hh hT hM lower ha hab hb).trans
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
    gcongr
  have H := weightedDiscrepancy x w N D (by dsimp [D]; positivity) hw hmono hprefix
  dsimp [x,D] at H
  convert H using 1
  congr 1
  simp_rw [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (b-a)]
  ring

theorem localWeightedProfileProgression (θ a b c : ℝ) (m h τ T M N u : ℕ) (s : ℤ)
    (hm : 0 < m) (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hh : 0 < h) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T (h*M))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hmono : Antitone w) :
    |(∑ i ∈ range N, w i * (if
      ⌊((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ⌋ % (m : ℤ) = s ∧
      a ≤ Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) < b then (1 : ℝ) else 0)) -
      ((b-a)/(m : ℝ))*(∑ i ∈ range N, w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 := by
  let φ := (u : ℝ)*θ/(m : ℝ)
  let a' := ((s : ℝ)+a)/(m : ℝ)
  let b' := ((s : ℝ)+b)/(m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hsm' : s+1 ≤ (m : ℤ) := by omega
  have hsmR : (s : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hsm'
  have ha' : 0 ≤ a' := by dsimp [a']; positivity
  have hab' : a' ≤ b' := by dsimp [a',b']; gcongr
  have hb' : b' ≤ 1 := by dsimp [b']; apply (div_le_iff₀ hmR).2; linarith
  have H := localWeightedRotation θ φ a' b' c h τ T M N w hc hh hT hM lower ha' hab' hb' hw hmono
  have hsum : (∑ i ∈ range N, w i * (if
      ⌊((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ⌋ % (m : ℤ) = s ∧
      a ≤ Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) < b then (1 : ℝ) else 0)) =
      ∑ i ∈ range N, w i * (if a' ≤ Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) ∧
        Int.fract (φ+(i : ℝ)*((h : ℝ)*θ)) < b' then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have e : (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ)/(m : ℝ) =
        φ+(i : ℝ)*((h : ℝ)*θ) := by dsimp [φ]; field_simp
    have he := profileInterval (((u : ℝ)+(m : ℝ)*(h : ℝ)*(i : ℝ))*θ) m s a b hm hs0 hsm ha hab hb
    rw [e] at he
    rw [if_congr he rfl rfl]
  rw [hsum]
  have el : b'-a' = (b-a)/(m : ℝ) := by dsimp [a',b']; ring
  rwa [el] at H

theorem localHarmonicBandMassBounds (θ a b c : ℝ) (Q m τ T M N u : ℕ) (s : ℤ)
    (hm : 0 < m) (hQ : 2*m ≤ Q)
    (hstart : Q ≤ u) (hfirst : u < Q+m)
    (hcover : 2*Q ≤ u+m*N)
    (hlast : ∀ i < N, u+m*i < 2*Q)
    (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)/(4*(m : ℝ)^2)-(6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) ≤
       harmonicBandMass θ a b m N u s ∧
    harmonicBandMass θ a b m N u s ≤
       2*(b-a)/(m : ℝ)^2+(6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) := by
  let w := fun i : ℕ => 1/((u : ℝ)+(m : ℝ)*(i : ℝ))
  have hu : 0 < u := by omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hw : ∀ i, 0 ≤ w i := by intro i; dsimp [w]; positivity
  have hwm : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have H := localWeightedProfileProgression θ a b c m 1 τ T M N u s hm hs0 hsm hc (by omega) hT hM (by simpa using lower) ha hab hb w hw hwm
  simp only [Nat.cast_one,mul_one] at H
  change |harmonicBandMass θ a b m N u s - ((b-a)/(m : ℝ))*(∑ i ∈ range N,w i)| ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 at H
  have hE : (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*w 0 ≤
      (6*(N : ℝ)/(M : ℝ)+(T : ℝ))/(Q : ℝ) := by
    calc
      _ ≤ (6*(N : ℝ)/(M : ℝ)+(T : ℝ))*(1/(Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [w,Nat.cast_zero,mul_zero,add_zero]
        have hs : (Q : ℝ) ≤ (u : ℝ) := by exact_mod_cast hstart
        exact one_div_le_one_div_of_le hQr hs
      _ = _ := by ring
  have H' := abs_le.mp (H.trans hE)
  have hmass := harmonicProgressionBounds Q m N u hm hQ hstart hfirst hcover hlast
  have hcoef : 0 ≤ (b-a)/(m : ℝ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left hmass.1 hcoef
  have hhi := mul_le_mul_of_nonneg_left hmass.2 hcoef
  have he1 : (b-a)/(m : ℝ)*(1/(4*(m : ℝ))) = (b-a)/(4*(m : ℝ)^2) := by field_simp
  have he2 : (b-a)/(m : ℝ)*(2/(m : ℝ)) = 2*(b-a)/(m : ℝ)^2 := by field_simp
  rw [he1] at hlo
  rw [he2] at hhi
  change (b-a)/(4*(m : ℝ)^2) ≤ (b-a)/(m : ℝ)*(∑ i ∈ range N,w i) at hlo
  change (b-a)/(m : ℝ)*(∑ i ∈ range N,w i) ≤ 2*(b-a)/(m : ℝ)^2 at hhi
  constructor <;> linarith only [H'.1,H'.2,hlo,hhi]

theorem localReturnCountBound (θ r c : ℝ) (τ T M N : ℕ)
    (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T M)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((returnIndices N θ r).card : ℝ) ≤ 2*(N : ℝ)*r+12*(N : ℝ)/(M : ℝ)+2*(T : ℝ) := by
  classical
  let A := (range N).filter (fun k : ℕ => 0 ≤ Int.fract ((k : ℝ)*θ) ∧
    Int.fract ((k : ℝ)*θ) < r)
  let B := (range N).filter (fun k : ℕ => 1-r ≤ Int.fract ((k : ℝ)*θ) ∧
    Int.fract ((k : ℝ)*θ) < 1)
  have hsub : returnIndices N θ r ⊆ A ∪ B := by
    intro k hk
    rw [returnIndices,mem_filter] at hk
    have h := nearReturnBands ((k : ℝ)*θ) r hr1 hk.2
    rcases h with h|h
    · exact mem_union_left B (mem_filter.mpr ⟨hk.1,Int.fract_nonneg _,h⟩)
    · exact mem_union_right A (mem_filter.mpr ⟨hk.1,h,Int.fract_lt_one _⟩)
  have hcards := (card_le_card hsub).trans (card_union_le A B)
  have hcardr : ((returnIndices N θ r).card : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ) := by exact_mod_cast hcards
  have HA := localRotationDiscrepancy θ 0 0 r c 1 τ T M N hc (by omega) hT hM (by simpa using lower) (by norm_num) hr0 hr1
  have HB := localRotationDiscrepancy θ 0 (1-r) 1 c 1 τ T M N hc (by omega) hT hM (by simpa using lower) (by linarith) (by linarith) (by norm_num)
  simp only [Nat.cast_one,one_mul,zero_add,sub_zero] at HA HB
  have heA : rotationCount N θ 0 0 r = A.card := by simp [rotationCount,A]
  have heB : rotationCount N θ 0 (1-r) 1 = B.card := by simp [rotationCount,B]
  rw [heA] at HA
  rw [heB] at HB
  rw [show 1-(1-r)=r by ring] at HB
  have hE : 12*(N : ℝ)/(M : ℝ) = 2*(6*(N : ℝ)/(M : ℝ)) := by ring
  rw [hE]
  linarith only [hcardr, (abs_le.mp HA).2, (abs_le.mp HB).2]

theorem localCompatiblePairBound (θ c : ℝ) (τ T M K N g : ℕ)
    (hg : 0 < g) (hc : 0 < c) (hT : 0 < T) (hM : 0 < M)
    (lower : LocalSeparation θ T M) :
    ((compatiblePositivePairs K N g θ).card : ℝ) ≤
       (K : ℝ)*(2*(N : ℝ)/(g : ℝ)+12*(N : ℝ)/(M : ℝ)+2*(T : ℝ)) := by
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have H := localReturnCountBound θ (1/(g : ℝ)) c τ T M N hc hT hM lower (by positivity)
    (by apply (div_le_iff₀ (by positivity : (0:ℝ)<g)).2; simpa using hgR)
  have hC := compatiblePairCard K N g θ hg
  have hCR : ((compatiblePositivePairs K N g θ).card : ℝ) ≤
     (K : ℝ)*((returnIndices N θ (1/(g : ℝ))).card : ℝ) := by exact_mod_cast hC
  rw [mul_one_div] at H
  exact hCR.trans (mul_le_mul_of_nonneg_left H (by positivity))

theorem localRefinedCellError (θ a b c : ℝ) (Q g d m r t s τ T K : ℕ)
    (hQ : 0<Q) (hg : 0<g) (hd : 0<d) (hm : 0<m)
    (hgd : g*d≤2*Q) (hcompat : t≡s [MOD g.gcd m]) (ht : t<g) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K)
    (lower : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    |refinedOutputMass θ a b Q (2*Q) g d m r t s -
      ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r|
      ≤ 36/((g:ℝ)*(K:ℝ))+(T:ℝ)/(Q:ℝ) := by
  classical
  by_cases hne : (refinedInputs Q (2*Q) g d m r).Nonempty
  · obtain ⟨u,N,h,v,hu,hh,hhd,hv,hL,hN,hI,hO⟩ :=
      refinedCellProgression θ a b Q (2*Q) g d m r t s hQ hg hd hm hcompat ht hs hne
    let l := g.lcm m
    have hl : 0<l := Nat.lcm_pos hg hm
    have hgl : g≤l := Nat.le_of_dvd hl (Nat.dvd_lcm_left g m)
    have hNh : g*(N*h)≤3*Q := by
      have hN' : l*h*N≤Q+l*h := by
        rw [hL] at hN
        change l*h*N≤2*Q-Q+l*h at hN
        omega
      have he : l*(h*N-h)≤Q := by
        rw [Nat.mul_sub,← Nat.mul_assoc]
        omega
      have hgh : g*h≤2*Q := (Nat.mul_le_mul_left g hhd).trans hgd
      have hgdif := Nat.mul_le_mul_right (h*N-h) hgl
      have hsum : h*N=(h*N-h)+min (h*N) h := by omega
      have hbound : g*(h*N) ≤ g*(h*N-h)+g*h := by
        conv_lhs => rw [hsum,Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _
      rw [Nat.mul_comm N h]
      omega
    have hNhR : (N:ℝ)*(h:ℝ)≤3*(Q:ℝ)/(g:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<g)).2
      have H : (g:ℝ)*((N:ℝ)*(h:ℝ))≤3*(Q:ℝ) := by exact_mod_cast hNh
      linarith only [H]
    let w : ℕ→ℝ := fun i=>1/((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))
    have huR : (0:ℝ)<u := by exact_mod_cast hQ.trans_le hu
    have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
    have hw : ∀ i,0≤w i := by intro i; dsimp [w]; positivity
    have hmono : Antitone w := by
      intro i j hij
      dsimp [w]
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    have hwQ : ∀ i,w i≤1/(Q:ℝ) := by
      intro i
      dsimp [w]
      apply one_div_le_one_div_of_le hQ'
      have H : (Q:ℝ)≤u := by exact_mod_cast hu
      linarith [show 0≤(l:ℝ)*(h:ℝ)*(i:ℝ) by positivity]
    by_cases hsmall : h≤K
    · let M := K/h
      have hM : 0<M := Nat.div_pos hsmall hh
      have hMul : h*M≤K := by simpa [M,Nat.mul_comm] using Nat.div_mul_le_self K h
      have hKM : (K:ℝ)≤2*(h:ℝ)*(M:ℝ) := by
        have hdiv : h*M+K%h=K := Nat.div_add_mod K h
        have hrem := Nat.mod_lt K hh
        have hm1 : h≤h*M := by simpa using Nat.mul_le_mul_left h (Nat.one_le_iff_ne_zero.mpr hM.ne')
        have H : K≤2*(h*M) := by omega
        have H' : K≤2*h*M := by simpa [Nat.mul_assoc] using H
        exact_mod_cast H'
      have hscale := localSepMono θ T K (h*M) lower hMul
      have H := localWeightedProfileProgression θ a b c l h τ T M N u (v:ℤ)
        hl (by positivity) (by exact_mod_cast hv) hc hh hT hM hscale
        ha hab hb w hw hmono
      rw [hO,hI]
      have H' : |(∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then 1 else 0)) -
          ((b-a)/(l:ℝ))*(∑ i∈range N,w i)| ≤
          (6*(N:ℝ)/(M:ℝ)+(T:ℝ))*w 0 := H
      change _ ≤ _
      apply H'.trans
      have h1 : 6*(N:ℝ)/(M:ℝ)≤12*(N:ℝ)*(h:ℝ)/(K:ℝ) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hKM (show 0≤(N:ℝ) by positivity)]
      have h2 : 12*(N:ℝ)*(h:ℝ)/(K:ℝ)≤36*(Q:ℝ)/((g:ℝ)*(K:ℝ)) := by
        have hh' := mul_le_mul_of_nonneg_left hNhR (show (0:ℝ)≤12 by norm_num)
        have h3 : 12*(N:ℝ)*(h:ℝ)≤36*(Q:ℝ)/(g:ℝ) := by
          calc
            _ = 12*((N:ℝ)*(h:ℝ)) := by ring
            _ ≤ 12*(3*(Q:ℝ)/(g:ℝ)) := hh'
            _ = _ := by ring
        calc
          _ ≤ (36*(Q:ℝ)/(g:ℝ))/(K:ℝ) := div_le_div_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
      calc
        _ ≤ (6*(N:ℝ)/(M:ℝ)+(T:ℝ))*(1/(Q:ℝ)) :=
          mul_le_mul_of_nonneg_left (hwQ 0) (by positivity)
        _ ≤ (36*(Q:ℝ)/((g:ℝ)*(K:ℝ))+(T:ℝ))*(1/(Q:ℝ)) :=
          mul_le_mul_of_nonneg_right (add_le_add (h1.trans h2) le_rfl) (by positivity)
        _ = _ := by field_simp
    · rw [hI,hO]
      have hmass : ∑ i∈range N,w i≤(N:ℝ)/(Q:ℝ) := by
        calc
          _ ≤ ∑ _i∈range N,1/(Q:ℝ) := sum_le_sum (fun i _=>hwQ i)
          _ = _ := by simp [div_eq_mul_inv]
      have hO0 : 0≤∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0) := by
        apply sum_nonneg
        intro i hi
        exact mul_nonneg (hw i) (by split_ifs <;> norm_num)
      have hO1 : (∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0))
          ≤ ∑ i∈range N,w i := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ w i*1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw i)
          _ = _ := by ring
      have hW0 : 0≤(b-a)/(l:ℝ) := by positivity
      have hW1 : (b-a)/(l:ℝ)≤1 := by
        apply (div_le_iff₀ (by positivity)).2
        have h : (1:ℝ)≤l := by exact_mod_cast hl
        linarith
      have hM0 : 0≤∑ i∈range N,w i := sum_nonneg (fun i _=>hw i)
      have hB : (N:ℝ)/(Q:ℝ)≤3/((g:ℝ)*(K:ℝ)) := by
        have hhK : (K:ℝ)≤h := by exact_mod_cast (not_le.mp hsmall).le
        have hnK : (N:ℝ)*(K:ℝ)≤3*(Q:ℝ)/(g:ℝ) :=
          (mul_le_mul_of_nonneg_left hhK (by positivity)).trans hNhR
        apply (div_le_div_iff₀ hQ' (by positivity)).2
        have H := (le_div_iff₀ (show (0:ℝ)<g by positivity)).mp hnK
        linarith only [H]
      change |(∑ i∈range N,w i*_) - ((b-a)/(l:ℝ))*(∑ i∈range N,w i)|≤_
      have hC : |(∑ i∈range N,w i*(if
          ⌊((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ⌋%(l:ℤ)=v ∧
          a≤Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ) ∧
          Int.fract (((u:ℝ)+(l:ℝ)*(h:ℝ)*(i:ℝ))*θ)<b then (1:ℝ) else 0)) -
          ((b-a)/(l:ℝ))*(∑ i∈range N,w i)|≤∑ i∈range N,w i := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg hW0 hM0,mul_le_mul_of_nonneg_right hW1 hM0]
      apply hC.trans (hmass.trans (hB.trans _))
      have H : (3:ℝ)/((g:ℝ)*(K:ℝ))≤36/((g:ℝ)*(K:ℝ)) := by gcongr; norm_num
      exact H.trans (le_add_of_nonneg_right (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [refinedInputMass,refinedOutputMass,hne]
    positivity

theorem localCellCovarianceBound (θ a b a' b' c : ℝ)
    (Q R g d m r s g0 τ T K : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hg : 0<g) (hd : 0<d)
    (hm : 0<m) (hs : s<m) (h0 : 0<g0) (hgm : g.gcd m=g0)
    (hc : 0<c) (hT : 0<T) (hK : 0<K)
    (lower : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |cellCovariance θ a b a' b' Q R g d m r s g0| ≤
      (216/(K:ℝ)+6*(g:ℝ)*(T:ℝ)/(R:ℝ))/(d:ℝ) := by
  classical
  let P := (selectedBand θ a b Q m r s).filter (fun q=>g*d∣q)
  let S := (selectedBand θ a' b' R m r s).filter (fun q=>g*d∣q)
  by_cases hgd : g*d≤2*Q
  · have hdiv : g0∣g := hgm ▸ Nat.gcd_dvd_left g m
    have hdm : g0∣m := hgm ▸ Nat.gcd_dvd_right g m
    let f := fun q=>relativeResidueLabel g g0 hg h0 hdiv (slopeRemainder θ q)
    have hrect : cellCovariance θ a b a' b' Q R g d m r s g0 =
        ∑ q∈P,∑ t∈S, ((if f q=f t then (g0:ℝ)*(g:ℝ) else 0)-(g0:ℝ)^2)*
          (1/(q:ℝ))*(1/(t:ℝ)) := by
      unfold cellCovariance
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro t ht
      have hqmod := ((selectedBand_mem θ a b Q m r s q).mp (mem_filter.mp hq).1).2.2.1
      have htmod := ((selectedBand_mem θ a' b' R m r s t).mp (mem_filter.mp ht).1).2.2.1
      have hx : slopeRemainder θ q%g0=slopeRemainder θ t%g0 := by
        rw [← Nat.mod_mod_of_dvd (slopeRemainder θ q) hdm,
            ← Nat.mod_mod_of_dvd (slopeRemainder θ t) hdm,hqmod,htmod]
      have H := relativeResidueLabel_eq_iff g g0 hg h0 hdiv
          (slopeRemainder θ q) (slopeRemainder θ t) hx
      have H' : f q=f t ↔ slopeRemainder θ q%g=slopeRemainder θ t%g := H
      simp only [H']
    let A := fun i : Fin (g/g0)=>∑ q∈P,if f q=i then 1/(q:ℝ) else 0
    let B := fun i : Fin (g/g0)=>∑ t∈S,if f t=i then 1/(t:ℝ) else 0
    let Abar := ((b-a)/(g.lcm m:ℝ))*refinedInputMass Q (2*Q) g d m r
    let Bbar := ((b'-a')/(g.lcm m:ℝ))*refinedInputMass R (2*R) g d m r
    have hG : (g:ℝ)=(g0:ℝ)*(Fintype.card (Fin (g/g0)):ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
    have hA : ∀ i, |A i-Abar|≤3/((g:ℝ)*(d:ℝ)) := by
      intro i
      have H := labelCellMass θ a b Q g d m r s g0 hθ hg h0 hgm i
      change A i=refinedOutputMass θ a b Q (2*Q) g d m r (outputResidue g0 s i) s at H
      rw [H]
      exact refinedCellTrivialBound θ a b Q g d m r (outputResidue g0 s i) s hQ hg hd hm ha hab hb
    have hB : ∀ i, |B i-Bbar|≤(36/(K:ℝ))/(g:ℝ)+(T:ℝ)/(R:ℝ) := by
      intro i
      have H := labelCellMass θ a' b' R g d m r s g0 hθ hg h0 hgm i
      change B i=refinedOutputMass θ a' b' R (2*R) g d m r (outputResidue g0 s i) s at H
      rw [H]
      have hi := outputResidue_lt g g0 s h0 hdiv i
      have hmod := outputResidue_mod g0 s i
      have hmod' : outputResidue g0 s i≡s [MOD g.gcd m] := by simpa only [hgm] using hmod
      have H' := localRefinedCellError θ a' b' c R g d m r (outputResidue g0 s i) s τ T K
        (hQ.trans_le hQR) hg hd hm (hgd.trans (Nat.mul_le_mul_left 2 hQR)) hmod' hi hs
        hc hT hK lower ha' hab' hb'
      exact H'.trans (by ring_nf; rfl)
    rw [hrect,rectangleConditionalCovariance]
    change |(g0:ℝ)*(g:ℝ)*(∑ i,A i*B i)-(g0:ℝ)^2*(∑ i,A i)*(∑ i,B i)|≤_
    calc
      _ ≤ 6*(36/(K:ℝ)+(g:ℝ)*((T:ℝ)/(R:ℝ)))/(d:ℝ) :=
        asymmetricResidueBound (g:ℝ) (g0:ℝ) (d:ℝ) (36/(K:ℝ)) ((T:ℝ)/(R:ℝ))
          A B Abar Bbar (by positivity) (by positivity) (by positivity) (by positivity) hG hA hB
      _ = _ := by ring
  · have hP : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have H := mem_filter.mp (show q∈(selectedBand θ a b Q m r s).filter (fun q=>g*d∣q) from hq)
      have H' := (selectedBand_mem θ a b Q m r s q).mp H.1
      have hq0 := hQ.trans_le H'.1.1
      have hle := Nat.le_of_dvd hq0 H.2
      omega
    unfold cellCovariance
    change |∑ q∈P, _|≤_
    rw [hP]
    simp
    positivity

theorem localSmallBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s τ T K k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K) (hD : 2*Q≤2^k-1)
    (lower : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |smallBlockCovariance θ a b a' b' Q R G m r s| ≤
      (k:ℝ)*((G:ℝ)*(216/(K:ℝ))+(G:ℝ)^2*(6*(T:ℝ)/(R:ℝ))) := by
  have h0 : 0<r.gcd m := Nat.gcd_pos_of_pos_right _ hm
  rw [smallBlockCovarianceExpansion θ a b a' b' Q R G m r s hQ (hQ.trans_le hQR)]
  let C := fun g d => if g.gcd m=r.gcd m then
      cellCovariance θ a b a' b' Q R g d m r s (r.gcd m) else 0
  apply asymmetricSmallGcdAggregate C G (2*Q) k (216/(K:ℝ)) (6*(T:ℝ)/(R:ℝ))
    (by positivity) (by positivity) hD
  intro g d hg hd
  dsimp [C]
  by_cases hgm : (g+1).gcd m=r.gcd m
  · rw [if_pos hgm]
    have H := localCellCovarianceBound θ a b a' b' c Q R (g+1) (d+1) m r s (r.gcd m)
      τ T K hθ hQ hQR (by positivity) (by positivity) hm hs h0 hgm hc hT hK lower
      ha hab hb ha' hab' hb'
    push_cast at H
    exact H.trans (by ring_nf; rfl)
  · rw [if_neg hgm,abs_zero]
    positivity

theorem localGcdJointMassBound (θ a b a' b' c : ℝ)
    (Q R m r s g g0 τ T M : ℕ) (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R)
    (hg : 0<g) (hgd : g≤2*Q) (hc : 0<c) (hT : 0<T) (hM : 0<M)
    (lower : LocalSeparation θ T M) :
    gcdJointMass θ a b a' b' Q R m r s g g0 ≤
      64*(g0:ℝ)/(g:ℝ)^2+384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
        16*(g0:ℝ)*(T:ℝ)/(R:ℝ) := by
  classical
  have hR : 0<R := hQ.trans_le hQR
  let K := (2*Q-1)/g+1
  let N := (2*R-1)/g+1
  let P := compatibleBlockPairs θ a b a' b' Q R m r s g
  have hk := quotientRangeBound Q g hg hgd
  have hn := quotientRangeBound R g hg (hgd.trans (Nat.mul_le_mul_left 2 hQR))
  have hcard : (P.card:ℝ)≤2*((compatiblePositivePairs K N g θ).card:ℝ) := by
    exact_mod_cast compatibleBlockPairCard θ a b a' b' Q R m r s g hθ hQR hg
  have hcount := localCompatiblePairBound θ c τ T M K N g hg hc hT hM lower
  have hbound : (P.card:ℝ)≤2*(4*(Q:ℝ)/(g:ℝ))*
      (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ)) := by
    change (K:ℝ)≤4*(Q:ℝ)/(g:ℝ) at hk
    change (N:ℝ)≤4*(R:ℝ)/(g:ℝ) at hn
    calc
      _ ≤ 2*((K:ℝ)*(2*(N:ℝ)/(g:ℝ)+12*(N:ℝ)/(M:ℝ)+2*(T:ℝ))) :=
        hcard.trans (mul_le_mul_of_nonneg_left hcount (by norm_num))
      _ ≤ 2*((4*(Q:ℝ)/(g:ℝ))*
          (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul hk _ (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  change ∑ p∈P,(g0:ℝ)*(g:ℝ)/((p.1:ℝ)*(p.2:ℝ))≤_
  calc
    _ ≤ ∑ _p∈P,(g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have H := (mem_filter.mp (show p∈compatibleBlockPairs θ a b a' b' Q R m r s g from hp)).1
      have Hp := mem_product.mp (mem_filter.mp H).1
      have hq := ((selectedBand_mem θ a b Q m r s p.1).mp Hp.1).1.1
      have ht := ((selectedBand_mem θ a' b' R m r s p.2).mp Hp.2).1.1
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr <;> exact_mod_cast (by assumption)
    _ = (P.card:ℝ)*((g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ))) := by simp
    _ ≤ (2*(4*(Q:ℝ)/(g:ℝ))*
      (2*(4*(R:ℝ)/(g:ℝ))/(g:ℝ)+12*(4*(R:ℝ)/(g:ℝ))/(M:ℝ)+2*(T:ℝ)))*
        ((g0:ℝ)*(g:ℝ)/((Q:ℝ)*(R:ℝ))) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by
      have hg' : (g:ℝ)≠0 := by positivity
      have hM' : (M:ℝ)≠0 := by positivity
      have hQ' : (Q:ℝ)≠0 := by positivity
      have hR' : (R:ℝ)≠0 := by positivity
      field_simp
      ring

theorem localLargeBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s g0 τ T M B k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hG : 0<G)
    (hc : 0<c) (hT : 0<T) (hM : 0<M) (hD : 2*Q≤2^k-1)
    (lower : LocalSeparation θ T M)
    (hcap : ∀ g : ℕ, 0<g → (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty → g≤B) :
    |∑ g∈Ico (G+1) (2*Q+1),
        (gcdJointMass θ a b a' b' Q R m r s g g0-
         gcdProductMass θ a b a' b' Q R m r s g g0)| ≤
      (64*(g0:ℝ)+16*(g0:ℝ)^2)/(G:ℝ)+384*(g0:ℝ)*(k:ℝ)/(M:ℝ)+
        16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) := by
  classical
  let D := Ico (G+1) (2*Q+1)
  let J := fun g=>gcdJointMass θ a b a' b' Q R m r s g g0
  let V := fun g=>gcdProductMass θ a b a' b' Q R m r s g g0
  have hJ : ∀ g∈D,J g≤64*(g0:ℝ)/(g:ℝ)^2+
      384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
      (if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0) := by
    intro g hg
    have H := mem_Ico.mp hg
    have hg0 : 0<g := by omega
    have hgd : g≤2*Q := by omega
    by_cases hB : g≤B
    · rw [if_pos hB]
      exact localGcdJointMassBound θ a b a' b' c Q R m r s g g0 τ T M hθ hQ hQR hg0 hgd hc hT hM lower
    · have hz : ¬ (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty := by
        intro hn
        exact hB (hcap g hg0 hn)
      rw [Finset.not_nonempty_iff_eq_empty] at hz
      simp [J,gcdJointMass,hz,hB]
      positivity
  have hV : ∀ g∈D,V g≤16*(g0:ℝ)^2/(g:ℝ)^2 := by
    intro g hg
    have H := mem_Ico.mp hg
    exact gcdProductMassBound θ a b a' b' Q R m r s g g0 hQ hQR (by omega) (by omega)
  have hSq := inverseSquareIcoBound G (2*Q) hG
  have hH := harmonicIcoBound G (2*Q) k hD
  have hcount : (D.filter (fun g=>g≤B)).card≤B := by
    have H : D.filter (fun g=>g≤B)⊆Icc 1 B := by
      intro g hg
      have H := mem_filter.mp hg
      have H' := mem_Ico.mp H.1
      exact mem_Icc.mpr ⟨by omega,H.2⟩
    simpa using card_le_card H
  have hcountR : ((D.filter (fun g=>g≤B)).card:ℝ)≤B := by exact_mod_cast hcount
  have hsum : (∑ g∈D,if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0)≤
      16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) := by
    rw [← Finset.sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (B:ℝ)*(16*(g0:ℝ)*(T:ℝ)/(R:ℝ)) :=
        mul_le_mul_of_nonneg_right hcountR (by positivity)
      _ = _ := by ring
  change |∑ g∈D,(J g-V g)|≤_
  calc
    _ ≤ ∑ g∈D,|J g-V g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g∈D,(J g+V g) := by
      apply sum_le_sum
      intro g hg
      rw [abs_le]
      constructor <;>
        linarith [gcdJointMassNonneg θ a b a' b' Q R m r s g g0,
          gcdProductMassNonneg θ a b a' b' Q R m r s g g0]
    _ ≤ ∑ g∈D, ((64*(g0:ℝ)/(g:ℝ)^2+
      384*(g0:ℝ)/((g:ℝ)*(M:ℝ))+
      (if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0))+16*(g0:ℝ)^2/(g:ℝ)^2) :=
      sum_le_sum (fun g hg=>add_le_add (hJ g hg) (hV g hg))
    _ = (64*(g0:ℝ)+16*(g0:ℝ)^2)*(∑ g∈D,1/(g:ℝ)^2)+
      (384*(g0:ℝ)/(M:ℝ))*(∑ g∈D,1/(g:ℝ))+
      (∑ g∈D,if g≤B then 16*(g0:ℝ)*(T:ℝ)/(R:ℝ) else 0) := by
        simp only [div_eq_mul_inv,mul_inv_rev,one_mul,Finset.sum_add_distrib,← Finset.mul_sum]
        ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hSq (show 0≤64*(g0:ℝ)+16*(g0:ℝ)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hH (show 0≤384*(g0:ℝ)/(M:ℝ) by positivity)
      change _ ≤ _
      calc
        _ ≤ (64*(g0:ℝ)+16*(g0:ℝ)^2)*(1/(G:ℝ))+
          (384*(g0:ℝ)/(M:ℝ))*(k:ℝ)+16*(g0:ℝ)*(T:ℝ)*(B:ℝ)/(R:ℝ) :=
            add_le_add (add_le_add h1 h2) hsum
        _ = _ := by ring

theorem localUnifiedOffBlockCovarianceBound (θ a b a' b' c : ℝ)
    (Q R G m r s τ T K T' M B k : ℕ)
    (hθ : 0≤θ) (hQ : 0<Q) (hQR : Q≤R) (hG : 0<G) (hm : 0<m) (hs : s<m)
    (hc : 0<c) (hT : 0<T) (hK : 0<K) (hT' : 0<T') (hM : 0<M) (hD : 2*Q≤2^k-1)
    (lower : LocalSeparation θ T K)
    (lower' : LocalSeparation θ T' M)
    (hcap : ∀ g : ℕ, 0<g → (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty → g≤B)
    (hdiag : ∀ q∈selectedBand θ a b Q m r s,
      q∈selectedBand θ a' b' R m r s → G<q)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |offBlockCovariance θ a b a' b' Q R m r s|≤
      (k:ℝ)*((G:ℝ)*(216/(K:ℝ))+(G:ℝ)^2*(6*(T:ℝ)/(R:ℝ)))+
      ((64*(r.gcd m:ℝ)+16*(r.gcd m:ℝ)^2)/(G:ℝ)+
        384*(r.gcd m:ℝ)*(k:ℝ)/(M:ℝ)+
        16*(r.gcd m:ℝ)*(T':ℝ)*(B:ℝ)/(R:ℝ)) := by
  rw [offBlockCovarianceSplit θ a b a' b' Q R m r s G hQ (hQ.trans_le hQR) hdiag]
  exact (abs_add_le _ _).trans (add_le_add
    (localSmallBlockCovarianceBound θ a b a' b' c Q R G m r s τ T K k
      hθ hQ hQR hm hs hc hT hK hD lower ha hab hb ha' hab' hb')
    (localLargeBlockCovarianceBound θ a b a' b' c Q R G m r s (r.gcd m) τ T' M B k
      hθ hQ hQR hG hc hT' hM hD lower' hcap))

theorem compatibleBlockLocalCap (θ a b a' b' : ℝ) (Q R m r s g D : ℕ)
    (hθ : 0≤θ) (hQR : Q≤R) (hg : 0<g) (hD : 0<D) (hRpos : 0<R)
    (lower : ∀ (d : ℕ) (p : ℤ), 0<d → d≤2*D → (D:ℝ)/(R:ℝ)≤|(d:ℝ)*θ-(p:ℝ)|)
    (hne : (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty) :
    g≤R/D := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp',hcompat⟩ := mem_filter.mp (show p∈compatibleBlockPairs θ a b a' b' Q R m r s g from hp)
  obtain ⟨hpp,hne',hgcd⟩ := mem_filter.mp (show p∈blockPairs θ a b a' b' Q R m r s g from hp')
  have Hq := (selectedBand_mem θ a b Q m r s p.1).mp (mem_product.mp hpp).1
  have Ht := (selectedBand_mem θ a' b' R m r s p.2).mp (mem_product.mp hpp).2
  have hdq : g∣p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
  have hdt : g∣p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
  have hminD : g∣min p.1 p.2 := by
    rcases le_total p.1 p.2 with H|H
    · simpa [min_eq_left H] using hdq
    · simpa [min_eq_right H] using hdt
  have hmaxD : g∣max p.1 p.2 := by
    rcases le_total p.1 p.2 with H|H
    · simpa [max_eq_right H] using hdt
    · simpa [max_eq_left H] using hdq
  have hlt : min p.1 p.2/g<max p.1 p.2/g := by
    by_contra! H
    have H' := Nat.mul_le_mul_left g H
    rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD] at H'
    omega
  have hR : g*(max p.1 p.2/g)≤2*R := by
    rw [Nat.mul_div_cancel' hmaxD]
    exact max_le (Hq.1.2.le.trans (Nat.mul_le_mul_left 2 hQR)) Ht.1.2.le
  have hcom : (g:ℤ)∣(⌊((g*(max p.1 p.2/g) : ℕ):ℝ)*θ⌋ -
      ⌊((g*(min p.1 p.2/g) : ℕ):ℝ)*θ⌋) := by
    rw [Nat.mul_div_cancel' hminD,Nat.mul_div_cancel' hmaxD]
    rcases le_total p.1 p.2 with H|H
    · rw [min_eq_left H,max_eq_right H]
      exact compatiblePairDiv θ p.1 p.2 g hθ hcompat
    · rw [min_eq_right H,max_eq_left H]
      exact compatiblePairDiv θ p.2 p.1 g hθ hcompat.symm
  let u := min p.1 p.2/g
  let v := max p.1 p.2/g
  have huv : u<v := hlt
  have hvR : g*v≤2*R := hR
  obtain ⟨z,hz⟩ := compatibleDifference θ g u v hg hcom
  have hdiff : 0<v-u := Nat.sub_pos_of_lt huv
  by_contra! hbig
  have hRD : R<g*D := (Nat.div_lt_iff_lt_mul hD).mp hbig
  have hvD : v≤2*D := by
    by_contra! hbad
    have H := Nat.mul_le_mul_left g hbad.le
    nlinarith only [H,hRD,hvR]
  have hnear := lower (v-u) z hdiff ((Nat.sub_le _ _).trans hvD)
  rw [Nat.cast_sub huv.le] at hnear
  have hgr : (0:ℝ)<g := by exact_mod_cast hg
  have hRR : (0:ℝ)<R := by exact_mod_cast hRpos
  have hprod : (R:ℝ)<(g:ℝ)*(D:ℝ) := by exact_mod_cast hRD
  have hratio : 1/(g:ℝ)<(D:ℝ)/(R:ℝ) := by
    apply (div_lt_div_iff₀ hgr hRR).2
    nlinarith only [hprod]
  linarith only [hnear,hz,hratio]


/-- A local-width estimate independent of finite Diophantine type. -/
theorem localDyadicBandWidthBound (θ a b : ℝ) (m r T K j : ℕ) (s : ℤ)
    (hm : 0<m) (hr : r<m) (hQ : 2*m≤2^j)
    (hs0 : 0≤s) (hsm : s<(m:ℤ)) (hT : 0<T) (hK : 0<K)
    (lower : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    (b-a)/(4*(m:ℝ)^2)-(12/(K:ℝ)+(T:ℝ)/(2:ℝ)^j)≤
      dyadicBandMass θ a b (2^j) m r s ∧
    dyadicBandMass θ a b (2^j) m r s≤
      2*(b-a)/(m:ℝ)^2+(12/(K:ℝ)+(T:ℝ)/(2:ℝ)^j) := by
  obtain ⟨u,N,hstart,hfirst,hmod,hcover,hlast,hN,hexact⟩ :=
    completeDyadicProgression (2^j) m r hm hr hQ
  have H := localHarmonicBandMassBounds θ a b 1 (2^j) m 0 T K N u s
    hm hQ hstart hfirst hcover hlast hs0 hsm (by norm_num) hT hK lower ha hab hb
  rw [blockMassTransfer θ a b (2^j) m r u N s hm hexact] at H
  have hNr : (N:ℝ)≤2*(2:ℝ)^j := by exact_mod_cast hN
  have hE : (6*(N:ℝ)/(K:ℝ)+(T:ℝ))/(2:ℝ)^j≤12/(K:ℝ)+(T:ℝ)/(2:ℝ)^j := by
    rw [add_div]
    have h1 : (6*(N:ℝ)/(K:ℝ))/(2:ℝ)^j≤12/(K:ℝ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      field_simp
      linarith only [hNr]
    linarith only [h1]
  push_cast at H
  constructor <;> linarith only [H.1,H.2,hE]

/-- Numerical width error and covariance error, with a single approximation
scale T and a cap parameter D. -/
noncomputable def localWidthError (T K k : ℕ) : ℝ := 12/(K:ℝ)+(T:ℝ)/(2:ℝ)^k

noncomputable def localCovError (m G K T D k : ℕ) : ℝ :=
  ((k:ℝ)+2)*((G:ℝ)*(216/(K:ℝ))+(G:ℝ)^2*(6*(T:ℝ)/(2:ℝ)^k))+
      ((64*(m:ℝ)+16*(m:ℝ)^2)/(G:ℝ)+
        384*(m:ℝ)*((k:ℝ)+2)/(K:ℝ)+16*(m:ℝ)*(T:ℝ)/(D:ℝ))

theorem localCovErrorNonneg (m G K T D k : ℕ) :
    0≤localCovError m G K T D k := by unfold localCovError; positivity

theorem localDyadicCovarianceBound (θ a b a' b' : ℝ) (j k m r s G K T D : ℕ)
    (hθ : 0≤θ) (hjk : j≤k) (hm : 0<m) (hs : s<m)
    (hG : 0<G) (hK : 0<K) (hT : 0<T) (hD : 0<D) (hGR : G<2^k)
    (lower : LocalSeparation θ T K)
    (cap : ∀ (n : ℕ) (p : ℤ), 0<n → n≤2*D → (D:ℝ)/(2:ℝ)^k≤|(n:ℝ)*θ-(p:ℝ)|)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (ha' : 0≤a') (hab' : a'≤b') (hb' : b'≤1) :
    |offBlockCovariance θ a b a' b' (2^j) (2^k) m r s|≤localCovError m G K T D k := by
  let Q : ℕ := 2^j
  let R : ℕ := 2^k
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hQR : Q≤R := Nat.pow_le_pow_right (by norm_num) hjk
  have hD' : 2*Q≤2^(k+2)-1 := by
    have H : 2^(k+2)=4*R := by dsimp [R]; rw [pow_add]; norm_num; ring
    rw [H]; omega
  have hdiag : ∀ q∈selectedBand θ a b Q m r s,
      q∈selectedBand θ a' b' R m r s → G<q := by
    intro q hq ht
    have Hq := (selectedBand_mem θ a b Q m r s q).mp hq
    have Ht := (selectedBand_mem θ a' b' R m r s q).mp ht
    by_cases he : j=k
    · exact hGR.trans_le Ht.1.1
    · have H : 2*Q≤R := by
        dsimp [Q,R]; rw [← pow_succ' (2:ℕ) j]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hcap : ∀ g : ℕ, 0<g → (compatibleBlockPairs θ a b a' b' Q R m r s g).Nonempty → g≤R/D := by
    intro g hg hn
    apply compatibleBlockLocalCap θ a b a' b' Q R m r s g D hθ hQR hg hD hR _ hn
    simpa [R] using cap
  have H := localUnifiedOffBlockCovarianceBound θ a b a' b' 1 Q R G m r s 0 T K T K (R/D) (k+2)
    hθ hQ hQR hG hm hs (by norm_num) hT hK hT hK hD' lower lower hcap hdiag ha hab hb ha' hab' hb'
  have hgcd : (r.gcd m:ℝ)≤m := by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_right r m)
  have hdiv : ((R/D:ℕ):ℝ)*(D:ℝ)≤R := by exact_mod_cast Nat.div_mul_le_self R D
  have hrat : ((R/D:ℕ):ℝ)/(R:ℝ)≤1/(D:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa using hdiv
  have hlast : 16*(r.gcd m:ℝ)*(T:ℝ)*((R/D:ℕ):ℝ)/(R:ℝ)≤16*(m:ℝ)*(T:ℝ)/(D:ℝ) := by
    calc
      _ = 16*(r.gcd m:ℝ)*(T:ℝ)*(((R/D:ℕ):ℝ)/(R:ℝ)) := by ring
      _ ≤ 16*(m:ℝ)*(T:ℝ)*(1/(D:ℝ)) := by gcongr
      _ = _ := by ring
  apply H.trans
  unfold localCovError
  dsimp [R] at hlast ⊢
  push_cast
  apply add_le_add (by rfl)
  apply add_le_add
  · gcongr
  · push_cast at hlast; exact hlast

/-- Everything numerical is isolated in the eventual existence of scales,
with summable errors. No finite-type assumption occurs. -/
def LocalScaleSchedule (θ : ℝ) (m : ℕ) (G K T D : ℕ→ℕ) : Prop :=
  Summable (fun k=>localWidthError (T k) (K k) k) ∧
  Summable (fun k : ℕ=>((k:ℝ)+1)*localCovError m (G k) (K k) (T k) (D k) k) ∧
  ∃ J : ℕ, ∀ k≥J,
    0<G k ∧ 0<K k ∧ 0<T k ∧ 0<D k ∧ G k<2^k ∧ 2*m≤2^k ∧
      LocalSeparation θ (T k) (K k) ∧
      (∀ (n : ℕ) (p : ℤ), 0<n → n≤2*D k → (D k:ℝ)/(2:ℝ)^k≤|(n:ℝ)*θ-(p:ℝ)|)


theorem localWidthMassSummableIff (θ : ℝ) (m r : ℕ) (s : ℤ)
    (a b : ℕ → ℝ) (hm : 0 < m) (hr : r<m)
    (hs0 : 0 ≤ s) (hsm : s < (m : ℤ))
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K T D)
    (hi : ∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1) :
    Summable (fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) ↔
    Summable (fun j => b j-a j) := by
  obtain ⟨hE0,_,J,hJ⟩ := hsc
  let w := fun n : ℕ => b (J+n)-a (J+n)
  let d := fun n : ℕ => dyadicBandMass θ (a (J+n)) (b (J+n)) (2^(J+n)) m r s
  let E := fun n : ℕ => localWidthError (T (J+n)) (K (J+n)) (J+n)
  have H : ∀ n : ℕ, w n/(4*(m:ℝ)^2)-E n≤d n ∧ d n≤2*w n/(m:ℝ)^2+E n := by
    intro n
    let j := J+n
    obtain ⟨_,hK,hT,_,_,hQ,hsep,_⟩ := hJ j (by dsimp [j]; omega)
    exact localDyadicBandWidthBound θ (a j) (b j) m r (T j) (K j) j s hm hr hQ hs0 hsm hT hK hsep
      (hi j).1 (hi j).2.1 (hi j).2.2
  have hE : Summable E := by
    simpa [E,Nat.add_comm] using (summable_nat_add_iff J).mpr hE0
  have hW : ∀ n, 0 ≤ w n := fun n => sub_nonneg.mpr (hi _).2.1
  have hD : ∀ n, 0 ≤ d n := fun n => dyadicBandMassNonneg _ _ _ _ _ _ _
  have hLocal : ∀ n, w n/(4*(m : ℝ)^2)-E n ≤ d n ∧
    d n≤2*w n/(m : ℝ)^2+E n := H
  have hds : Summable (fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) ↔ Summable d := by
    simpa [d,Nat.add_comm] using (summable_nat_add_iff (f := fun j => dyadicBandMass θ (a j) (b j) (2^j) m r s) J).symm
  have hws : Summable (fun j => b j-a j) ↔ Summable w := by
    simpa [w,Nat.add_comm] using (summable_nat_add_iff (f := fun j => b j-a j) J).symm
  rw [hds,hws]
  constructor
  · intro hd
    have hx : Summable (fun n => (4*(m : ℝ)^2)*(d n+E n)) := (hd.add hE).mul_left _
    apply hx.of_nonneg_of_le hW
    intro n
    have h := (hLocal n).1
    have he : w n/(4*(m : ℝ)^2) ≤ d n+E n := by linarith
    rw [div_le_iff₀ (by positivity)] at he
    simpa [mul_comm] using he
  · intro hw
    have hx : Summable (fun n => 2*w n/(m : ℝ)^2+E n) :=
      ((hw.mul_left 2).div_const _).add hE
    exact hx.of_nonneg_of_le hD (fun n => (hLocal n).2)


theorem localReciprocalCriterion (θ : ℝ) (m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (hm : 0<m) (hr : r<m) (hs0 : 0≤s) (hsm : s<(m:ℤ))
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    Summable (selectedReciprocal θ a b m r s) ↔ Summable (fun j=>b j-a j) :=
  (actualReciprocalBlocksIff θ a b m r s).trans
    (localWidthMassSummableIff θ m r s a b hm hr hs0 hsm G K T D hsc hi)

theorem localUniformCovariance (θ : ℝ) (m r s : ℕ) (a b : ℕ→ℝ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K T D)
    (hθ : 0≤θ) (hm : 0<m) (hs : s<m)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    ∃ A : ℝ,0≤A ∧ ∀ N,
      |∑ j∈range N,∑ k∈range N,
        offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s|≤A := by
  apply summableRowsUniform _
    (fun j k=>offBlockCovariance_symm θ (a j) (b j) (a k) (b k) (2^j) (2^k) m r s)
  obtain ⟨_,hE,J,hJ⟩ := hsc
  apply (summable_nat_add_iff J).mp
  apply ((summable_nat_add_iff J).mpr hE).of_nonneg_of_le
  · intro k; exact sum_nonneg (fun _ _=>abs_nonneg _)
  · intro n
    let k := n+J
    obtain ⟨hG,hK,hT,hD,hGR,_,hsep,hcap⟩ := hJ k (by dsimp [k]; omega)
    change (∑ j∈range (k+1),_)≤_
    calc
      _ ≤ ∑ _j∈range (k+1),localCovError m (G k) (K k) (T k) (D k) k := by
        apply sum_le_sum
        intro j hj
        exact localDyadicCovarianceBound θ (a j) (b j) (a k) (b k) j k m r s
          (G k) (K k) (T k) (D k) hθ (by have H:=mem_range.mp hj; omega) hm hs hG hK hT hD hGR hsep hcap
          (hi j).1 (hi j).2.1 (hi j).2.2 (hi k).1 (hi k).2.1 (hi k).2.2
      _ = _ := by simp [nsmul_eq_mul,k]


theorem localDivergentPrefixMean (θ : ℝ) (m r s : ℕ) (a b : ℕ→ℝ)
    (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m) (G K U D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K U D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    ∀ M : ℝ, ∃ N : ℕ, M≤meanSum
      (fun q : ↥(prefixBands θ a b m r s N)=>q.val/(r.gcd m)) := by
  intro M
  by_contra! h
  apply hW
  apply (localReciprocalCriterion θ m r (s:ℤ) a b hm hr (by positivity)
    (by exact_mod_cast hs) G K U D hsc hi).mp
  apply summable_of_sum_range_le (c:=M) (selectedReciprocalNonneg θ a b m r (s:ℤ))
  intro n
  have H := h n
  rw [prefixMean θ a b m r s n hm,prefixBandSumReciprocal θ a b m r s n hθ] at H
  have h0 : (1:ℝ)≤r.gcd m := by exact_mod_cast Nat.gcd_pos_of_pos_right r hm
  have hmass : 0≤∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q :=
    sum_nonneg (fun q _=>selectedReciprocalNonneg θ a b m r (s:ℤ) q)
  calc
    _ ≤ ∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q :=
      sum_le_sum_of_subset_of_nonneg (range_mono n.lt_two_pow_self.le)
        (fun q _ _=>selectedReciprocalNonneg θ a b m r (s:ℤ) q)
    _ ≤ (r.gcd m:ℝ)*(∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q) := by
      simpa using mul_le_mul_of_nonneg_right h0 hmass
    _ ≤ M := H.le

theorem localAccessibleSurvivorSmall (θ : ℝ) (m r s : ℕ) (a b : ℕ→ℝ)
    (T : ℕ→ℕ) (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m)
    (G K U D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K U D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    ∀ ε : ℝ,0<ε → ∃ X0 : ℕ,∀ X≥X0,
      (accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ)≤ε := by
  classical
  intro ε he
  obtain ⟨C,hC,hcov⟩ := localUniformCovariance θ m r s a b G K U D hsc hθ hm hs hi
  obtain ⟨N,hN⟩ := localDivergentPrefixMean θ m r s a b hθ hm hr hs G K U D hsc hi hW
    (max 1 (2*(1+C)/ε))
  let P := prefixBands θ a b m r s N
  let g := r.gcd m
  let q := fun i : ↥P=>i.val/g
  let rem := fun i : ↥P=>slopeRemainder θ i.val/g
  let act := fun i : ↥P=>T i.val
  let A := meanSum q
  let Y : ℕ := ∑ i : ↥P,act i
  let D : ℝ := (Y:ℝ)+((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/A^2
  have hA1 : 1≤A := (le_max_left _ _).trans hN
  have hA : 0<A := by linarith
  have hA' : 2*(1+C)/ε≤A := (le_max_right _ _).trans hN
  have hA2 : 0<A^2 := sq_pos_of_pos hA
  have hbase : (A+C)/A^2≤ε/2 := by
    have h1 : (A+C)/A^2≤(1+C)/A := by
      apply (div_le_div_iff₀ hA2 hA).2
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hA1),hA1,
        mul_nonneg (mul_nonneg hC hA.le) (sub_nonneg.mpr hA1)]
    apply h1.trans
    have H := (div_le_iff₀ he).1 hA'
    apply (div_le_iff₀ hA).2
    nlinarith only [H]
  have hq : ∀ i : ↥P,0<q i := by
    intro i
    have hi0 := ((prefixBands_mem θ a b m r s N i.val).mp i.property).1
    have hd := (prefixProfileDvd θ a b m r s N i.val i.property).1
    exact Nat.div_pos (Nat.le_of_dvd hi0 hd) (Nat.gcd_pos_of_pos_right _ hm)
  have hY : ∀ i : ↥P,act i≤Y := by
    intro i
    exact single_le_sum (s:=Finset.univ) (fun j _=>Nat.zero_le (act j)) (mem_univ i)
  have hvar : periodicVariance q rem≤A+C :=
    prefixVarianceBound θ a b m r s N hm C (hcov N)
  obtain ⟨X0,hX0⟩ := exists_nat_gt (max 1 (2*D/ε))
  refine ⟨X0,?_⟩
  intro X hX
  have hXr : (X0:ℝ)≤X := by exact_mod_cast hX
  have hXposR : (0:ℝ)<X := lt_of_lt_of_le (by linarith [le_max_left (1:ℝ) (2*D/ε)]) hXr
  have hXpos : 0<X := by exact_mod_cast hXposR
  have hsmall : D/(X:ℝ)≤ε/2 := by
    have H : 2*D/ε≤(X:ℝ) := (le_max_right _ _).trans (hX0.le.trans hXr)
    have H' := (div_le_iff₀ he).1 H
    apply (div_le_iff₀ hXposR).2
    nlinarith only [H']
  have hsub := accessibleSurvivorLeBank θ a b m r s N X T hθ hm
  have H := activatedHeadcountBound q rem act X Y hXpos hq hY hA
  calc
    _ ≤ (activatedSurvivorCount q rem act X:ℝ)/(X:ℝ) := by
      apply div_le_div_of_nonneg_right _ hXposR.le
      exact_mod_cast hsub
    _ ≤ (Y:ℝ)/(X:ℝ)+(periodicVariance q rem+
      ((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/(X:ℝ))/A^2 := H
    _ ≤ (A+C)/A^2+D/(X:ℝ) := by
      dsimp [D]
      calc
        _ ≤ (Y:ℝ)/(X:ℝ)+(A+C+
          ((Fintype.card ↥P:ℝ)^2+2*A*(Fintype.card ↥P:ℝ))/(X:ℝ))/A^2 := by gcongr
        _ = _ := by ring
    _ ≤ ε := by linarith only [hbase,hsmall]

theorem localDivergentBandDensity (θ : ℝ) (m r s : ℕ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hθ : 0≤θ) (hm : 0<m) (hr : r<m) (hs : s<m)
    (G K U D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K U D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
      atTop (𝓝 (1/(r.gcd m:ℝ))) := by
  classical
  let P := deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T
  let g := r.gcd m
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hm
  have hpart : ∀ X, modCount X g s=countPred P X+accessibleSurvivorCount θ a b m r s T X := by
    intro X
    have H := countPredPartition P (fun n=>n≡s [MOD g]) X
      (fun n hn=>deletedImpliesAccessible θ a b m r s T hθ n hn)
    have hmod : modCount X g s=countPred (fun n=>n≡s [MOD g]) X := by
      unfold modCount countPred
      apply congrArg Finset.card
      exact @Finset.filter_congr_decidable ℕ (range X) (fun n=>n≡s [MOD g])
        (fun n=>@Nat.instDecidableModEq g n s) (fun n=>Classical.propDecidable _)
    rw [hmod]
    exact H
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨X0,hX0⟩ := localAccessibleSurvivorSmall θ m r s a b T hθ hm hr hs G K U D hsc hi hW
    (ε/3) (by positivity)
  obtain ⟨Y,hY⟩ := exists_nat_gt (max 1 (3/ε))
  refine ⟨max X0 Y,?_⟩
  intro X hX
  have hX1 : X0≤X := (le_max_left _ _).trans hX
  have hX2 : Y≤X := (le_max_right _ _).trans hX
  have hXR : (Y:ℝ)≤X := by exact_mod_cast hX2
  have hXpos : (0:ℝ)<X := by linarith [le_max_left (1:ℝ) (3/ε)]
  have hfrac : 1/(X:ℝ)<ε/3 := by
    apply (div_lt_iff₀ hXpos).mpr
    have H := (le_max_right (1:ℝ) (3/ε)).trans_lt (hY.trans_le hXR)
    have H' := (div_lt_iff₀ he).mp H
    nlinarith only [H']
  have hS := hX0 X hX1
  have hM : |(modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ)|≤1/(X:ℝ) := by
    have H := singleCountError X g s hg
    have heq : (modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ) =
        ((modCount X g s:ℝ)-(X:ℝ)/(g:ℝ))/(X:ℝ) := by
          field_simp
    rw [heq,abs_div,abs_of_pos hXpos]
    exact div_le_div_of_nonneg_right H hXpos.le
  change dist (countFraction P X) (1/(g:ℝ))<ε
  rw [Real.dist_eq]
  have heq : countFraction P X-1/(g:ℝ) =
      ((modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ))-
      (accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ) := by
    unfold countFraction
    rw [hpart X,Nat.cast_add,add_div]
    ring
  rw [heq]
  calc
    _ ≤ |(modCount X g s:ℝ)/(X:ℝ)-1/(g:ℝ)|+
        |(accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ)| := abs_sub _ _
    _ ≤ 1/(X:ℝ)+ε/3 := by
      have hnon : 0≤(accessibleSurvivorCount θ a b m r s T X:ℝ)/(X:ℝ) := by positivity
      rw [abs_of_nonneg hnon]
      exact add_le_add hM hS
    _ < _ := by linarith only [hfrac,he]

theorem localSummableBandDensity (θ : ℝ) (m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hm : 0<m) (hr : r<m)
    (hs0 : 0≤s) (hsm : s < (m : ℤ))
    (G K U D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K U D)
    (hi : ∀ j, 0≤a j ∧ a j≤b j ∧ b j≤1)
    (hT : ∀ q,q≤T q) (hW : Summable (fun j=>b j-a j)) :
    let R := slopeSelected θ a b m r s
    let rem := slopeRemainder θ
    Summable (reciprocalRule R) ∧ ∃ β : ℝ,
      Tendsto (countFraction (deletedBy R rem T)) atTop (𝓝 β) ∧
      Tendsto (prefixDensityValue R rem) atTop (𝓝 β) := by
  dsimp
  have hS := (localReciprocalCriterion θ m r s a b hm hr hs0 hsm G K U D hsc hi).mpr hW
  rw [←slopeReciprocalEq] at hS
  refine ⟨hS,?_⟩
  obtain ⟨β,hDensity⟩ := summableActivatedDensity (slopeSelected θ a b m r s) (slopeRemainder θ) T hT hS
  exact ⟨β,hDensity,prefixDensityConvergence _ _ _ hT hS β hDensity⟩

theorem localBandDensityDichotomy (θ : ℝ) (m r s : ℕ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hθ : 0≤θ) (hθ1 : θ<1)
    (hm : 0<m) (hr : r<m) (hs : s<m) (G K U D : ℕ→ℕ) (hsc : LocalScaleSchedule θ m G K U D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) (hT : ∀ q,q≤T q) :
    (Summable (fun j=>b j-a j) →
      Summable (reciprocalRule (slopeSelected θ a b m r (s:ℤ))) ∧
      ∃ β : ℝ,
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 β) ∧
        Tendsto (prefixDensityValue (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ))
          atTop (𝓝 β)) ∧
    (¬Summable (fun j=>b j-a j) →
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 (1/(r.gcd m:ℝ)))) := by
  constructor
  · intro h
    exact localSummableBandDensity θ m r (s:ℤ) a b T hm hr (by positivity)
      (by exact_mod_cast hs) G K U D hsc hi hT h
  · exact localDivergentBandDensity θ m r s a b T hθ hm hr hs G K U D hsc hi

#print axioms localDyadicBandWidthBound
#print axioms localDyadicCovarianceBound
#print axioms localWidthMassSummableIff
#print axioms localUniformCovariance
#print axioms localBandDensityDichotomy
/-- A particularly simple finite test: polynomial cutoffs and one
Dirichlet scale per dyadic block. The exponential size requirements
are automatic once k is sufficiently large. -/
def PolynomialWindowTests (θ : ℝ) (m : ℕ) (T : ℕ→ℕ) : Prop :=
  ∃ J : ℕ, ∀ k≥J,
    1≤k ∧ 0<T k ∧ k^4<2^k ∧ 2*m≤2^k ∧
      T k*k^14≤2^k ∧ LocalSeparation θ (T k) (k^9) ∧
      (∀ (n : ℕ) (p : ℤ), 0<n → n≤2*(T k*k^4) →
        ((T k*k^4:ℕ):ℝ)/(2:ℝ)^k≤|(n:ℝ)*θ-(p:ℝ)|)

theorem polynomialLocalSchedule (θ : ℝ) (m : ℕ) (T : ℕ→ℕ)
    (h : PolynomialWindowTests θ m T) :
    LocalScaleSchedule θ m (fun k=>k^4) (fun k=>k^9) T (fun k=>T k*k^4) := by
  obtain ⟨J,hJ⟩ := h
  have hnum : ∀ k≥J, localWidthError (T k) (k^9) k≤13/(k:ℝ)^4 ∧
      ((k:ℝ)+1)*localCovError m (k^4) (k^9) (T k) (T k*k^4) k≤
        2*(666+1232*(m:ℝ)+16*(m:ℝ)^2)/(k:ℝ)^3 := by
    intro k hk
    obtain ⟨hk1,hT,hG,hQ,hTR,hsep,hcap⟩ := hJ k hk
    have hkR : (1:ℝ)≤k := by exact_mod_cast hk1
    have hkp : (0:ℝ)<k := by linarith
    have hTp : (0:ℝ)<T k := by exact_mod_cast hT
    have hTR' : (T k:ℝ)*(k:ℝ)^14≤(2:ℝ)^k := by exact_mod_cast hTR
    have hrat : (T k:ℝ)/(2:ℝ)^k≤1/(k:ℝ)^14 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simpa using hTR'
    have hpow (i j : ℕ) (hij : i≤j) : 1/(k:ℝ)^j≤1/(k:ℝ)^i :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hkR hij)
    have hW : localWidthError (T k) (k^9) k≤13/(k:ℝ)^4 := by
      unfold localWidthError
      push_cast
      have H9 := mul_le_mul_of_nonneg_left (hpow 4 9 (by omega)) (show (0:ℝ)≤12 by norm_num)
      have H14 := hrat.trans (hpow 4 14 (by omega))
      calc
        _ = 12*(1/(k:ℝ)^9)+(T k:ℝ)/(2:ℝ)^k := by ring
        _ ≤ 12*(1/(k:ℝ)^4)+1/(k:ℝ)^4 := add_le_add H9 H14
        _ = _ := by ring
    have hA : (k:ℝ)^4*(216/(k:ℝ)^9)=216/(k:ℝ)^5 := by field_simp <;> ring
    have hB : ((k:ℝ)^4)^2*(6*(T k:ℝ)/(2:ℝ)^k)≤6/(k:ℝ)^6 := by
      calc
        _ = 6*((k:ℝ)^4)^2*((T k:ℝ)/(2:ℝ)^k) := by ring
        _ ≤ 6*((k:ℝ)^4)^2*(1/(k:ℝ)^14) := by gcongr
        _ = _ := by field_simp <;> ring
    have hAB : ((k:ℝ)+2)*((k:ℝ)^4*(216/(k:ℝ)^9)+
        ((k:ℝ)^4)^2*(6*(T k:ℝ)/(2:ℝ)^k))≤666/(k:ℝ)^4 := by
      rw [hA]
      have H : 6/(k:ℝ)^6≤6/(k:ℝ)^5 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hpow 5 6 (by omega)) (show (0:ℝ)≤6 by norm_num)
      calc
        _ ≤ (3*(k:ℝ))*(216/(k:ℝ)^5+6/(k:ℝ)^5) := by
          apply mul_le_mul (by linarith) (add_le_add le_rfl (hB.trans H)) (by positivity) (by positivity)
        _ = _ := by field_simp <;> ring
    have hC : 384*(m:ℝ)*((k:ℝ)+2)/(k:ℝ)^9≤1152*(m:ℝ)/(k:ℝ)^4 := by
      calc
        _ ≤ 384*(m:ℝ)*(3*(k:ℝ))/(k:ℝ)^9 := by gcongr; linarith
        _ = 1152*(m:ℝ)/(k:ℝ)^8 := by field_simp <;> ring
        _ ≤ _ := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hpow 4 8 (by omega))
            (show 0≤1152*(m:ℝ) by positivity)
    have hD : 16*(m:ℝ)*(T k:ℝ)/((T k:ℝ)*(k:ℝ)^4)=16*(m:ℝ)/(k:ℝ)^4 := by
      field_simp
    have hCov : localCovError m (k^4) (k^9) (T k) (T k*k^4) k≤
        (666+1232*(m:ℝ)+16*(m:ℝ)^2)/(k:ℝ)^4 := by
      unfold localCovError
      push_cast
      rw [hD]
      calc
        _ ≤ 666/(k:ℝ)^4+((64*(m:ℝ)+16*(m:ℝ)^2)/(k:ℝ)^4+
            1152*(m:ℝ)/(k:ℝ)^4+16*(m:ℝ)/(k:ℝ)^4) :=
          add_le_add hAB (add_le_add (add_le_add le_rfl hC) le_rfl)
        _ = _ := by ring
    refine ⟨hW,?_⟩
    calc
      _ ≤ (2*(k:ℝ))*((666+1232*(m:ℝ)+16*(m:ℝ)^2)/(k:ℝ)^4) :=
        mul_le_mul (by linarith) hCov (localCovErrorNonneg ..) (by positivity)
      _ = _ := by field_simp <;> ring
  refine ⟨?_,?_,J,?_⟩
  · apply (summable_nat_add_iff J).mp
    apply ((summable_nat_add_iff J).mpr
      (((Real.summable_one_div_nat_pow (p:=4)).mpr (by omega)).mul_left 13)).of_nonneg_of_le
    · intro k; unfold localWidthError; positivity
    · intro k
      simpa only [div_eq_mul_inv,one_mul] using (hnum (k+J) (by omega)).1
  · apply (summable_nat_add_iff J).mp
    apply ((summable_nat_add_iff J).mpr
      (((Real.summable_one_div_nat_pow (p:=3)).mpr (by omega)).mul_left
        (2*(666+1232*(m:ℝ)+16*(m:ℝ)^2)))).of_nonneg_of_le
    · intro k; exact mul_nonneg (by positivity) (localCovErrorNonneg ..)
    · intro k
      simpa only [div_eq_mul_inv,one_mul] using (hnum (k+J) (by omega)).2
  · intro k hk
    obtain ⟨hk1,hT,hG,hQ,hTR,hsep,hcap⟩ := hJ k hk
    exact ⟨by positivity,by positivity,hT,by positivity,hG,hQ,hsep,hcap⟩

#print axioms polynomialLocalSchedule

theorem polynomialBandDensityDichotomy (θ : ℝ) (m r s : ℕ)
    (a b : ℕ→ℝ) (T : ℕ→ℕ) (hθ : 0≤θ) (hθ1 : θ<1)
    (hm : 0<m) (hr : r<m) (hs : s<m) (U : ℕ→ℕ) (hsc : PolynomialWindowTests θ m U)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) (hT : ∀ q,q≤T q) :
    (Summable (fun j=>b j-a j) →
      Summable (reciprocalRule (slopeSelected θ a b m r (s:ℤ))) ∧
      ∃ β : ℝ,
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 β) ∧
        Tendsto (prefixDensityValue (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ))
          atTop (𝓝 β)) ∧
    (¬Summable (fun j=>b j-a j) →
        Tendsto (countFraction (deletedBy (slopeSelected θ a b m r (s:ℤ)) (slopeRemainder θ) T))
          atTop (𝓝 (1/(r.gcd m:ℝ)))) := by
  exact localBandDensityDichotomy θ m r s a b T hθ hθ1 hm hr hs _ _ _ _
    (polynomialLocalSchedule θ m U hsc) hi hT

#print axioms polynomialBandDensityDichotomy


/-- Both directions of reciprocal-width equivalence under the finite tests. -/
theorem polynomialReciprocalCriterion (θ : ℝ) (m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (hm : 0<m) (hr : r<m) (hs0 : 0≤s) (hsm : s<(m:ℤ))
    (U : ℕ→ℕ) (hsc : PolynomialWindowTests θ m U)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    Summable (reciprocalRule (slopeSelected θ a b m r s)) ↔ Summable (fun j=>b j-a j) := by
  rw [slopeReciprocalEq]
  exact localReciprocalCriterion θ m r s a b hm hr hs0 hsm _ _ _ _
    (polynomialLocalSchedule θ m U hsc) hi

#print axioms localRotationDiscrepancy
#print axioms localWeightedRotation
#print axioms localWeightedProfileProgression
#print axioms localRefinedCellError
#print axioms localSmallBlockCovarianceBound
#print axioms localLargeBlockCovarianceBound
#print axioms localUnifiedOffBlockCovarianceBound
#print axioms compatibleBlockLocalCap
#print axioms localReciprocalCriterion
#print axioms polynomialReciprocalCriterion
#print axioms localDivergentBandDensity
#print axioms localSummableBandDensity
end ShrinkingBands


/-! ## Thinning -/

open Finset
namespace Thinning

/-- Full average over the cyclic orbit of the step u. Repetitions do
not matter since every orbit element occurs equally often. -/
noncomputable def orbitFraction (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (u v : ZMod L) : ℝ :=
  (∑ t : ZMod L, if v+t*u∈A then (1:ℝ) else 0)/(L:ℝ)

theorem orbitFraction_shift (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (u v t : ZMod L) :
    orbitFraction L A u (v+t*u)=orbitFraction L A u v := by
  unfold orbitFraction
  congr 1
  calc
    _ = ∑ x : ZMod L, if v+(t+x)*u∈A then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [add_mul,add_assoc]
    _ = _ := by
      exact Equiv.sum_comp (Equiv.addLeft t) (fun x : ZMod L=>if v+x*u∈A then (1:ℝ) else 0)

noncomputable def goodOrbit (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (ε : ℝ) (u : ZMod L) : Finset (ZMod L) :=
  univ.filter (fun v=>1-ε≤orbitFraction L A u v)

theorem mem_goodOrbit_shift (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (ε : ℝ) (u v t : ZMod L) :
    v+t*u∈goodOrbit L A ε u ↔ v∈goodOrbit L A ε u := by
  simp [goodOrbit,orbitFraction_shift L A u v t]

/-- The good-orbit restriction is invariant under any translation along
the orbit. -/
theorem sum_good_shift (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (ε : ℝ) (u t : ZMod L) (f : ZMod L→ℝ) :
    (∑ v∈goodOrbit L A ε u,f (v+t*u))=∑ v∈goodOrbit L A ε u,f v := by
  classical
  unfold goodOrbit
  rw [sum_filter,sum_filter]
  calc
    _ = ∑ v : ZMod L, if 1-ε≤orbitFraction L A u (v+t*u) then f (v+t*u) else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [orbitFraction_shift L A u v t]
    _ = _ := Equiv.sum_comp (Equiv.addRight (t*u)) (fun v : ZMod L=>if 1-ε≤orbitFraction L A u v then f v else 0)

/-- Average over high-coverage orbits equals the number of good starting
points lying in A. -/
theorem sum_good_fraction (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (ε : ℝ) (u : ZMod L) :
    (∑ v∈goodOrbit L A ε u,orbitFraction L A u v)=
    ∑ v∈goodOrbit L A ε u,if v∈A then (1:ℝ) else 0 := by
  classical
  let H := goodOrbit L A ε u
  let f := fun v : ZMod L=>if v∈A then (1:ℝ) else 0
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  unfold orbitFraction
  change (∑ v∈H,(∑ t : ZMod L,f (v+t*u))/(L:ℝ))=∑ v∈H,f v
  rw [←sum_div,sum_comm]
  simp_rw [show ∀ t : ZMod L, (∑ v∈H,f (v+t*u))=∑ v∈H,f v from
    fun t=>sum_good_shift L A ε u t f]
  simp [hL]

theorem allPairsCount (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    (∑ u : ZMod L,∑ v : ZMod L, if v∈A ∧ v+u∈A then (1:ℝ) else 0)=(A.card:ℝ)^2 := by
  classical
  rw [sum_comm]
  have h : ∀ v : ZMod L, (∑ u : ZMod L,if v∈A ∧ v+u∈A then (1:ℝ) else 0)=
      if v∈A then (A.card:ℝ) else 0 := by
    intro v
    by_cases hv:v∈A
    · simp only [hv,true_and,if_true]
      calc
        _ = ∑ x : ZMod L,if x∈A then (1:ℝ) else 0 :=
          Equiv.sum_comp (Equiv.addLeft v) _
        _ = _ := by simp
    · simp [hv]
  simp_rw [h]
  rw [←Finset.sum_filter]
  simp [pow_two]

/-- Stronger clipped overlap bound: the sum of max(0,2f-1) over
all profiles is at most the number of independent pairs in A. -/
theorem clippedOrbitPairBound (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (u : ZMod L) :
    (∑ v : ZMod L,max 0 (2*orbitFraction L A u v-1))≤
      ∑ v : ZMod L,if v∈A ∧ v+u∈A then (1:ℝ) else 0 := by
  classical
  let H := goodOrbit L A (1/2) u
  let f := fun v : ZMod L=>if v∈A then (1:ℝ) else 0
  have hrewrite : (∑ v : ZMod L,max 0 (2*orbitFraction L A u v-1))=
      ∑ v∈H,(2*orbitFraction L A u v-1) := by
    unfold H goodOrbit
    rw [sum_filter]
    apply sum_congr rfl
    intro v hv
    by_cases hv':1-1/2≤orbitFraction L A u v
    · rw [if_pos hv',max_eq_right (by linarith)]
    · rw [if_neg hv',max_eq_left (by linarith)]
  rw [hrewrite,sum_sub_distrib,←mul_sum,sum_good_fraction L A (1/2) u,sum_const,nsmul_eq_mul]
  have h2 : (∑ v∈H,f (v+u))=∑ v∈H,f v := by
    simpa only [one_mul] using sum_good_shift L A (1/2) u 1 f
  have h3 : (∑ v∈H,(f v+f (v+u)-1))≤∑ v∈H,if v∈A ∧ v+u∈A then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro v hv
    dsimp [f]
    split_ifs <;> norm_num <;> simp_all
  have h4 : (∑ v∈H,if v∈A ∧ v+u∈A then (1:ℝ) else 0)≤
      ∑ v : ZMod L,if v∈A ∧ v+u∈A then (1:ℝ) else 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by split_ifs <;> norm_num)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,h2] at h3
  change 2*(∑ v∈H,f v)-(H.card:ℝ)*1≤_
  linarith only [h3,h4]

theorem clippedProfileBound (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    (∑ u : ZMod L,∑ v : ZMod L,max 0 (2*orbitFraction L A u v-1))≤(A.card:ℝ)^2 := by
  rw [←allPairsCount L A]
  exact sum_le_sum (fun u _=>clippedOrbitPairBound L A u)

#print axioms clippedProfileBound
end Thinning


/-! ## Transfer -/
open Finset Filter Topology
namespace Thinning

noncomputable def profileWeight {ι κ : Type*} [DecidableEq κ]
    (B : Finset ι) (w : ι→ℝ) (p : ι→κ) (j : κ) : ℝ :=
  ∑ q∈B,if p q=j then w q else 0

theorem profileWeightedSum {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Finset ι) (w : ι→ℝ) (p : ι→κ) (c : κ→ℝ) :
    (∑ q∈B,w q*c (p q))=∑ j,c j*profileWeight B w p j := by
  classical
  unfold profileWeight
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [show (∑ j,c j*(if p q=j then w q else 0))=
      ∑ j,if p q=j then c j*w q else 0 by
    apply sum_congr rfl
    intro j hj
    split_ifs <;> ring]
  simp [mul_comm]

theorem profileWeightedUpper {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Finset ι) (w : ι→ℝ) (p : ι→κ) (c : κ→ℝ) (b E : ℝ)
    (hc : ∀ j,0≤c j ∧ c j≤1) (hE : 0≤E)
    (hp : ∀ j,profileWeight B w p j≤b+E) :
    (∑ q∈B,w q*c (p q))≤b*(∑ j,c j)+(Fintype.card κ:ℝ)*E := by
  rw [profileWeightedSum]
  calc
    _ ≤ ∑ j,c j*(b+E) := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hp j) (hc j).1)
    _ = b*(∑ j,c j)+(∑ j,c j)*E := by rw [←sum_mul]; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ hE
      calc
        _ ≤ ∑ _j : κ,(1:ℝ) := sum_le_sum (fun j _=>(hc j).2)
        _ = _ := by simp

theorem clippingSplit {ι : Type*} [DecidableEq ι]
    (B R : Finset ι) (w f : ι→ℝ) (hR : R⊆B)
    (hw : ∀ q∈B,0≤w q) :
    (∑ q∈R,w q)≤
      (∑ q∈B,w q*max 0 (2*f q-1))+2*(∑ q∈R,w q*(1-f q)) := by
  calc
    _ ≤ ∑ q∈R,(w q*max 0 (2*f q-1)+2*(w q*(1-f q))) := by
      apply sum_le_sum
      intro q hq
      have H := mul_le_mul_of_nonneg_left (le_max_right 0 (2*f q-1)) (hw q (hR hq))
      linarith only [H]
    _ = (∑ q∈R,w q*max 0 (2*f q-1))+2*(∑ q∈R,w q*(1-f q)) := by
      rw [sum_add_distrib,←mul_sum]
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg hR (fun q hq _=>
      mul_nonneg (hw q hq) (le_max_left _ _))) le_rfl

/-- Abstract finite arithmetic estimate: retained weights pay either
the clipped two-point mass, or twice their missed mass. -/
theorem finiteClippedRetention {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B R : Finset ι) (w : ι→ℝ) (p : ι→κ) (f : κ→ℝ) (b E U V : ℝ)
    (hR : R⊆B) (hw : ∀ q∈B,0≤w q) (hf : ∀ j,f j≤1)
    (hb : 0≤b) (hE : 0≤E)
    (hp : ∀ j,profileWeight B w p j≤b+E)
    (hc : (∑ j,max 0 (2*f j-1))≤U)
    (hmiss : (∑ q∈R,w q*(1-f (p q)))≤V) :
    (∑ q∈R,w q)≤b*U+(Fintype.card κ:ℝ)*E+2*V := by
  have hclip (j : κ) : 0≤max 0 (2*f j-1) ∧ max 0 (2*f j-1)≤1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [hf j])⟩
  have hp' := profileWeightedUpper B w p (fun j=>max 0 (2*f j-1)) b E hclip hE hp
  exact (clippingSplit B R w (fun q=>f (p q)) hR hw).trans
    (add_le_add (hp'.trans (add_le_add (mul_le_mul_of_nonneg_left hc hb) le_rfl))
      (mul_le_mul_of_nonneg_left hmiss (by norm_num)))

/-- If a finite set has fraction d and W has centered second moment V,
its W-mass is at most d M + eta M + V/(4 eta M). Young's inequality
avoids a square-root in the formal statement. -/
theorem missedMomentBound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (E : Finset Ω) (W : Ω→ℝ) (M η V : ℝ)
    (hM : 0<M) (hη : 0<η)
    (hV : (∑ x : Ω,(W x-M)^2)/(Fintype.card Ω:ℝ)≤V) :
    (∑ x∈E,W x)/(Fintype.card Ω:ℝ)≤
      ((E.card:ℝ)/(Fintype.card Ω:ℝ))*M+η*M+V/(4*η*M) := by
  have hηM : 0<η*M := by positivity
  have hpoint (x : Ω) : W x≤M+η*M+(W x-M)^2/(4*η*M) := by
    have H : W x-(M+η*M)≤(W x-M)^2/(4*η*M) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (W x-M-2*η*M)]
    linarith only [H]
  have hSum : (∑ x∈E,W x)≤(E.card:ℝ)*(M+η*M)+
      (∑ x : Ω,(W x-M)^2)/(4*η*M) := by
    calc
      _ ≤ ∑ x∈E,(M+η*M+(W x-M)^2/(4*η*M)) := sum_le_sum (fun x _=>hpoint x)
      _ = (E.card:ℝ)*(M+η*M)+(∑ x∈E,(W x-M)^2)/(4*η*M) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div]
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _=>by positivity)
  have hN : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have hD : (E.card:ℝ)/(Fintype.card Ω:ℝ)≤1 := by
    apply (div_le_iff₀ hN).2
    simpa only [one_mul] using (show (E.card:ℝ)≤Fintype.card Ω by exact_mod_cast Finset.card_le_univ E)
  calc
    _ ≤ ((E.card:ℝ)*(M+η*M)+(∑ x : Ω,(W x-M)^2)/(4*η*M))/(Fintype.card Ω:ℝ) :=
      div_le_div_of_nonneg_right hSum hN.le
    _ = ((E.card:ℝ)/(Fintype.card Ω:ℝ))*M+
        ((E.card:ℝ)/(Fintype.card Ω:ℝ))*(η*M)+
        ((∑ x : Ω,(W x-M)^2)/(Fintype.card Ω:ℝ))/(4*η*M) := by ring
    _ ≤ _ := by
      apply add_le_add _ (div_le_div_of_nonneg_right hV (by positivity))
      apply add_le_add le_rfl
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hηM.le

#print axioms finiteClippedRetention
#print axioms missedMomentBound
end Thinning

open Filter Topology
namespace Thinning
theorem clippedLimit (R M betaJ : ℕ→ℝ) (beta : ℝ)
    (hbeta : 0≤beta) (hJ : ∀ J,0≤betaJ J ∧ betaJ J≤beta)
    (hlim : Tendsto betaJ atTop (𝓝 beta))
    (hstep : ∀ J δ,0<δ → ∀ᶠ n in atTop,R n/M n≤(betaJ J)^2+2*(beta-betaJ J)+δ) :
    ∀ δ>0,∀ᶠ n in atTop,R n/M n≤beta^2+δ := by
  intro δ hδ
  obtain ⟨J,hJ'⟩ := Metric.tendsto_atTop.mp hlim (δ/4) (by positivity)
  have hdist := hJ' J le_rfl
  rw [Real.dist_eq,abs_lt] at hdist
  have hsq : (betaJ J)^2≤beta^2 := pow_le_pow_left₀ (hJ J).1 (hJ J).2 2
  filter_upwards [hstep J (δ/2) (by positivity)] with n hn
  linarith only [hn,hsq,hdist.1]

#print axioms clippedLimit
end Thinning


/-! ## ProfilePatch -/
open Finset Filter Topology
namespace ShrinkingBands

noncomputable def canonicalProgressionMass (Q m : ℕ) : ℝ :=
    ∑ i∈range (Q/m),1/((Q:ℝ)+(m:ℝ)*(i:ℝ))

/-- All complete progressions in one block have almost the same
harmonic mass, with no logarithm lemma needed. -/
theorem progressionMassNearCanonical (Q m u N : ℕ)
    (hQ : 0<Q) (hm : 0<m) (hu : Q≤u) (hu' : u<Q+m)
    (hcover : 2*Q≤u+m*N) (hlast : ∀ i<N,u+m*i<2*Q) :
    |(∑ i∈range N,1/((u:ℝ)+(m:ℝ)*(i:ℝ)))-canonicalProgressionMass Q m|≤1/(Q:ℝ) := by
  have hu0 : 0<u := by omega
  let n := Q/m
  let f := fun i : ℕ=>1/((Q:ℝ)+(m:ℝ)*(i:ℝ))
  let w := fun i : ℕ=>1/((u:ℝ)+(m:ℝ)*(i:ℝ))
  have hn : m*n+Q%m=Q := Nat.div_add_mod Q m
  have hrem := Nat.mod_lt Q hm
  have hnN : n≤N := by
    by_contra! hbad
    have H := Nat.mul_le_mul_left m (show N+1≤n by omega)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega
  have hNn : N≤n+1 := by
    by_contra! hbad
    have H := hlast (n+1) hbad
    rw [Nat.mul_add,Nat.mul_one] at H
    omega
  have hf : ∀ i,0≤f i := by intro i; dsimp [f]; positivity
  have hw : ∀ i,0≤w i := by intro i; dsimp [w]; positivity
  have hle : ∀ i,w i≤f i := by
    intro i
    dsimp [w,f]
    apply one_div_le_one_div_of_le (by positivity)
    have H : (Q:ℝ)≤u := by exact_mod_cast hu
    linarith
  have hge : ∀ i,f (i+1)≤w i := by
    intro i
    dsimp [w,f]
    apply one_div_le_one_div_of_le (by positivity)
    have H : (u:ℝ)<(Q:ℝ)+m := by exact_mod_cast hu'
    push_cast
    linarith only [H]
  have htop : (∑ i∈range N,w i)≤(∑ i∈range n,f i)+f 0 := by
    calc
      _ ≤ ∑ i∈range N,f i := sum_le_sum (fun i _=>hle i)
      _ ≤ ∑ i∈range (n+1),f i := sum_le_sum_of_subset_of_nonneg (range_mono hNn) (fun i _ _=>hf i)
      _ = (∑ i∈range n,f i)+f n := sum_range_succ _ _
      _ ≤ _ := by
        gcongr
        dsimp [f]
        apply one_div_le_one_div_of_le (by positivity)
        norm_num
        positivity
  have hbot : (∑ i∈range n,f i)-f 0≤∑ i∈range N,w i := by
    calc
      _ ≤ (∑ i∈range n,f (i+1)) := by
        have H := sum_range_succ' f n
        rw [sum_range_succ] at H
        linarith [hf n]
      _ ≤ ∑ i∈range n,w i := sum_le_sum (fun i _=>hge i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hnN) (fun i _ _=>hw i)
  change |(∑ i∈range N,w i)-(∑ i∈range n,f i)|≤1/(Q:ℝ)
  have hf0 : f 0=1/(Q:ℝ) := by simp [f]
  rw [abs_le,←hf0]
  constructor <;> linarith only [htop,hbot]

/-- Explicit common main term for all input/output residue pairs. -/
theorem localProfileMainTerm (θ a b : ℝ) (Q m r T K : ℕ) (s : ℤ)
    (hm : 0<m) (hr : r<m) (hQ : 2*m≤Q) (hs0 : 0≤s) (hs : s<(m:ℤ))
    (hT : 0<T) (hK : 0<K) (hsep : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    |dyadicBandMass θ a b Q m r s-
      ((b-a)/(m:ℝ))*canonicalProgressionMass Q m|≤12/(K:ℝ)+(T:ℝ)/(Q:ℝ)+1/(Q:ℝ) := by
  obtain ⟨u,N,hstart,hfirst,hmod,hcover,hlast,hN,hexact⟩ := completeDyadicProgression Q m r hm hr hQ
  have hQp : 0<Q := by omega
  have hu : 0<u := by omega
  let w := fun i : ℕ=>1/((u:ℝ)+(m:ℝ)*(i:ℝ))
  have hw : ∀ i,0≤w i := by intro i; dsimp [w]; positivity
  have hmono : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have H := localWeightedProfileProgression θ a b 1 m 1 0 T K N u s hm hs0 hs (by norm_num)
    (by decide) hT hK (by simpa using hsep) ha hab hb w hw hmono
  simp only [Nat.cast_one,mul_one] at H
  change |harmonicBandMass θ a b m N u s-((b-a)/(m:ℝ))*(∑ i∈range N,w i)|≤
      (6*(N:ℝ)/(K:ℝ)+(T:ℝ))*w 0 at H
  rw [blockMassTransfer θ a b Q m r u N s hm hexact] at H
  have hNr : (N:ℝ)≤2*(Q:ℝ) := by exact_mod_cast hN
  have hW0 : w 0≤1/(Q:ℝ) := by
    simp only [w,Nat.cast_zero,mul_zero,add_zero]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hstart)
  have hE : (6*(N:ℝ)/(K:ℝ)+(T:ℝ))*w 0≤12/(K:ℝ)+(T:ℝ)/(Q:ℝ) := by
    calc
      _ ≤ (6*(N:ℝ)/(K:ℝ)+(T:ℝ))*(1/(Q:ℝ)) := by gcongr
      _ ≤ (6*(2*(Q:ℝ))/(K:ℝ)+(T:ℝ))*(1/(Q:ℝ)) := by gcongr
      _ = _ := by field_simp <;> ring
  have hp := progressionMassNearCanonical Q m u N hQp hm hstart hfirst hcover hlast
  change |(∑ i∈range N,w i)-canonicalProgressionMass Q m|≤1/(Q:ℝ) at hp
  have hcoef : 0≤(b-a)/(m:ℝ) := by positivity
  have hc1 : (b-a)/(m:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).2
    have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
    linarith
  have he : dyadicBandMass θ a b Q m r s-((b-a)/(m:ℝ))*canonicalProgressionMass Q m =
      (dyadicBandMass θ a b Q m r s-((b-a)/(m:ℝ))*(∑ i∈range N,w i))+
      ((b-a)/(m:ℝ))*((∑ i∈range N,w i)-canonicalProgressionMass Q m) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add (H.trans hE)
  rw [abs_mul,abs_of_nonneg hcoef]
  calc
    _ ≤ ((b-a)/(m:ℝ))*(1/(Q:ℝ)) := by gcongr
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (by positivity : 0≤1/(Q:ℝ))

#print axioms progressionMassNearCanonical
#print axioms localProfileMainTerm

theorem dyadicBandMassIf (θ a b : ℝ) (Q m r : ℕ) (s : ℤ) :
    dyadicBandMass θ a b Q m r s=
    ∑ q∈Ico Q (2*Q),if q%m=r ∧ ⌊(q:ℝ)*θ⌋%(m:ℤ)=s ∧
      a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b then 1/(q:ℝ) else 0 := by
  classical
  unfold dyadicBandMass
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  split_ifs <;> simp_all

theorem dyadicProfilesPartition (θ a b : ℝ) (Q m : ℕ) (hm : 0<m) :
    (∑ r∈range m,∑ s∈range m,dyadicBandMass θ a b Q m r (s:ℤ))=
    dyadicBandMass θ a b Q 1 0 0 := by
  classical
  simp_rw [dyadicBandMassIf]
  rw [sum_comm]
  have hswap : (∑ s∈range m,∑ r∈range m,∑ q∈Ico Q (2*Q),
      if q%m=r ∧ ⌊(q:ℝ)*θ⌋%(m:ℤ)=(s:ℤ) ∧
        a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b then 1/(q:ℝ) else 0)=
      ∑ q∈Ico Q (2*Q),∑ s∈range m,∑ r∈range m,
      if q%m=r ∧ ⌊(q:ℝ)*θ⌋%(m:ℤ)=(s:ℤ) ∧
        a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b then 1/(q:ℝ) else 0 := by
    calc
      _ = ∑ s∈range m,∑ q∈Ico Q (2*Q),∑ r∈range m,_ :=
        sum_congr rfl (fun _ _=>sum_comm)
      _ = _ := sum_comm
  rw [hswap]
  apply sum_congr rfl
  intro q hq
  let v := (⌊(q:ℝ)*θ⌋%(m:ℤ)).toNat
  have hv0 : 0≤⌊(q:ℝ)*θ⌋%(m:ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hv : (v:ℤ)=⌊(q:ℝ)*θ⌋%(m:ℤ) := Int.toNat_of_nonneg hv0
  have hvm : v<m := by
    have H := Int.emod_lt_of_pos ⌊(q:ℝ)*θ⌋ (show (0:ℤ)<m by exact_mod_cast hm)
    rw [←hv] at H
    exact_mod_cast H
  have hqm := Nat.mod_lt q hm
  by_cases hb' : a≤Int.fract ((q:ℝ)*θ) ∧ Int.fract ((q:ℝ)*θ)<b
  · simp only [hb',and_true,Nat.mod_one,Int.emod_one,eq_self_iff_true,true_and,if_true]
    rw [←hv]
    simp only [Int.natCast_inj]
    rw [show (∑ s∈range m,∑ r∈range m,if q%m=r ∧ v=s then 1/(q:ℝ) else 0)=
      ∑ s∈range m,if v=s then ∑ r∈range m,if q%m=r then 1/(q:ℝ) else 0 else 0 by
        apply sum_congr rfl
        intro s hs
        by_cases h:v=s <;> simp [h]]
    simp [Finset.sum_ite_eq',mem_range.mpr hqm,mem_range.mpr hvm]
  · simp [hb']

/-- Absolute discrepancy of each pair profile relative to the full block,
with a common summable error. -/
theorem localProfileUniformError (θ a b : ℝ) (Q m r T K : ℕ) (s : ℕ)
    (hm : 0<m) (hr : r<m) (hs : s<m) (hQ : 2*m≤Q)
    (hT : 0<T) (hK : 0<K) (hsep : LocalSeparation θ T K)
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    |dyadicBandMass θ a b Q m r (s:ℤ)-
      dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2|≤
      2*(12/(K:ℝ)+(T:ℝ)/(Q:ℝ)+1/(Q:ℝ)) := by
  let E := 12/(K:ℝ)+(T:ℝ)/(Q:ℝ)+1/(Q:ℝ)
  let z := ((b-a)/(m:ℝ))*canonicalProgressionMass Q m
  have hloc : ∀ r∈range m,∀ s∈range m,
      |dyadicBandMass θ a b Q m r (s:ℤ)-z|≤E := by
    intro r hr s hs
    exact localProfileMainTerm θ a b Q m r T K s hm (mem_range.mp hr) hQ
      (by positivity) (by exact_mod_cast mem_range.mp hs) hT hK hsep ha hab hb
  have hsum :
      |dyadicBandMass θ a b Q 1 0 0-(m:ℝ)^2*z|≤(m:ℝ)^2*E := by
    rw [←dyadicProfilesPartition θ a b Q m hm]
    have H : (∑ r∈range m,∑ s∈range m,dyadicBandMass θ a b Q m r (s:ℤ))-(m:ℝ)^2*z=
      ∑ r∈range m,∑ s∈range m,(dyadicBandMass θ a b Q m r (s:ℤ)-z) := by
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      ring
    rw [H]
    calc
      _ ≤ ∑ r∈range m,∑ s∈range m,|dyadicBandMass θ a b Q m r (s:ℤ)-z| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _=>abs_sum_le_sum_abs _ _))
      _ ≤ ∑ r∈range m,∑ s∈range m,E := sum_le_sum (fun r hr=>sum_le_sum (fun s hs=>hloc r hr s hs))
      _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]
  have hs' : |z-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2|≤E := by
    have hmP : 0<(m:ℝ)^2 := by positivity
    rw [show z-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2=
      -(dyadicBandMass θ a b Q 1 0 0-(m:ℝ)^2*z)/(m:ℝ)^2 by field_simp <;> ring,
      abs_div,abs_neg,abs_of_pos hmP]
    exact (div_le_iff₀ hmP).2 (by simpa only [mul_comm] using hsum)
  change _≤2*E
  calc
    _ ≤ |dyadicBandMass θ a b Q m r (s:ℤ)-z|+
        |z-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2| := by
      have H := abs_add_le (dyadicBandMass θ a b Q m r (s:ℤ)-z)
        (z-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2)
      rw [show (dyadicBandMass θ a b Q m r (s:ℤ)-z)+
        (z-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2)=
        dyadicBandMass θ a b Q m r (s:ℤ)-dyadicBandMass θ a b Q 1 0 0/(m:ℝ)^2 by ring] at H
      exact H
    _ ≤ E+E := add_le_add (hloc r (mem_range.mpr hr) s (mem_range.mpr hs)) hs'
    _ = _ := by ring

#print axioms dyadicProfilesPartition
#print axioms localProfileUniformError

/-- Uniform bounded absolute error for every complete dyadic prefix. -/
theorem localProfilePrefixError (θ : ℝ) (a b : ℕ→ℝ) (m r s : ℕ)
    (hm : 0<m) (hr : r<m) (hs : s<m)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ n,
    |(∑ q∈range (2^n),selectedReciprocal θ a b m r (s:ℤ) q)-
      (∑ q∈range (2^n),selectedReciprocal θ a b 1 0 0 q)/(m:ℝ)^2|≤C := by
  let err := fun k=>|dyadicBandMass θ (a k) (b k) (2^k) m r (s:ℤ)-
    dyadicBandMass θ (a k) (b k) (2^k) 1 0 0/(m:ℝ)^2|
  obtain ⟨hE,_,J,hJ⟩ := hsc
  let J' := max J (2*m)
  have hgeo : Summable (fun k : ℕ=>1/(2:ℝ)^k) := by
    simpa only [one_div_pow] using (summable_geometric_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num))
  have hES : Summable (fun k=>2*(localWidthError (T k) (K k) k+1/(2:ℝ)^k)) :=
    (hE.add hgeo).mul_left 2
  have hsum : Summable err := by
    apply (summable_nat_add_iff J').mp
    apply ((summable_nat_add_iff J').mpr hES).of_nonneg_of_le
    · intro k; exact abs_nonneg _
    · intro k
      let j := k+J'
      have hj : J≤j := by dsimp [j,J']; omega
      obtain ⟨_,hK,hT,_,_,_,hsep,_⟩ := hJ j hj
      have hq : 2*m≤2^j := by
        have H : 2*m≤j := by dsimp [j,J']; omega
        exact H.trans j.lt_two_pow_self.le
      change err j≤_
      unfold err localWidthError
      have H := localProfileUniformError θ (a j) (b j) (2^j) m r (T j) (K j) s
        hm hr hs hq hT hK hsep (hi j).1 (hi j).2.1 (hi j).2.2
      push_cast at H
      exact H
  refine ⟨∑' k,err k,tsum_nonneg (fun _=>abs_nonneg _),?_⟩
  intro n
  rw [←actualPrefixMass θ a b m r (s:ℤ) n,←actualPrefixMass θ a b 1 0 0 n,
    sum_div,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (hsum.sum_le_tsum _ (fun _ _=>abs_nonneg _))

#print axioms localProfilePrefixError
end ShrinkingBands


/-! ## CountBridge -/

open Finset Filter Topology
namespace Thinning

theorem sumRangeBlocks (q N : ℕ) (f : ℕ→ℝ) :
    (∑ n∈range (q*N),f n)=∑ i∈range N,∑ j∈range q,f (q*i+j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem sumZModRange (L : ℕ) [NeZero L] (f : ZMod L→ℝ) :
    (∑ i∈range L,f (i:ZMod L))=∑ t : ZMod L,f t := by
  classical
  refine sum_bij (fun i _=>(i:ZMod L)) ?_ ?_ ?_ ?_
  · intro i hi; exact mem_univ _
  · intro i hi j hj he
    have H := congrArg ZMod.val he
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] using H
  · intro t ht
    exact ⟨t.val,mem_range.mpr (ZMod.val_lt t),ZMod.natCast_zmod_val t⟩
  · intros; rfl

theorem sumZModMultiple (L N : ℕ) [NeZero L] (f : ZMod L→ℝ) :
    (∑ i∈range (L*N),f (i:ZMod L))=(N:ℝ)*∑ t : ZMod L,f t := by
  rw [sumRangeBlocks]
  have H (i : ℕ) : (∑ j∈range L,f ((L*i+j:ℕ):ZMod L))=∑ t : ZMod L,f t := by
    rw [←sumZModRange L f]
    apply sum_congr rfl
    intro j hj
    push_cast
    simp [ZMod.natCast_self]
  simp_rw [H]
  simp [nsmul_eq_mul]

theorem orbitFraction_le_one (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (u v : ZMod L) :
    orbitFraction L A u v≤1 := by
  unfold orbitFraction
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))).2
  calc
    _ ≤ ∑ _t : ZMod L,(1:ℝ) := sum_le_sum (fun _ _=>by split_ifs <;> norm_num)
    _ = 1*(L:ℝ) := by simp

/-- Exact conditional orbit mass in any common period q L N. -/
theorem hitOutsideOrbitAverage (L q a N : ℕ) [NeZero L] (hq : 0<q) (hN : 0<N)
    (A : Finset (ZMod L)) :
    (∑ n∈range (q*(L*N)),if (n:ZMod L)∈A then 0 else ShrinkingBands.hit q a n)/
      ((q*(L*N):ℕ):ℝ)=
      (1-orbitFraction L A (q:ZMod L) (a:ZMod L))/(q:ℝ) := by
  classical
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hNR : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  let f := fun n : ℕ=>if (n:ZMod L)∈A then (0:ℝ) else ShrinkingBands.hit q a n
  let r := a%q
  let g := fun t : ZMod L=>if (r:ZMod L)+t*(q:ZMod L)∈A then (0:ℝ) else 1
  have hr : r<q := Nat.mod_lt _ hq
  have hinner (i : ℕ) : (∑ j∈range q,f (q*i+j))=g (i:ZMod L) := by
    have H (j : ℕ) (hj : j∈range q) : f (q*i+j)=if r=j then g (i:ZMod L) else 0 := by
      have hmod : (q*i+j)≡a [MOD q] ↔ r=j := by
        unfold Nat.ModEq r
        rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hj),eq_comm]
      unfold f ShrinkingBands.hit
      rw [if_congr hmod rfl rfl]
      by_cases he:r=j
      · subst j
        simp [g,add_comm,mul_comm]
      · simp [he]
    rw [sum_congr rfl H]
    simp [mem_range.mpr hr]
  have hshift : orbitFraction L A (q:ZMod L) (r:ZMod L)=
      orbitFraction L A (q:ZMod L) (a:ZMod L) := by
    have H := Nat.div_add_mod a q
    have H' : (r:ZMod L)+(a/q:ℕ)*(q:ZMod L)=(a:ZMod L) := by
      have Hnat : r+(a/q)*q=a := by simpa [r,Nat.add_comm,Nat.mul_comm] using H
      simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun n : ℕ=>(n:ZMod L)) Hnat
    conv_rhs => rw [←H']
    exact (orbitFraction_shift L A _ _ _).symm
  have hg : (∑ t : ZMod L,g t)=(L:ℝ)*(1-orbitFraction L A (q:ZMod L) (a:ZMod L)) := by
    have H (t : ZMod L) : g t=1-(if (r:ZMod L)+t*(q:ZMod L)∈A then (1:ℝ) else 0) := by
      dsimp [g]; split_ifs <;> norm_num
    simp_rw [H]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card,←hshift]
    unfold orbitFraction
    field_simp [hL]
  change (∑ n∈range (q*(L*N)),f n)/((q*(L*N):ℕ):ℝ)=_
  rw [sumRangeBlocks]
  simp_rw [hinner]
  rw [sumZModMultiple L N g,hg]
  push_cast
  field_simp [hL,hqR,hNR] <;> ring

#print axioms hitOutsideOrbitAverage
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands
noncomputable def baseBank (θ : ℝ) (a b : ℕ→ℝ) (n : ℕ) :=
    prefixBands θ a b 1 0 0 n
noncomputable def baseWeight (q : ℕ) : ℝ := 1/(q:ℝ)
noncomputable def orbitProfile (L : ℕ) (θ : ℝ) (q : ℕ) : ZMod L × ZMod L :=
    ((q:ZMod L),(slopeRemainder θ q:ZMod L))
noncomputable def baseMass (θ : ℝ) (a b : ℕ→ℝ) (n : ℕ) : ℝ :=
    ∑ q∈baseBank θ a b n,baseWeight q

theorem profileBankFilter (θ : ℝ) (a b : ℕ→ℝ) (L n : ℕ) [NeZero L]
    (j : ZMod L×ZMod L) :
    (baseBank θ a b n).filter (fun q=>orbitProfile L θ q=j)=
      prefixBands θ a b L j.1.val j.2.val n := by
  classical
  ext q
  rw [mem_filter]
  unfold baseBank
  rw [prefixBands_mem,prefixBands_mem]
  have H (x : ℕ) (y : ZMod L) : (x:ZMod L)=y ↔ x%L=y.val := by
    constructor
    · intro h
      rw [←h,ZMod.val_natCast]
    · intro h
      rw [←ZMod.natCast_zmod_val y,←h,ZMod.natCast_mod]
  simp [orbitProfile,Prod.ext_iff,H,Nat.mod_one]
  tauto

theorem profileWeightBound (θ : ℝ) (a b : ℕ→ℝ)
    (L : ℕ) [NeZero L] (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ n (j : ZMod L×ZMod L),
      profileWeight (baseBank θ a b n) baseWeight (orbitProfile L θ) j≤
      baseMass θ a b n/(L:ℝ)^2+C := by
  classical
  have hL : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
  choose C hC hbound using fun (j : ZMod L×ZMod L)=>
    localProfilePrefixError θ a b L j.1.val j.2.val hL (ZMod.val_lt _) (ZMod.val_lt _) G K T D hsc hi
  refine ⟨∑ j,C j,sum_nonneg (fun j _=>(hC j)),?_⟩
  intro n j
  have H := hbound j n
  have hbase := prefixBandSumReciprocal θ a b 1 0 0 n hθ
  simp only [Nat.cast_zero] at hbase
  rw [←prefixBandSumReciprocal θ a b L j.1.val j.2.val n hθ,←hbase] at H
  unfold profileWeight
  rw [←sum_filter,profileBankFilter]
  simp only [baseWeight,baseMass,baseBank]
  have hC' : C j≤∑ j,C j := single_le_sum (fun k _=>hC k) (mem_univ j)
  linarith only [(abs_le.mp H).2,hC']

#print axioms profileWeightBound
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands

theorem periodicPrefixMod (R : ℕ→Prop) (a : ℕ→ℕ) (J L n : ℕ)
    (hdiv : ∀ q≤J,0<q→q∣L) :
    periodicPrefix R a J (n%L) ↔ periodicPrefix R a J n := by
  constructor
  · rintro ⟨q,hq,hR,hq0,hmod⟩
    refine ⟨q,hq,hR,hq0,?_⟩
    unfold Nat.ModEq at hmod ⊢
    rwa [Nat.mod_mod_of_dvd _ (hdiv q hq hq0)] at hmod
  · rintro ⟨q,hq,hR,hq0,hmod⟩
    refine ⟨q,hq,hR,hq0,?_⟩
    unfold Nat.ModEq at hmod ⊢
    rwa [Nat.mod_mod_of_dvd _ (hdiv q hq hq0)]

theorem prefixZeroActivation (R : ℕ→Prop) (a : ℕ→ℕ) (J n : ℕ) :
    prefixDeletedBy R a (fun _=>0) J n ↔ periodicPrefix R a J n := by
  unfold prefixDeletedBy periodicPrefix
  simp

theorem periodicPrefixTendsto (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ) :
    Tendsto (countFraction (periodicPrefix R a J)) atTop (𝓝 (prefixDensityValue R a J)) := by
  have H : periodicPrefix R a J=prefixDeletedBy R a (fun _=>0) J :=
    funext (fun n=>propext (prefixZeroActivation R a J n).symm)
  rw [H]
  exact finitePrefixDensity R a (fun _=>0) J

theorem prefixDensityMonotone (R : ℕ→Prop) (a : ℕ→ℕ) :
    Monotone (prefixDensityValue R a) := by
  classical
  intro J K hJK
  apply le_of_tendsto_of_tendsto' (periodicPrefixTendsto R a J) (periodicPrefixTendsto R a K)
  intro n
  unfold countFraction countPred
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show (range n).filter (periodicPrefix R a J)⊆
      (range n).filter (periodicPrefix R a K) from by
    intro x hx
    obtain ⟨hx',q,hq,hR,hq0,hmod⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx',q,hq.trans hJK,hR,hq0,hmod⟩)

theorem prefixDensityBounds (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ) :
    0≤prefixDensityValue R a J ∧ prefixDensityValue R a J≤1 := by
  classical
  unfold prefixDensityValue countPred
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity)).2
  simpa only [one_mul] using (show
    (((range J.factorial).filter (periodicPrefix R a J)).card:ℝ)≤J.factorial by
      have H := card_filter_le (s:=range J.factorial) (p:=periodicPrefix R a J)
      rw [card_range] at H
      exact_mod_cast H)

theorem prefixDensityLimit (R : ℕ→Prop) (a : ℕ→ℕ) :
    ∃ beta : ℝ,0≤beta ∧ beta≤1 ∧
      (∀ J,0≤prefixDensityValue R a J ∧ prefixDensityValue R a J≤beta) ∧
      Tendsto (prefixDensityValue R a) atTop (𝓝 beta) := by
  let f := prefixDensityValue R a
  have hbd : BddAbove (Set.range f) := ⟨1,by rintro _ ⟨J,rfl⟩; exact (prefixDensityBounds R a J).2⟩
  let beta := ⨆ J,f J
  have hlim : Tendsto f atTop (𝓝 beta) := tendsto_atTop_ciSup (prefixDensityMonotone R a) hbd
  have hle (J : ℕ) : f J≤beta := le_ciSup hbd J
  have h0 : 0≤beta := (prefixDensityBounds R a 0).1.trans (hle 0)
  have h1 : beta≤1 := ciSup_le (fun J=>(prefixDensityBounds R a J).2)
  exact ⟨beta,h0,h1,fun J=>⟨(prefixDensityBounds R a J).1,hle J⟩,hlim⟩

/-- Actual activated lower density is at least the limit of finite
periodic prefix densities, even with arbitrary finite delays. -/
theorem lowerDensityFromPrefixLimit (R : ℕ→Prop) (a T : ℕ→ℕ) (beta : ℝ)
    (hlim : Tendsto (prefixDensityValue R a) atTop (𝓝 beta)) :
    ∀ δ>0,∀ᶠ n in atTop,beta-δ≤countFraction (deletedBy R a T) n := by
  intro δ hδ
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hlim (δ/2) (by positivity)
  have hj := hJ J le_rfl
  rw [Real.dist_eq,abs_lt] at hj
  have H := Metric.tendsto_atTop.mp (finitePrefixDensity R a T J) (δ/2) (by positivity)
  obtain ⟨N,hN⟩ := H
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN n hn
  rw [Real.dist_eq,abs_lt] at h
  linarith only [h.1,hj.1,prefixDeletedFractionLE R a T J n]

noncomputable def residueSet (L : ℕ) [NeZero L] (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ) :
    Finset (ZMod L) := by
  classical
  exact univ.filter (fun v=>periodicPrefix R a J v.val)

theorem residueSetDensity (L : ℕ) [NeZero L] (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ)
    (hL : L=J.factorial) :
    ((residueSet L R a J).card:ℝ)/(L:ℝ)=prefixDensityValue R a J := by
  classical
  unfold prefixDensityValue countPred
  rw [←hL]
  congr 1
  unfold residueSet
  rw [←sum_boole,←sum_boole]
  rw [←sumZModRange L]
  apply sum_congr rfl
  intro n hn
  rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]

theorem mem_residueSet_iff (L : ℕ) [NeZero L] (R : ℕ→Prop) (a : ℕ→ℕ) (J n : ℕ)
    (hL : L=J.factorial) :
    (n:ZMod L)∈residueSet L R a J ↔ periodicPrefix R a J n := by
  simp only [residueSet,mem_filter,mem_univ,true_and,ZMod.val_natCast]
  exact periodicPrefixMod R a J L n (fun q hq hq0=>hL.symm ▸ Nat.dvd_factorial hq0 hq)

theorem baseMassTendsto (θ : ℝ) (a b : ℕ→ℝ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    Tendsto (baseMass θ a b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  have hns : ¬Summable (selectedReciprocal θ a b 1 0 0) := by
    intro h
    exact hW ((localReciprocalCriterion θ 1 0 0 a b (by decide) (by decide) (by norm_num) (by norm_num)
      G K T D hsc hi).mp h)
  obtain ⟨N,hN⟩ : ∃ N,M≤∑ q∈range N,selectedReciprocal θ a b 1 0 0 q := by
    by_contra! h
    apply hns
    exact summable_of_sum_range_le (c:=M) (selectedReciprocalNonneg θ a b 1 0 0) (fun N=>(h N).le)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold baseMass baseWeight baseBank
  rw [prefixBandSumReciprocal θ a b 1 0 0 n hθ]
  exact hN.trans (sum_le_sum_of_subset_of_nonneg (range_mono (hn.trans n.lt_two_pow_self.le))
    (fun q _ _=>selectedReciprocalNonneg θ a b 1 0 0 q))

#print axioms prefixDensityLimit
#print axioms lowerDensityFromPrefixLimit
#print axioms baseMassTendsto
end Thinning


/-! ## MainThinning -/
open Finset Filter Topology
namespace Thinning
open ShrinkingBands

noncomputable def retainedBank (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (baseBank θ a b n).filter R

noncomputable def retainedMass (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (n : ℕ) : ℝ :=
  ∑ q∈retainedBank θ a b R n,baseWeight q

noncomputable def bankHits (θ : ℝ) (B : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ q∈B,hit q (slopeRemainder θ q) x

theorem hitNonneg (q a x : ℕ) : 0≤hit q a x := by unfold hit; positivity

/-- A finite retained bank's outside-A reciprocal mass is bounded by
the full base bank's hit mass on the newly covered points. -/
theorem bankMissBound (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (J n P L : ℕ)
    [NeZero L] (hL : L=J.factorial) (hP : 0<P)
    (hdiv : ∀ q∈baseBank θ a b n,∃ N>0,P=q*(L*N)) :
    let B := baseBank θ a b n
    let S := retainedBank θ a b R n
    let A := residueSet L R (slopeRemainder θ) J
    let E : Finset ℕ := by
      classical
      exact (range P).filter (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
        ¬periodicPrefix R (slopeRemainder θ) J x)
    (∑ q∈S,baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L)))≤
      (∑ x∈E,bankHits θ B x)/(P:ℝ) := by
  classical
  dsimp only
  let B := baseBank θ a b n
  let S := retainedBank θ a b R n
  let A := residueSet L R (slopeRemainder θ) J
  let E := (range P).filter (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
      ¬periodicPrefix R (slopeRemainder θ) J x)
  have hSB : S⊆B := filter_subset _ _
  have hq (q : ℕ) (hq : q∈B) : 0<q := ((prefixBands_mem θ a b 1 0 0 n q).mp hq).1
  have hqY (q : ℕ) (hq : q∈B) : q≤2^n := ((prefixBands_mem θ a b 1 0 0 n q).mp hq).2.1.le
  have hEq (q : ℕ) (hqs : q∈S) :
      baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L))=
      (∑ x∈E,hit q (slopeRemainder θ q) x)/(P:ℝ) := by
    obtain ⟨N,hN,hPN⟩ := hdiv q (hSB hqs)
    have H := hitOutsideOrbitAverage L q (slopeRemainder θ q) N (hq q (hSB hqs)) hN A
    rw [←hPN] at H
    have Hsum : (∑ x∈range P,if (x:ZMod L)∈A then 0 else hit q (slopeRemainder θ q) x)=
        ∑ x∈E,hit q (slopeRemainder θ q) x := by
      unfold E
      rw [sum_filter]
      apply sum_congr rfl
      intro x hx
      have hA : (x:ZMod L)∈A ↔ periodicPrefix R (slopeRemainder θ) J x :=
        mem_residueSet_iff L R (slopeRemainder θ) J x hL
      by_cases hd : x≡slopeRemainder θ q [MOD q]
      · have hdel : periodicPrefix R (slopeRemainder θ) (2^n) x :=
          ⟨q,hqY q (hSB hqs),(mem_filter.mp hqs).2,hq q (hSB hqs),hd⟩
        by_cases hJ : periodicPrefix R (slopeRemainder θ) J x
        · have hA' := hA.mpr hJ
          simp [hA',hJ,hdel]
        · have hA' : ¬(x:ZMod L)∈A := fun h=>hJ (hA.mp h)
          simp [hA',hJ,hdel]
      · simp [hit,hd]
    rw [Hsum] at H
    unfold baseWeight
    rw [H]
    ring
  change (∑ q∈S,baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L)))≤_
  calc
    _ = ∑ q∈S,(∑ x∈E,hit q (slopeRemainder θ q) x)/(P:ℝ) := sum_congr rfl hEq
    _ = (∑ x∈E,∑ q∈S,hit q (slopeRemainder θ q) x)/(P:ℝ) := by rw [←sum_div,sum_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro x hx
      exact sum_le_sum_of_subset_of_nonneg hSB (fun q _ _=>hitNonneg _ _ _)

theorem missedMomentRangeBound (P : ℕ) (hP : 0<P)
    (E : Finset ℕ) (hE : E⊆range P) (W : ℕ→ℝ) (M η V : ℝ)
    (hM : 0<M) (hη : 0<η)
    (hV : (∑ x∈range P,(W x-M)^2)/(P:ℝ)≤V) :
    (∑ x∈E,W x)/(P:ℝ)≤((E.card:ℝ)/(P:ℝ))*M+η*M+V/(4*η*M) := by
  have hηM : 0<η*M := by positivity
  have hpoint (x : ℕ) : W x≤M+η*M+(W x-M)^2/(4*η*M) := by
    have H : W x-(M+η*M)≤(W x-M)^2/(4*η*M) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (W x-M-2*η*M)]
    linarith only [H]
  have hSum : (∑ x∈E,W x)≤(E.card:ℝ)*(M+η*M)+
      (∑ x∈range P,(W x-M)^2)/(4*η*M) := by
    calc
      _ ≤ ∑ x∈E,(M+η*M+(W x-M)^2/(4*η*M)) := sum_le_sum (fun x _=>hpoint x)
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div]
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hE (fun _ _ _=>by positivity)
  have hN : 0<(P:ℝ) := by positivity
  have hD : (E.card:ℝ)/(P:ℝ)≤1 := by
    apply (div_le_iff₀ hN).2
    simpa only [one_mul] using (show (E.card:ℝ)≤P by exact_mod_cast (card_le_card hE).trans (by simp))
  calc
    _ ≤ ((E.card:ℝ)*(M+η*M)+(∑ x∈range P,(W x-M)^2)/(4*η*M))/(P:ℝ) :=
      div_le_div_of_nonneg_right hSum hN.le
    _ = ((E.card:ℝ)/(P:ℝ))*M+((E.card:ℝ)/(P:ℝ))*(η*M)+
          ((∑ x∈range P,(W x-M)^2)/(P:ℝ))/(4*η*M) := by ring
    _ ≤ _ := by
      apply add_le_add _ (div_le_div_of_nonneg_right hV (by positivity))
      apply add_le_add le_rfl
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hηM.le

theorem bankVarianceUpper (θ : ℝ) (a b : ℕ→ℝ) (n P : ℕ) (hP : 0<P)
    (C : ℝ) (hC : |∑ j∈range n,∑ k∈range n,
      offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) 1 0 0|≤C) :
    (∑ x∈range P,(bankHits θ (baseBank θ a b n) x-baseMass θ a b n)^2)/(P:ℝ)≤
      baseMass θ a b n+C+
      (((baseBank θ a b n).card:ℝ)^2+2*baseMass θ a b n*((baseBank θ a b n).card:ℝ))/(P:ℝ) := by
  classical
  let B := baseBank θ a b n
  let q := fun i : ↥B=>i.val
  let rem := fun i : ↥B=>slopeRemainder θ i.val
  have hq (i : ↥B) : 0<q i := ((prefixBands_mem θ a b 1 0 0 n i.val).mp i.property).1
  have H := empiricalVarianceUpper q rem P hP hq
  have hvar := prefixVarianceBound θ a b 1 0 0 n (by decide) C hC
  simp only [Nat.gcd_zero_left,Nat.div_one] at hvar
  change periodicVariance q rem≤meanSum q+C at hvar
  have hmean : meanSum q=baseMass θ a b n := by
    unfold meanSum baseMass baseWeight pSingle
    exact (Finset.sum_subtype (p:=fun j=>j∈B) B (fun _=>Iff.rfl) (fun j=>1/(j:ℝ))).symm
  have hhit (x : ℕ) : hitSum q rem x=bankHits θ B x := by
    unfold hitSum bankHits
    exact (Finset.sum_subtype (p:=fun j=>j∈B) B (fun _=>Iff.rfl) (fun j=>hit j (slopeRemainder θ j) x)).symm
  simp_rw [hmean,hhit,Fintype.card_coe] at H
  rw [hmean] at hvar
  exact H.trans (add_le_add hvar le_rfl)

#print axioms bankMissBound
#print axioms bankVarianceUpper
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands

/-- Finite prefix retention bound. The profile error is fixed once
the approximating bank J is fixed, independently of the new prefix. -/
theorem finiteThinningStep (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (beta C : ℝ) (hC : 0≤C)
    (hbeta : ∀ J,prefixDensityValue R (slopeRemainder θ) J≤beta)
    (hcov : ∀ n,|∑ j∈range n,∑ k∈range n,
      offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) 1 0 0|≤C)
    (J : ℕ) :
    ∃ C' : ℝ,0≤C' ∧ ∀ n, J≤2^n → 0<baseMass θ a b n → ∀ η>0,
      retainedMass θ a b R n≤
      baseMass θ a b n*(prefixDensityValue R (slopeRemainder θ) J)^2+
        C'+2*((beta-prefixDensityValue R (slopeRemainder θ) J+3*η)*baseMass θ a b n+
          (baseMass θ a b n+C+1)/(4*η*baseMass θ a b n)) := by
  classical
  let L := J.factorial
  have hL : 0<L := Nat.factorial_pos J
  letI : NeZero L := ⟨hL.ne'⟩
  let A := residueSet L R (slopeRemainder θ) J
  let bJ := prefixDensityValue R (slopeRemainder θ) J
  obtain ⟨E0,hE0,hprof⟩ := profileWeightBound θ a b L hθ G K T D hsc hi
  refine ⟨(L:ℝ)^2*E0,by positivity,?_⟩
  intro n hJ hM η hη
  let B := baseBank θ a b n
  let S := retainedBank θ a b R n
  let M := baseMass θ a b n
  have hMp : 0<M := hM
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) J) η hη
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) (2^n)) η hη
  let Err := (B.card:ℝ)^2+2*M*(B.card:ℝ)
  obtain ⟨N3,hN3⟩ := exists_nat_gt (max 1 Err)
  let N0 := max N1 (max N2 N3)
  let P := L*(2^n).factorial*N0
  have hN30 : 0<N3 := by
    have H := (le_max_left (1:ℝ) Err).trans_lt hN3
    exact_mod_cast (show (0:ℝ)<N3 by linarith)
  have hN0 : 0<N0 := hN30.trans_le ((le_max_right N2 N3).trans (le_max_right N1 _))
  have hP0 : 0<P := by dsimp [P]; positivity
  have hPbig : N0≤P := by
    have H : 1≤L*(2^n).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hL.ne' (Nat.factorial_ne_zero _))
    simpa [P] using Nat.mul_le_mul_right N0 H
  have hNP1 : N1≤P := (le_max_left _ _).trans hPbig
  have hNP2 : N2≤P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPbig
  have hNP3 : N3≤P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPbig
  have hErr : Err/(P:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).2
    have H : (N3:ℝ)≤P := by exact_mod_cast hNP3
    linarith [le_max_right (1:ℝ) Err]
  have hdiv : ∀ q∈B,∃ N>0,P=q*(L*N) := by
    intro q hq
    have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
    have hd := Nat.dvd_factorial H.1 H.2.1.le
    let N := ((2^n).factorial/q)*N0
    refine ⟨N, Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) H.1) hN0,?_⟩
    dsimp [P,N]
    calc
      _ = L*((2^n).factorial)*N0 := rfl
      _ = q*(L*(((2^n).factorial/q)*N0)) := by
        conv_lhs => rw [←Nat.mul_div_cancel' hd]
        ring
  let E := (range P).filter (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
    ¬periodicPrefix R (slopeRemainder θ) J x)
  have hEden : (E.card:ℝ)/(P:ℝ)≤beta-bJ+2*η := by
    have H := countPredPartition (periodicPrefix R (slopeRemainder θ) J)
      (periodicPrefix R (slopeRemainder θ) (2^n)) P (fun x hx=>by
        obtain ⟨q,hq,hR,hq0,hmod⟩ := hx
        exact ⟨q,hq.trans hJ,hR,hq0,hmod⟩)
    have H' := hN1 P hNP1
    have H'' := hN2 P hNP2
    rw [Real.dist_eq,abs_lt] at H' H''
    have hpart : countFraction (periodicPrefix R (slopeRemainder θ) (2^n)) P =
        countFraction (periodicPrefix R (slopeRemainder θ) J) P+(E.card:ℝ)/(P:ℝ) := by
      have hEc : countPred (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
          ¬periodicPrefix R (slopeRemainder θ) J x) P=E.card := by
        unfold countPred E
        apply congrArg Finset.card
        ext x
        simp
      unfold countFraction
      rw [H,Nat.cast_add,add_div,hEc]
    linarith only [H'.1,H''.2,hpart,hbeta (2^n)]
  have hvar := bankVarianceUpper θ a b n P hP0 C (hcov n)
  have hvar' : (∑ x∈range P,(bankHits θ B x-M)^2)/(P:ℝ)≤M+C+1 := by
    exact hvar.trans (add_le_add le_rfl hErr)
  have hmiss := bankMissBound θ a b R J n P L rfl hP0 hdiv
  dsimp only at hmiss
  have hmoment := missedMomentRangeBound P hP0 E (filter_subset _ _) (bankHits θ B) M η (M+C+1) hMp hη hvar'
  let V := (beta-bJ+3*η)*M+(M+C+1)/(4*η*M)
  have hmiss' : (∑ q∈S,baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L)))≤V := by
    apply hmiss.trans (hmoment.trans ?_)
    unfold V
    have H := mul_le_mul_of_nonneg_right hEden hMp.le
    linarith only [H]
  let f := fun j : ZMod L×ZMod L=>orbitFraction L A j.1 j.2
  have hclip : (∑ j : ZMod L×ZMod L,max 0 (2*f j-1))≤(A.card:ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    exact clippedProfileBound L A
  have H := finiteClippedRetention B S baseWeight (orbitProfile L θ) f (M/(L:ℝ)^2) E0
    ((A.card:ℝ)^2) V (filter_subset _ _) (fun _ _=>by unfold baseWeight; positivity)
    (fun j=>orbitFraction_le_one L A j.1 j.2) (by positivity) hE0 (hprof n) hclip hmiss'
  have hcard : (Fintype.card (ZMod L×ZMod L):ℝ)=(L:ℝ)^2 := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]
  rw [hcard] at H
  have hAd := residueSetDensity L R (slopeRemainder θ) J rfl
  change (A.card:ℝ)/(L:ℝ)=bJ at hAd
  have hre : M/(L:ℝ)^2*(A.card:ℝ)^2=M*bJ^2 := by rw [←hAd]; ring
  rw [hre] at H
  exact H

#print axioms finiteThinningStep
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands

/-- Square-root retention theorem for an arbitrary subselection of a
divergent shrinking-window sieve. The first conclusion is a bound on
the asymptotic harmonic retention ratio in terms of the same beta that
is a lower bound on activated ordinary density. No thinning regularity
or activation growth bound is assumed. -/
theorem localThinningSquareRoot (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    ∃ beta : ℝ,0≤beta ∧ beta≤1 ∧
      Tendsto (prefixDensityValue R' (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ δ>0,∀ᶠ n in atTop,retainedMass θ a b R n/baseMass θ a b n≤beta^2+δ) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤countFraction (deletedBy R' (slopeRemainder θ) Act) x) := by
  classical
  dsimp only
  let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
  have hRbase (n : ℕ) : retainedBank θ a b R' n=retainedBank θ a b R n := by
    ext q
    unfold retainedBank
    simp only [mem_filter,R']
    constructor
    · tauto
    · rintro ⟨hq,hR⟩
      have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
      unfold slopeSelected
      refine ⟨hq,hR,H.2.2.1,?_,H.2.2.2.2.1,H.2.2.2.2.2⟩
      exact (natFloorModEq θ q 1 0 hθ).mp H.2.2.2.1
  have hReq (n : ℕ) : retainedMass θ a b R' n=retainedMass θ a b R n := by
    unfold retainedMass
    rw [hRbase]
  obtain ⟨beta,hbeta0,hbeta1,hJ,hlim⟩ := prefixDensityLimit R' (slopeRemainder θ)
  obtain ⟨C,hC,hcov⟩ := localUniformCovariance θ 1 0 0 a b G K T D hsc hθ (by decide) (by decide) hi
  have hMlim := baseMassTendsto θ a b hθ G K T D hsc hi hW
  refine ⟨beta,hbeta0,hbeta1,hlim,?_,lowerDensityFromPrefixLimit R' (slopeRemainder θ) Act beta hlim⟩
  apply clippedLimit (retainedMass θ a b R) (baseMass θ a b)
    (prefixDensityValue R' (slopeRemainder θ)) beta hbeta0 hJ hlim
  intro J δ hδ
  let bJ := prefixDensityValue R' (slopeRemainder θ) J
  let η := δ/12
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C',hC',hstep⟩ := finiteThinningStep θ a b R' hθ G K T D hsc hi beta C hC
    (fun J=>(hJ J).2) hcov J
  let A := C'+(C+2)/(2*η)
  have hA : 0≤A := by dsimp [A]; positivity
  have hLarge := tendsto_atTop.mp hMlim (max 1 (2*A/δ))
  filter_upwards [hLarge,eventually_ge_atTop J] with n hn hJn
  let M := baseMass θ a b n
  have hM1 : 1≤M := (le_max_left _ _).trans hn
  have hM : 0<M := by linarith
  have hJ' : J≤2^n := hJn.trans n.lt_two_pow_self.le
  have H := hstep n hJ' hM η hη
  rw [hReq] at H
  change retainedMass θ a b R n≤M*bJ^2+C'+
    2*((beta-bJ+3*η)*M+(M+C+1)/(4*η*M)) at H
  have hR : (M+C+1)/(4*η*M)≤(C+2)/(4*η) := by
    have H : M+C+1≤(C+2)*M := by
      nlinarith only [hM1,mul_nonneg (add_nonneg hC zero_le_one) (sub_nonneg.mpr hM1)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ ((C+2)*M)*(4*η) := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring
  have hA' : A≤(δ/2)*M := by
    have H := (le_max_right 1 (2*A/δ)).trans hn
    have H' := (div_le_iff₀ hδ).mp H
    linarith only [H']
  have hfinal : retainedMass θ a b R n≤M*(bJ^2+2*(beta-bJ)+6*η)+A := by
    have H' := mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤2 by norm_num)
    have he : 2*((C+2)/(4*η))=(C+2)/(2*η) := by ring
    rw [he] at H'
    dsimp only [A]
    linarith only [H,H']
  apply (div_le_iff₀ hM).2
  dsimp only [η] at hfinal
  change retainedMass θ a b R n≤(bJ^2+2*(beta-bJ)+δ)*M
  nlinarith only [hfinal,hA']

#print axioms localThinningSquareRoot
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands

/-- Explicit square-root lower bound, parameterized by any nonnegative
lower bound on the limsup of harmonic retention. -/
theorem localThinningLowerDensity (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) (ρ : ℝ) (hρ : 0≤ρ)
    (hret : ∀ δ>0,∃ᶠ n in atTop,ρ-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,Real.sqrt ρ-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  obtain ⟨beta,hβ0,hβ1,hlim,hup,hlow⟩ :=
    localThinningSquareRoot θ a b R Act hθ G K T D hsc hi hW
  have hρβ : ρ≤beta^2 := by
    by_contra! h
    let δ := (ρ-beta^2)/3
    have hd : 0<δ := by dsimp [δ]; positivity
    obtain ⟨n,hn1,hn2⟩ := ((hret δ hd).and_eventually (hup δ hd)).exists
    dsimp only [δ] at hn1 hn2
    linarith only [hn1,hn2,h]
  have hroot : Real.sqrt ρ≤beta := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg hβ0] using Real.sqrt_le_sqrt hρβ
  intro δ hd
  filter_upwards [hlow δ hd] with x hx
  linarith only [hx,hroot]

#print axioms localThinningLowerDensity
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands

/-- Exact retained reciprocal fraction for a complete residue profile. -/
theorem profileRetentionRatio (θ : ℝ) (a b : ℕ→ℝ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) (m r s : ℕ)
    (hm : 0<m) (hr : r<m) (hs : s<m) :
    Tendsto (fun n=>retainedMass θ a b (fun q=>q%m=r ∧ slopeRemainder θ q%m=s) n/
      baseMass θ a b n) atTop (𝓝 (1/(m:ℝ)^2)) := by
  classical
  have hMlim := baseMassTendsto θ a b hθ G K T D hsc hi hW
  obtain ⟨C,hC,herr⟩ := localProfilePrefixError θ a b m r s hm hr hs G K T D hsc hi
  have hbank (n : ℕ) :
      retainedBank θ a b (fun q=>q%m=r ∧ slopeRemainder θ q%m=s) n=
      prefixBands θ a b m r s n := by
    ext q
    unfold retainedBank baseBank
    simp only [mem_filter,prefixBands_mem]
    simp [Nat.mod_one]
    tauto
  have hmass (n : ℕ) : |retainedMass θ a b (fun q=>q%m=r ∧ slopeRemainder θ q%m=s) n-
      baseMass θ a b n/(m:ℝ)^2|≤C := by
    unfold retainedMass baseMass baseBank
    rw [hbank]
    simp only [baseWeight]
    rw [prefixBandSumReciprocal θ a b m r s n hθ]
    have H := prefixBandSumReciprocal θ a b 1 0 0 n hθ
    simp only [Nat.cast_zero] at H
    rw [H]
    exact herr n
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hMlim (max 1 ((C+1)/ε)))
  refine ⟨N,?_⟩
  intro n hn
  have H := hN n hn
  have hM : 0<baseMass θ a b n := by linarith [le_max_left (1:ℝ) ((C+1)/ε)]
  rw [Real.dist_eq]
  have heq :
      retainedMass θ a b (fun q=>q%m=r ∧ slopeRemainder θ q%m=s) n/baseMass θ a b n-
        1/(m:ℝ)^2=
      (retainedMass θ a b (fun q=>q%m=r ∧ slopeRemainder θ q%m=s) n-
        baseMass θ a b n/(m:ℝ)^2)/baseMass θ a b n := by field_simp <;> ring
  rw [heq,abs_div,abs_of_pos hM]
  apply (div_lt_iff₀ hM).2
  have hB := (le_max_right (1:ℝ) ((C+1)/ε)).trans H
  have hB' := (div_le_iff₀ he).mp hB
  linarith only [hmass n,hB']

/-- Sharpness at reciprocal squares: the retained profile q=0 modulo m
and any output residue has fraction 1/m^2 and deletion density 1/m. -/
theorem profileThinningSharp (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) (m s : ℕ) (hm : 0<m) (hs : s<m)
    (hscm : LocalScaleSchedule θ m G K T D) :
    let R := fun q=>q%m=0 ∧ slopeRemainder θ q%m=s
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 (1/(m:ℝ)^2)) ∧
    Tendsto (countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
      (slopeRemainder θ) Act)) atTop (𝓝 (1/(m:ℝ))) := by
  dsimp only
  refine ⟨profileRetentionRatio θ a b hθ G K T D hsc hi hW m 0 s hm hm hs,?_⟩
  have H := localDivergentBandDensity θ m 0 s a b Act hθ hm hm hs G K T D hscm hi hW
  simp only [Nat.gcd_zero_left] at H
  have he : (fun q=> (q%m=0 ∧ slopeRemainder θ q%m=s) ∧ slopeSelected θ a b 1 0 0 q)=
      slopeSelected θ a b m 0 (s:ℤ) := by
    funext q
    apply propext
    unfold slopeSelected
    rw [←natFloorModEq θ q m s hθ]
    simp [Nat.mod_one,Int.emod_one]
    tauto
  rwa [he]

#print axioms profileRetentionRatio
#print axioms profileThinningSharp
end Thinning


/-! ## Patch.lean -/
open Finset Filter Topology
namespace Thinning
open ShrinkingBands

/-- Union bound on each high-occupancy orbit, for an arbitrary
finite arithmetic progression length. -/
theorem clippedOrbitProgressionBound (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (u : ZMod L) (k : ℕ) (hk : 0 < k) :
    (∑ v : ZMod L,max 0 ((k:ℝ)*orbitFraction L A u v-((k:ℝ)-1)))≤
      ∑ v : ZMod L,if (∀ t∈range k,v+(t:ZMod L)*u∈A) then (1:ℝ) else 0 := by
  classical
  let ε : ℝ := 1/(k:ℝ)
  let H := goodOrbit L A ε u
  let f := fun v : ZMod L=>if v∈A then (1:ℝ) else 0
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hrewrite : (∑ v : ZMod L,max 0 ((k:ℝ)*orbitFraction L A u v-((k:ℝ)-1)))=
      ∑ v∈H,((k:ℝ)*orbitFraction L A u v-((k:ℝ)-1)) := by
    unfold H goodOrbit
    rw [sum_filter]
    apply sum_congr rfl
    intro v hv
    have Hiff : 1-ε≤orbitFraction L A u v ↔
        (k:ℝ)-1≤(k:ℝ)*orbitFraction L A u v := by
      dsimp [ε]
      rw [show (1-1/(k:ℝ))=((k:ℝ)-1)/(k:ℝ) by field_simp]
      rw [div_le_iff₀ hkR,mul_comm]
    by_cases hv':1-ε≤orbitFraction L A u v
    · rw [if_pos hv',max_eq_right (sub_nonneg.mpr (Hiff.mp hv'))]
    · rw [if_neg hv',max_eq_left (by linarith [not_le.mp (fun h=>hv' (Hiff.mpr h))])]
  rw [hrewrite,sum_sub_distrib,←mul_sum,sum_good_fraction L A ε u,sum_const,nsmul_eq_mul]
  have hshift : ∀ t : ℕ, (∑ v∈H,f (v+(t:ZMod L)*u))=∑ v∈H,f v :=
    fun t=>sum_good_shift L A ε u (t:ZMod L) f
  have hpoint (v : ZMod L) :
      (∑ t∈range k,f (v+(t:ZMod L)*u))-((k:ℝ)-1)≤
        if (∀ t∈range k,v+(t:ZMod L)*u∈A) then (1:ℝ) else 0 := by
    by_cases hall:∀ t∈range k,v+(t:ZMod L)*u∈A
    · rw [if_pos hall]
      have h : (∑ t∈range k,f (v+(t:ZMod L)*u))=(k:ℝ) := by
        calc
          _ = ∑ _t∈range k,(1:ℝ) := sum_congr rfl (fun t ht=>if_pos (hall t ht))
          _ = _ := by simp
      linarith
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨t,ht,hbad⟩ := hall
      have hzero : f (v+(t:ZMod L)*u)=0 := if_neg hbad
      have hs : (∑ j∈range k,f (v+(j:ZMod L)*u))≤(k:ℝ)-1 := by
        rw [←Finset.sum_erase_add _ _ ht,hzero,add_zero]
        calc
          _ ≤ ∑ _j∈(range k).erase t,(1:ℝ) := sum_le_sum (fun j _=>by dsimp [f]; split_ifs <;> norm_num)
          _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem ht,card_range,Nat.cast_sub (by omega)]; simp
      linarith
  have H1 := sum_le_sum (fun v (_ : v∈H)=>hpoint v)
  rw [sum_sub_distrib,sum_comm (s:=H),sum_const,nsmul_eq_mul] at H1
  simp_rw [hshift,sum_const,card_range,nsmul_eq_mul] at H1
  exact H1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by split_ifs <;> norm_num))

theorem clippedProgressionProfileBound (L : ℕ) [NeZero L] (A : Finset (ZMod L))
    (k : ℕ) (hk : 0<k) :
    (∑ u : ZMod L,∑ v : ZMod L,max 0 ((k:ℝ)*orbitFraction L A u v-((k:ℝ)-1)))≤
      ∑ u : ZMod L,∑ v : ZMod L,if (∀ t∈range k,v+(t:ZMod L)*u∈A) then (1:ℝ) else 0 :=
  sum_le_sum (fun u _=>clippedOrbitProgressionBound L A u k hk)

theorem clippingSplitK {ι : Type*} [DecidableEq ι]
    (B R : Finset ι) (w f : ι→ℝ) (k : ℝ) (hk : 0≤k) (hR : R⊆B)
    (hw : ∀ q∈B,0≤w q) :
    (∑ q∈R,w q)≤
      (∑ q∈B,w q*max 0 (k*f q-(k-1)))+k*(∑ q∈R,w q*(1-f q)) := by
  calc
    _ ≤ ∑ q∈R,(w q*max 0 (k*f q-(k-1))+k*(w q*(1-f q))) := by
      apply sum_le_sum
      intro q hq
      have H := mul_le_mul_of_nonneg_left (le_max_right 0 (k*f q-(k-1))) (hw q (hR hq))
      linarith only [H]
    _ = (∑ q∈R,w q*max 0 (k*f q-(k-1)))+k*(∑ q∈R,w q*(1-f q)) := by
      rw [sum_add_distrib,←mul_sum]
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg hR (fun q hq _=>
      mul_nonneg (hw q hq) (le_max_left _ _))) le_rfl

theorem finiteClippedRetentionK {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B R : Finset ι) (w : ι→ℝ) (p : ι→κ) (f : κ→ℝ) (b E U V k : ℝ)
    (hk : 0≤k) (hR : R⊆B) (hw : ∀ q∈B,0≤w q) (hf : ∀ j,f j≤1)
    (hb : 0≤b) (hE : 0≤E)
    (hp : ∀ j,profileWeight B w p j≤b+E)
    (hc : (∑ j,max 0 (k*f j-(k-1)))≤U)
    (hmiss : (∑ q∈R,w q*(1-f (p q)))≤V) :
    (∑ q∈R,w q)≤b*U+(Fintype.card κ:ℝ)*E+k*V := by
  have hclip (j : κ) : 0≤max 0 (k*f j-(k-1)) ∧ max 0 (k*f j-(k-1))≤1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_left (hf j) hk])⟩
  have hp' := profileWeightedUpper B w p (fun j=>max 0 (k*f j-(k-1))) b E hclip hE hp
  exact (clippingSplitK B R w (fun q=>f (p q)) k hk hR hw).trans
    (add_le_add (hp'.trans (add_le_add (mul_le_mul_of_nonneg_left hc hb) le_rfl))
      (mul_le_mul_of_nonneg_left hmiss hk))

end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands
noncomputable def progressionProfileFraction (R : ℕ→Prop) (a : ℕ→ℕ) (J k : ℕ) : ℝ := by
  classical
  letI : NeZero J.factorial := ⟨Nat.factorial_ne_zero J⟩
  let A := residueSet J.factorial R a J
  exact (∑ u : ZMod J.factorial,∑ v : ZMod J.factorial,if (∀ t∈range k,v+(t:ZMod J.factorial)*u∈A) then (1:ℝ) else 0)/(J.factorial:ℝ)^2

theorem finiteThinningProgressionStep (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (beta C : ℝ) (hC : 0≤C)
    (hbeta : ∀ J,prefixDensityValue R (slopeRemainder θ) J≤beta)
    (hcov : ∀ n,|∑ j∈range n,∑ k∈range n,
      offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) 1 0 0|≤C)
    (J k : ℕ) (hk : 0<k) :
    ∃ C' : ℝ,0≤C' ∧ ∀ n, J≤2^n → 0<baseMass θ a b n → ∀ η>0,
      retainedMass θ a b R n≤
      baseMass θ a b n*progressionProfileFraction R (slopeRemainder θ) J k+
        C'+(k:ℝ)*((beta-prefixDensityValue R (slopeRemainder θ) J+3*η)*baseMass θ a b n+
          (baseMass θ a b n+C+1)/(4*η*baseMass θ a b n)) := by
  classical
  let L := J.factorial
  have hL : 0<L := Nat.factorial_pos J
  letI : NeZero L := ⟨hL.ne'⟩
  let A := residueSet L R (slopeRemainder θ) J
  let bJ := prefixDensityValue R (slopeRemainder θ) J
  obtain ⟨E0,hE0,hprof⟩ := profileWeightBound θ a b L hθ G K T D hsc hi
  refine ⟨(L:ℝ)^2*E0,by positivity,?_⟩
  intro n hJ hM η hη
  let B := baseBank θ a b n
  let S := retainedBank θ a b R n
  let M := baseMass θ a b n
  have hMp : 0<M := hM
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) J) η hη
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) (2^n)) η hη
  let Err := (B.card:ℝ)^2+2*M*(B.card:ℝ)
  obtain ⟨N3,hN3⟩ := exists_nat_gt (max 1 Err)
  let N0 := max N1 (max N2 N3)
  let P := L*(2^n).factorial*N0
  have hN30 : 0<N3 := by
    have H := (le_max_left (1:ℝ) Err).trans_lt hN3
    exact_mod_cast (show (0:ℝ)<N3 by linarith)
  have hN0 : 0<N0 := hN30.trans_le ((le_max_right N2 N3).trans (le_max_right N1 _))
  have hP0 : 0<P := by dsimp [P]; positivity
  have hPbig : N0≤P := by
    have H : 1≤L*(2^n).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hL.ne' (Nat.factorial_ne_zero _))
    simpa [P] using Nat.mul_le_mul_right N0 H
  have hNP1 : N1≤P := (le_max_left _ _).trans hPbig
  have hNP2 : N2≤P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPbig
  have hNP3 : N3≤P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPbig
  have hErr : Err/(P:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).2
    have H : (N3:ℝ)≤P := by exact_mod_cast hNP3
    linarith [le_max_right (1:ℝ) Err]
  have hdiv : ∀ q∈B,∃ N>0,P=q*(L*N) := by
    intro q hq
    have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
    have hd := Nat.dvd_factorial H.1 H.2.1.le
    let N := ((2^n).factorial/q)*N0
    refine ⟨N, Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) H.1) hN0,?_⟩
    dsimp [P,N]
    calc
      _ = L*((2^n).factorial)*N0 := rfl
      _ = q*(L*(((2^n).factorial/q)*N0)) := by
        conv_lhs => rw [←Nat.mul_div_cancel' hd]
        ring
  let E := (range P).filter (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
    ¬periodicPrefix R (slopeRemainder θ) J x)
  have hEden : (E.card:ℝ)/(P:ℝ)≤beta-bJ+2*η := by
    have H := countPredPartition (periodicPrefix R (slopeRemainder θ) J)
      (periodicPrefix R (slopeRemainder θ) (2^n)) P (fun x hx=>by
        obtain ⟨q,hq,hR,hq0,hmod⟩ := hx
        exact ⟨q,hq.trans hJ,hR,hq0,hmod⟩)
    have H' := hN1 P hNP1
    have H'' := hN2 P hNP2
    rw [Real.dist_eq,abs_lt] at H' H''
    have hpart : countFraction (periodicPrefix R (slopeRemainder θ) (2^n)) P =
        countFraction (periodicPrefix R (slopeRemainder θ) J) P+(E.card:ℝ)/(P:ℝ) := by
      have hEc : countPred (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
          ¬periodicPrefix R (slopeRemainder θ) J x) P=E.card := by
        unfold countPred E
        apply congrArg Finset.card
        ext x
        simp
      unfold countFraction
      rw [H,Nat.cast_add,add_div,hEc]
    linarith only [H'.1,H''.2,hpart,hbeta (2^n)]
  have hvar := bankVarianceUpper θ a b n P hP0 C (hcov n)
  have hvar' : (∑ x∈range P,(bankHits θ B x-M)^2)/(P:ℝ)≤M+C+1 := by
    exact hvar.trans (add_le_add le_rfl hErr)
  have hmiss := bankMissBound θ a b R J n P L rfl hP0 hdiv
  dsimp only at hmiss
  have hmoment := missedMomentRangeBound P hP0 E (filter_subset _ _) (bankHits θ B) M η (M+C+1) hMp hη hvar'
  let V := (beta-bJ+3*η)*M+(M+C+1)/(4*η*M)
  have hmiss' : (∑ q∈S,baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L)))≤V := by
    apply hmiss.trans (hmoment.trans ?_)
    unfold V
    have H := mul_le_mul_of_nonneg_right hEden hMp.le
    linarith only [H]
  let f := fun j : ZMod L×ZMod L=>orbitFraction L A j.1 j.2
  let Ck := ∑ u : ZMod L,∑ v : ZMod L,if (∀ t∈range k,v+(t:ZMod L)*u∈A) then (1:ℝ) else 0
  have hclip : (∑ j : ZMod L×ZMod L,max 0 ((k:ℝ)*f j-((k:ℝ)-1)))≤Ck := by
    rw [Fintype.sum_prod_type]
    exact clippedProgressionProfileBound L A k hk
  have H := finiteClippedRetentionK B S baseWeight (orbitProfile L θ) f (M/(L:ℝ)^2) E0
    Ck V (k:ℝ) (by positivity) (filter_subset _ _) (fun _ _=>by unfold baseWeight; positivity)
    (fun j=>orbitFraction_le_one L A j.1 j.2) (by positivity) hE0 (hprof n) hclip hmiss'
  have hcard : (Fintype.card (ZMod L×ZMod L):ℝ)=(L:ℝ)^2 := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]
  rw [hcard] at H
  change retainedMass θ a b R n≤M*(Ck/(L:ℝ)^2)+(L:ℝ)^2*E0+(k:ℝ)*V
  change retainedMass θ a b R n≤M/(L:ℝ)^2*Ck+(L:ℝ)^2*E0+(k:ℝ)*V at H
  convert H using 1 <;> ring

#print axioms clippedOrbitProgressionBound
#print axioms finiteThinningProgressionStep
end Thinning

namespace Thinning
/-- Numerical consequence of the two finite-progression bounds. -/
theorem fourPointHalfNumeric (b t : ℝ) (hb : 7/10≤b) (hb1 : b≤1)
    (ht0 : 0≤t) (ht : t≤1-b)
    (hF : (1/2:ℝ)≤1-3*b+3*b^2+t^2)
    (hG : (1/2:ℝ)≤b^2-b*t+t^2) : 3867/5000≤b := by
  by_contra! hn
  have hb' : b≤3867/5000 := hn.le
  by_cases h : t≤801/5000
  · have hsq : b^2-(3867/5000:ℝ)^2≤(b-3867/5000)*(7/10+3867/5000) := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hb')]
    have htSq : t^2≤(801/5000:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤t+801/5000 by linarith)]
    nlinarith only [hsq,htSq,hF,hb']
  · have h0 : (801/5000:ℝ)≤t := (not_le.mp h).le
    have ht' : t≤3/10 := by linarith
    have h1 : b^2-b*t+t^2≤(3867/5000:ℝ)^2-(3867/5000)*t+t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show 0≤b+(3867/5000:ℝ)-t by linarith)]
    have h2 : -(3867/5000:ℝ)*t+t^2≤-(3867/5000:ℝ)*(801/5000)+(801/5000:ℝ)^2 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h0) (show t+(801/5000:ℝ)-(3867/5000:ℝ)≤0 by linarith)]
    linarith only [h1,h2,hG]
#print axioms fourPointHalfNumeric
end Thinning

open Finset Filter Topology
namespace Thinning
open ShrinkingBands
theorem localThinningProgressionBound (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    ∃ beta : ℝ,0≤beta ∧ beta≤1 ∧
      Tendsto (prefixDensityValue R' (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ J k,0<k→∀ δ>0,∀ᶠ n in atTop,retainedMass θ a b R n/baseMass θ a b n≤progressionProfileFraction R' (slopeRemainder θ) J k+(k:ℝ)*(beta-prefixDensityValue R' (slopeRemainder θ) J)+δ) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤countFraction (deletedBy R' (slopeRemainder θ) Act) x) := by
  classical
  dsimp only
  let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
  have hRbase (n : ℕ) : retainedBank θ a b R' n=retainedBank θ a b R n := by
    ext q
    unfold retainedBank
    simp only [mem_filter,R']
    constructor
    · tauto
    · rintro ⟨hq,hR⟩
      have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
      unfold slopeSelected
      refine ⟨hq,hR,H.2.2.1,?_,H.2.2.2.2.1,H.2.2.2.2.2⟩
      exact (natFloorModEq θ q 1 0 hθ).mp H.2.2.2.1
  have hReq (n : ℕ) : retainedMass θ a b R' n=retainedMass θ a b R n := by
    unfold retainedMass
    rw [hRbase]
  obtain ⟨beta,hbeta0,hbeta1,hJ,hlim⟩ := prefixDensityLimit R' (slopeRemainder θ)
  obtain ⟨C,hC,hcov⟩ := localUniformCovariance θ 1 0 0 a b G K T D hsc hθ (by decide) (by decide) hi
  have hMlim := baseMassTendsto θ a b hθ G K T D hsc hi hW
  refine ⟨beta,hbeta0,hbeta1,hlim,?_,lowerDensityFromPrefixLimit R' (slopeRemainder θ) Act beta hlim⟩
  intro J k hk δ hδ
  let U := progressionProfileFraction R' (slopeRemainder θ) J k
  let bJ := prefixDensityValue R' (slopeRemainder θ) J
  let η := δ/(6*(k:ℝ))
  have hη : 0<η := by dsimp [η]; positivity
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  obtain ⟨C',hC',hstep⟩ := finiteThinningProgressionStep θ a b R' hθ G K T D hsc hi beta C hC
    (fun J=>(hJ J).2) hcov J k hk
  let A := C'+(k:ℝ)*(C+2)/(4*η)
  have hA : 0≤A := by dsimp [A]; positivity
  have hLarge := tendsto_atTop.mp hMlim (max 1 (2*A/δ))
  filter_upwards [hLarge,eventually_ge_atTop J] with n hn hJn
  let M := baseMass θ a b n
  have hM1 : 1≤M := (le_max_left _ _).trans hn
  have hM : 0<M := by linarith
  have hJ' : J≤2^n := hJn.trans n.lt_two_pow_self.le
  have H := hstep n hJ' hM η hη
  rw [hReq] at H
  change retainedMass θ a b R n≤M*U+C'+
    (k:ℝ)*((beta-bJ+3*η)*M+(M+C+1)/(4*η*M)) at H
  have hR : (M+C+1)/(4*η*M)≤(C+2)/(4*η) := by
    have H : M+C+1≤(C+2)*M := by
      nlinarith only [hM1,mul_nonneg (add_nonneg hC zero_le_one) (sub_nonneg.mpr hM1)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ ((C+2)*M)*(4*η) := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring
  have hA' : A≤(δ/2)*M := by
    have H := (le_max_right 1 (2*A/δ)).trans hn
    have H' := (div_le_iff₀ hδ).mp H
    linarith only [H']
  have hfinal : retainedMass θ a b R n≤M*(U+(k:ℝ)*(beta-bJ+3*η))+A := by
    have H' := mul_le_mul_of_nonneg_left hR hkR.le
    dsimp only [A]
    have he : (k:ℝ)*((C+2)/(4*η))=(k:ℝ)*(C+2)/(4*η) := by ring
    rw [he] at H'
    linarith only [H,H']
  have hetaEq : (k:ℝ)*(3*η)=δ/2 := by dsimp [η]; field_simp <;> ring
  apply (div_le_iff₀ hM).2
  change retainedMass θ a b R n≤(U+(k:ℝ)*(beta-bJ)+δ)*M
  have H' : M*(U+(k:ℝ)*(beta-bJ+3*η))=M*(U+(k:ℝ)*(beta-bJ)+δ/2) := by
    rw [show (k:ℝ)*(beta-bJ+3*η)=(k:ℝ)*(beta-bJ)+(k:ℝ)*(3*η) by ring,hetaEq]
    ring
  rw [H'] at hfinal
  nlinarith only [hfinal,hA']

#print axioms localThinningProgressionBound
end Thinning






/-! ## Parity.lean -/
open Finset
namespace Thinning

theorem double_tag_injective (m : ℕ) [NeZero (4*m)] :
    Function.Injective (fun u : ZMod (4*m)=> (u+u,decide (u.val<2*m))) := by
  intro u v h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change u+u=v+v at h1
  change decide (u.val<2*m)=decide (v.val<2*m) at h2
  have he := congrArg ZMod.val h1
  rw [ZMod.val_add,ZMod.val_add] at he
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  apply ZMod.val_injective _ 
  by_cases hU : u.val<2*m
  · have hV : v.val<2*m := by simpa [hU] using h2.symm
    rw [Nat.mod_eq_of_lt (by omega : u.val+u.val<4*m),Nat.mod_eq_of_lt (by omega : v.val+v.val<4*m)] at he
    omega
  · have hV : ¬v.val<2*m := by simpa [hU] using h2.symm
    rw [Nat.mod_eq_sub_mod (by omega : 4*m≤u.val+u.val), Nat.mod_eq_sub_mod (by omega : 4*m≤v.val+v.val),
      Nat.mod_eq_of_lt (by omega : u.val+u.val-4*m<4*m),
      Nat.mod_eq_of_lt (by omega : v.val+v.val-4*m<4*m)] at he
    omega

theorem pair_double_tag_injective (m : ℕ) [NeZero (4*m)] :
    Function.Injective (fun p : ZMod (4*m)×ZMod (4*m)=>
      ((p.2,p.2+p.1+p.1),decide (p.1.val<2*m))) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨hv,h2⟩,htag⟩ := h
  subst v'
  have hu : u+u=u'+u' := by rw [add_assoc,add_assoc] at h2; exact add_left_cancel h2
  have hU := double_tag_injective m (Prod.ext hu htag)
  subst u'
  rfl

theorem val_add_mod_small (m d : ℕ) [NeZero (4*m)] (hd : d∣4*m) (u v : ZMod (4*m)) :
    (u+v).val%d=(u.val+v.val)%d := by
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hd]

end Thinning

namespace Thinning
open Finset
noncomputable def paritySlice {m : ℕ} (A : Finset (ZMod (4*m))) (i : ℕ) :=
  A.filter (fun x=>x.val%2=i)

noncomputable def quarterSlice {m : ℕ} (A : Finset (ZMod (4*m))) (i : ℕ) :=
  A.filter (fun x=>x.val%4=i)

theorem quarter_card_partition (m : ℕ) (A : Finset (ZMod (4*m))) (i : ℕ) (hi : i<2) :
    (paritySlice A i).card=(quarterSlice A i).card+(quarterSlice A (i+2)).card := by
  classical
  have he : paritySlice A i=quarterSlice A i ∪ quarterSlice A (i+2) := by
    ext x
    simp only [paritySlice,quarterSlice,mem_filter,mem_union]
    by_cases hx : x∈A <;> simp [hx] <;> omega
  have hd : Disjoint (quarterSlice A i) (quarterSlice A (i+2)) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [quarterSlice,mem_filter] at hx hy
    omega
  rw [he,card_union_of_disjoint hd]

noncomputable def oddPairs (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i : ℕ) :=
  (univ : Finset (ZMod (4*m)×ZMod (4*m))).filter
    (fun p=>p.1.val%2=1 ∧ p.2.val%2=i ∧ p.2∈A ∧ p.2+p.1+p.1∈A)

theorem oddPairsCard (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i : ℕ) (hi : i<2) :
    ((oddPairs m A i).card:ℝ)≤((paritySlice A i).card:ℝ)^2 := by
  classical
  let B := quarterSlice A i
  let C := quarterSlice A (i+2)
  let S := ((B ×ˢ C) ∪ (C ×ˢ B)) ×ˢ (univ : Finset Bool)
  have hm : ∀ p∈oddPairs m A i,((p.2,p.2+p.1+p.1),decide (p.1.val<2*m))∈S := by
    intro p hp
    simp only [oddPairs,mem_filter,mem_univ,true_and] at hp
    have hadd1 := val_add_mod_small m 4 (by omega) p.2 p.1
    have hAdd2 := val_add_mod_small m 4 (by omega) (p.2+p.1) p.1
    have hZ : (p.2+p.1+p.1).val%4=(p.2.val+2*p.1.val)%4 := by omega
    have hsplit : (p.2.val%4=i ∧ (p.2+p.1+p.1).val%4=i+2) ∨
        (p.2.val%4=i+2 ∧ (p.2+p.1+p.1).val%4=i) := by omega
    simp only [S,mem_product,mem_union,mem_univ,and_true,B,C,quarterSlice,mem_filter]
    rcases hsplit with h | h
    · exact Or.inl ⟨⟨hp.2.2.1,h.1⟩,hp.2.2.2,h.2⟩
    · exact Or.inr ⟨⟨hp.2.2.1,h.1⟩,hp.2.2.2,h.2⟩
  have hcard : (oddPairs m A i).card≤S.card :=
    card_le_card_of_injOn _ hm (pair_double_tag_injective m).injOn
  have hS : S.card≤4*B.card*C.card := by
    unfold S
    simp only [Finset.card_product,card_univ,Fintype.card_bool]
    have H := card_union_le (B ×ˢ C) (C ×ˢ B)
    rw [card_product,card_product] at H
    nlinarith
  have hAB := quarter_card_partition m A i hi
  have hcast : ((oddPairs m A i).card:ℝ)≤4*(B.card:ℝ)*(C.card:ℝ) := by exact_mod_cast hcard.trans hS
  have hAB' : ((paritySlice A i).card:ℝ)=(B.card:ℝ)+(C.card:ℝ) := by exact_mod_cast hAB
  rw [hAB']
  nlinarith only [hcast,sq_nonneg ((B.card:ℝ)-(C.card:ℝ))]

end Thinning


namespace Thinning
open Finset
noncomputable def fourSet (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :=
  (univ : Finset (ZMod (4*m)×ZMod (4*m))).filter
    (fun p=>p.2∈A ∧ p.2+p.1∈A ∧ p.2+p.1+p.1∈A ∧ p.2+p.1+p.1+p.1∈A)

noncomputable def fourSlice (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i j : ℕ) :=
  (fourSet m A).filter (fun p=>p.1.val%2=i ∧ p.2.val%2=j)

theorem fourEvenSlice (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i : ℕ) :
    ((fourSlice m A 0 i).card:ℝ)≤((paritySlice A i).card:ℝ)^2 := by
  classical
  have H : (fourSlice m A 0 i).card≤((paritySlice A i) ×ˢ (paritySlice A i)).card := by
    apply card_le_card_of_injOn (fun p=>(p.2,p.2+p.1))
    · intro p hp
      change p∈fourSlice m A 0 i at hp
      change (p.2,p.2+p.1)∈(paritySlice A i ×ˢ paritySlice A i)
      simp only [fourSlice,fourSet,mem_filter,mem_univ,true_and] at hp
      simp only [mem_product,paritySlice,mem_filter]
      have h := val_add_mod_small m 2 (by omega) p.2 p.1
      refine ⟨⟨hp.1.1,hp.2.2⟩,hp.1.2.1,?_⟩
      omega
    · intro x hx y hy h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change x.2=y.2 at h1
      change x.2+x.1=y.2+y.1 at h2
      rw [h1] at h2
      exact Prod.ext (add_left_cancel h2) h1
  rw [card_product] at H
  rw [pow_two]
  exact_mod_cast H

theorem fourOddSlice (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i : ℕ) (hi : i<2) :
    ((fourSlice m A 1 i).card:ℝ)≤min (((paritySlice A 0).card:ℝ)^2) (((paritySlice A 1).card:ℝ)^2) := by
  classical
  have H : (fourSlice m A 1 i).card≤(oddPairs m A i).card := card_le_card (by
    intro p hp
    simp only [fourSlice,fourSet,oddPairs,mem_filter,mem_univ,true_and] at hp ⊢
    exact ⟨hp.2.1,hp.2.2,hp.1.1,hp.1.2.2.1⟩)
  have H' : (fourSlice m A 1 i).card≤(oddPairs m A (1-i)).card := by
    apply card_le_card_of_injOn (fun p=>(p.1,p.2+p.1))
    · intro p hp
      change p∈fourSlice m A 1 i at hp
      change (p.1,p.2+p.1)∈oddPairs m A (1-i)
      simp only [fourSlice,fourSet,oddPairs,mem_filter,mem_univ,true_and] at hp ⊢
      refine ⟨hp.2.1,?_,hp.1.2.1,hp.1.2.2.2⟩
      have h := val_add_mod_small m 2 (by omega) p.2 p.1
      omega
    · intro x hx y hy h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change x.1=y.1 at h1
      change x.2+x.1=y.2+y.1 at h2
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
  have A1 := (show ((fourSlice m A 1 i).card:ℝ)≤(oddPairs m A i).card by exact_mod_cast H).trans (oddPairsCard m A i hi)
  have A2 := (show ((fourSlice m A 1 i).card:ℝ)≤(oddPairs m A (1-i)).card by exact_mod_cast H').trans (oddPairsCard m A (1-i) (by omega))
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · exact le_min A1 (by simpa using A2)
  · exact le_min (by simpa using A2) A1

theorem fourSlicePartition (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    (fourSet m A).card=(fourSlice m A 0 0).card+(fourSlice m A 0 1).card+
      (fourSlice m A 1 0).card+(fourSlice m A 1 1).card := by
  classical
  let E := (fourSet m A).filter (fun p=>p.1.val%2=0)
  let O := (fourSet m A).filter (fun p=>¬p.1.val%2=0)
  have he : E.card+O.card=(fourSet m A).card := card_filter_add_card_filter_not (s:=fourSet m A) _
  have hE := card_filter_add_card_filter_not (s:=E) (fun p=>p.2.val%2=0)
  have hO := card_filter_add_card_filter_not (s:=O) (fun p=>p.2.val%2=0)
  have a0 : E.filter (fun p=>p.2.val%2=0)=fourSlice m A 0 0 := by
    ext p; simp [E,fourSlice,and_assoc]
  have a1 : E.filter (fun p=>¬p.2.val%2=0)=fourSlice m A 0 1 := by
    ext p; simp [E,fourSlice,and_assoc]
  have a2 : O.filter (fun p=>p.2.val%2=0)=fourSlice m A 1 0 := by
    ext p; simp [O,fourSlice,and_assoc]
  have a3 : O.filter (fun p=>¬p.2.val%2=0)=fourSlice m A 1 1 := by
    ext p; simp [O,fourSlice,and_assoc]
  rw [a0,a1] at hE
  rw [a2,a3] at hO
  omega

theorem fourSetParityUpper (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    ((fourSet m A).card:ℝ)≤((paritySlice A 0).card:ℝ)^2+
      ((paritySlice A 1).card:ℝ)^2+2*min (((paritySlice A 0).card:ℝ)^2) (((paritySlice A 1).card:ℝ)^2) := by
  rw [fourSlicePartition,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  linarith only [fourEvenSlice m A 0,fourEvenSlice m A 1,fourOddSlice m A 0 (by decide),fourOddSlice m A 1 (by decide)]
#print axioms fourSetParityUpper
end Thinning

namespace Thinning
open Finset
noncomputable def doublePairSet (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :=
  (univ : Finset (ZMod (4*m)×ZMod (4*m))).filter
    (fun p=>p.2∈A ∧ p.2+p.1+p.1∈A)

theorem doublePairCard (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    ((doublePairSet m A).card:ℝ)≤2*(((paritySlice A 0).card:ℝ)^2+((paritySlice A 1).card:ℝ)^2) := by
  classical
  let B := paritySlice A 0
  let C := paritySlice A 1
  let S := ((B ×ˢ B) ∪ (C ×ˢ C)) ×ˢ (univ : Finset Bool)
  have hm : ∀ p∈doublePairSet m A,((p.2,p.2+p.1+p.1),decide (p.1.val<2*m))∈S := by
    intro p hp
    simp only [doublePairSet,mem_filter,mem_univ,true_and] at hp
    have hadd1 := val_add_mod_small m 2 (by omega) p.2 p.1
    have hadd2 := val_add_mod_small m 2 (by omega) (p.2+p.1) p.1
    have hZ : (p.2+p.1+p.1).val%2=p.2.val%2 := by omega
    simp only [S,mem_product,mem_union,mem_univ,and_true,B,C,paritySlice,mem_filter]
    by_cases hz : p.2.val%2=0
    · exact Or.inl ⟨⟨hp.1,hz⟩,hp.2,hZ.trans hz⟩
    · have h1 : p.2.val%2=1 := by omega
      exact Or.inr ⟨⟨hp.1,h1⟩,hp.2,hZ.trans h1⟩
  have hcard : (doublePairSet m A).card≤S.card :=
    card_le_card_of_injOn _ hm (pair_double_tag_injective m).injOn
  have hS : S.card≤2*(B.card^2+C.card^2) := by
    unfold S
    simp only [Finset.card_product,card_univ,Fintype.card_bool]
    have H := card_union_le (B ×ˢ B) (C ×ˢ C)
    rw [card_product,card_product] at H
    nlinarith
  exact_mod_cast hcard.trans hS

theorem paritySliceCardSum (m : ℕ) (A : Finset (ZMod (4*m))) :
    (paritySlice A 0).card+(paritySlice A 1).card=A.card := by
  classical
  have H := card_filter_add_card_filter_not (s:=A) (fun x=>x.val%2=0)
  have h : (A.filter fun x=>¬x.val%2=0)=paritySlice A 1 := by
    ext x; simp only [paritySlice,mem_filter]
    by_cases hx:x∈A <;> simp [hx] <;> omega
  rw [h] at H
  exact H

theorem parityUniverseCard (m : ℕ) [NeZero (4*m)] (i : ℕ) (hi : i<2) :
    (paritySlice (univ : Finset (ZMod (4*m))) i).card=2*m := by
  classical
  rw [←card_range (2*m)]
  refine card_bij (fun x hx=>x.val/2) ?_ ?_ ?_
  · intro x hx
    simp only [mem_range]
    have H := ZMod.val_lt x
    omega
  · intro x hx y hy he
    apply ZMod.val_injective _
    simp only [paritySlice,mem_filter,mem_univ,true_and] at hx hy
    omega
  · intro j hj
    simp only [mem_range] at hj
    let x : ZMod (4*m) := (2*j+i:ℕ)
    have hx : x.val=2*j+i := ZMod.val_natCast_of_lt (by omega)
    refine ⟨x,?_,?_⟩
    · simp [paritySlice,hx] <;> omega
    · rw [hx]; omega
end Thinning

namespace Thinning
open Finset
theorem pairCountFirst (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    (∑ u : ZMod L,∑ v : ZMod L, if v∈A ∧ v+u∈A then (1:ℝ) else 0)=(A.card:ℝ)^2 := by
  classical
  rw [sum_comm]
  have H (v : ZMod L) : (∑ u : ZMod L,if v∈A ∧ v+u∈A then (1:ℝ) else 0)=
      if v∈A then (A.card:ℝ) else 0 := by
    by_cases hv:v∈A
    · simp only [hv,true_and,if_true]
      calc
        _ = ∑ x : ZMod L,if x∈A then (1:ℝ) else 0 := Equiv.sum_comp (Equiv.addLeft v) _
        _ = _ := by simp
    · simp [hv]
  simp_rw [H]
  rw [←Finset.sum_filter]
  simp [pow_two]

theorem singleCountShift (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (s : ZMod L) :
    (∑ v : ZMod L,if v+s∈A then (1:ℝ) else 0)=(A.card:ℝ) := by
  classical
  calc
    _ = ∑ x : ZMod L,if x∈A then (1:ℝ) else 0 := Equiv.sum_comp (Equiv.addRight s) _
    _ = _ := by simp

theorem fourSetCardSum (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    ((fourSet m A).card:ℝ) =
      ∑ u : ZMod (4*m),∑ v : ZMod (4*m), if v∈A ∧ v+u∈A ∧ v+u+u∈A ∧ v+u+u+u∈A then (1:ℝ) else 0 := by
  classical
  rw [←Fintype.sum_prod_type (fun p : ZMod (4*m)×ZMod (4*m)=>if p.2∈A ∧ p.2+p.1∈A ∧ p.2+p.1+p.1∈A ∧ p.2+p.1+p.1+p.1∈A then (1:ℝ) else 0)]
  simp [fourSet,←sum_filter]

theorem doublePairCardSum (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    ((doublePairSet m A).card:ℝ) =
      ∑ u : ZMod (4*m),∑ v : ZMod (4*m), if v∈A ∧ v+u+u∈A then (1:ℝ) else 0 := by
  classical
  rw [←Fintype.sum_prod_type (fun p : ZMod (4*m)×ZMod (4*m)=>if p.2∈A ∧ p.2+p.1+p.1∈A then (1:ℝ) else 0)]
  simp [doublePairSet,←sum_filter]

theorem fourSetComplementUpper (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    let B := (univ : Finset (ZMod (4*m))) \ A
    ((fourSet m A).card:ℝ)≤(4*(m:ℝ))^2-3*(4*(m:ℝ))*(B.card:ℝ)+2*(B.card:ℝ)^2+
      2*(((paritySlice B 0).card:ℝ)^2+((paritySlice B 1).card:ℝ)^2) := by
  classical
  dsimp only
  let L := 4*m
  let B := (univ : Finset (ZMod L)) \ A
  let f := fun v : ZMod L=>if v∈B then (1:ℝ) else 0
  let P := fun v w : ZMod L=>if v∈B ∧ w∈B then (1:ℝ) else 0
  have hp (u v : ZMod L) :
      (if v∈A ∧ v+u∈A ∧ v+u+u∈A ∧ v+u+u+u∈A then (1:ℝ) else 0)≤
       1-f v-f (v+u)-f (v+u+u)+P v (v+u)+P v (v+u+u)+P (v+u) (v+u+u) := by
    dsimp [f,P,B]
    try simp only [mem_sdiff,mem_univ,true_and]
    by_cases h0:v∈A <;> by_cases h1:v+u∈A <;> by_cases h2:v+u+u∈A <;> by_cases h3:v+u+u+u∈A <;> norm_num [h0,h1,h2,h3]
  have hsum := sum_le_sum (fun u (_:u∈(univ : Finset (ZMod L)))=>
    sum_le_sum (fun v (_:v∈(univ : Finset (ZMod L)))=>hp u v))
  rw [←fourSetCardSum] at hsum
  have hsingle (s : ZMod L) : (∑ v : ZMod L,f (v+s))=(B.card:ℝ) :=
    singleCountShift L B s
  have hsingle0 : (∑ v : ZMod L,f v)=(B.card:ℝ) := by simpa using hsingle 0
  have hsingle2 (u : ZMod L) : (∑ v : ZMod L,f (v+u+u))=(B.card:ℝ) := by
    simpa only [add_assoc] using hsingle (u+u)
  have hpair (u : ZMod L) : (∑ v : ZMod L,P (v+u) (v+u+u))=∑ v : ZMod L,P v (v+u) :=
    Equiv.sum_comp (Equiv.addRight u) (fun v=>P v (v+u))
  have hpr : (∑ u : ZMod L,∑ v : ZMod L,P v (v+u))=(B.card:ℝ)^2 := pairCountFirst L B
  have hpr2 : (∑ u : ZMod L,∑ v : ZMod L,P v (v+u+u))=((doublePairSet m B).card:ℝ) :=
    (doublePairCardSum m B).symm
  simp only [sum_add_distrib,sum_sub_distrib] at hsum
  simp_rw [hsingle0,hsingle,hsingle2,hpair] at hsum
  rw [hpr,hpr2] at hsum
  simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] at hsum
  have H := doublePairCard m B
  dsimp only [L] at hsum
  push_cast at hsum
  change ((fourSet m A).card:ℝ)≤(4*(m:ℝ))^2-3*(4*(m:ℝ))*(B.card:ℝ)+2*(B.card:ℝ)^2+
      2*(((paritySlice B 0).card:ℝ)^2+((paritySlice B 1).card:ℝ)^2)
  linarith only [hsum,H]
#print axioms fourSetComplementUpper
end Thinning

namespace Thinning
open Finset
theorem parityComplementCard (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) (i : ℕ) (hi : i<2) :
    (paritySlice ((univ : Finset (ZMod (4*m))) \ A) i).card+(paritySlice A i).card=2*m := by
  classical
  let U := paritySlice (univ : Finset (ZMod (4*m))) i
  have he : paritySlice ((univ : Finset (ZMod (4*m))) \ A) i=U \ paritySlice A i := by
    ext x
    simp [U,paritySlice]
    tauto
  rw [he,card_sdiff_add_card_eq_card (by
    intro x hx
    simp only [U,paritySlice,mem_filter,mem_univ,true_and] at hx ⊢
    exact hx.2),parityUniverseCard m i hi]

theorem fourSetNormalized (m : ℕ) [NeZero (4*m)] (A : Finset (ZMod (4*m))) :
    let b := (A.card:ℝ)/(4*(m:ℝ))
    let P := ((fourSet m A).card:ℝ)/(4*(m:ℝ))^2
    ∃ t : ℝ,0≤t ∧ t≤1-b ∧
      P≤1-3*b+3*b^2+t^2 ∧ P≤b^2-b*t+t^2 := by
  classical
  dsimp only
  let L : ℝ := 4*(m:ℝ)
  have hL : 0<L := by
    have hm : 0<m := by have := NeZero.ne (4*m); omega
    positivity
  let b := (A.card:ℝ)/L
  let P := ((fourSet m A).card:ℝ)/L^2
  let x := ((paritySlice A 0).card:ℝ)/L
  let y := ((paritySlice A 1).card:ℝ)/L
  let B := (univ : Finset (ZMod (4*m))) \ A
  have hsum : b=x+y := by
    unfold b x y
    rw [←add_div]
    congr 1
    exact_mod_cast (paritySliceCardSum m A).symm
  have hx0 : 0≤x := by positivity
  have hy0 : 0≤y := by positivity
  have hxC : ((paritySlice B 0).card:ℝ)/L=1/2-x := by
    have H : ((paritySlice B 0).card:ℝ)+((paritySlice A 0).card:ℝ)=2*(m:ℝ) := by exact_mod_cast parityComplementCard m A 0 (by decide)
    unfold x
    apply (div_eq_iff hL.ne').2
    calc
      _ = L/2-((paritySlice A 0).card:ℝ) := by dsimp [L]; linarith
      _ = _ := by field_simp [hL.ne'] <;> ring
  have hyC : ((paritySlice B 1).card:ℝ)/L=1/2-y := by
    have H : ((paritySlice B 1).card:ℝ)+((paritySlice A 1).card:ℝ)=2*(m:ℝ) := by exact_mod_cast parityComplementCard m A 1 (by decide)
    unfold y
    apply (div_eq_iff hL.ne').2
    calc
      _ = L/2-((paritySlice A 1).card:ℝ) := by dsimp [L]; linarith
      _ = _ := by field_simp [hL.ne'] <;> ring
  have hx1 : x≤1/2 := by linarith [show 0≤((paritySlice B 0).card:ℝ)/L by positivity]
  have hy1 : y≤1/2 := by linarith [show 0≤((paritySlice B 1).card:ℝ)/L by positivity]
  have hB : (B.card:ℝ)/L=1-b := by
    have H : ((paritySlice B 0).card:ℝ)+((paritySlice B 1).card:ℝ)=(B.card:ℝ) := by exact_mod_cast paritySliceCardSum m B
    rw [←H,add_div,hxC,hyC,hsum]
    ring
  have hF := fourSetComplementUpper m A
  dsimp only at hF
  change ((fourSet m A).card:ℝ)≤L^2-3*L*(B.card:ℝ)+2*(B.card:ℝ)^2+
      2*(((paritySlice B 0).card:ℝ)^2+((paritySlice B 1).card:ℝ)^2) at hF
  have hF' : P≤1-3*((B.card:ℝ)/L)+2*((B.card:ℝ)/L)^2+
      2*((((paritySlice B 0).card:ℝ)/L)^2+(((paritySlice B 1).card:ℝ)/L)^2) := by
    unfold P
    apply (div_le_iff₀ (by positivity : 0<L^2)).2
    have he : (1-3*((B.card:ℝ)/L)+2*((B.card:ℝ)/L)^2+
      2*((((paritySlice B 0).card:ℝ)/L)^2+(((paritySlice B 1).card:ℝ)/L)^2))*L^2=
      L^2-3*L*(B.card:ℝ)+2*(B.card:ℝ)^2+
      2*(((paritySlice B 0).card:ℝ)^2+((paritySlice B 1).card:ℝ)^2) := by field_simp [hL.ne'] <;> ring
    rw [he]
    exact hF
  rw [hB,hxC,hyC] at hF'
  have hG := fourSetParityUpper m A
  have hG0 : P≤x^2+3*y^2 := by
    unfold P x y
    apply (div_le_iff₀ (by positivity : 0<L^2)).2
    have hmin := min_le_right (((paritySlice A 0).card:ℝ)^2) (((paritySlice A 1).card:ℝ)^2)
    have H : ((fourSet m A).card:ℝ)≤((paritySlice A 0).card:ℝ)^2+3*((paritySlice A 1).card:ℝ)^2 := by linarith only [hG,hmin]
    have he : ((((paritySlice A 0).card:ℝ)/L)^2+3*(((paritySlice A 1).card:ℝ)/L)^2)*L^2=
      ((paritySlice A 0).card:ℝ)^2+3*((paritySlice A 1).card:ℝ)^2 := by field_simp [hL.ne'] <;> ring
    rw [he]
    exact H
  have hG1 : P≤3*x^2+y^2 := by
    unfold P x y
    apply (div_le_iff₀ (by positivity : 0<L^2)).2
    have hmin := min_le_left (((paritySlice A 0).card:ℝ)^2) (((paritySlice A 1).card:ℝ)^2)
    have H : ((fourSet m A).card:ℝ)≤3*((paritySlice A 0).card:ℝ)^2+((paritySlice A 1).card:ℝ)^2 := by linarith only [hG,hmin]
    have he : (3*(((paritySlice A 0).card:ℝ)/L)^2+(((paritySlice A 1).card:ℝ)/L)^2)*L^2=
      3*((paritySlice A 0).card:ℝ)^2+((paritySlice A 1).card:ℝ)^2 := by field_simp [hL.ne'] <;> ring
    rw [he]
    exact H
  change ∃ t : ℝ,0≤t ∧ t≤1-b ∧ P≤1-3*b+3*b^2+t^2 ∧ P≤b^2-b*t+t^2
  rw [hsum]
  by_cases h : y≤x
  · refine ⟨x-y,by linarith,by linarith,?_,?_⟩
    · rw [hsum] at hF'
      nlinarith only [hF']
    · nlinarith only [hG0]
  · refine ⟨y-x,by linarith,by linarith,?_,?_⟩
    · rw [hsum] at hF'
      nlinarith only [hF']
    · nlinarith only [hG1]
#print axioms fourSetNormalized
end Thinning

namespace Thinning
open Finset
theorem fourProgressionNormalized (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (h4 : 4∣L) :
    let b := (A.card:ℝ)/(L:ℝ)
    let P := (∑ u : ZMod L,∑ v : ZMod L,if (∀ t∈range 4,v+(t:ZMod L)*u∈A) then (1:ℝ) else 0)/(L:ℝ)^2
    ∃ t : ℝ,0≤t ∧ t≤1-b ∧ P≤1-3*b+3*b^2+t^2 ∧ P≤b^2-b*t+t^2 := by
  classical
  obtain ⟨m,rfl⟩ := h4
  dsimp only
  push_cast
  have he (u v : ZMod (4*m)) :
      (∀ t∈range 4,v+(t:ZMod (4*m))*u∈A) ↔
      v∈A ∧ v+u∈A ∧ v+u+u∈A ∧ v+u+u+u∈A := by
    have h3mul : (3:ZMod (4*m))*u=u+(u+u) := by ring
    constructor
    · intro h
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      norm_num [two_mul,h3mul,add_assoc] at h0 h1 h2 h3 ⊢
      exact ⟨h0,h1,h2,h3⟩
    · intro h t ht
      have ht' : t<4 := mem_range.mp ht
      interval_cases t <;> norm_num [two_mul,h3mul,add_assoc] at h ⊢ <;> tauto
  simp_rw [he]
  rw [←fourSetCardSum]
  exact fourSetNormalized m A
#print axioms fourProgressionNormalized
end Thinning








/-! ## Final.lean -/
open Finset Filter Topology
namespace Thinning
open ShrinkingBands
theorem fourPointMargin (b t P : ℝ) (hb : 7/10≤b) (hb' : b≤3867/5000)
    (ht0 : 0≤t) (ht : t≤1-b)
    (hF : P≤1-3*b+3*b^2+t^2)
    (hG : P≤b^2-b*t+t^2) : P≤49995/100000 := by
  by_cases h : t≤801/5000
  · have hsq : b^2-(3867/5000:ℝ)^2≤(b-3867/5000)*(7/10+3867/5000) := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hb')]
    have htSq : t^2≤(801/5000:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤t+801/5000 by linarith)]
    nlinarith only [hsq,htSq,hF,hb']
  · have h0 : (801/5000:ℝ)≤t := (not_le.mp h).le
    have ht' : t≤3/10 := by linarith
    have h1 : b^2-b*t+t^2≤(3867/5000:ℝ)^2-(3867/5000)*t+t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show 0≤b+(3867/5000:ℝ)-t by linarith)]
    have h2 : -(3867/5000:ℝ)*t+t^2≤-(3867/5000:ℝ)*(801/5000)+(801/5000:ℝ)^2 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h0) (show t+(801/5000:ℝ)-(3867/5000:ℝ)≤0 by linarith)]
    linarith only [h1,h2,hG]

theorem prefixFourMargin (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ) (hJ : 4≤J)
    (h0 : 7/10≤prefixDensityValue R a J) (h1 : prefixDensityValue R a J≤3867/5000) :
    progressionProfileFraction R a J 4≤49995/100000 := by
  classical
  let L := J.factorial
  letI : NeZero L := ⟨Nat.factorial_ne_zero J⟩
  let A := residueSet L R a J
  have hd := residueSetDensity L R a J rfl
  obtain ⟨t,ht0,ht,hF,hG⟩ := fourProgressionNormalized L A (Nat.dvd_factorial (by decide) hJ)
  rw [hd] at ht hF hG
  exact fourPointMargin (prefixDensityValue R a J) t (progressionProfileFraction R a J 4) h0 h1 ht0 ht hF hG

/-- Half retention forces at least 77.34 percent lower ordinary deletion
density, with arbitrary finite activation delays under the original
local-scale hypotheses. -/
theorem localThinningHalfFourPointCore (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(1/2:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∃ beta : ℝ, (3867/5000:ℝ)≤beta ∧
      Tendsto (prefixDensityValue (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤
        countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
          (slopeRemainder θ) Act) x) := by
  classical
  obtain ⟨beta,hβ0,hβ1,hlim,hup,hlow⟩ :=
    localThinningProgressionBound θ a b R Act hθ G K T D hsc hi hW
  obtain ⟨beta',hβ0',hβ1',hlim',hup',_⟩ :=
    localThinningSquareRoot θ a b R Act hθ G K T D hsc hi hW
  have he : beta'=beta := tendsto_nhds_unique hlim' hlim
  subst beta'
  have hbhalf : (1/2:ℝ)≤beta^2 := by
    by_contra! h
    let δ := ((1/2:ℝ)-beta^2)/3
    have hd : 0<δ := by dsimp [δ]; positivity
    obtain ⟨n,hn1,hn2⟩ := ((hret δ hd).and_eventually (hup' δ hd)).exists
    dsimp only [δ] at hn1 hn2
    linarith only [hn1,hn2,h]
  have hb0 : 7/10<beta := by
    by_contra! h
    have hh := pow_le_pow_left₀ hβ0 h 2
    norm_num at hh
    linarith
  have hb : (3867/5000:ℝ)≤beta := by
    by_contra! hn
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    let e := min ((beta-7/10)/2) (1/1000000:ℝ)
    have he0 : 0<e := by dsimp [e]; positivity
    obtain ⟨J0,hJ0⟩ := Metric.tendsto_atTop.mp hlim e he0
    let J := max J0 4
    let bJ := prefixDensityValue R' (slopeRemainder θ) J
    have H := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at H
    change -e<bJ-beta ∧ bJ-beta<e at H
    have he1 : e≤(beta-7/10)/2 := min_le_left _ _
    have he2 : e≤(1/1000000:ℝ) := min_le_right _ _
    have hJcard := prefixFourMargin R' (slopeRemainder θ) J (le_max_right _ _)
      (show 7/10≤bJ by linarith only [H.1,he1,hb0]) (show bJ≤3867/5000 by
        have hle : bJ≤beta := by
          apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
          filter_upwards [eventually_ge_atTop J] with n hn
          exact prefixDensityMonotone R' (slopeRemainder θ) hn
        linarith only [hle,hn])
    obtain ⟨n,hn1,hn2⟩ := ((hret (1/1000000) (by norm_num)).and_eventually
      (hup J 4 (by decide) (1/1000000) (by norm_num))).exists
    change retainedMass θ a b R n/baseMass θ a b n≤
      progressionProfileFraction R' (slopeRemainder θ) J 4+4*(beta-bJ)+1/1000000 at hn2
    linarith only [hn1,hn2,hJcard,H.1,he2]
  exact ⟨beta,hb,hlim,hlow⟩

theorem localThinningHalfFourPoint (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(1/2:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,(3867/5000:ℝ)-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  obtain ⟨beta,hb,hlim,hlow⟩ := localThinningHalfFourPointCore θ a b R Act hθ G K T D hsc hi hW hret
  intro δ hd
  filter_upwards [hlow δ hd] with x hx
  linarith only [hx,hb]
#print axioms localThinningHalfFourPointCore
#print axioms localThinningHalfFourPoint
end Thinning



open Finset Filter Topology
namespace Thinning
open ShrinkingBands
noncomputable def clippedProfileFraction (R : ℕ→Prop) (a : ℕ→ℕ) (J k : ℕ) : ℝ := by
  classical
  letI : NeZero J.factorial := ⟨Nat.factorial_ne_zero J⟩
  let A := residueSet J.factorial R a J
  exact (∑ j : ZMod J.factorial × ZMod J.factorial,max 0 ((k:ℝ)*orbitFraction J.factorial A j.1 j.2-((k:ℝ)-1)))/(J.factorial:ℝ)^2

theorem finiteThinningExactClipStep (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (beta C : ℝ) (hC : 0≤C)
    (hbeta : ∀ J,prefixDensityValue R (slopeRemainder θ) J≤beta)
    (hcov : ∀ n,|∑ j∈range n,∑ k∈range n,
      offBlockCovariance θ (a j) (b j) (a k) (b k) (2^j) (2^k) 1 0 0|≤C)
    (J k : ℕ) (hk : 0<k) :
    ∃ C' : ℝ,0≤C' ∧ ∀ n, J≤2^n → 0<baseMass θ a b n → ∀ η>0,
      retainedMass θ a b R n≤
      baseMass θ a b n*clippedProfileFraction R (slopeRemainder θ) J k+
        C'+(k:ℝ)*((beta-prefixDensityValue R (slopeRemainder θ) J+3*η)*baseMass θ a b n+
          (baseMass θ a b n+C+1)/(4*η*baseMass θ a b n)) := by
  classical
  let L := J.factorial
  have hL : 0<L := Nat.factorial_pos J
  letI : NeZero L := ⟨hL.ne'⟩
  let A := residueSet L R (slopeRemainder θ) J
  let bJ := prefixDensityValue R (slopeRemainder θ) J
  obtain ⟨E0,hE0,hprof⟩ := profileWeightBound θ a b L hθ G K T D hsc hi
  refine ⟨(L:ℝ)^2*E0,by positivity,?_⟩
  intro n hJ hM η hη
  let B := baseBank θ a b n
  let S := retainedBank θ a b R n
  let M := baseMass θ a b n
  have hMp : 0<M := hM
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) J) η hη
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.mp
    (periodicPrefixTendsto R (slopeRemainder θ) (2^n)) η hη
  let Err := (B.card:ℝ)^2+2*M*(B.card:ℝ)
  obtain ⟨N3,hN3⟩ := exists_nat_gt (max 1 Err)
  let N0 := max N1 (max N2 N3)
  let P := L*(2^n).factorial*N0
  have hN30 : 0<N3 := by
    have H := (le_max_left (1:ℝ) Err).trans_lt hN3
    exact_mod_cast (show (0:ℝ)<N3 by linarith)
  have hN0 : 0<N0 := hN30.trans_le ((le_max_right N2 N3).trans (le_max_right N1 _))
  have hP0 : 0<P := by dsimp [P]; positivity
  have hPbig : N0≤P := by
    have H : 1≤L*(2^n).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hL.ne' (Nat.factorial_ne_zero _))
    simpa [P] using Nat.mul_le_mul_right N0 H
  have hNP1 : N1≤P := (le_max_left _ _).trans hPbig
  have hNP2 : N2≤P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPbig
  have hNP3 : N3≤P := ((le_max_right _ _).trans (le_max_right _ _)).trans hPbig
  have hErr : Err/(P:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).2
    have H : (N3:ℝ)≤P := by exact_mod_cast hNP3
    linarith [le_max_right (1:ℝ) Err]
  have hdiv : ∀ q∈B,∃ N>0,P=q*(L*N) := by
    intro q hq
    have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
    have hd := Nat.dvd_factorial H.1 H.2.1.le
    let N := ((2^n).factorial/q)*N0
    refine ⟨N, Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) H.1) hN0,?_⟩
    dsimp [P,N]
    calc
      _ = L*((2^n).factorial)*N0 := rfl
      _ = q*(L*(((2^n).factorial/q)*N0)) := by
        conv_lhs => rw [←Nat.mul_div_cancel' hd]
        ring
  let E := (range P).filter (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
    ¬periodicPrefix R (slopeRemainder θ) J x)
  have hEden : (E.card:ℝ)/(P:ℝ)≤beta-bJ+2*η := by
    have H := countPredPartition (periodicPrefix R (slopeRemainder θ) J)
      (periodicPrefix R (slopeRemainder θ) (2^n)) P (fun x hx=>by
        obtain ⟨q,hq,hR,hq0,hmod⟩ := hx
        exact ⟨q,hq.trans hJ,hR,hq0,hmod⟩)
    have H' := hN1 P hNP1
    have H'' := hN2 P hNP2
    rw [Real.dist_eq,abs_lt] at H' H''
    have hpart : countFraction (periodicPrefix R (slopeRemainder θ) (2^n)) P =
        countFraction (periodicPrefix R (slopeRemainder θ) J) P+(E.card:ℝ)/(P:ℝ) := by
      have hEc : countPred (fun x=>periodicPrefix R (slopeRemainder θ) (2^n) x ∧
          ¬periodicPrefix R (slopeRemainder θ) J x) P=E.card := by
        unfold countPred E
        apply congrArg Finset.card
        ext x
        simp
      unfold countFraction
      rw [H,Nat.cast_add,add_div,hEc]
    linarith only [H'.1,H''.2,hpart,hbeta (2^n)]
  have hvar := bankVarianceUpper θ a b n P hP0 C (hcov n)
  have hvar' : (∑ x∈range P,(bankHits θ B x-M)^2)/(P:ℝ)≤M+C+1 := by
    exact hvar.trans (add_le_add le_rfl hErr)
  have hmiss := bankMissBound θ a b R J n P L rfl hP0 hdiv
  dsimp only at hmiss
  have hmoment := missedMomentRangeBound P hP0 E (filter_subset _ _) (bankHits θ B) M η (M+C+1) hMp hη hvar'
  let V := (beta-bJ+3*η)*M+(M+C+1)/(4*η*M)
  have hmiss' : (∑ q∈S,baseWeight q*(1-orbitFraction L A (q:ZMod L) (slopeRemainder θ q:ZMod L)))≤V := by
    apply hmiss.trans (hmoment.trans ?_)
    unfold V
    have H := mul_le_mul_of_nonneg_right hEden hMp.le
    linarith only [H]
  let f := fun j : ZMod L×ZMod L=>orbitFraction L A j.1 j.2
  let Ck := ∑ j : ZMod L×ZMod L,max 0 ((k:ℝ)*f j-((k:ℝ)-1))
  have hclip : (∑ j : ZMod L×ZMod L,max 0 ((k:ℝ)*f j-((k:ℝ)-1)))≤Ck := le_rfl
  have H := finiteClippedRetentionK B S baseWeight (orbitProfile L θ) f (M/(L:ℝ)^2) E0
    Ck V (k:ℝ) (by positivity) (filter_subset _ _) (fun _ _=>by unfold baseWeight; positivity)
    (fun j=>orbitFraction_le_one L A j.1 j.2) (by positivity) hE0 (hprof n) hclip hmiss'
  have hcard : (Fintype.card (ZMod L×ZMod L):ℝ)=(L:ℝ)^2 := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two]
  rw [hcard] at H
  change retainedMass θ a b R n≤M*(Ck/(L:ℝ)^2)+(L:ℝ)^2*E0+(k:ℝ)*V
  change retainedMass θ a b R n≤M/(L:ℝ)^2*Ck+(L:ℝ)^2*E0+(k:ℝ)*V at H
  convert H using 1 <;> ring

theorem localThinningExactClipBound (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    ∃ beta : ℝ,0≤beta ∧ beta≤1 ∧
      Tendsto (prefixDensityValue R' (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ J k,0<k→∀ δ>0,∀ᶠ n in atTop,retainedMass θ a b R n/baseMass θ a b n≤clippedProfileFraction R' (slopeRemainder θ) J k+(k:ℝ)*(beta-prefixDensityValue R' (slopeRemainder θ) J)+δ) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤countFraction (deletedBy R' (slopeRemainder θ) Act) x) := by
  classical
  dsimp only
  let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
  have hRbase (n : ℕ) : retainedBank θ a b R' n=retainedBank θ a b R n := by
    ext q
    unfold retainedBank
    simp only [mem_filter,R']
    constructor
    · tauto
    · rintro ⟨hq,hR⟩
      have H := (prefixBands_mem θ a b 1 0 0 n q).mp hq
      unfold slopeSelected
      refine ⟨hq,hR,H.2.2.1,?_,H.2.2.2.2.1,H.2.2.2.2.2⟩
      exact (natFloorModEq θ q 1 0 hθ).mp H.2.2.2.1
  have hReq (n : ℕ) : retainedMass θ a b R' n=retainedMass θ a b R n := by
    unfold retainedMass
    rw [hRbase]
  obtain ⟨beta,hbeta0,hbeta1,hJ,hlim⟩ := prefixDensityLimit R' (slopeRemainder θ)
  obtain ⟨C,hC,hcov⟩ := localUniformCovariance θ 1 0 0 a b G K T D hsc hθ (by decide) (by decide) hi
  have hMlim := baseMassTendsto θ a b hθ G K T D hsc hi hW
  refine ⟨beta,hbeta0,hbeta1,hlim,?_,lowerDensityFromPrefixLimit R' (slopeRemainder θ) Act beta hlim⟩
  intro J k hk δ hδ
  let U := clippedProfileFraction R' (slopeRemainder θ) J k
  let bJ := prefixDensityValue R' (slopeRemainder θ) J
  let η := δ/(6*(k:ℝ))
  have hη : 0<η := by dsimp [η]; positivity
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  obtain ⟨C',hC',hstep⟩ := finiteThinningExactClipStep θ a b R' hθ G K T D hsc hi beta C hC
    (fun J=>(hJ J).2) hcov J k hk
  let A := C'+(k:ℝ)*(C+2)/(4*η)
  have hA : 0≤A := by dsimp [A]; positivity
  have hLarge := tendsto_atTop.mp hMlim (max 1 (2*A/δ))
  filter_upwards [hLarge,eventually_ge_atTop J] with n hn hJn
  let M := baseMass θ a b n
  have hM1 : 1≤M := (le_max_left _ _).trans hn
  have hM : 0<M := by linarith
  have hJ' : J≤2^n := hJn.trans n.lt_two_pow_self.le
  have H := hstep n hJ' hM η hη
  rw [hReq] at H
  change retainedMass θ a b R n≤M*U+C'+
    (k:ℝ)*((beta-bJ+3*η)*M+(M+C+1)/(4*η*M)) at H
  have hR : (M+C+1)/(4*η*M)≤(C+2)/(4*η) := by
    have H : M+C+1≤(C+2)*M := by
      nlinarith only [hM1,mul_nonneg (add_nonneg hC zero_le_one) (sub_nonneg.mpr hM1)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ ((C+2)*M)*(4*η) := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring
  have hA' : A≤(δ/2)*M := by
    have H := (le_max_right 1 (2*A/δ)).trans hn
    have H' := (div_le_iff₀ hδ).mp H
    linarith only [H']
  have hfinal : retainedMass θ a b R n≤M*(U+(k:ℝ)*(beta-bJ+3*η))+A := by
    have H' := mul_le_mul_of_nonneg_left hR hkR.le
    dsimp only [A]
    have he : (k:ℝ)*((C+2)/(4*η))=(k:ℝ)*(C+2)/(4*η) := by ring
    rw [he] at H'
    linarith only [H,H']
  have hetaEq : (k:ℝ)*(3*η)=δ/2 := by dsimp [η]; field_simp <;> ring
  apply (div_le_iff₀ hM).2
  change retainedMass θ a b R n≤(U+(k:ℝ)*(beta-bJ)+δ)*M
  have H' : M*(U+(k:ℝ)*(beta-bJ+3*η))=M*(U+(k:ℝ)*(beta-bJ)+δ/2) := by
    rw [show (k:ℝ)*(beta-bJ+3*η)=(k:ℝ)*(beta-bJ)+(k:ℝ)*(3*η) by ring,hetaEq]
    ring
  rw [H'] at hfinal
  nlinarith only [hfinal,hA']


#print axioms finiteThinningExactClipStep
#print axioms localThinningExactClipBound
end Thinning



open Finset
namespace PrimeDigit

theorem boxHit :
    (11/16:ℚ)*(7/9)*(24/25)*(48/49)*(168/169)=2112/4225 ∧
    (2112/4225:ℚ)<1/2 ∧
    (1/4:ℚ)*(1/3)*(4/5)*(6/7)*(12/13)=24/455 ∧
    (1:ℚ)-24/455=431/455 := by norm_num

theorem roundedMargin :
    (525:ℝ)^8*3*10000 < (506:ℝ)^8*70*576 := by norm_num

/-- The interpolation calculation behind a prime whose first digit
is exposed with probability at most 1/11. The nonnegative moment
C is bounded by the interpolation of A and B via Hölder. -/
theorem eraseMoment (q A B C r : ℝ)
    (hq : 0<q) (hq' : q≤1/64)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hB' : B≤A^q)
    (hr : 0≤r) (hr' : r≤1/11)
    (hinter : C≤A^(7*q/(1-q))*B^((1-8*q)/(1-q))) :
    C^(1/8:ℝ) ≤ (1-r)*A^q+r*B := by
  let b : ℝ := (1-8*q)/(8*(1-q))
  have hden : 0<1-q := by linarith
  have hb0 : 0≤b := by dsimp [b]; exact div_nonneg (by linarith) (by positivity)
  have hb1 : b≤1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hbr : r≤b := by
    apply hr'.trans
    dsimp [b]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hpow := Real.rpow_le_rpow hC hinter (by norm_num : (0:ℝ)≤1/8)
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hpow
  have haexp : 7*q/(1-q)*(1/8) = q*(1-b) := by
    dsimp [b]; field_simp <;> ring
  have hbexp : (1-8*q)/(1-q)*(1/8)=b := by
    dsimp [b]; field_simp <;> ring
  rw [haexp,hbexp,Real.rpow_mul hA] at hpow
  have hmean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hb1) hb0
    (Real.rpow_nonneg hA q) hB (by ring : 1-b+b=1)
  exact hpow.trans (hmean.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (sub_nonneg.mpr hB')]))

#print axioms boxHit
#print axioms roundedMargin
#print axioms eraseMoment
end PrimeDigit

namespace PrimeDigit
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def avg (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

noncomputable def lp8 (w f : ι → ℝ) : ℝ :=
  (avg w (fun i => f i ^ (8:ℝ))) ^ (1/8:ℝ)

theorem avg_nonneg (w f : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i) :
    0≤avg w f := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))

theorem avg_mono (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (h : ∀ i, f i≤g i) :
    avg w f≤avg w g := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

theorem lp8_nonneg (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hf : ∀ i,0≤f i) : 0≤lp8 w f :=
  Real.rpow_nonneg (avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) _)) _

theorem lp8_mono (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (h : ∀ i, f i≤g i) : lp8 w f≤lp8 w g := by
  unfold lp8
  apply Real.rpow_le_rpow (avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _))
  · apply avg_mono _ _ _ hw
    intro i
    exact Real.rpow_le_rpow (hf i) (h i) (by norm_num)
  · norm_num

theorem scaled_power8 (w f : ℝ) (hw : 0≤w) (hf : 0≤f) :
    (w^(1/8:ℝ)*f)^(8:ℝ)=w*f^(8:ℝ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) hf,←Real.rpow_mul hw]
  norm_num

theorem lp8_add (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (hg : ∀ i, 0≤g i) :
    lp8 w (fun i => f i+g i) ≤ lp8 w f+lp8 w g := by
  have H := Real.Lp_add_le_of_nonneg (s:=univ)
      (f:=fun i => (w i)^(1/8:ℝ)*f i)
      (g:=fun i => (w i)^(1/8:ℝ)*g i)
      (p:=8) (by norm_num) (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hf i))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hg i))
  simp only [←mul_add] at H
  simp only [scaled_power8 _ _ (hw _) (hf _),
    scaled_power8 _ _ (hw _) (hg _),scaled_power8 _ _ (hw _) (add_nonneg (hf _) (hg _))] at H
  exact H

theorem lp8_scale (w f : ι→ℝ) (c : ℝ) (hw : ∀ i, 0≤w i)
    (hf : ∀ i, 0≤f i) (hc : 0≤c) :
    lp8 w (fun i=>c*f i)=c*lp8 w f := by
  unfold lp8 avg
  simp_rw [Real.mul_rpow hc (hf _),←mul_assoc,mul_comm (w _) (c^(8:ℝ)),mul_assoc,←mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (by
    exact sum_nonneg (fun i _=>mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))),
    ←Real.rpow_mul hc]
  norm_num

omit [Fintype κ] in
theorem lp8_sums (w : ι→ℝ) (f : κ→ι→ℝ) (s : Finset κ)
    (hw : ∀ i, 0≤w i) (hf : ∀ j i, 0≤f j i) :
    lp8 w (fun i=>∑ j∈s, f j i)≤∑ j∈s, lp8 w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lp8,avg,Real.zero_rpow (by norm_num : (8:ℝ)≠0),Real.zero_rpow (by norm_num : (1/8:ℝ)≠0)]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (lp8_add w (f j) (fun i=>∑ j∈s,f j i) hw (hf j)
      (fun i=>Finset.sum_nonneg (fun j _=>hf j i))).trans (add_le_add_right ih _)

theorem lp8_mixed (w : ι→ℝ) (v : κ→ℝ) (f : κ→ι→ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ j, 0≤v j) (hf : ∀ j i, 0≤f j i) :
    lp8 w (fun i => avg v (fun j=>f j i)) ≤ avg v (fun j=>lp8 w (f j)) := by
  unfold avg
  have H := lp8_sums w (fun j i => v j*f j i) univ hw (fun j i=>mul_nonneg (hv j) (hf j i))
  simpa only [lp8_scale w (f _) (v _) hw (hf _) (hv _)] using H

#print axioms lp8_mixed
end PrimeDigit

namespace PrimeDigit
variable {ι : Type*} [Fintype ι]
theorem avg_const (w : ι→ℝ) (c : ℝ) (hs : ∑ i,w i=1) :
    avg w (fun _=>c)=c := by
  unfold avg
  rw [←sum_mul,hs,one_mul]

theorem avg_add (w f g : ι→ℝ) :
    avg w (fun i=>f i+g i)=avg w f+avg w g := by
  unfold avg; simp only [mul_add,sum_add_distrib]

theorem avg_scale (w f : ι→ℝ) (c : ℝ) :
    avg w (fun i=>c*f i)=c*avg w f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem avg_rpow_jensen (w f : ι→ℝ) (hw : ∀ i, 0≤w i) (hs : ∑ i,w i=1)
    (hf : ∀ i, 0≤f i) (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    avg w (fun i=>f i^q) ≤ (avg w f)^q := by
  exact (Real.concaveOn_rpow hq hq').le_map_sum (fun i _=>hw i) hs (fun i _=>hf i)

theorem avg_rpow_zero (w f : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (q : ℝ) (hq : 0<q) (hz : avg w f=0) :
    avg w (fun i=>f i^q)=0 := by
  unfold avg at hz ⊢
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>mul_nonneg (hw i) (hf i))).mp hz
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (H i hi) with h|h
  · simp [h]
  · simp [h,Real.zero_rpow hq.ne']

theorem avg_interpolate (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hf : ∀ i,0≤f i) (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    avg w (fun i=>f i^(8*q)) ≤ (avg w f)^(7*q/(1-q))*
        (avg w (fun i=>f i^q))^((1-8*q)/(1-q)) := by
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let a := 7*q/(1-q)
  let b := (1-8*q)/(1-q)
  have hden : 0<1-q := by linarith
  have ha : 0<a := by dsimp [a]; exact div_pos (by positivity) hden
  have hb : 0<b := by
    dsimp [b]
    exact div_pos (by linarith) hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hexp : a+q*b=8*q := by dsimp [a,b]; field_simp; ring
  have hA : 0≤A := avg_nonneg _ _ hw hf
  have hB : 0≤B := avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _)
  by_cases hA0 : A=0
  · rw [avg_rpow_zero w f hw hf (8*q) (by positivity) hA0]
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAp : 0<A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBp : 0<B := by
    by_contra! H
    have hB0 : B=0 := le_antisymm H hB
    have H' := avg_rpow_zero w (fun i=>f i^q) hw (fun i=>Real.rpow_nonneg (hf i) _) (1/q) (by positivity) hB0
    have HR (i : ι) : (f i^q)^(1/q:ℝ)=f i := by
      rw [←Real.rpow_mul (hf i),show q*(1/q)=1 by field_simp]
      exact Real.rpow_one _
    simp_rw [HR] at H'
    exact hA0 H'
  let F := fun i => f i/A
  let G := fun i => f i^q/B
  have hF : ∀ i,0≤F i := fun i=>div_nonneg (hf i) hA
  have hG : ∀ i,0≤G i := fun i=>div_nonneg (Real.rpow_nonneg (hf i) _) hB
  have hFavg : avg w F=1 := by
    unfold F avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hA0
  have hGavg : avg w G=1 := by
    unfold G avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hBp.ne'
  have H (i : ι) := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hF i) (hG i) hab
  have H' := avg_mono w _ _ hw H
  rw [avg_add,avg_scale,avg_scale,hFavg,hGavg] at H'
  simp only [mul_one,hab] at H'
  have hpoint (i : ι) : f i^(8*q)=(A^a*B^b)*(F i^a*G i^b) := by
    unfold F G
    rw [Real.div_rpow (hf i) hA,Real.div_rpow (Real.rpow_nonneg (hf i) _) hB,
      ←Real.rpow_mul (hf i)]
    rw [←hexp,Real.rpow_add_of_nonneg (hf i) ha.le (mul_nonneg hq.le hb.le)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hAp a), ne_of_gt (Real.rpow_pos_of_pos hBp b)]
  rw [show avg w (fun i=>f i^(8*q))=(A^a*B^b)*avg w (fun i=>F i^a*G i^b) by
    simp_rw [hpoint]; exact avg_scale _ _ _]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) H'

end PrimeDigit

namespace PrimeDigit
variable {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]

theorem lp8_const (w : ι→ℝ) (c : ℝ) (hc : 0≤c) (hs : ∑ i,w i=1) :
    lp8 w (fun _=>c)=c := by
  unfold lp8
  rw [avg_const _ _ hs,←Real.rpow_mul hc]
  norm_num

/-- Tensorization of approximate lower moment bounds, with dimension-free
error when both component bounds are exact. -/
theorem tensorMoments (w₁ : ι→ℝ) (w₂ : κ→ℝ) (v : υ→ℝ)
    (f : ι→κ→ℝ) (g : υ→κ→ℝ) (out : υ→ℝ)
    (C₁ C₂ e₁ e₂ : ℝ)
    (hw₁ : ∀ i,0≤w₁ i) (hw₂ : ∀ i,0≤w₂ i) (hv : ∀ j,0≤v j)
    (hs₂ : ∑ i,w₂ i=1) (hsv : ∑ j,v j=1)
    (hf : ∀ i k,0≤f i k) (hg : ∀ j k,0≤g j k)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : ∀ k,C₁*lp8 w₁ (fun i=>f i k) ≤ avg v (fun j=>g j k)+e₁)
    (h₂ : ∀ j,C₂*lp8 w₂ (g j) ≤ out j+e₂) :
    C₁*C₂*lp8 w₂ (fun k=>lp8 w₁ (fun i=>f i k)) ≤ avg v out+C₂*e₁+e₂ := by
  have hfn (k : κ) : 0≤lp8 w₁ (fun i=>f i k) := lp8_nonneg _ _ hw₁ (fun i=>hf i k)
  have hgn (k : κ) : 0≤avg v (fun j=>g j k) := avg_nonneg _ _ hv (fun j=>hg j k)
  have H := lp8_mono w₂ _ _ hw₂ (fun k=>mul_nonneg hC₁ (hfn k)) h₁
  rw [lp8_scale _ _ _ hw₂ hfn hC₁] at H
  have H' := lp8_add w₂ (fun k=>avg v (fun j=>g j k)) (fun _=>e₁) hw₂ hgn (fun _=>he₁)
  rw [lp8_const _ _ he₁ hs₂] at H'
  have HM := lp8_mixed w₂ v g hw₂ hv hg
  have H₁ : C₁*lp8 w₂ (fun k=>lp8 w₁ (fun i=>f i k)) ≤ avg v (fun j=>lp8 w₂ (g j))+e₁ :=
    H.trans (H'.trans (add_le_add_left HM _))
  have H₂ := avg_mono v _ _ hv h₂
  rw [avg_scale,avg_add,avg_const _ _ hsv] at H₂
  nlinarith only [mul_le_mul_of_nonneg_left H₁ hC₂,H₂]

#print axioms avg_interpolate
#print axioms tensorMoments
end PrimeDigit

namespace PrimeDigit
/-- A linear lower support bound on a short interval attains its
smallest ratio against the eighth root at the right endpoint. -/
theorem linearRootBound (A b x y : ℝ) (hA : 0≤A) (hb : 0≤b) (hx : 0≤x)
    (hy : 0<y) (hxy : x≤y) (hs : 7*b*y≤A) :
    (A+b*y)*(x/y)^(1/8:ℝ) ≤ A+b*x := by
  have H := Real.geom_mean_le_arith_mean2_weighted (by norm_num : 0≤(7/8:ℝ))
    (by norm_num : 0≤(1/8:ℝ)) (by norm_num : 0≤(1:ℝ)) (div_nonneg hx hy.le)
    (by norm_num : (7/8:ℝ)+1/8=1)
  simp only [Real.one_rpow,one_mul,mul_one] at H
  have H' := mul_le_mul_of_nonneg_left H (show 0≤A+b*y by positivity)
  have H'' : (A+b*y)*(7/8+(1/8)*(x/y)) ≤ A+b*x := by
    apply (le_of_mul_le_mul_right ?_ hy)
    have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)
    field_simp
    nlinarith only [h]
  exact H'.trans H''

theorem eighthRootCompare (A B x y : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hx : 0<x) (hy : 0<y) (h : A^8*y≤B^8*x) :
    A*(y/x)^(1/8:ℝ) ≤ B := by
  apply (Real.rpow_le_rpow_iff (by positivity) hB (by norm_num : (0:ℝ)<8)).mp
  rw [Real.mul_rpow hA (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
    ←Real.rpow_mul (div_nonneg hy.le hx.le)]
  norm_num [Real.rpow_natCast] at *
  rw [←mul_div_assoc]; exact (div_le_iff₀ hx).2 h

#print axioms linearRootBound
#print axioms eighthRootCompare
end PrimeDigit

namespace PrimeDigit
theorem rootFromEndpoint (A b x y t h₀ : ℝ) (hA : 0≤A) (hb : 0≤b)
    (hx : 0≤x) (hy : 0<y) (hxy : x≤y) (hs : 7*b*y≤A)
    (ht : 0<t) (hh : 0≤h₀) (hc : h₀^8*y ≤ (A+b*y)^8*t) :
    h₀*(x/t)^(1/8:ℝ) ≤ A+b*x := by
  have H := eighthRootCompare h₀ (A+b*y) t y hh (by positivity) ht hy hc
  have H' := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hx hy.le) (1/8:ℝ))
  rw [mul_assoc,←Real.mul_rpow (div_nonneg hy.le ht.le) (div_nonneg hx hy.le)] at H'
  have he : y/t*(x/y)=x/t := by field_simp
  rw [he] at H'
  exact H'.trans (linearRootBound A b x y hA hb hx hy hxy hs)

noncomputable def binaryA (m : ℕ) : ℝ :=
  (64+16*((m+3)/4)+(4:ℕ)*((m+1)/2)+m : ℕ)/128

theorem binaryRoot (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤8)
    (hxy : x≤(m:ℝ)/8) :
    (11/16:ℝ)*(x/(1/4))^(1/8:ℝ) ≤ binaryA m+x/16 := by
  have hy : 0<(m:ℝ)/8 := by positivity
  have H := rootFromEndpoint (binaryA m) (1/16) x ((m:ℝ)/8) (1/4) (11/16)
    (by unfold binaryA; positivity) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [binaryA])
    (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [binaryA])
  convert H using 1 <;> ring

noncomputable def primeA (p m : ℕ) : ℝ :=
    1-1/(p:ℝ)+((p:ℝ)-1)*m/(p:ℝ)^3

theorem prime3Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤3)
    (hxy : x≤(m:ℝ)/3) :
    (7/9:ℝ)*(x/(1/3))^(1/8:ℝ) ≤ primeA 3 m+x/9 := by
  have hy : 0<(m:ℝ)/3 := by positivity
  have H := rootFromEndpoint (primeA 3 m) (1/9) x ((m:ℝ)/3) (1/3) (7/9)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime5Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤5)
    (hxy : x≤(m:ℝ)/5) :
    (23/25:ℝ)*(x/(3/5))^(1/8:ℝ) ≤ primeA 5 m+x/25 := by
  have hy : 0<(m:ℝ)/5 := by positivity
  have H := rootFromEndpoint (primeA 5 m) (1/25) x ((m:ℝ)/5) (3/5) (23/25)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime7Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤7)
    (hxy : x≤(m:ℝ)/7) :
    (48/49:ℝ)*(x/(6/7))^(1/8:ℝ) ≤ primeA 7 m+x/49 := by
  have hy : 0<(m:ℝ)/7 := by positivity
  have H := rootFromEndpoint (primeA 7 m) (1/49) x ((m:ℝ)/7) (6/7) (48/49)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

#print axioms binaryRoot
#print axioms prime3Root
#print axioms prime5Root
#print axioms prime7Root
end PrimeDigit

namespace PrimeDigit
variable {ι υ : Type*} [Fintype ι] [Fintype υ]

/-- The large-prime calculation needs only the total no-information
probability and preservation of the input distribution. -/
theorem tailChannelMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (hidden : Finset υ) (f : ι→ℝ) (q : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i) (hsK : ∀ j,∑ i,K j i=1)
    (hpres : ∀ i,∑ j,v j*K j i=w i)
    (hhidden : ∀ j∈hidden,∀ i,K j i=w i)
    (hprob : 1-1/11≤∑ j∈hidden,v j)
    (hf : ∀ i,0≤f i) (hq : 0<q) (hq' : q≤1/64) :
    lp8 w (fun i=>f i^q) ≤ avg v (fun j=>(avg (K j) f)^q) := by
  classical
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let C := avg w (fun i=>f i^(8*q))
  let r := 1-∑ j∈hidden,v j
  have hr : 0≤r := by
    unfold r
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ hidden) (fun j _ _=>hv j)
    rw [hsv] at H
    linarith
  have hr' : r≤1/11 := by dsimp [r]; linarith
  have HA := avg_nonneg w f hw hf
  have HB : 0≤B := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) q)
  have HC : 0≤C := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) (8*q))
  have hB' := avg_rpow_jensen w f hw hsw hf q hq.le (by linarith)
  have H := eraseMoment q A B C r hq hq' HA HB HC hB' hr hr' (avg_interpolate w f hw hsw hf q hq hq')
  have H' : lp8 w (fun i=>f i^q)=C^(1/8:ℝ) := by
    unfold lp8 C
    simp_rw [←Real.rpow_mul (hf _),mul_comm q (8:ℝ)]
  rw [H']
  apply H.trans
  have hprobEq : ∑ j∈hidden,v j=1-r := by dsimp [r]; ring
  have hprobRem : ∑ j∈univ\hidden,v j=r := by
    have H := sum_sdiff (subset_univ hidden) (f:=v)
    rw [hsv] at H
    dsimp [r]
    linarith
  have hsplit : avg v (fun j=>(avg (K j) f)^q)=
      (∑ j∈hidden,v j*(avg (K j) f)^q)+∑ j∈univ\hidden,v j*(avg (K j) f)^q := by
    unfold avg
    rw [←sum_sdiff (subset_univ hidden)]
    ring
  rw [hsplit]
  have hmain : (∑ j∈hidden,v j*(avg (K j) f)^q)=(1-r)*A^q := by
    calc
      _ = ∑ j∈hidden,v j*A^q := by
        apply sum_congr rfl
        intro j hj
        have h := funext (hhidden j hj)
        rw [h]
      _ = _ := by rw [←sum_mul,hprobEq]
  rw [hmain]
  -- For the revealed observations, an upper bound on the total input moment
  -- is the average moment over all observed fibers by preservation.
  have hp (j : υ) : avg (K j) (fun i=>f i^q)≤(avg (K j) f)^q :=
    avg_rpow_jensen _ _ (hK j) (hsK j) hf q hq.le (by linarith)
  have hpres' : ∑ j,v j*avg (K j) (fun i=>f i^q)=B := by
    unfold avg B
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hpres]
    rfl
  have hhidden' : ∑ j∈hidden,v j*avg (K j) (fun i=>f i^q)=(1-r)*B := by
    calc
      _ = ∑ j∈hidden,v j*B := by
        apply sum_congr rfl
        intro j hj
        rw [funext (hhidden j hj)]
      _ = _ := by rw [←sum_mul,hprobEq]
  have hrem' : ∑ j∈univ\hidden,v j*avg (K j) (fun i=>f i^q)=r*B := by
    have HH := sum_sdiff (subset_univ hidden) (f:=fun j=>v j*avg (K j) (fun i=>f i^q))
    rw [hpres',hhidden'] at HH
    linarith
  have HH := sum_le_sum (s:=univ\hidden) (fun j _=>mul_le_mul_of_nonneg_left (hp j) (hv j))
  rw [hrem'] at HH
  linarith

#print axioms tailChannelMoment
end PrimeDigit

namespace PrimeDigit
noncomputable def levelCount (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j∈Finset.range m, if (j:ℝ)/(m:ℝ)<z then 1 else 0

theorem levelCount_eq (m : ℕ) (hm : 0<m) (z : ℝ) :
    levelCount m z = (min m ⌈(m:ℝ)*z⌉₊ : ℕ) := by
  classical
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have H : ((range m).filter (fun j : ℕ=>(j:ℝ)/(m:ℝ)<z))=range (min m ⌈(m:ℝ)*z⌉₊) := by
    ext j
    simp only [mem_filter,mem_range,lt_min_iff,Nat.lt_ceil]
    rw [div_lt_iff₀ hmp,mul_comm z]
  unfold levelCount
  rw [←sum_filter,H]
  simp

theorem levelCount_upper (m : ℕ) (hm : 0<m) (z : ℝ) (hz : 0≤z) :
    levelCount m z ≤ (m:ℝ)*z+1 := by
  rw [levelCount_eq m hm z]
  have h1 : ((min m ⌈(m:ℝ)*z⌉₊:ℕ):ℝ)≤(⌈(m:ℝ)*z⌉₊:ℝ) := by exact_mod_cast min_le_right _ _
  exact h1.trans (Nat.ceil_lt_add_one (by positivity : 0≤(m:ℝ)*z)).le

theorem levelCount_lower (m : ℕ) (hm : 0<m) (z : ℝ) (hz : z≤1) :
    (m:ℝ)*z≤levelCount m z := by
  rw [levelCount_eq m hm z]
  have h1 : ⌈(m:ℝ)*z⌉₊≤m := Nat.ceil_le.mpr (by nlinarith)
  rw [min_eq_right h1]
  exact Nat.le_ceil _

#print axioms levelCount_upper
#print axioms levelCount_lower
end PrimeDigit

namespace PrimeDigit
variable {ι υ : Type*} [Fintype ι] [Fintype υ]

/-- A finite layer-cake conversion of robust support expansion to the
moment bound needed for tensorization. The mesh incurs an error 2/m. -/
theorem levelMoment (w : ι→ℝ) (v : υ→ℝ) (z : ι→ℝ) (o : υ→ℝ)
    (m : ℕ) (hm : 0<m) (C e d : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hz : ∀ i,0≤z i) (hz' : ∀ i,z i≤1) (ho : ∀ j,0≤o j)
    (hC : 0≤C) (he : 0≤e) (hd : 0<d)
    (G : ℕ→υ→ℝ) (hG : ∀ j y,G j y=0 ∨ G j y=1)
    (hlevel : ∀ j∈range m,∀ y,G j y=1→(j:ℝ)/(m:ℝ)≤o y/d)
    (hhigh : ∀ j∈range m, C*lp8 w (fun i=>if (j:ℝ)/(m:ℝ)<z i then 1 else 0)
      ≤ avg v (G j)+e) :
    d*C*lp8 w z≤avg v o+d*e+2*d/(m:ℝ) := by
  classical
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  let F := fun (j : ℕ) i => if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let S := fun i=>∑ j∈range m,F j i
  have hF : ∀ j i,0≤F j i := by intro j i; dsimp [F]; split <;> norm_num
  have hS : ∀ i,0≤S i := fun i=>sum_nonneg (fun j _=>hF j i)
  have hS' : ∀ i,z i≤(1/(m:ℝ))*S i := by
    intro i
    have HH := levelCount_lower m hm (z i) (hz' i)
    change (m:ℝ)*z i≤S i at HH
    field_simp
    nlinarith
  have H₁ := lp8_mono w z _ hw hz hS'
  rw [lp8_scale _ _ _ hw hS (by positivity)] at H₁
  have HH := lp8_sums w F (range m) hw hF
  have H₂ := H₁.trans (mul_le_mul_of_nonneg_left HH (by positivity : 0≤1/(m:ℝ)))
  have Hhigh := sum_le_sum (s:=range m) hhigh
  change (∑ j∈range m,C*lp8 w (F j))≤∑ j∈range m,(avg v (G j)+e) at Hhigh
  rw [←mul_sum,sum_add_distrib] at Hhigh
  simp only [sum_const,card_range,nsmul_eq_mul] at Hhigh
  have H₃ : C*lp8 w z≤(1/(m:ℝ))*(∑ j∈range m,avg v (G j))+e := by
    have H₄ := mul_le_mul_of_nonneg_left H₂ hC
    field_simp at H₄ ⊢
    nlinarith only [H₄,Hhigh]
  have hsum (y : υ) : (∑ j∈range m,G j y)≤(m:ℝ)*(o y/d)+2 := by
    have Hsum : (∑ j∈range m,G j y)≤levelCount m (o y/d+1/(m:ℝ)) := by
      unfold levelCount
      apply sum_le_sum
      intro j hj
      rcases hG j y with h|h
      · rw [h]; split <;> norm_num
      · have H := hlevel j hj y h
        have H' : (j:ℝ)/(m:ℝ)<o y/d+1/(m:ℝ) := by linarith [show 0<1/(m:ℝ) by positivity]
        rw [h, if_pos H']
    have H := Hsum.trans (levelCount_upper m hm _ (add_nonneg (div_nonneg (ho y) hd.le) (by positivity)))
    have hcancel : (m:ℝ)*(o y/d+1/(m:ℝ))=(m:ℝ)*(o y/d)+1 := by field_simp
    linarith only [H,hcancel]
  have Hsum := avg_mono v _ _ hv hsum
  have Hleft : avg v (fun y=>∑ j∈range m,G j y)=∑ j∈range m,avg v (G j) := by
    unfold avg; simp_rw [mul_sum]; rw [sum_comm]
  rw [Hleft,avg_add,avg_const _ _ hsv] at Hsum
  have Hright : avg v (fun y=>(m:ℝ)*(o y/d))=(m:ℝ)/d*avg v o := by
    have HH (y : υ) : (m:ℝ)*(o y/d)=((m:ℝ)/d)*o y := by ring
    simp_rw [HH]
    exact avg_scale _ _ _
  rw [Hright] at Hsum
  have H₄ := mul_le_mul_of_nonneg_left H₃ hd.le
  have H₅ := mul_le_mul_of_nonneg_left Hsum (show 0≤d/(m:ℝ) by positivity)
  field_simp at H₄ H₅ ⊢
  nlinarith only [mul_le_mul_of_nonneg_left H₄ hd.le,H₅]

#print axioms levelMoment
end PrimeDigit

namespace PrimeDigit
variable {ι υ : Type*} [Fintype ι] [Fintype υ]

theorem supportToMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (f : ι→ℝ) (q δ C e : ℝ) (m : ℕ) (hm : 0<m)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i)
    (hf : ∀ i,0≤f i) (hf' : ∀ i,f i≤1)
    (hq : 0<q) (hδ : 0<δ) (hC : 0≤C) (he : 0≤e)
    (hhigh : ∀ E : ι→ℝ, (∀ i,E i=0 ∨ E i=1) →
      C*(avg w E)^(1/8:ℝ) ≤ avg v (fun j=>if δ<avg (K j) E then 1 else 0)+e) :
    δ^q*C*lp8 w (fun i=>f i^q)≤avg v (fun j=>(avg (K j) f)^q)+δ^q*e+2*δ^q/(m:ℝ) := by
  classical
  let z := fun i=>f i^q
  let o := fun j=>(avg (K j) f)^q
  let d := δ^q
  let F := fun (j:ℕ) i=>if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let G := fun (j:ℕ) y=>if δ<avg (K y) (F j) then (1:ℝ) else 0
  have hz : ∀ i,0≤z i := fun i=>Real.rpow_nonneg (hf i) _
  have hz' : ∀ i,z i≤1 := fun i=>by
    unfold z
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (hf i) (hf' i) hq.le
  have ho : ∀ j,0≤o j := fun j=>Real.rpow_nonneg (avg_nonneg _ _ (hK j) hf) _
  have hd : 0<d := Real.rpow_pos_of_pos hδ _
  have hG : ∀ j y,G j y=0 ∨ G j y=1 := fun j y=>by unfold G; split <;> simp
  have hlevel (j : ℕ) (hj : j∈range m) (y : υ) (hh : G j y=1) :
      (j:ℝ)/(m:ℝ)≤o y/d := by
    have ht : 0≤(j:ℝ)/(m:ℝ) := by positivity
    let t := (j:ℝ)/(m:ℝ)
    have ht' : 0≤t^(1/q:ℝ) := Real.rpow_nonneg ht _
    have hroot : (t^(1/q:ℝ))^q=t := by
      rw [←Real.rpow_mul ht,show (1/q)*q=1 by field_simp,Real.rpow_one]
    have hyy : δ<avg (K y) (F j) := by
      dsimp [G] at hh
      split at hh
      · assumption
      · norm_num at hh
    have hlow (i : ι) : t^(1/q:ℝ)*F j i ≤ f i := by
      unfold F
      split
      · have H : t<(f i)^q := by assumption
        rw [mul_one]
        apply (Real.rpow_le_rpow_iff ht' (hf i) hq).mp
        rw [hroot]
        exact H.le
      · simp [hf i]
    have hl := avg_mono (K y) _ f (hK y) hlow
    rw [avg_scale] at hl
    have hlo : δ*t^(1/q:ℝ)≤avg (K y) f := by
      nlinarith only [hl,mul_le_mul_of_nonneg_left hyy.le ht']
    have HP := Real.rpow_le_rpow (mul_nonneg hδ.le ht') hlo hq.le
    rw [Real.mul_rpow hδ.le ht',hroot] at HP
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using HP)
  have hhi (j : ℕ) (_hj : j∈range m) :
      C*lp8 w (F j)≤avg v (G j)+e := by
    have H := hhigh (F j) (fun i=>by unfold F; split <;> simp)
    have HE : lp8 w (F j)=(avg w (F j))^(1/8:ℝ) := by
      unfold lp8 F
      simp only [ite_pow,Real.one_rpow,Real.zero_rpow (by norm_num : (8:ℝ)≠0)]
    rw [HE]
    exact H
  exact levelMoment w v z o m hm C e d hw hsw hv hsv hz hz' ho hC he hd G hG hlevel hhi

#print axioms supportToMoment
end PrimeDigit


open Finset
namespace PrimeDigit

noncomputable def uniform (L : ℕ) (_ : ZMod L) : ℝ := 1/(L:ℝ)
noncomputable def profileUniform (L : ℕ) (_ : ZMod L×ZMod L) : ℝ := 1/(L:ℝ)^2

noncomputable def cyclicAvg (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (u v : ZMod L) : ℝ :=
  (∑ t : ZMod L,f (v+t*u))/(L:ℝ)

noncomputable def orbitK (L : ℕ) [NeZero L] (p : ZMod L×ZMod L) (x : ZMod L) : ℝ :=
  cyclicAvg L (fun y=>if y=x then 1 else 0) p.1 p.2

theorem uniform_sum (L : ℕ) [NeZero L] : ∑ x,uniform L x=1 := by
  simp [uniform,ZMod.card,NeZero.ne L]

theorem profileUniform_sum (L : ℕ) [NeZero L] : ∑ x,profileUniform L x=1 := by
  simp only [profileUniform,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  have h : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem cyclicAvg_nonneg (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (hf : ∀ x,0≤f x)
    (u v : ZMod L) : 0≤cyclicAvg L f u v :=
  div_nonneg (sum_nonneg (fun t _=>hf _)) (by positivity)

theorem orbitK_nonneg (L : ℕ) [NeZero L] (p : ZMod L×ZMod L) (x : ZMod L) :
    0≤orbitK L p x := cyclicAvg_nonneg _ _ (fun y=>by split <;> norm_num) _ _

theorem orbitK_normal (L : ℕ) [NeZero L] (p : ZMod L×ZMod L) :
    ∑ x,orbitK L p x=1 := by
  classical
  unfold orbitK cyclicAvg
  rw [←sum_div,sum_comm]
  simp [ZMod.card,NeZero.ne L]

theorem avg_orbitK (L : ℕ) [NeZero L] (p : ZMod L×ZMod L) (f : ZMod L→ℝ) :
    avg (orbitK L p) f = cyclicAvg L f p.1 p.2 := by
  classical
  unfold avg orbitK cyclicAvg
  simp_rw [div_mul_eq_mul_div,←sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  simp

theorem orbitK_preserve (L : ℕ) [NeZero L] (x : ZMod L) :
    ∑ p,profileUniform L p*orbitK L p x=uniform L x := by
  classical
  have huv (u : ZMod L) : (∑ v : ZMod L, orbitK L (u,v) x)=1 := by
    unfold orbitK cyclicAvg
    simp only [Prod.fst,Prod.snd]
    rw [←sum_div,sum_comm]
    have H (t : ZMod L) : (∑ v : ZMod L, if v+t*u=x then (1:ℝ) else 0)=1 := by
      calc
        _ = ∑ v : ZMod L, if v=x then (1:ℝ) else 0 :=
          Equiv.sum_comp (Equiv.addRight (t*u)) (fun v : ZMod L=>if v=x then (1:ℝ) else 0)
        _ = 1 := by simp
    simp [H,ZMod.card,NeZero.ne L]
  rw [Fintype.sum_prod_type]
  unfold profileUniform uniform
  simp only [←mul_sum,huv,mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem orbitK_unit (L : ℕ) [NeZero L] (p : ZMod L×ZMod L) (h : IsUnit p.1)
    (x : ZMod L) : orbitK L p x=uniform L x := by
  classical
  obtain ⟨u,hu⟩ := h
  unfold orbitK cyclicAvg uniform
  congr 1
  rw [←hu]
  let e := (Units.mulRight u).trans (Equiv.addLeft p.2)
  calc
    _ = ∑ t : ZMod L, if t=x then (1:ℝ) else 0 :=
      Equiv.sum_comp e (fun t : ZMod L=>if t=x then (1:ℝ) else 0)
    _ = 1 := by simp

#print axioms orbitK_normal
#print axioms avg_orbitK
#print axioms orbitK_preserve
#print axioms orbitK_unit
end PrimeDigit

namespace PrimeDigit
def localHit (L : ℕ) [NeZero L] (B : Finset (ZMod L)) (p : ZMod L×ZMod L) : Bool :=
  decide (∃ t : ZMod L, p.2+t*p.1∈B)

def hitCount (L : ℕ) [NeZero L] (B : Finset (ZMod L)) : ℕ :=
  (Finset.univ : Finset (ZMod L×ZMod L)).filter (fun p=>localHit L B p=true) |>.card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem localBoxCounts :
    hitCount 4 {0}=11 ∧ hitCount 3 {0}=7 ∧
    hitCount 5 (univ.erase 0)=24 ∧ hitCount 7 (univ.erase 0)=48 ∧
    hitCount 13 (univ.erase 0)=168 := by decide

#print axioms localBoxCounts
end PrimeDigit

namespace PrimeDigit
/-- The orbit-average operator factors exactly over relatively prime moduli. -/
theorem cyclicAvg_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) (u v : ZMod (m*n)) :
    let E := ZMod.chineseRemainder h
    cyclicAvg (m*n) f u v =
      cyclicAvg m (fun x=>cyclicAvg n (fun y=>f (E.symm (x,y))) (E u).2 (E v).2)
        (E u).1 (E v).1 := by
  classical
  let E := ZMod.chineseRemainder h
  change cyclicAvg (m*n) f u v =
      cyclicAvg m (fun x=>cyclicAvg n (fun y=>f (E.symm (x,y))) (E u).2 (E v).2)
        (E u).1 (E v).1
  unfold cyclicAvg
  have H := Equiv.sum_comp E.toEquiv.symm (fun t : ZMod (m*n)=>f (v+t*u))
  rw [←H,Fintype.sum_prod_type,Nat.cast_mul]
  have Hpoint (a : ZMod m) (b : ZMod n) :
      v+E.symm (a,b)*u = E.symm ((E v).1+a*(E u).1,(E v).2+b*(E u).2) := by
    apply E.injective
    simp only [map_add,map_mul,RingEquiv.apply_symm_apply]
    rfl
  change (∑ a : ZMod m,∑ b : ZMod n, f (v+E.symm (a,b)*u))/((m:ℝ)*(n:ℝ)) = _
  simp_rw [Hpoint]
  rw [←sum_div,div_div]
  ring

#print axioms cyclicAvg_crt
end PrimeDigit

namespace PrimeDigit
noncomputable def unitProfiles (L : ℕ) [NeZero L] : Finset (ZMod L×ZMod L) := by
  classical
  exact univ.filter (fun p=>IsUnit p.1)

theorem unitProfiles_card (L : ℕ) [NeZero L] :
    (unitProfiles L).card = L.totient*L := by
  classical
  let e : (ZMod L)ˣ × ZMod L ≃ {p : ZMod L×ZMod L // IsUnit p.1} :=
    { toFun := fun p=>⟨(p.1,p.2),p.1.isUnit⟩
      invFun := fun p=>(p.property.unit,p.val.2)
      left_inv := by
        intro p
        apply Prod.ext
        · apply Units.ext
          exact IsUnit.unit_spec _
        · rfl
      right_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · change (↑p.property.unit : ZMod L)=p.val.1
          exact p.property.unit_spec
        · rfl }
  have H := Fintype.card_congr e
  rw [Fintype.card_prod,ZMod.card,ZMod.card_units_eq_totient] at H
  unfold unitProfiles
  rw [Fintype.card_subtype] at H
  exact H.symm

theorem primeTail (p e : ℕ) (hp : p.Prime) (hp' : 11≤p)
    [NeZero (p^(e+1))]
    (f : ZMod (p^(e+1))→ℝ) (hf : ∀ i,0≤f i)
    (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    lp8 (uniform (p^(e+1))) (fun i=>f i^q) ≤
      avg (profileUniform (p^(e+1))) (fun j=>(cyclicAvg (p^(e+1)) f j.1 j.2)^q) := by
  classical
  let L := p^(e+1)
  have hL : 0<L := by dsimp [L]; positivity
  have Hprob : 1-1/11≤∑ j∈unitProfiles L,profileUniform L j := by
    simp only [profileUniform,sum_const,nsmul_eq_mul,unitProfiles_card]
    have hp0 : 0<(p:ℝ) := by positivity
    have hpR : (11:ℝ)≤p := by exact_mod_cast hp'
    have heq : ((L.totient*L:ℕ):ℝ)*(1/(L:ℝ)^2)=1-1/(p:ℝ) := by
      dsimp [L]
      rw [Nat.totient_prime_pow_succ hp]
      push_cast
      rw [Nat.cast_sub hp.one_lt.le,pow_succ (↑p:ℝ) e]
      field_simp
      <;> ring
    rw [heq]
    have H := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) hpR
    linarith
  have H := tailChannelMoment (uniform L) (profileUniform L) (orbitK L)
    (unitProfiles L) f q (fun i=>by unfold uniform; positivity) (uniform_sum L)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum L)
    (orbitK_nonneg L) (orbitK_normal L) (orbitK_preserve L)
    (fun j hj i=>orbitK_unit L j (by simpa [unitProfiles] using hj) i) Hprob hf hq hq'
  simpa only [avg_orbitK] using H

#print axioms unitProfiles_card
#print axioms primeTail
end PrimeDigit

namespace PrimeDigit
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem avg_comm (w : ι→ℝ) (v : κ→ℝ) (f : ι→κ→ℝ) :
    avg w (fun i=>avg v (f i)) = avg v (fun j=>avg w (fun i=>f i j)) := by
  unfold avg
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem avg_uniform_eq (L : ℕ) [NeZero L] (f : ZMod L→ℝ) :
    avg (uniform L) f=(∑ x,f x)/(L:ℝ) := by
  unfold avg uniform
  simp_rw [one_div,mul_comm ((L:ℝ)⁻¹),←div_eq_mul_inv,←sum_div]

theorem avg_uniform_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) :
    avg (uniform (m*n)) f =
      avg (uniform m) (fun x=>avg (uniform n) (fun y=>f ((ZMod.chineseRemainder h).symm (x,y)))) := by
  let E := ZMod.chineseRemainder h
  simp_rw [avg_uniform_eq]
  have H := Equiv.sum_comp E.toEquiv.symm f
  rw [←H,Fintype.sum_prod_type,Nat.cast_mul,←sum_div,div_div]
  rw [mul_comm (m:ℝ) (n:ℝ)]
  rfl

theorem avg_profile_eq (L : ℕ) [NeZero L] (f : ZMod L×ZMod L→ℝ) :
    avg (profileUniform L) f =
      avg (uniform L) (fun u=>avg (uniform L) (fun v=>f (u,v))) := by
  unfold avg profileUniform uniform
  rw [Fintype.sum_prod_type]
  simp_rw [mul_sum,←mul_assoc]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem avg_profile_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)×ZMod (m*n)→ℝ) :
    let E := ZMod.chineseRemainder h
    avg (profileUniform (m*n)) f =
      avg (profileUniform m) (fun a=>avg (profileUniform n) (fun b=>
        f (E.symm (a.1,b.1), E.symm (a.2,b.2)))) := by
  dsimp only
  simp_rw [avg_profile_eq,avg_uniform_crt m n h]
  apply congrArg (avg (uniform m))
  funext a
  rw [avg_comm]

theorem lp8_uniform_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) (hf : ∀ x,0≤f x) :
    let E := ZMod.chineseRemainder h
    lp8 (uniform (m*n)) f =
      lp8 (uniform n) (fun y=>lp8 (uniform m) (fun x=> f (E.symm (x,y)))) := by
  dsimp only
  unfold lp8
  rw [avg_uniform_crt m n h,avg_comm]
  congr 1
  apply congrArg (avg (uniform n))
  funext y
  rw [←Real.rpow_mul (avg_nonneg _ _ (fun i=>by unfold uniform; positivity)
    (fun i=>Real.rpow_nonneg (hf _) _))]
  norm_num

#print axioms avg_profile_crt
#print axioms lp8_uniform_crt
end PrimeDigit

namespace PrimeDigit
theorem cyclicAvg_le_one (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (hf : ∀ x,f x≤1)
    (u v : ZMod L) : cyclicAvg L f u v≤1 := by
  unfold cyclicAvg
  have H : (∑ t : ZMod L,f (v+t*u))≤∑ _t : ZMod L,(1:ℝ) :=
    sum_le_sum (fun t _=>hf _)
  simp [ZMod.card] at H
  exact (div_le_iff₀ (by exact_mod_cast NeZero.pos L : 0<(L:ℝ))).2 (by simpa using H)

theorem cyclicAvg_crt_comm (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) (u v : ZMod (m*n)) :
    let E := ZMod.chineseRemainder h
    cyclicAvg (m*n) f u v =
      cyclicAvg n (fun y=>cyclicAvg m (fun x=>f (E.symm (x,y))) (E u).1 (E v).1)
        (E u).2 (E v).2 := by
  dsimp only
  rw [cyclicAvg_crt m n h]
  unfold cyclicAvg
  rw [←sum_div,div_div,←sum_div,div_div,sum_comm,mul_comm (m:ℝ) (n:ℝ)]

def HasMoment (L : ℕ) [NeZero L] (q C e : ℝ) : Prop :=
  ∀ f : ZMod L→ℝ, (∀ i,0≤f i) → (∀ i,f i≤1) →
    C*lp8 (uniform L) (fun i=>f i^q)≤
      avg (profileUniform L) (fun j=>(cyclicAvg L f j.1 j.2)^q)+e

theorem crtMoments (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (q C₁ C₂ e₁ e₂ : ℝ)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : HasMoment m q C₁ e₁) (h₂ : HasMoment n q C₂ e₂) :
    HasMoment (m*n) q (C₁*C₂) (C₂*e₁+e₂) := by
  classical
  intro f hf hf'
  let E := ZMod.chineseRemainder h
  let z := fun (x : ZMod m) (y : ZMod n)=> f (E.symm (x,y))^q
  let G := fun (a : ZMod m×ZMod m) (y : ZMod n)=>
    cyclicAvg m (fun x=>f (E.symm (x,y))) a.1 a.2
  let g := fun a y=>G a y^q
  let o := fun a => avg (profileUniform n) (fun b=>(cyclicAvg n (G a) b.1 b.2)^q)
  have hG (a : ZMod m×ZMod m) (y : ZMod n) : 0≤G a y :=
    cyclicAvg_nonneg _ _ (fun x=>hf _) _ _
  have hG' (a : ZMod m×ZMod m) (y : ZMod n) : G a y≤1 :=
    cyclicAvg_le_one _ _ (fun x=>hf' _) _ _
  have H₁ (y : ZMod n) :
      C₁*lp8 (uniform m) (fun x=>z x y)≤avg (profileUniform m) (fun a=>g a y)+e₁ :=
    h₁ (fun x=>f (E.symm (x,y))) (fun x=>hf _) (fun x=>hf' _)
  have H₂ (a : ZMod m×ZMod m) :
      C₂*lp8 (uniform n) (g a)≤o a+e₂ := h₂ (G a) (hG a) (hG' a)
  have H := tensorMoments (uniform m) (uniform n) (profileUniform m)
    z g o C₁ C₂ e₁ e₂
    (fun i=>by unfold uniform; positivity) (fun i=>by unfold uniform; positivity)
    (fun j=>by unfold profileUniform; positivity)
    (uniform_sum n) (profileUniform_sum m)
    (fun i k=>Real.rpow_nonneg (hf _) _) (fun j k=>Real.rpow_nonneg (hG j k) _)
    hC₁ hC₂ he₁ H₁ H₂
  have HL : lp8 (uniform (m*n)) (fun i=>f i^q)=
       lp8 (uniform n) (fun y=>lp8 (uniform m) (fun x=>z x y)) :=
    lp8_uniform_crt m n h _ (fun i=>Real.rpow_nonneg (hf i) _)
  have HR : avg (profileUniform (m*n)) (fun j=>(cyclicAvg (m*n) f j.1 j.2)^q)
      = avg (profileUniform m) o := by
    rw [avg_profile_crt m n h]
    apply congrArg (avg (profileUniform m))
    funext a
    unfold o
    apply congrArg (avg (profileUniform n))
    funext b
    rw [cyclicAvg_crt_comm m n h]
    dsimp [E,G]
    simp
  rw [HL,HR]
  linarith only [H]

#print axioms crtMoments
end PrimeDigit

namespace PrimeDigit
theorem momentOne (q : ℝ) : HasMoment 1 q 1 0 := by
  intro f hf hf'
  have he (i : ZMod 1) : i=0 := Subsingleton.elim _ _
  have he' (j : ZMod 1×ZMod 1) : j=(0,0) := Subsingleton.elim _ _
  unfold lp8 avg uniform profileUniform cyclicAvg
  simp only [he,he']
  simp only [Nat.cast_one,one_pow,div_one,one_mul,add_zero,zero_mul,sum_const,card_univ,
    ZMod.card,Fintype.card_prod,one_nsmul,Nat.one_mul]
  rw [←Real.rpow_mul (Real.rpow_nonneg (hf 0) _)]
  norm_num

theorem allTail (L : ℕ) [NeZero L] (q : ℝ) (hq : 0<q) (hq' : q≤1/64)
    (hL : ∀ p, p.Prime → p∣L → 11≤p) :
    HasMoment L q 1 0 := by
  let M : ℕ→Prop := fun n=>∀ hn : n≠0,
    (∀ p, p.Prime→p∣n→11≤p) → @HasMoment n ⟨hn⟩ q 1 0
  have H (n : ℕ) : M n := by
    apply Nat.recOnPosPrimePosCoprime (motive:=M) ?_ ?_ ?_ ?_ n
    · intro p e hp he hpn H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      letI : NeZero (p^(k+1)) := ⟨hpn⟩
      have hp' := H p hp (by exact dvd_pow_self p (Nat.succ_ne_zero k))
      intro f hf hf'
      simpa using primeTail p k hp hp' f hf q hq hq'
    · intro hn
      exact (hn rfl).elim
    · intro hn H
      exact momentOne q
    · intro a b ha hb hab hA hB hAB H
      letI : NeZero a := ⟨by omega⟩
      letI : NeZero b := ⟨by omega⟩
      letI : NeZero (a*b) := ⟨hAB⟩
      have HA := hA (NeZero.ne a) (fun p hp hpa=>H p hp (hpa.trans (dvd_mul_right a b)))
      have HB := hB (NeZero.ne b) (fun p hp hpb=>H p hp (hpb.trans (dvd_mul_left b a)))
      simpa using crtMoments a b hab q 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) HA HB
  exact H L (NeZero.ne L) hL

#print axioms allTail
end PrimeDigit


open Finset
namespace PrimeDigit

theorem cyclicAvg_shift (L : ℕ) [NeZero L] (f : ZMod L→ℝ)
    (u v t : ZMod L) :
    cyclicAvg L f u (v+t*u)=cyclicAvg L f u v := by
  unfold cyclicAvg
  congr 1
  calc
    _ = ∑ x : ZMod L, f (v+(t+x)*u) := by
      apply sum_congr rfl
      intro x hx
      rw [add_mul,add_assoc]
    _ = _ := Equiv.sum_comp (Equiv.addLeft t) (fun x : ZMod L=>f (v+x*u))

theorem cyclicAvg_unit_mul (L : ℕ) [NeZero L] (f : ZMod L→ℝ)
    (u v : ZMod L) (w : (ZMod L)ˣ) :
    cyclicAvg L f (u*w) v=cyclicAvg L f u v := by
  unfold cyclicAvg
  congr 1
  calc
    _ = ∑ x : ZMod L, f (v+(x*w)*u) := by
      apply sum_congr rfl
      intro x hx
      congr 1
      ring
    _ = _ := Equiv.sum_comp (Units.mulRight w) (fun x : ZMod L=>f (v+x*u))

theorem cyclicAvg_valuation (p e j : ℕ) (hp : p.Prime) (he : 0<e)
    [NeZero (p^e)] (f : ZMod (p^e)→ℝ) (u v : ZMod (p^e))
    (hd : p^j∣u.val) (hn : ¬p^(j+1)∣u.val) :
    cyclicAvg (p^e) f u v=cyclicAvg (p^e) f (↑(p^j):ZMod (p^e)) v := by
  obtain ⟨a,ha⟩ := hd
  have hna : ¬p∣a := by
    intro H
    obtain ⟨b,hb⟩ := H
    apply hn
    use b
    rw [ha,hb,pow_succ,mul_assoc]
  have hu : IsUnit (a:ZMod (p^e)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 hna
  obtain ⟨w,hw⟩ := hu
  have hu' : u=(↑(p^j):ZMod (p^e))*w := by
    rw [hw,←Nat.cast_mul,←ha,ZMod.natCast_zmod_val]
  rw [hu']
  exact cyclicAvg_unit_mul _ _ _ _ _

theorem cyclicAvg_mean (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (u : ZMod L) :
    avg (uniform L) (cyclicAvg L f u)=avg (uniform L) f := by
  rw [avg_uniform_eq,avg_uniform_eq]
  unfold cyclicAvg
  rw [←sum_div,sum_comm]
  have H (t : ZMod L) : (∑ v : ZMod L, f (v+t*u))=∑ v : ZMod L, f v :=
    Equiv.sum_comp (Equiv.addRight (t*u)) f
  simp_rw [H]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem finEquiv_cast (L : ℕ) [NeZero L] (i : Fin L) :
    ZMod.finEquiv L i=(i.val:ZMod L) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L =>
    apply ZMod.val_injective (L+1)
    rw [ZMod.val_cast_of_lt i.isLt]
    rfl

noncomputable def digitEquiv (m d : ℕ) [NeZero (m*d)] :
    Fin m × Fin d ≃ ZMod (m*d) :=
    finProdFinEquiv.trans (ZMod.finEquiv (m*d)).toEquiv

theorem digitEquiv_cast (m d : ℕ) [NeZero (m*d)] (z : Fin m × Fin d) :
    digitEquiv m d z = (z.2.val:ZMod (m*d))+(d:ZMod (m*d))*z.1.val := by
  change ZMod.finEquiv (m*d) (finProdFinEquiv z)=_
  rw [finEquiv_cast]
  change ((z.2.val+d*z.1.val:ℕ):ZMod (m*d))=_
  push_cast
  rfl

theorem digitEquiv_val (m d : ℕ) [NeZero (m*d)] (z : Fin m × Fin d) :
    (digitEquiv m d z).val=z.2.val+d*z.1.val := by
  rw [digitEquiv_cast,←Nat.cast_mul,←Nat.cast_add]
  exact ZMod.val_cast_of_lt (finProdFinEquiv z).isLt

theorem multiples_count (m d : ℕ) [NeZero (m*d)] :
    (univ.filter (fun u : ZMod (m*d)=>d∣u.val)).card=m := by
  classical
  have hd : 0<d := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right (NeZero.ne (m*d)))
  let e := digitEquiv m d
  have H (z : Fin m × Fin d) : d∣(e z).val ↔ z.2.val=0 := by
    rw [digitEquiv_val]
    constructor
    · intro h
      have h' : d∣z.2.val := (Nat.dvd_add_iff_left (dvd_mul_right d z.1.val)).2 h
      exact Nat.eq_zero_of_dvd_of_lt h' z.2.isLt
    · intro h
      simp [h]
  have E := Equiv.sum_comp e (fun u : ZMod (m*d)=>if d∣u.val then (1:ℕ) else 0)
  simp only [H,Fintype.sum_prod_type] at E
  have hsum : (∑ j : Fin d, if j.val=0 then (1:ℕ) else 0)=1 := by
    letI : NeZero d := ⟨hd.ne'⟩
    rw [sum_eq_single (0:Fin d)]
    · simp
    · intro j hj hj0
      have H : j.val≠0 := fun h=>hj0 (Fin.ext (by simpa using h))
      simp [H]
    · simp
  simp_rw [hsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at E
  simpa using E.symm

/-- At step d the high-average start fraction has denominator d. -/
theorem high_fraction_digits (m d : ℕ) [NeZero (m*d)]
    (f : ZMod (m*d)→ℝ) (δ : ℝ) :
    let r := (univ.filter (fun a : Fin d=>δ<cyclicAvg (m*d) f d a.val)).card
    avg (uniform (m*d)) (fun v=>if δ<cyclicAvg (m*d) f d v then 1 else 0)=
      (r:ℝ)/d := by
  classical
  dsimp only
  rw [avg_uniform_eq]
  have E := Equiv.sum_comp (digitEquiv m d) (fun v : ZMod (m*d)=>if δ<cyclicAvg (m*d) f d v then (1:ℝ) else 0)
  rw [←E,Fintype.sum_prod_type]
  simp only [digitEquiv_cast,mul_comm (d:ZMod (m*d)),cyclicAvg_shift]
  have H : (∑ j : Fin d, if δ<cyclicAvg (m*d) f d j.val then (1:ℝ) else 0) =
      ((univ.filter (fun j : Fin d=>δ<cyclicAvg (m*d) f d j.val)).card:ℝ) := by
    simp [sum_filter]
  rw [H]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have hm : (m:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_mul_ne_zero_left (NeZero.ne (m*d)))
  have hd : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_mul_ne_zero_right (NeZero.ne (m*d)))
  field_simp

theorem high_fraction_lower (L : ℕ) [NeZero L] (f : ZMod L→ℝ)
    (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1) (δ : ℝ) (hδ : 0≤δ) (u : ZMod L) :
    avg (uniform L) f-δ≤avg (uniform L) (fun v=>if δ<cyclicAvg L f u v then 1 else 0) := by
  classical
  have H := avg_mono (uniform L) (cyclicAvg L f u)
    (fun v=>δ+(if δ<cyclicAvg L f u v then 1 else 0)) (fun i=>by unfold uniform; positivity)
    (fun v=>by split <;> linarith [cyclicAvg_le_one L f hf' u v])
  rw [cyclicAvg_mean,avg_add,avg_const _ _ (uniform_sum L)] at H
  linarith

#print axioms cyclicAvg_valuation
#print axioms cyclicAvg_mean
#print axioms multiples_count
#print axioms high_fraction_digits
#print axioms high_fraction_lower
end PrimeDigit

namespace PrimeDigit
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sharpBoxCounts :
    hitCount 4 {0}=11 ∧ hitCount 3 {0}=7 ∧
    hitCount 5 {0,1,2}=23 ∧ hitCount 7 (univ.erase 0)=48 := by decide
theorem sharpBoxArithmetic :
    (1/4:ℚ)*(1/3)*(3/5)*(6/7)=3/70 ∧
    1-(11/16:ℚ)*(7/9)*(23/25)*(48/49)=272/525 ∧
    1-(3/70:ℚ)=67/70 := by norm_num
#print axioms sharpBoxCounts
#print axioms sharpBoxArithmetic
end PrimeDigit

open Finset
namespace PrimeDigit

noncomputable def highFraction (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (δ : ℝ) (u : ZMod L) : ℝ :=
  avg (uniform L) (fun v=>if δ<cyclicAvg L f u v then 1 else 0)

theorem highFraction_nonneg (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (δ : ℝ) (u : ZMod L) :
    0≤highFraction L f δ u :=
  avg_nonneg _ _ (fun i=>by unfold uniform; positivity) (fun i=>by split <;> norm_num)

theorem highFraction_ceil (L d : ℕ) [NeZero L] (hd : d∣L)
    (f : ZMod L→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy : y≤avg (uniform L) f-δ) :
    (⌈(d:ℝ)*y⌉₊:ℝ)/d ≤ highFraction L f δ d := by
  obtain ⟨m,hL⟩ := hd
  have hL' : L=m*d := by simpa [Nat.mul_comm] using hL
  clear hL
  subst L
  have hdR : 0<(d:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right (NeZero.ne (m*d)))
  let r := (univ.filter (fun a : Fin d=>δ<cyclicAvg (m*d) f d a.val)).card
  have H : highFraction (m*d) f δ d=(r:ℝ)/d :=
    high_fraction_digits m d f δ
  have H' := high_fraction_lower (m*d) f hf hf' δ hδ d
  change _≤highFraction (m*d) f δ d at H'
  rw [H] at H' ⊢
  apply div_le_div_of_nonneg_right _ hdR.le
  exact_mod_cast (Nat.ceil_le.2 (by
    have h := (le_div_iff₀ hdR).1 (hy.trans H')
    simpa [mul_comm] using h))

theorem multiples_count_dvd (L d : ℕ) [NeZero L] (hd : d∣L) :
    (univ.filter (fun u : ZMod L=>d∣u.val)).card=L/d := by
  obtain ⟨m,hL⟩ := hd
  have hL' : L=m*d := by simpa [Nat.mul_comm] using hL
  clear hL
  subst L
  rw [multiples_count]
  have hd₀ : 0<d := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right (NeZero.ne (m*d)))
  simp [Nat.mul_div_cancel _ hd₀]

noncomputable def valuationSet (p e j : ℕ) [NeZero (p^e)] : Finset (ZMod (p^e)) :=
  univ.filter (fun u=>p^j∣u.val ∧ ¬p^(j+1)∣u.val)

theorem valuationSet_card (p e j : ℕ) [NeZero (p^e)] (hj : j<e) :
    (valuationSet p e j).card=p^e/p^j-p^e/p^(j+1) := by
  classical
  have H₁ : p^j∣p^e := pow_dvd_pow _ hj.le
  have H₂ : p^(j+1)∣p^e := pow_dvd_pow _ (by omega)
  have H₃ : p^j∣p^(j+1) := pow_dvd_pow _ (by omega)
  let A := (univ : Finset (ZMod (p^e))).filter (fun u=>p^j∣u.val)
  let B := (univ : Finset (ZMod (p^e))).filter (fun u=>p^(j+1)∣u.val)
  have hBA : B⊆A := by
    intro u hu
    simp only [A,B,mem_filter,mem_univ,true_and] at hu ⊢
    exact H₃.trans hu
  have H : valuationSet p e j=A\B := by
    ext u
    simp [valuationSet,A,B]
  rw [H,card_sdiff_of_subset hBA]
  rw [show A.card=p^e/p^j from multiples_count_dvd _ _ H₁,
      show B.card=p^e/p^(j+1) from multiples_count_dvd _ _ H₂]

theorem valuationSet_weight (p e j : ℕ) [NeZero (p^e)] (hp : p.Prime) (hj : j<e) :
    (∑ u∈valuationSet p e j,uniform (p^e) u)=(1-1/(p:ℝ))/(p:ℝ)^j := by
  rw [show (∑ u∈valuationSet p e j,uniform (p^e) u)=
    ((valuationSet p e j).card:ℝ)/(p:ℝ)^e by simp [uniform,div_eq_mul_inv]]
  rw [valuationSet_card p e j hj]
  have hp0 : 0<p := hp.pos
  have H₁ : p^e / p^j = p^(e-j) := by
    conv_lhs => rw [←Nat.sub_add_cancel hj.le,pow_add]
    exact Nat.mul_div_cancel _ (by positivity)
  have H₂ : p^e / p^(j+1) = p^(e-(j+1)) := by
    conv_lhs => rw [←Nat.sub_add_cancel (show j+1≤e by omega),pow_add]
    exact Nat.mul_div_cancel _ (by positivity)
  rw [H₁,H₂,Nat.cast_sub (by
    apply Nat.pow_le_pow_right hp.one_lt.le
    omega)]
  push_cast
  have h₁ : (p:ℝ)^e=(p:ℝ)^(e-j)*(p:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel hj.le]
  have h₂ : (p:ℝ)^(e-j)=(p:ℝ)^(e-(j+1))*(p:ℝ) := by
    rw [←pow_succ]; congr 1; omega
  rw [h₁,h₂]
  have hpR : (p:ℝ)≠0 := by positivity
  field_simp
  <;> ring

theorem highFraction_valuation (p e j : ℕ) [NeZero (p^e)] (hp : p.Prime) (hj : j<e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy : y≤avg (uniform (p^e)) f-δ)
    (u : ZMod (p^e)) (hu : u∈valuationSet p e j) :
    (⌈(p:ℝ)^j*y⌉₊:ℝ)/(p:ℝ)^j ≤ highFraction (p^e) f δ u := by
  simp only [valuationSet,mem_filter,mem_univ,true_and] at hu
  have H := highFraction_ceil (p^e) (p^j) (pow_dvd_pow _ hj.le) f hf hf' δ y hδ hy
  rw [Nat.cast_pow] at H
  convert H using 1
  unfold highFraction
  apply congrArg (avg (uniform (p^e)))
  funext v
  rw [cyclicAvg_valuation p e j hp (by omega) f u v hu.1 hu.2]

#print axioms highFraction_ceil
#print axioms valuationSet_card
#print axioms valuationSet_weight
#print axioms highFraction_valuation
end PrimeDigit

open Finset
namespace PrimeDigit

theorem valuationSet_unique (p e i j : ℕ) [NeZero (p^e)] (u : ZMod (p^e))
    (hi : u∈valuationSet p e i) (hj : u∈valuationSet p e j) : i=j := by
  simp only [valuationSet,mem_filter,mem_univ,true_and] at hi hj
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2 ((pow_dvd_pow p (show i + 1 ≤ j by omega)).trans hj.1)).elim
  · exact h
  · exact (hj.2 ((pow_dvd_pow p (show j + 1 ≤ i by omega)).trans hi.1)).elim

noncomputable def highMean (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (δ : ℝ) : ℝ :=
  avg (profileUniform L) (fun z=>if δ<cyclicAvg L f z.1 z.2 then 1 else 0)

theorem highMean_nonneg (L : ℕ) [NeZero L] (f : ZMod L→ℝ) (δ : ℝ) :
    0≤highMean L f δ :=
  avg_nonneg _ _ (fun i=>by unfold profileUniform; positivity) (fun i=>by split <;> norm_num)

theorem highMean_levels (p e k : ℕ) [NeZero (p^e)] (hp : p.Prime) (hk : k≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy : y≤avg (uniform (p^e)) f-δ) :
    y+(∑ j∈range k, ((1-1/(p:ℝ))/(p:ℝ)^j)*((⌈(p:ℝ)^j*y⌉₊:ℝ)/(p:ℝ)^j-y))
      ≤ highMean (p^e) f δ := by
  classical
  let L := p^e
  let c := fun j : ℕ=>(⌈(p:ℝ)^j*y⌉₊:ℝ)/(p:ℝ)^j-y
  have H (u : ZMod L) : y+(∑ j∈range k, if u∈valuationSet p e j then c j else 0)
      ≤ highFraction L f δ u := by
    by_cases h : ∃ j∈range k, u∈valuationSet p e j
    · obtain ⟨j,hj,hju⟩ := h
      rw [sum_eq_single j]
      · rw [if_pos hju]
        have H' := highFraction_valuation p e j hp (by simp at hj; omega) f hf hf' δ y hδ hy u hju
        dsimp [c]; linarith only [H']
      · intro i hi hij
        rw [if_neg (fun hiu=>hij (valuationSet_unique p e i j u hiu hju))]
      · simp [hj]
    · have Hzero : (∑ j∈range k, if u∈valuationSet p e j then c j else 0)=0 := by
        apply sum_eq_zero
        intro j hj
        exact if_neg (fun hu=>h ⟨j,hj,hu⟩)
      rw [Hzero,add_zero]
      exact hy.trans (high_fraction_lower L f hf hf' δ hδ u)
  have I := avg_mono (uniform L) _ _ (fun i=>by unfold uniform; positivity) H
  rw [avg_add,avg_const _ _ (uniform_sum L)] at I
  have HM : highMean L f δ=avg (uniform L) (highFraction L f δ) := by
    unfold highMean highFraction
    rw [avg_profile_eq]
  have HS : avg (uniform L) (fun u=>∑ j∈range k, if u∈valuationSet p e j then c j else 0)=
      ∑ j∈range k, ((1-1/(p:ℝ))/(p:ℝ)^j)*c j := by
    unfold avg
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have H' : (∑ i : ZMod L, uniform L i*(if i∈valuationSet p e j then c j else 0)) =
        (∑ i∈valuationSet p e j,uniform L i)*c j := by
      rw [sum_mul]
      have E : (univ.filter (fun i : ZMod L=>i∈valuationSet p e j))=valuationSet p e j := by ext i; simp
      rw [←E,sum_filter]
      apply sum_congr rfl
      intro i hi
      split <;> simp_all
    rw [H',valuationSet_weight p e j hp (by simp at hj; omega)]
  rw [HS,←HM] at I
  exact I

theorem ceil_scaled (a b : ℕ) (y : ℝ) :
    ⌈((a*b:ℕ):ℝ)*y⌉₊≤a*⌈(b:ℝ)*y⌉₊ := by
  apply Nat.ceil_le.2
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil ((b:ℝ)*y)) (show 0≤(a:ℝ) by positivity)]

theorem binaryHigh (e : ℕ) [NeZero (2^e)] (he : 4≤e)
    (f : ZMod (2^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (2^e)) f-δ) :
    (11/16:ℝ)*(y/(1/4))^(1/8:ℝ)≤highMean (2^e) f δ := by
  let m := ⌈8*y⌉₊
  have hm : 1≤m := Nat.one_le_ceil_iff.2 (by positivity)
  have hm' : m≤8 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
  have hmy : y≤(m:ℝ)/8 := by
    have H := Nat.le_ceil (8*y)
    dsimp [m]; linarith
  have h₁ : ⌈y⌉₊=1 := by
    have H : 1≤⌈y⌉₊ := Nat.one_le_ceil_iff.2 hy₀
    have H' : ⌈y⌉₊≤1 := Nat.ceil_le.2 (by simpa using hy₁)
    omega
  have h₂ : (m+3)/4≤⌈2*y⌉₊ := by
    have H := ceil_scaled 4 2 y
    change m≤4*⌈2*y⌉₊ at H
    omega
  have h₃ : (m+1)/2≤⌈4*y⌉₊ := by
    have H := ceil_scaled 2 4 y
    change m≤2*⌈4*y⌉₊ at H
    omega
  have H := highMean_levels 2 e 4 (by decide) he f hf hf' δ y hδ hy
  norm_num [sum_range_succ,h₁] at H
  have R := binaryRoot y m hy₀.le hm hm' hmy
  unfold binaryA at R
  push_cast at R
  have h₂' : (((m+3)/4:ℕ):ℝ)≤(⌈2*y⌉₊:ℝ) := by exact_mod_cast h₂
  have h₃' : (((m+1)/2:ℕ):ℝ)≤(⌈4*y⌉₊:ℝ) := by exact_mod_cast h₃
  dsimp [m] at R h₂' h₃'
  linarith only [R,H,h₂',h₃']

theorem oddHigh (p e : ℕ) [NeZero (p^e)] (hp : p.Prime) (he : 2≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (p^e)) f-δ) :
    primeA p ⌈(p:ℝ)*y⌉₊+y/(p:ℝ)^2≤highMean (p^e) f δ := by
  have h₁ : ⌈y⌉₊=1 := by
    have H : 1≤⌈y⌉₊ := Nat.one_le_ceil_iff.2 hy₀
    have H' : ⌈y⌉₊≤1 := Nat.ceil_le.2 (by simpa using hy₁)
    omega
  have H := highMean_levels p e 2 hp he f hf hf' δ y hδ hy
  norm_num [sum_range_succ,h₁] at H
  unfold primeA
  convert H using 1
  have hpR : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp
  <;> ring

#print axioms highMean_levels
#print axioms binaryHigh
#print axioms oddHigh
end PrimeDigit

open Finset
namespace PrimeDigit

noncomputable def smallMass (p : ℕ) : ℝ :=
  if p=2 then 1/4 else if p=3 then 1/3 else if p=5 then 3/5 else 6/7
noncomputable def smallHit (p : ℕ) : ℝ :=
  if p=2 then 11/16 else if p=3 then 7/9 else if p=5 then 23/25 else 48/49
noncomputable def smallC (p : ℕ) : ℝ := smallHit p*(1/smallMass p)^(1/8:ℝ)

theorem smallMass_pos (p : ℕ) : 0<smallMass p := by
  unfold smallMass; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num
theorem smallC_nonneg (p : ℕ) : 0≤smallC p := by
  unfold smallC
  apply mul_nonneg
  · unfold smallHit; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num
  · exact Real.rpow_nonneg (by positivity [smallMass_pos p]) _

theorem smallHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (p^e)) f-δ) :
    smallC p*y^(1/8:ℝ)≤highMean (p^e) f δ := by
  unfold smallC
  rw [mul_assoc,←Real.mul_rpow (by positivity [smallMass_pos p]) hy₀.le]
  rw [one_div_mul_eq_div]
  rcases hp with rfl|rfl|rfl|rfl
  · simpa [smallMass,smallHit] using binaryHigh e he f hf hf' δ y hδ hy₀ hy₁ hy
  · have H := oddHigh 3 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈3*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈3*y⌉₊≤3 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈3*y⌉₊:ℝ)/3 := by linarith only [Nat.le_ceil (3*y)]
    exact (by simpa [smallMass,smallHit] using (prime3Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 5 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈5*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈5*y⌉₊≤5 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈5*y⌉₊:ℝ)/5 := by linarith only [Nat.le_ceil (5*y)]
    exact (by simpa [smallMass,smallHit] using (prime5Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 7 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈7*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈7*y⌉₊≤7 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈7*y⌉₊:ℝ)/7 := by linarith only [Nat.le_ceil (7*y)]
    exact (by simpa [smallMass,smallHit] using (prime7Root y _ hy₀.le hm hm' hy').trans H)

theorem robustHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ : ℝ) (hδ : 0≤δ) :
    smallC p*(avg (uniform (p^e)) f)^(1/8:ℝ)≤
      highMean (p^e) f δ+smallC p*δ^(1/8:ℝ) := by
  let x := avg (uniform (p^e)) f
  have hx : 0≤x := avg_nonneg _ _ (fun i=>by unfold uniform; positivity) hf
  have hx' : x≤1 := by
    have H := avg_mono (uniform (p^e)) f (fun _=>1) (fun i=>by unfold uniform; positivity) hf'
    rw [avg_const _ _ (uniform_sum (p^e))] at H
    exact H
  change smallC p*x^(1/8:ℝ)≤_
  by_cases h : x≤δ
  · have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by norm_num : 0≤(1/8:ℝ))) (smallC_nonneg p)
    linarith only [H,highMean_nonneg (p^e) f δ]
  · have hxy : 0<x-δ := by linarith
    have H := smallHigh p e hp he f hf hf' δ (x-δ) hδ hxy (by linarith) (by rfl)
    have R := Real.rpow_add_le_add_rpow hxy.le hδ (by norm_num : 0≤(1/8:ℝ)) (by norm_num : (1/8:ℝ)≤1)
    rw [sub_add_cancel] at R
    have HR := mul_le_mul_of_nonneg_left R (smallC_nonneg p)
    linarith only [HR,H]

noncomputable def momentC (p : ℕ) (δ q : ℝ) : ℝ := δ^q*smallC p
noncomputable def momentE (p : ℕ) (δ q : ℝ) (m : ℕ) : ℝ :=
  δ^q*(smallC p*δ^(1/8:ℝ))+2*δ^q/(m:ℝ)

theorem smallMoment (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m) :
    HasMoment (p^e) q (momentC p δ q) (momentE p δ q m) := by
  intro f hf hf'
  have H := supportToMoment (uniform (p^e)) (profileUniform (p^e)) (orbitK (p^e))
    f q δ (smallC p) (smallC p*δ^(1/8:ℝ)) m hm
    (fun i=>by unfold uniform; positivity) (uniform_sum _)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum _)
    (orbitK_nonneg _) hf hf' hq hδ (smallC_nonneg p)
    (mul_nonneg (smallC_nonneg p) (Real.rpow_nonneg hδ.le _))
    (fun E hE=>by
      have H' := robustHigh p e hp he E
        (fun i=>by rcases hE i with h|h <;> simp [h])
        (fun i=>by rcases hE i with h|h <;> simp [h])
        δ hδ.le
      simpa [highMean,avg_orbitK] using H')
  simp only [avg_orbitK] at H
  unfold momentC momentE
  linarith only [H]

#print axioms robustHigh
#print axioms smallMoment
end PrimeDigit

open Finset
namespace PrimeDigit

theorem momentC_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) : 0≤momentC p δ q :=
  mul_nonneg (Real.rpow_nonneg hδ _) (smallC_nonneg p)
theorem momentE_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) (m : ℕ) : 0≤momentE p δ q m := by
  unfold momentE
  positivity [smallC_nonneg p,Real.rpow_nonneg hδ q,Real.rpow_nonneg hδ (1/8:ℝ)]

theorem attachSmall (n p : ℕ) [NeZero n] (hp : p.Prime)
    (hp' : p=2∨p=3∨p=5∨p=7) (he : 4≤n.factorization p)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m)
    (C E : ℝ) (hC : 0≤C)
    (H : @HasMoment (ordCompl[p] n) ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩ q C E) :
    HasMoment n q (momentC p δ q*C) (C*momentE p δ q m+E) := by
  let e := n.factorization p
  let M := ordCompl[p] n
  have hp0 : 0<p := hp.pos
  letI : NeZero (p^e) := ⟨by positivity⟩
  letI : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  letI : NeZero (p^e*M) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hc : (p^e).Coprime M := (Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left _
  have H₁ := smallMoment p e hp' he δ q hδ hq m hm
  have H₂ := crtMoments (p^e) M hc q (momentC p δ q) C (momentE p δ q m) E
    (momentC_nonneg p δ q hδ.le) hC (momentE_nonneg p δ q hδ.le m) H₁ H
  have heq : p^e*M=n := Nat.ordProj_mul_ordCompl_eq_self n p
  simpa only [heq] using H₂

noncomputable def combinedC (δ q : ℝ) : ℝ :=
  momentC 2 δ q*(momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))
noncomputable def combinedE (δ q : ℝ) (m : ℕ) : ℝ :=
  (momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))*momentE 2 δ q m+
  ((momentC 5 δ q*momentC 7 δ q)*momentE 3 δ q m+
  (momentC 7 δ q*momentE 5 δ q m+momentE 7 δ q m))

theorem combinedMoment (n : ℕ) [NeZero n]
    (h2 : 4≤n.factorization 2) (h3 : 4≤n.factorization 3)
    (h5 : 4≤n.factorization 5) (h7 : 4≤n.factorization 7)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (hq' : q≤1/64) (m : ℕ) (hm : 0<m) :
    HasMoment n q (combinedC δ q) (combinedE δ q m) := by
  let n₂ := ordCompl[2] n
  letI : NeZero n₂ := ⟨(Nat.ordCompl_pos 2 (NeZero.ne n)).ne'⟩
  let n₃ := ordCompl[3] n₂
  letI : NeZero n₃ := ⟨(Nat.ordCompl_pos 3 (NeZero.ne n₂)).ne'⟩
  let n₅ := ordCompl[5] n₃
  letI : NeZero n₅ := ⟨(Nat.ordCompl_pos 5 (NeZero.ne n₃)).ne'⟩
  let n₇ := ordCompl[7] n₅
  letI : NeZero n₇ := ⟨(Nat.ordCompl_pos 7 (NeZero.ne n₅)).ne'⟩
  have hF2 : n₂.factorization = n.factorization.erase 2 := Nat.factorization_ordCompl n 2
  have hF3 : n₃.factorization = n₂.factorization.erase 3 := Nat.factorization_ordCompl n₂ 3
  have hF5 : n₅.factorization = n₃.factorization.erase 5 := Nat.factorization_ordCompl n₃ 5
  have hF7 : n₇.factorization = n₅.factorization.erase 7 := Nat.factorization_ordCompl n₅ 7
  have Htail : ∀ p, p.Prime→p∣n₇→11≤p := by
    intro p hp hd
    by_contra h
    have hp' : 2≤p := hp.two_le
    have hp'' : p=2∨p=3∨p=5∨p=7 := by
      interval_cases p <;> first | decide | (exfalso; exact (by decide : ¬Nat.Prime _) hp)
    have H := (Nat.Prime.dvd_iff_one_le_factorization hp (NeZero.ne n₇)).mp hd
    rcases hp'' with rfl|rfl|rfl|rfl <;> simp [hF7,hF5,hF3,hF2,Finsupp.erase_apply] at H
  have H := allTail n₇ q hq hq' Htail
  have Cpos (p : ℕ) : 0≤momentC p δ q := momentC_nonneg p δ q hδ.le
  have H7 := attachSmall n₅ 7 (by decide) (by decide)
    (by simpa [hF5,hF3,hF2,Finsupp.erase_apply] using h7)
    δ q hδ hq m hm 1 0 (by norm_num) H
  simp only [mul_one,one_mul,add_zero] at H7
  have H5 := attachSmall n₃ 5 (by decide) (by decide)
    (by simpa [hF3,hF2,Finsupp.erase_apply] using h5)
    δ q hδ hq m hm _ _ (Cpos 7) H7
  have H3 := attachSmall n₂ 3 (by decide) (by decide)
    (by simpa [hF2,Finsupp.erase_apply] using h3)
    δ q hδ hq m hm _ _ (mul_nonneg (Cpos 5) (Cpos 7)) H5
  have H2 := attachSmall n 2 (by decide) (by decide) h2 δ q hδ hq m hm _ _
    (mul_nonneg (Cpos 3) (mul_nonneg (Cpos 5) (Cpos 7))) H3
  exact H2

#print axioms attachSmall
#print axioms combinedMoment
end PrimeDigit

open Finset Filter Topology
namespace PrimeDigit
noncomputable def idealC : ℝ := smallC 2*(smallC 3*(smallC 5*smallC 7))
noncomputable def seqδ (n : ℕ) : ℝ := Real.exp (-(n:ℝ))
noncomputable def seqq (n : ℕ) : ℝ := 1/(n:ℝ)^2

theorem seq_power_limit : Tendsto (fun n=>seqδ n ^ seqq n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ=>((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H := Real.continuous_exp.continuousAt.tendsto.comp h.neg
  simp only [neg_zero,Real.exp_zero] at H
  apply H.congr' 
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold seqδ seqq
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  change Real.exp (-(n:ℝ)⁻¹)=Real.exp (-(n:ℝ)*(1/(n:ℝ)^2))
  apply congrArg Real.exp
  field_simp [hnR]

theorem seqδ_limit : Tendsto seqδ atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem momentC_limit (p : ℕ) :
    Tendsto (fun n=>momentC p (seqδ n) (seqq n)) atTop (𝓝 (smallC p)) := by
  simpa [momentC] using seq_power_limit.mul (tendsto_const_nhds (x:=smallC p))

theorem momentE_limit (p : ℕ) :
    Tendsto (fun n=>momentE p (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n=>seqδ n^(1/8:ℝ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).atBot_mul_const (by norm_num : 0<(1/8:ℝ)))
    convert H using 1
    funext n
    rw [seqδ,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    rfl
  have h : Tendsto (fun n : ℕ=>((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H := (seq_power_limit.mul ((tendsto_const_nhds (x:=smallC p)).mul hd)).add
    ((tendsto_const_nhds (x:=(2:ℝ))).mul seq_power_limit |>.mul h)
  simpa [momentE,div_eq_mul_inv,mul_assoc] using H

theorem combinedC_limit :
    Tendsto (fun n=>combinedC (seqδ n) (seqq n)) atTop (𝓝 idealC) := by
  exact (momentC_limit 2).mul ((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7)))
theorem combinedE_limit :
    Tendsto (fun n=>combinedE (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have H := (((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7))).mul
    (momentE_limit 2)).add
    ((((momentC_limit 5).mul (momentC_limit 7)).mul (momentE_limit 3)).add
    (((momentC_limit 7).mul (momentE_limit 5)).add (momentE_limit 7)))
  simpa [combinedE] using H

theorem params (c ρ : ℝ) (h : 1-ρ < idealC*c^(1/8:ℝ)) :
    ∃ δ q : ℝ, ∃ m : ℕ, 0<δ ∧ 0<q ∧ q≤1/64 ∧ 0<m ∧
      1-ρ < combinedC δ q*c^(1/8:ℝ)-combinedE δ q m := by
  have H : Tendsto (fun n=>combinedC (seqδ n) (seqq n)*c^(1/8:ℝ)-combinedE (seqδ n) (seqq n) n)
      atTop (𝓝 (idealC*c^(1/8:ℝ))) := by
    simpa using (combinedC_limit.mul (tendsto_const_nhds (x:=c^(1/8:ℝ)))).sub combinedE_limit
  obtain ⟨n,hn,h'⟩ := ((eventually_ge_atTop (8:ℕ)).and (H.eventually (Ioi_mem_nhds h))).exists
  refine ⟨seqδ n,seqq n,n,Real.exp_pos _,?_,?_,by omega,h'⟩
  · unfold seqq; positivity
  · unfold seqq
    have hnR : (8:ℝ)≤n := by exact_mod_cast hn
    apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) (by norm_num)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-8)]

theorem idealC_eq : idealC=(253/525:ℝ)*(70/3:ℝ)^(1/8:ℝ) := by
  unfold idealC smallC smallHit smallMass
  norm_num only [if_pos,if_neg,show (2:ℕ)≠3 by decide,show (3:ℕ)≠2 by decide,
    show (5:ℕ)≠2 by decide,show (5:ℕ)≠3 by decide,show (7:ℕ)≠2 by decide,
    show (7:ℕ)≠3 by decide,show (7:ℕ)≠5 by decide]
  calc
    _ = ((11/16:ℝ)*(7/9)*(23/25)*(48/49))*
        ((1/(1/4:ℝ))^(1/8:ℝ)*((1/(1/3:ℝ))^(1/8:ℝ)*
        ((1/(3/5:ℝ))^(1/8:ℝ)*(1/(6/7:ℝ))^(1/8:ℝ)))) := by ring
    _ = _ := by
      rw [←Real.mul_rpow (by norm_num : 0≤(1/(3/5:ℝ))) (by norm_num : 0≤(1/(6/7:ℝ))),
        ←Real.mul_rpow (by norm_num : 0≤(1/(1/3:ℝ))) (by norm_num : 0≤(1/(3/5:ℝ))*(1/(6/7:ℝ))),
        ←Real.mul_rpow (by norm_num : 0≤(1/(1/4:ℝ))) (by norm_num : 0≤(1/(1/3:ℝ))*((1/(3/5:ℝ))*(1/(6/7:ℝ))))]
      norm_num

theorem idealMargin : 1-(1/2:ℝ) < idealC*(576/10000:ℝ)^(1/8:ℝ) := by
  rw [idealC_eq,mul_assoc,←Real.mul_rpow (by norm_num : 0≤(70/3:ℝ)) (by norm_num : 0≤(576/10000:ℝ))]
  have H : (525/506:ℝ)<((70/3:ℝ)*(576/10000))^(1/8:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 8 (Real.rpow_nonneg (by norm_num) _)
    have E : (((70/3:ℝ)*(576/10000))^(1/8:ℝ))^8=(70/3:ℝ)*(576/10000) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(70/3:ℝ)*(576/10000))]
      norm_num
    rw [E]
    norm_num
  linarith

#print axioms params
#print axioms idealC_eq
#print axioms idealMargin
end PrimeDigit

open Finset Filter Topology
namespace PrimeDigit

theorem clip_rpow (h q : ℝ) (k : ℕ) (hh : 0≤h) (hh' : h≤1) (hq : 0<q) (hk : 0<k) :
    h^q≤min 1 ((k:ℝ)*h)+(1/(k:ℝ))^q := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  by_cases H : 1≤(k:ℝ)*h
  · rw [min_eq_left H]
    have H' := Real.rpow_le_rpow hh hh' hq.le
    rw [Real.one_rpow] at H'
    linarith only [H',Real.rpow_nonneg (by positivity : 0≤1/(k:ℝ)) q]
  · rw [min_eq_right (le_of_not_ge H)]
    have H' : h≤1/(k:ℝ) := (le_div_iff₀ hkR).2 (by linarith only [not_le.mp H])
    have H'' := Real.rpow_le_rpow hh H' hq.le
    linarith only [H'',mul_nonneg hkR.le hh]

theorem exists_small_power (q ε : ℝ) (hq : 0<q) (hε : 0<ε) :
    ∃ k : ℕ,0<k ∧ (1/(k:ℝ))^q<ε := by
  let t := ε^(1/q:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos hε _
  obtain ⟨k,hk⟩ := exists_nat_gt (1/t)
  have hkR : 0<(k:ℝ) := (by positivity : 0<1/t) |>.trans hk
  have hk' : 0<k := by exact_mod_cast hkR
  refine ⟨k,hk',?_⟩
  have H : 1/(k:ℝ)<t := (div_lt_iff₀ hkR).2 (by
    have H' := (div_lt_iff₀ ht).1 hk
    simpa [mul_comm] using H')
  have H' := Real.rpow_lt_rpow (by positivity : 0≤1/(k:ℝ)) H hq
  unfold t at H'
  rwa [←Real.rpow_mul hε.le,show (1/q)*q=1 by field_simp,Real.rpow_one] at H'

theorem uniformClip (L : ℕ) [NeZero L] (δ q C E : ℝ) (k : ℕ)
    (hk : 0<k) (hq : 0<q) (hC : 0≤C) (H : HasMoment L q C E)
    (f : ZMod L→ℝ) (hf : ∀ x,f x=0∨f x=1) :
    C*(avg (uniform L) f)^(1/8:ℝ)-E-(1/(k:ℝ))^q≤
      avg (profileUniform L) (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) := by
  have hf0 : ∀ x,0≤f x := fun x=>by rcases hf x with h|h <;> simp [h]
  have hf1 : ∀ x,f x≤1 := fun x=>by rcases hf x with h|h <;> simp [h]
  have hp : ∀ x,f x^q=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow hq.ne']
  have hp8 : ∀ x,f x^(8:ℝ)=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow (by norm_num : (8:ℝ)≠0)]
  have H₁ := H f hf0 hf1
  simp only [hp,lp8,hp8] at H₁
  have H₂ := avg_mono (profileUniform L) (fun z=>(cyclicAvg L f z.1 z.2)^q)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)+(1/(k:ℝ))^q)
    (fun j=>by unfold profileUniform; positivity)
    (fun z=>clip_rpow _ q k (cyclicAvg_nonneg L f hf0 _ _) (cyclicAvg_le_one L f hf1 _ _) hq hk)
  rw [avg_add,avg_const _ _ (profileUniform_sum L)] at H₂
  linarith only [H₁,H₂]

theorem prefixClipBridge (R : ℕ→Prop) (a : ℕ→ℕ) (J k : ℕ) :
    letI : NeZero J.factorial := ⟨Nat.factorial_ne_zero J⟩
    let f := fun x : ZMod J.factorial=>if x∈Thinning.residueSet J.factorial R a J then (0:ℝ) else 1
    avg (uniform J.factorial) f=1-ShrinkingBands.prefixDensityValue R a J ∧
      Thinning.clippedProfileFraction R a J k=
        1-avg (profileUniform J.factorial) (fun z=>min 1 ((k:ℝ)*cyclicAvg J.factorial f z.1 z.2)) := by
  classical
  let L := J.factorial
  letI : NeZero L := ⟨Nat.factorial_ne_zero J⟩
  let A := Thinning.residueSet L R a J
  let f := fun x : ZMod L=>if x∈A then (0:ℝ) else 1
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  have H : (avg (uniform L) (fun x=>if x∈A then (1:ℝ) else 0)) =
      ((A.card:ℝ)/(L:ℝ)) := by rw [avg_uniform_eq]; simp
  have hpoint (x : ZMod L) : f x+(if x∈A then (1:ℝ) else 0)=1 := by unfold f; split <;> simp_all
  have HH : avg (uniform L) (fun x=>f x+(if x∈A then (1:ℝ) else 0))=1 := by
    simp only [hpoint,avg_const _ _ (uniform_sum L)]
  rw [avg_add,H,Thinning.residueSetDensity L R a J rfl] at HH
  have orbit (u v : ZMod L) : cyclicAvg L f u v+Thinning.orbitFraction L A u v=1 := by
    unfold cyclicAvg Thinning.orbitFraction
    rw [←add_div,←sum_add_distrib]
    simp only [hpoint]
    simp [ZMod.card,NeZero.ne L]
  have eq (z : ZMod L×ZMod L) :
      max 0 ((k:ℝ)*Thinning.orbitFraction L A z.1 z.2-((k:ℝ)-1))+
          min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)=1 := by
    have H := orbit z.1 z.2
    rw [show (k:ℝ)*Thinning.orbitFraction L A z.1 z.2-((k:ℝ)-1)=
      1-(k:ℝ)*cyclicAvg L f z.1 z.2 by linear_combination (k:ℝ)*H]
    rcases le_total 1 ((k:ℝ)*cyclicAvg L f z.1 z.2) with H|H
    · rw [min_eq_left H,max_eq_left (by linarith)]; ring
    · rw [min_eq_right H,max_eq_right (by linarith)]; ring
  have P : avg (profileUniform L) (fun z=>max 0 ((k:ℝ)*Thinning.orbitFraction L A z.1 z.2-((k:ℝ)-1)))=
      Thinning.clippedProfileFraction R a J k := by
    unfold avg profileUniform Thinning.clippedProfileFraction
    simp_rw [one_div,mul_comm ((L:ℝ)^2)⁻¹,←div_eq_mul_inv,←sum_div]
    rfl
  have Q : avg (profileUniform L) (fun z=>max 0 ((k:ℝ)*Thinning.orbitFraction L A z.1 z.2-((k:ℝ)-1))+
          min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2))=1 := by
    simp only [eq,avg_const _ _ (profileUniform_sum L)]
  rw [avg_add,P] at Q
  change avg (uniform L) f=1-ShrinkingBands.prefixDensityValue R a J ∧ _
  constructor
  · linarith only [HH]
  · linarith only [Q]

theorem prefixClipBound (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(1/8:ℝ)) :
    ∃ k : ℕ, ∃ ε>0, 0<k ∧ ∀ (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ),
      2401≤J→c≤1-ShrinkingBands.prefixDensityValue R a J→
      Thinning.clippedProfileFraction R a J k≤ρ-ε := by
  obtain ⟨δ,q,m,hδ,hq,hq',hm,H⟩ := params c ρ h
  let ε := (combinedC δ q*c^(1/8:ℝ)-combinedE δ q m-(1-ρ))/3
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨k,hk,hsmall⟩ := exists_small_power q ε hq he
  refine ⟨k,ε,he,hk,?_⟩
  intro R a J hJ hcJ
  let L := J.factorial
  letI : NeZero L := ⟨Nat.factorial_ne_zero J⟩
  have Hfac (p : ℕ) (hp : p.Prime) (hp' : p^4≤J) : 4≤L.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne L)).1 (Nat.dvd_factorial (by positivity [hp.pos]) hp')
  have Hmom := combinedMoment L (Hfac 2 (by decide) (by norm_num; omega))
    (Hfac 3 (by decide) (by norm_num; omega)) (Hfac 5 (by decide) (by norm_num; omega))
    (Hfac 7 (by decide) (by norm_num; omega)) δ q hδ hq hq' m hm
  let f := fun x : ZMod L=>if x∈Thinning.residueSet L R a J then (0:ℝ) else 1
  have hC : 0≤combinedC δ q := by
    unfold combinedC
    positivity [momentC_nonneg 2 δ q hδ.le,momentC_nonneg 3 δ q hδ.le,
        momentC_nonneg 5 δ q hδ.le,momentC_nonneg 7 δ q hδ.le]
  have Hclip := uniformClip L δ q _ _ k hk hq hC Hmom f (fun x=>by unfold f; split <;> simp)
  obtain ⟨HM,HC⟩ := prefixClipBridge R a J k
  change avg (uniform L) f=1-ShrinkingBands.prefixDensityValue R a J at HM
  rw [HM] at Hclip
  have Hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc hcJ (by norm_num : 0≤(1/8:ℝ))) hC
  change Thinning.clippedProfileFraction R a J k=1-avg (profileUniform L)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) at HC
  dsimp only [ε] at he hsmall ⊢
  linarith only [Hclip,Hmono,HC,he,hsmall]

#print axioms prefixClipBridge
#print axioms prefixClipBound
end PrimeDigit

namespace Thinning
open ShrinkingBands PrimeDigit
theorem localThinningPrimeDigit (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(1/8:ℝ))
    (hret : ∀ δ>0,∃ᶠ n in atTop,ρ-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∃ beta : ℝ, 1-c≤beta ∧
      Tendsto (prefixDensityValue (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤
        countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
          (slopeRemainder θ) Act) x) := by
  classical
  obtain ⟨beta,hβ0,hβ1,hlim,hup,hlow⟩ :=
    localThinningExactClipBound θ a b R Act hθ G K T D hsc hi hW
  obtain ⟨k,ε,he,hk,Hclip⟩ := prefixClipBound ρ c hc h
  have hβ : 1-c≤beta := by
    by_contra! hn
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    let η := ε/(4*(k:ℝ))
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨J0,hJ0⟩ := Metric.tendsto_atTop.mp hlim η hη
    let J := max J0 2401
    let bJ := prefixDensityValue R' (slopeRemainder θ) J
    have H := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at H
    change -η<bJ-beta ∧ bJ-beta<η at H
    have hle : bJ≤beta := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [eventually_ge_atTop J] with n hn
      exact prefixDensityMonotone R' (slopeRemainder θ) hn
    have Hc := Hclip R' (slopeRemainder θ) J (le_max_right _ _) (by linarith only [hle,hn])
    obtain ⟨n,hn1,hn2⟩ := ((hret (ε/4) (by positivity)).and_eventually
      (hup J k hk (ε/4) (by positivity))).exists
    change retainedMass θ a b R n/baseMass θ a b n≤
      clippedProfileFraction R' (slopeRemainder θ) J k+(k:ℝ)*(beta-bJ)+ε/4 at hn2
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk
    have HE : (k:ℝ)*η=ε/4 := by dsimp [η]; field_simp
    have HH := mul_le_mul_of_nonneg_left (show beta-bJ≤η by linarith only [H.1]) hkR.le
    rw [HE] at HH
    linarith only [hn1,hn2,Hc,HH,he]
  exact ⟨beta,hβ,hlim,hlow⟩

theorem localThinningHalfPrimeDigit (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(1/2:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,(9424/10000:ℝ)-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  obtain ⟨beta,hb,hlim,hlow⟩ := localThinningPrimeDigit θ a b R Act hθ G K T D hsc hi hW
    (1/2) (576/10000) (by norm_num) idealMargin hret
  intro δ hd
  filter_upwards [hlow δ hd] with x hx
  linarith only [hx,hb]

#print axioms localThinningPrimeDigit
#print axioms localThinningHalfPrimeDigit
end Thinning

namespace PrimeDigit
theorem ideal_exact_point : idealC*(3/70:ℝ)^(1/8:ℝ)=(253/525:ℝ) := by
  rw [idealC_eq,mul_assoc,←Real.mul_rpow (by norm_num : 0≤(70/3:ℝ)) (by norm_num : 0≤(3/70:ℝ))]
  norm_num

theorem idealC_pos : 0 < idealC := by rw [idealC_eq]; positivity
end PrimeDigit

namespace Thinning
open ShrinkingBands PrimeDigit
theorem localThinningSharpPointLower (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(272/525:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,(67/70:ℝ)-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  intro δ hd
  let c := (3/70:ℝ)+δ/2
  have hc : 0≤c := by dsimp [c]; positivity
  have H : 1-(272/525:ℝ) < idealC*c^(1/8:ℝ) := by
    have H' := Real.rpow_lt_rpow (by norm_num : 0≤(3/70:ℝ)) (show (3/70:ℝ)<c by dsimp [c]; linarith) (by norm_num : 0<(1/8:ℝ))
    have H'' := mul_lt_mul_of_pos_left H' idealC_pos
    rw [ideal_exact_point] at H''
    linarith only [H'']
  obtain ⟨beta,hb,hlim,hlow⟩ := localThinningPrimeDigit θ a b R Act hθ G K T D hsc hi hW
    (272/525) c hc H hret
  filter_upwards [hlow (δ/2) (by positivity)] with x hx
  dsimp [c] at hb
  linarith only [hx,hb]
#print axioms localThinningSharpPointLower
end Thinning


/-! ## Caps -/
open Finset Filter Topology
namespace Thinning
open ShrinkingBands PrimeDigit

theorem profileSetRetention (θ : ℝ) (a b : ℕ→ℝ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (L : ℕ) [NeZero L] (S : Finset (ZMod L×ZMod L)) :
    Tendsto (fun n=>retainedMass θ a b (fun q=>orbitProfile L θ q∈S) n/baseMass θ a b n)
      atTop (𝓝 ((S.card:ℝ)/(L:ℝ)^2)) := by
  classical
  have H (z : ZMod L×ZMod L) :
      Tendsto (fun n=>retainedMass θ a b (fun q=>orbitProfile L θ q=z) n/baseMass θ a b n)
        atTop (𝓝 (1/(L:ℝ)^2)) := by
    have H' := profileRetentionRatio θ a b hθ G K T D hsc hi hW L z.1.val z.2.val
      (NeZero.pos L) (ZMod.val_lt _) (ZMod.val_lt _)
    have eq (q : ℕ) : orbitProfile L θ q=z ↔ q%L=z.1.val ∧ slopeRemainder θ q%L=z.2.val := by
      have HH (x : ℕ) (y : ZMod L) : (x:ZMod L)=y ↔ x%L=y.val := by
        constructor
        · intro h
          rw [←h,ZMod.val_natCast]
        · intro h
          rw [←ZMod.natCast_zmod_val y,←h,ZMod.natCast_mod]
      simp [orbitProfile,Prod.ext_iff,HH]
    simpa only [eq] using H'
  have H' := tendsto_finsetSum S (fun z hz=>H z)
  have E (n : ℕ) : retainedMass θ a b (fun q=>orbitProfile L θ q∈S) n/baseMass θ a b n=
      ∑ z∈S,retainedMass θ a b (fun q=>orbitProfile L θ q=z) n/baseMass θ a b n := by
    rw [←sum_div]
    congr 1
    unfold retainedMass retainedBank
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    by_cases h : orbitProfile L θ q∈S
    · rw [if_pos h,sum_eq_single (orbitProfile L θ q)]
      · simp
      · intro z hz hne
        rw [if_neg (Ne.symm hne)]
      · simp [h]
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro z hz
      have hne : orbitProfile L θ q≠z := by intro he; apply h; rw [he]; exact hz
      rw [if_neg hne]
  rw [show (∑ _z∈S, (1/(L:ℝ)^2))=(S.card:ℝ)/(L:ℝ)^2 by simp [div_eq_mul_inv]] at H'
  exact H'.congr (fun n=>(E n).symm)

noncomputable def avoidProfiles (L : ℕ) [NeZero L] (B : Finset (ZMod L)) :
    Finset (ZMod L×ZMod L) := univ.filter (fun z=>localHit L B z=false)

theorem avoidProfiles_card (L : ℕ) [NeZero L] (B : Finset (ZMod L)) :
    (avoidProfiles L B).card=L^2-hitCount L B := by
  classical
  have H : avoidProfiles L B=(univ : Finset (ZMod L×ZMod L))\(univ.filter (fun z=>localHit L B z=true)) := by
    ext z
    simp [avoidProfiles]
  rw [H,card_sdiff_of_subset (filter_subset _ _)]
  simp [hitCount,Fintype.card_prod,ZMod.card,pow_two]

theorem protectedByProfiles (θ : ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (L : ℕ) [NeZero L] (B : Finset (ZMod L)) (n : ℕ)
    (H : deletedBy (fun q=>orbitProfile L θ q∈avoidProfiles L B ∧ R q) (slopeRemainder θ) Act n) :
    (n:ZMod L)∉B := by
  obtain ⟨q,hq,_,_,hmod⟩ := H
  obtain ⟨t,ht⟩ := hmod.symm.dvd
  intro hn
  have he : (n:ZMod L)=(slopeRemainder θ q:ZMod L)+(t:ZMod L)*(q:ZMod L) := by
    have h : (n:ℤ)=(slopeRemainder θ q:ℤ)+t*q := by linarith only [ht]
    exact_mod_cast congrArg (fun x : ℤ=>(x:ZMod L)) h
  have J : localHit L B (orbitProfile L θ q)=true := by
    unfold localHit orbitProfile
    apply decide_eq_true
    exact ⟨(t:ZMod L),he ▸ hn⟩
  have K := (mem_filter.mp hq.1).2
  rw [J] at K
  contradiction

theorem profileMaskCap (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (L : ℕ) [NeZero L] (B : Finset (ZMod L)) :
    let R := fun q=>orbitProfile L θ q∈avoidProfiles L B
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop
      (𝓝 (((avoidProfiles L B).card:ℝ)/(L:ℝ)^2)) ∧
    (∀ ε>0,∀ᶠ n in atTop,countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act) n
        ≤ 1-(B.card:ℝ)/(L:ℝ)+ε) := by
  classical
  dsimp only
  refine ⟨profileSetRetention θ a b hθ G K T D hsc hi hW L (avoidProfiles L B),?_⟩
  let P := fun n : ℕ=>(n:ZMod L)∉B
  have hcnt : countPred P L=L-B.card := by
    have H : countPred (fun n : ℕ=>(n:ZMod L)∈B) L=B.card := by
      letI : DecidablePred (fun n : ℕ=>(n:ZMod L)∈B) := fun n=>Classical.propDecidable _
      unfold countPred
      refine Finset.card_bij (fun x _=>(x:ZMod L)) ?_ ?_ ?_
      · intro x hx
        exact (mem_filter.mp hx).2
      · intro x hx y hy hxy
        have E := congrArg ZMod.val hxy
        simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using E
      · intro x hx
        exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x),by simpa using hx⟩,ZMod.natCast_zmod_val x⟩
    have H' := countPredPartition (fun n : ℕ=>(n:ZMod L)∈B) (fun _=>True) L (fun _ _=>trivial)
    have Htrue : countPred (fun _=>True) L=L := by simp [countPred]
    rw [Htrue,H] at H'
    simp only [true_and] at H'
    change countPred P L=L-B.card
    unfold P
    omega
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)/ε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn1
  have H := periodicCountError P n L (NeZero.pos L)
  have Heq : (fun n=>P (n%L))=P := by funext n; simp [P,ZMod.natCast_mod]
  rw [Heq,hcnt,Nat.cast_sub (by simpa [ZMod.card] using card_le_univ B)] at H
  have HD : countPred (deletedBy (fun q=>orbitProfile L θ q∈avoidProfiles L B ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act) n≤countPred P n := by
    unfold countPred
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1,protectedByProfiles θ _ Act L B x hx.2⟩
  have hN' : (L:ℝ)≤ε*n := by
    have H' := (div_lt_iff₀ hε).1 hN
    have H'' : (N:ℝ)≤n := by exact_mod_cast ((le_max_left N 1).trans hn)
    nlinarith only [H',mul_le_mul_of_nonneg_left H'' hε.le]
  unfold countFraction
  apply (div_le_iff₀ hnR).2
  have hL : (L:ℝ)≠0 := by exact_mod_cast NeZero.ne L
  have HR : ((L:ℝ)-(B.card:ℝ))/(L:ℝ)=1-(B.card:ℝ)/(L:ℝ) := by field_simp
  rw [HR] at H
  have HD' : (countPred (deletedBy (fun q=>orbitProfile L θ q∈avoidProfiles L B ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act) n:ℝ)≤countPred P n := by exact_mod_cast HD
  linarith only [(abs_le.mp H).2,HD',hN']

#print axioms profileSetRetention
#print axioms avoidProfiles_card
#print axioms protectedByProfiles
#print axioms profileMaskCap
end Thinning



/-! ## Boxes -/
open Finset Filter Topology
namespace PrimeDigit

noncomputable def crtBox (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) : Finset (ZMod (m*n)) :=
  (A.product B).map (ZMod.chineseRemainder h).toEquiv.symm.toEmbedding

theorem crtBox_card (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    (crtBox m n h A B).card=A.card*B.card := by simp [crtBox]

theorem mem_crtBox (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) (x : ZMod (m*n)) :
    x∈crtBox m n h A B ↔ (ZMod.chineseRemainder h x).1∈A ∧ (ZMod.chineseRemainder h x).2∈B := by
  unfold crtBox
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    have H : (ZMod.chineseRemainder h) x=y := by
      rw [←he]; exact (ZMod.chineseRemainder h).apply_symm_apply y
    simpa [H] using hy
  · intro hx
    exact ⟨(ZMod.chineseRemainder h) x,by simpa using hx,(ZMod.chineseRemainder h).symm_apply_apply x⟩

theorem localHit_crtBox (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n))
    (u v : ZMod (m*n)) :
    localHit (m*n) (crtBox m n h A B) (u,v)=true ↔
      localHit m A (((ZMod.chineseRemainder h) u).1,((ZMod.chineseRemainder h) v).1)=true ∧
      localHit n B (((ZMod.chineseRemainder h) u).2,((ZMod.chineseRemainder h) v).2)=true := by
  simp only [localHit,decide_eq_true_eq,Prod.fst,Prod.snd,mem_crtBox,map_add,map_mul]
  let E := ZMod.chineseRemainder h
  constructor
  · rintro ⟨t,ht₁,ht₂⟩
    exact ⟨⟨(E t).1,ht₁⟩,⟨(E t).2,ht₂⟩⟩
  · rintro ⟨⟨t,ht⟩,⟨s,hs⟩⟩
    exact ⟨E.symm (t,s),by simpa [E] using ht,by simpa [E] using hs⟩

theorem hitCount_avg (L : ℕ) [NeZero L] (B : Finset (ZMod L)) :
    avg (profileUniform L) (fun z=>if localHit L B z=true then 1 else 0)=
      (hitCount L B:ℝ)/(L:ℝ)^2 := by
  classical
  unfold avg profileUniform hitCount
  simp_rw [one_div,mul_comm ((L:ℝ)^2)⁻¹,←div_eq_mul_inv,←sum_div]
  congr 1
  simp

theorem hitCount_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    hitCount (m*n) (crtBox m n h A B)=hitCount m A*hitCount n B := by
  classical
  have H := avg_profile_crt m n h
    (fun z=>if localHit (m*n) (crtBox m n h A B) z=true then (1:ℝ) else 0)
  rw [hitCount_avg] at H
  have E (a : ZMod m×ZMod m) (b : ZMod n×ZMod n) :
      (if localHit (m*n) (crtBox m n h A B)
        ((ZMod.chineseRemainder h).symm (a.1,b.1),(ZMod.chineseRemainder h).symm (a.2,b.2))=true
        then (1:ℝ) else 0)=
      (if localHit m A a=true then 1 else 0)*(if localHit n B b=true then 1 else 0) := by
    rw [if_congr (localHit_crtBox m n h A B _ _) rfl rfl]
    simp only [RingEquiv.apply_symm_apply]
    rcases a with ⟨a₁,a₂⟩
    rcases b with ⟨b₁,b₂⟩
    split_ifs <;> simp_all
  simp_rw [E,avg_scale,hitCount_avg] at H
  have hm : (m:ℝ)≠0 := by exact_mod_cast NeZero.ne m
  have hn : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  simp_rw [mul_comm (ite _ _ _) (↑(hitCount n B)/(n:ℝ)^2),avg_scale,hitCount_avg] at H
  push_cast at H
  field_simp at H
  have HH : hitCount (m*n) (crtBox m n h A B)=hitCount n B*hitCount m A := by exact_mod_cast H
  exact HH.trans (Nat.mul_comm _ _)

/-- Assemble exact cardinalities and hit counts without evaluating the large cyclic space. -/
theorem crtBox_counts (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (A : Finset (ZMod m)) (B : Finset (ZMod n))
    (a b x y : ℕ) (ha : A.card=a) (hb : B.card=b)
    (hx : hitCount m A=x) (hy : hitCount n B=y) :
    (crtBox m n h A B).card=a*b ∧ hitCount (m*n) (crtBox m n h A B)=x*y :=
  ⟨(crtBox_card m n h A B).trans (by rw [ha,hb]),
    (hitCount_crt m n h A B).trans (by rw [hx,hy])⟩

noncomputable def box12 : Finset (ZMod 12) := crtBox 4 3 (by decide) {0} {0}
noncomputable def box60a : Finset (ZMod 60) := crtBox 12 5 (by decide) box12 {0,1,2}
noncomputable def box60b : Finset (ZMod 60) := crtBox 12 5 (by decide) box12 (univ.erase 0)
noncomputable def box420 : Finset (ZMod 420) := crtBox 60 7 (by decide) box60a (univ.erase 0)
noncomputable def box420b : Finset (ZMod 420) := crtBox 60 7 (by decide) box60b (univ.erase 0)
noncomputable def box5460 : Finset (ZMod 5460) := crtBox 420 13 (by decide) box420b (univ.erase 0)

theorem box12_counts : box12.card=1 ∧ hitCount 12 box12=77 := by
  obtain ⟨h4,h3,_,_,_⟩ := localBoxCounts
  exact crtBox_counts 4 3 (by decide) {0} {0} 1 1 11 7 (by simp) (by simp) h4 h3

theorem box60a_counts : box60a.card=3 ∧ hitCount 60 box60a=1771 :=
  crtBox_counts 12 5 (by decide) box12 {0,1,2} 1 3 77 23
    box12_counts.1 (by decide) box12_counts.2 sharpBoxCounts.2.2.1

theorem box60b_counts : box60b.card=4 ∧ hitCount 60 box60b=1848 :=
  crtBox_counts 12 5 (by decide) box12 (univ.erase 0) 1 4 77 24
    box12_counts.1 (by simp) box12_counts.2 localBoxCounts.2.2.1

theorem box420_counts : box420.card=18 ∧ hitCount 420 box420=85008 :=
  crtBox_counts 60 7 (by decide) box60a (univ.erase 0) 3 6 1771 48
    box60a_counts.1 (by simp) box60a_counts.2 sharpBoxCounts.2.2.2

theorem box420b_counts : box420b.card=24 ∧ hitCount 420 box420b=88704 :=
  crtBox_counts 60 7 (by decide) box60b (univ.erase 0) 4 6 1848 48
    box60b_counts.1 (by simp) box60b_counts.2 localBoxCounts.2.2.2.1

theorem box5460_counts : box5460.card=288 ∧ hitCount 5460 box5460=14902272 :=
  crtBox_counts 420 13 (by decide) box420b (univ.erase 0) 24 12 88704 168
    box420b_counts.1 (by simp) box420b_counts.2 localBoxCounts.2.2.2.2

#print axioms hitCount_crt
#print axioms box420_counts
#print axioms box5460_counts
end PrimeDigit

namespace Thinning
open ShrinkingBands PrimeDigit
theorem sharpPointConstruction (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R := fun q=>orbitProfile 420 θ q∈avoidProfiles 420 box420
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 (272/525:ℝ)) ∧
    Tendsto (countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act)) atTop (𝓝 (67/70:ℝ)) := by
  classical
  dsimp only
  obtain ⟨Hret,Hcap⟩ := profileMaskCap θ a b Act hθ G K T D hsc hi hW 420 box420
  rw [avoidProfiles_card,box420_counts.2,show (((420:ℕ)^2-85008:ℕ):ℝ)/((420:ℕ):ℝ)^2=272/525 by norm_num] at Hret
  have hr : ∀ δ>0,∃ᶠ n in atTop,(272/525:ℝ)-δ≤
      retainedMass θ a b (fun q=>orbitProfile 420 θ q∈avoidProfiles 420 box420) n/baseMass θ a b n := by
    intro δ hd
    have H := Hret.eventually (Ioi_mem_nhds (show (272/525:ℝ)-δ<272/525 by linarith))
    exact (H.mono fun n hn=>hn.le).frequently
  refine ⟨Hret,?_⟩
  have Hl := localThinningSharpPointLower θ a b _ Act hθ G K T D hsc hi hW hr
  rw [box420_counts.1] at Hcap
  apply tendsto_order.2
  constructor
  · intro l hl
    let δ := ((67/70:ℝ)-l)/2
    have hd : 0<δ := by dsimp [δ]; linarith
    filter_upwards [Hl δ hd] with n hn
    dsimp [δ] at hn
    linarith
  · intro u hu
    let δ := (u-(67/70:ℝ))/2
    have hd : 0<δ := by dsimp [δ]; linarith
    filter_upwards [Hcap δ hd] with n hn
    dsimp [δ] at hn
    linarith

theorem halfPointConstruction (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R := fun q=>orbitProfile 5460 θ q∈avoidProfiles 5460 box5460
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 (2113/4225:ℝ)) ∧
    (∀ ε>0,∀ᶠ n in atTop,countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act) n
        ≤ (431/455:ℝ)+ε) := by
  classical
  dsimp only
  obtain ⟨Hret,Hcap⟩ := profileMaskCap θ a b Act hθ G K T D hsc hi hW 5460 box5460
  rw [avoidProfiles_card,box5460_counts.2,show (((5460:ℕ)^2-14902272:ℕ):ℝ)/((5460:ℕ):ℝ)^2=2113/4225 by norm_num] at Hret
  rw [box5460_counts.1] at Hcap
  refine ⟨Hret,?_⟩
  intro ε he
  filter_upwards [Hcap ε he] with n hn
  linarith
#print axioms sharpPointConstruction
#print axioms halfPointConstruction
end Thinning



/-! ## Seventh -/
open Finset Filter Topology
namespace PrimeDigit.Seven
theorem eraseMoment (q A B C r : ℝ)
    (hq : 0<q) (hq' : q≤1/64)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hB' : B≤A^q)
    (hr : 0≤r) (hr' : r≤1/11)
    (hinter : C≤A^(6*q/(1-q))*B^((1-7*q)/(1-q))) :
    C^(1/7:ℝ) ≤ (1-r)*A^q+r*B := by
  let b : ℝ := (1-7*q)/(7*(1-q))
  have hden : 0<1-q := by linarith
  have hb0 : 0≤b := by dsimp [b]; exact div_nonneg (by linarith) (by positivity)
  have hb1 : b≤1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hbr : r≤b := by
    apply hr'.trans
    dsimp [b]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hpow := Real.rpow_le_rpow hC hinter (by norm_num : (0:ℝ)≤1/7)
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hpow
  have haexp : 6*q/(1-q)*(1/7) = q*(1-b) := by
    dsimp [b]; field_simp <;> ring
  have hbexp : (1-7*q)/(1-q)*(1/7)=b := by
    dsimp [b]; field_simp <;> ring
  rw [haexp,hbexp,Real.rpow_mul hA] at hpow
  have hmean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hb1) hb0
    (Real.rpow_nonneg hA q) hB (by ring : 1-b+b=1)
  exact hpow.trans (hmean.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (sub_nonneg.mpr hB')]))

section
variable {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]
noncomputable def lp7 (w f : ι → ℝ) : ℝ :=
  (avg w (fun i => f i ^ (7:ℝ))) ^ (1/7:ℝ)

theorem lp7_nonneg (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hf : ∀ i,0≤f i) : 0≤lp7 w f :=
  Real.rpow_nonneg (avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) _)) _

theorem lp7_mono (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (h : ∀ i, f i≤g i) : lp7 w f≤lp7 w g := by
  unfold lp7
  apply Real.rpow_le_rpow (avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _))
  · apply avg_mono _ _ _ hw
    intro i
    exact Real.rpow_le_rpow (hf i) (h i) (by norm_num)
  · norm_num

theorem scaled_power7 (w f : ℝ) (hw : 0≤w) (hf : 0≤f) :
    (w^(1/7:ℝ)*f)^(7:ℝ)=w*f^(7:ℝ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) hf,←Real.rpow_mul hw]
  norm_num

theorem lp7_add (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (hg : ∀ i, 0≤g i) :
    lp7 w (fun i => f i+g i) ≤ lp7 w f+lp7 w g := by
  have H := Real.Lp_add_le_of_nonneg (s:=univ)
      (f:=fun i => (w i)^(1/7:ℝ)*f i)
      (g:=fun i => (w i)^(1/7:ℝ)*g i)
      (p:=7) (by norm_num) (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hf i))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hg i))
  simp only [←mul_add] at H
  simp only [scaled_power7 _ _ (hw _) (hf _),
    scaled_power7 _ _ (hw _) (hg _),scaled_power7 _ _ (hw _) (add_nonneg (hf _) (hg _))] at H
  exact H

theorem lp7_scale (w f : ι→ℝ) (c : ℝ) (hw : ∀ i, 0≤w i)
    (hf : ∀ i, 0≤f i) (hc : 0≤c) :
    lp7 w (fun i=>c*f i)=c*lp7 w f := by
  unfold lp7 avg
  simp_rw [Real.mul_rpow hc (hf _),←mul_assoc,mul_comm (w _) (c^(7:ℝ)),mul_assoc,←mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (by
    exact sum_nonneg (fun i _=>mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))),
    ←Real.rpow_mul hc]
  norm_num

omit [Fintype κ] in
theorem lp7_sums (w : ι→ℝ) (f : κ→ι→ℝ) (s : Finset κ)
    (hw : ∀ i, 0≤w i) (hf : ∀ j i, 0≤f j i) :
    lp7 w (fun i=>∑ j∈s, f j i)≤∑ j∈s, lp7 w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lp7,avg,Real.zero_rpow (by norm_num : (7:ℝ)≠0),Real.zero_rpow (by norm_num : (1/7:ℝ)≠0)]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (lp7_add w (f j) (fun i=>∑ j∈s,f j i) hw (hf j)
      (fun i=>Finset.sum_nonneg (fun j _=>hf j i))).trans (add_le_add_right ih _)

theorem lp7_mixed (w : ι→ℝ) (v : κ→ℝ) (f : κ→ι→ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ j, 0≤v j) (hf : ∀ j i, 0≤f j i) :
    lp7 w (fun i => avg v (fun j=>f j i)) ≤ avg v (fun j=>lp7 w (f j)) := by
  unfold avg
  have H := lp7_sums w (fun j i => v j*f j i) univ hw (fun j i=>mul_nonneg (hv j) (hf j i))
  simpa only [lp7_scale w (f _) (v _) hw (hf _) (hv _)] using H

theorem avg_interpolate (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hf : ∀ i,0≤f i) (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    avg w (fun i=>f i^(7*q)) ≤ (avg w f)^(6*q/(1-q))*
        (avg w (fun i=>f i^q))^((1-7*q)/(1-q)) := by
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let a := 6*q/(1-q)
  let b := (1-7*q)/(1-q)
  have hden : 0<1-q := by linarith
  have ha : 0<a := by dsimp [a]; exact div_pos (by positivity) hden
  have hb : 0<b := by
    dsimp [b]
    exact div_pos (by linarith) hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hexp : a+q*b=7*q := by dsimp [a,b]; field_simp; ring
  have hA : 0≤A := avg_nonneg _ _ hw hf
  have hB : 0≤B := avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _)
  by_cases hA0 : A=0
  · rw [avg_rpow_zero w f hw hf (7*q) (by positivity) hA0]
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAp : 0<A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBp : 0<B := by
    by_contra! H
    have hB0 : B=0 := le_antisymm H hB
    have H' := avg_rpow_zero w (fun i=>f i^q) hw (fun i=>Real.rpow_nonneg (hf i) _) (1/q) (by positivity) hB0
    have HR (i : ι) : (f i^q)^(1/q:ℝ)=f i := by
      rw [←Real.rpow_mul (hf i),show q*(1/q)=1 by field_simp]
      exact Real.rpow_one _
    simp_rw [HR] at H'
    exact hA0 H'
  let F := fun i => f i/A
  let G := fun i => f i^q/B
  have hF : ∀ i,0≤F i := fun i=>div_nonneg (hf i) hA
  have hG : ∀ i,0≤G i := fun i=>div_nonneg (Real.rpow_nonneg (hf i) _) hB
  have hFavg : avg w F=1 := by
    unfold F avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hA0
  have hGavg : avg w G=1 := by
    unfold G avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hBp.ne'
  have H (i : ι) := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hF i) (hG i) hab
  have H' := avg_mono w _ _ hw H
  rw [avg_add,avg_scale,avg_scale,hFavg,hGavg] at H'
  simp only [mul_one,hab] at H'
  have hpoint (i : ι) : f i^(7*q)=(A^a*B^b)*(F i^a*G i^b) := by
    unfold F G
    rw [Real.div_rpow (hf i) hA,Real.div_rpow (Real.rpow_nonneg (hf i) _) hB,
      ←Real.rpow_mul (hf i)]
    rw [←hexp,Real.rpow_add_of_nonneg (hf i) ha.le (mul_nonneg hq.le hb.le)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hAp a), ne_of_gt (Real.rpow_pos_of_pos hBp b)]
  rw [show avg w (fun i=>f i^(7*q))=(A^a*B^b)*avg w (fun i=>F i^a*G i^b) by
    simp_rw [hpoint]; exact avg_scale _ _ _]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) H'

theorem lp7_const (w : ι→ℝ) (c : ℝ) (hc : 0≤c) (hs : ∑ i,w i=1) :
    lp7 w (fun _=>c)=c := by
  unfold lp7
  rw [avg_const _ _ hs,←Real.rpow_mul hc]
  norm_num

theorem tensorMoments (w₁ : ι→ℝ) (w₂ : κ→ℝ) (v : υ→ℝ)
    (f : ι→κ→ℝ) (g : υ→κ→ℝ) (out : υ→ℝ)
    (C₁ C₂ e₁ e₂ : ℝ)
    (hw₁ : ∀ i,0≤w₁ i) (hw₂ : ∀ i,0≤w₂ i) (hv : ∀ j,0≤v j)
    (hs₂ : ∑ i,w₂ i=1) (hsv : ∑ j,v j=1)
    (hf : ∀ i k,0≤f i k) (hg : ∀ j k,0≤g j k)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : ∀ k,C₁*lp7 w₁ (fun i=>f i k) ≤ avg v (fun j=>g j k)+e₁)
    (h₂ : ∀ j,C₂*lp7 w₂ (g j) ≤ out j+e₂) :
    C₁*C₂*lp7 w₂ (fun k=>lp7 w₁ (fun i=>f i k)) ≤ avg v out+C₂*e₁+e₂ := by
  have hfn (k : κ) : 0≤lp7 w₁ (fun i=>f i k) := lp7_nonneg _ _ hw₁ (fun i=>hf i k)
  have hgn (k : κ) : 0≤avg v (fun j=>g j k) := avg_nonneg _ _ hv (fun j=>hg j k)
  have H := lp7_mono w₂ _ _ hw₂ (fun k=>mul_nonneg hC₁ (hfn k)) h₁
  rw [lp7_scale _ _ _ hw₂ hfn hC₁] at H
  have H' := lp7_add w₂ (fun k=>avg v (fun j=>g j k)) (fun _=>e₁) hw₂ hgn (fun _=>he₁)
  rw [lp7_const _ _ he₁ hs₂] at H'
  have HM := lp7_mixed w₂ v g hw₂ hv hg
  have H₁ : C₁*lp7 w₂ (fun k=>lp7 w₁ (fun i=>f i k)) ≤ avg v (fun j=>lp7 w₂ (g j))+e₁ :=
    H.trans (H'.trans (add_le_add_left HM _))
  have H₂ := avg_mono v _ _ hv h₂
  rw [avg_scale,avg_add,avg_const _ _ hsv] at H₂
  nlinarith only [mul_le_mul_of_nonneg_left H₁ hC₂,H₂]

theorem tailChannelMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (hidden : Finset υ) (f : ι→ℝ) (q : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i) (hsK : ∀ j,∑ i,K j i=1)
    (hpres : ∀ i,∑ j,v j*K j i=w i)
    (hhidden : ∀ j∈hidden,∀ i,K j i=w i)
    (hprob : 1-1/11≤∑ j∈hidden,v j)
    (hf : ∀ i,0≤f i) (hq : 0<q) (hq' : q≤1/64) :
    lp7 w (fun i=>f i^q) ≤ avg v (fun j=>(avg (K j) f)^q) := by
  classical
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let C := avg w (fun i=>f i^(7*q))
  let r := 1-∑ j∈hidden,v j
  have hr : 0≤r := by
    unfold r
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ hidden) (fun j _ _=>hv j)
    rw [hsv] at H
    linarith
  have hr' : r≤1/11 := by dsimp [r]; linarith
  have HA := avg_nonneg w f hw hf
  have HB : 0≤B := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) q)
  have HC : 0≤C := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) (7*q))
  have hB' := avg_rpow_jensen w f hw hsw hf q hq.le (by linarith)
  have H := eraseMoment q A B C r hq hq' HA HB HC hB' hr hr' (avg_interpolate w f hw hsw hf q hq hq')
  have H' : lp7 w (fun i=>f i^q)=C^(1/7:ℝ) := by
    unfold lp7 C
    simp_rw [←Real.rpow_mul (hf _),mul_comm q (7:ℝ)]
  rw [H']
  apply H.trans
  have hprobEq : ∑ j∈hidden,v j=1-r := by dsimp [r]; ring
  have hprobRem : ∑ j∈univ\hidden,v j=r := by
    have H := sum_sdiff (subset_univ hidden) (f:=v)
    rw [hsv] at H
    dsimp [r]
    linarith
  have hsplit : avg v (fun j=>(avg (K j) f)^q)=
      (∑ j∈hidden,v j*(avg (K j) f)^q)+∑ j∈univ\hidden,v j*(avg (K j) f)^q := by
    unfold avg
    rw [←sum_sdiff (subset_univ hidden)]
    ring
  rw [hsplit]
  have hmain : (∑ j∈hidden,v j*(avg (K j) f)^q)=(1-r)*A^q := by
    calc
      _ = ∑ j∈hidden,v j*A^q := by
        apply sum_congr rfl
        intro j hj
        have h := funext (hhidden j hj)
        rw [h]
      _ = _ := by rw [←sum_mul,hprobEq]
  rw [hmain]
  -- For the revealed observations, an upper bound on the total input moment
  -- is the average moment over all observed fibers by preservation.
  have hp (j : υ) : avg (K j) (fun i=>f i^q)≤(avg (K j) f)^q :=
    avg_rpow_jensen _ _ (hK j) (hsK j) hf q hq.le (by linarith)
  have hpres' : ∑ j,v j*avg (K j) (fun i=>f i^q)=B := by
    unfold avg B
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hpres]
    rfl
  have hhidden' : ∑ j∈hidden,v j*avg (K j) (fun i=>f i^q)=(1-r)*B := by
    calc
      _ = ∑ j∈hidden,v j*B := by
        apply sum_congr rfl
        intro j hj
        rw [funext (hhidden j hj)]
      _ = _ := by rw [←sum_mul,hprobEq]
  have hrem' : ∑ j∈univ\hidden,v j*avg (K j) (fun i=>f i^q)=r*B := by
    have HH := sum_sdiff (subset_univ hidden) (f:=fun j=>v j*avg (K j) (fun i=>f i^q))
    rw [hpres',hhidden'] at HH
    linarith
  have HH := sum_le_sum (s:=univ\hidden) (fun j _=>mul_le_mul_of_nonneg_left (hp j) (hv j))
  rw [hrem'] at HH
  linarith

theorem levelMoment (w : ι→ℝ) (v : υ→ℝ) (z : ι→ℝ) (o : υ→ℝ)
    (m : ℕ) (hm : 0<m) (C e d : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hz : ∀ i,0≤z i) (hz' : ∀ i,z i≤1) (ho : ∀ j,0≤o j)
    (hC : 0≤C) (he : 0≤e) (hd : 0<d)
    (G : ℕ→υ→ℝ) (hG : ∀ j y,G j y=0 ∨ G j y=1)
    (hlevel : ∀ j∈range m,∀ y,G j y=1→(j:ℝ)/(m:ℝ)≤o y/d)
    (hhigh : ∀ j∈range m, C*lp7 w (fun i=>if (j:ℝ)/(m:ℝ)<z i then 1 else 0)
      ≤ avg v (G j)+e) :
    d*C*lp7 w z≤avg v o+d*e+2*d/(m:ℝ) := by
  classical
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  let F := fun (j : ℕ) i => if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let S := fun i=>∑ j∈range m,F j i
  have hF : ∀ j i,0≤F j i := by intro j i; dsimp [F]; split <;> norm_num
  have hS : ∀ i,0≤S i := fun i=>sum_nonneg (fun j _=>hF j i)
  have hS' : ∀ i,z i≤(1/(m:ℝ))*S i := by
    intro i
    have HH := levelCount_lower m hm (z i) (hz' i)
    change (m:ℝ)*z i≤S i at HH
    field_simp
    nlinarith
  have H₁ := lp7_mono w z _ hw hz hS'
  rw [lp7_scale _ _ _ hw hS (by positivity)] at H₁
  have HH := lp7_sums w F (range m) hw hF
  have H₂ := H₁.trans (mul_le_mul_of_nonneg_left HH (by positivity : 0≤1/(m:ℝ)))
  have Hhigh := sum_le_sum (s:=range m) hhigh
  change (∑ j∈range m,C*lp7 w (F j))≤∑ j∈range m,(avg v (G j)+e) at Hhigh
  rw [←mul_sum,sum_add_distrib] at Hhigh
  simp only [sum_const,card_range,nsmul_eq_mul] at Hhigh
  have H₃ : C*lp7 w z≤(1/(m:ℝ))*(∑ j∈range m,avg v (G j))+e := by
    have H₄ := mul_le_mul_of_nonneg_left H₂ hC
    field_simp at H₄ ⊢
    nlinarith only [H₄,Hhigh]
  have hsum (y : υ) : (∑ j∈range m,G j y)≤(m:ℝ)*(o y/d)+2 := by
    have Hsum : (∑ j∈range m,G j y)≤levelCount m (o y/d+1/(m:ℝ)) := by
      unfold levelCount
      apply sum_le_sum
      intro j hj
      rcases hG j y with h|h
      · rw [h]; split <;> norm_num
      · have H := hlevel j hj y h
        have H' : (j:ℝ)/(m:ℝ)<o y/d+1/(m:ℝ) := by linarith [show 0<1/(m:ℝ) by positivity]
        rw [h, if_pos H']
    have H := Hsum.trans (levelCount_upper m hm _ (add_nonneg (div_nonneg (ho y) hd.le) (by positivity)))
    have hcancel : (m:ℝ)*(o y/d+1/(m:ℝ))=(m:ℝ)*(o y/d)+1 := by field_simp
    linarith only [H,hcancel]
  have Hsum := avg_mono v _ _ hv hsum
  have Hleft : avg v (fun y=>∑ j∈range m,G j y)=∑ j∈range m,avg v (G j) := by
    unfold avg; simp_rw [mul_sum]; rw [sum_comm]
  rw [Hleft,avg_add,avg_const _ _ hsv] at Hsum
  have Hright : avg v (fun y=>(m:ℝ)*(o y/d))=(m:ℝ)/d*avg v o := by
    have HH (y : υ) : (m:ℝ)*(o y/d)=((m:ℝ)/d)*o y := by ring
    simp_rw [HH]
    exact avg_scale _ _ _
  rw [Hright] at Hsum
  have H₄ := mul_le_mul_of_nonneg_left H₃ hd.le
  have H₅ := mul_le_mul_of_nonneg_left Hsum (show 0≤d/(m:ℝ) by positivity)
  field_simp at H₄ H₅ ⊢
  nlinarith only [mul_le_mul_of_nonneg_left H₄ hd.le,H₅]

theorem supportToMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (f : ι→ℝ) (q δ C e : ℝ) (m : ℕ) (hm : 0<m)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i)
    (hf : ∀ i,0≤f i) (hf' : ∀ i,f i≤1)
    (hq : 0<q) (hδ : 0<δ) (hC : 0≤C) (he : 0≤e)
    (hhigh : ∀ E : ι→ℝ, (∀ i,E i=0 ∨ E i=1) →
      C*(avg w E)^(1/7:ℝ) ≤ avg v (fun j=>if δ<avg (K j) E then 1 else 0)+e) :
    δ^q*C*lp7 w (fun i=>f i^q)≤avg v (fun j=>(avg (K j) f)^q)+δ^q*e+2*δ^q/(m:ℝ) := by
  classical
  let z := fun i=>f i^q
  let o := fun j=>(avg (K j) f)^q
  let d := δ^q
  let F := fun (j:ℕ) i=>if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let G := fun (j:ℕ) y=>if δ<avg (K y) (F j) then (1:ℝ) else 0
  have hz : ∀ i,0≤z i := fun i=>Real.rpow_nonneg (hf i) _
  have hz' : ∀ i,z i≤1 := fun i=>by
    unfold z
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (hf i) (hf' i) hq.le
  have ho : ∀ j,0≤o j := fun j=>Real.rpow_nonneg (avg_nonneg _ _ (hK j) hf) _
  have hd : 0<d := Real.rpow_pos_of_pos hδ _
  have hG : ∀ j y,G j y=0 ∨ G j y=1 := fun j y=>by unfold G; split <;> simp
  have hlevel (j : ℕ) (hj : j∈range m) (y : υ) (hh : G j y=1) :
      (j:ℝ)/(m:ℝ)≤o y/d := by
    have ht : 0≤(j:ℝ)/(m:ℝ) := by positivity
    let t := (j:ℝ)/(m:ℝ)
    have ht' : 0≤t^(1/q:ℝ) := Real.rpow_nonneg ht _
    have hroot : (t^(1/q:ℝ))^q=t := by
      rw [←Real.rpow_mul ht,show (1/q)*q=1 by field_simp,Real.rpow_one]
    have hyy : δ<avg (K y) (F j) := by
      dsimp [G] at hh
      split at hh
      · assumption
      · norm_num at hh
    have hlow (i : ι) : t^(1/q:ℝ)*F j i ≤ f i := by
      unfold F
      split
      · have H : t<(f i)^q := by assumption
        rw [mul_one]
        apply (Real.rpow_le_rpow_iff ht' (hf i) hq).mp
        rw [hroot]
        exact H.le
      · simp [hf i]
    have hl := avg_mono (K y) _ f (hK y) hlow
    rw [avg_scale] at hl
    have hlo : δ*t^(1/q:ℝ)≤avg (K y) f := by
      nlinarith only [hl,mul_le_mul_of_nonneg_left hyy.le ht']
    have HP := Real.rpow_le_rpow (mul_nonneg hδ.le ht') hlo hq.le
    rw [Real.mul_rpow hδ.le ht',hroot] at HP
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using HP)
  have hhi (j : ℕ) (_hj : j∈range m) :
      C*lp7 w (F j)≤avg v (G j)+e := by
    have H := hhigh (F j) (fun i=>by unfold F; split <;> simp)
    have HE : lp7 w (F j)=(avg w (F j))^(1/7:ℝ) := by
      unfold lp7 F
      simp only [ite_pow,Real.one_rpow,Real.zero_rpow (by norm_num : (7:ℝ)≠0)]
    rw [HE]
    exact H
  exact levelMoment w v z o m hm C e d hw hsw hv hsv hz hz' ho hC he hd G hG hlevel hhi

end
theorem linearRootBound (A b x y : ℝ) (hA : 0≤A) (hb : 0≤b) (hx : 0≤x)
    (hy : 0<y) (hxy : x≤y) (hs : 6*b*y≤A) :
    (A+b*y)*(x/y)^(1/7:ℝ) ≤ A+b*x := by
  have H := Real.geom_mean_le_arith_mean2_weighted (by norm_num : 0≤(6/7:ℝ))
    (by norm_num : 0≤(1/7:ℝ)) (by norm_num : 0≤(1:ℝ)) (div_nonneg hx hy.le)
    (by norm_num : (6/7:ℝ)+1/7=1)
  simp only [Real.one_rpow,one_mul,mul_one] at H
  have H' := mul_le_mul_of_nonneg_left H (show 0≤A+b*y by positivity)
  have H'' : (A+b*y)*(6/7+(1/7)*(x/y)) ≤ A+b*x := by
    apply (le_of_mul_le_mul_right ?_ hy)
    have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)
    field_simp
    nlinarith only [h]
  exact H'.trans H''

theorem seventhRootCompare (A B x y : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hx : 0<x) (hy : 0<y) (h : A^7*y≤B^7*x) :
    A*(y/x)^(1/7:ℝ) ≤ B := by
  apply (Real.rpow_le_rpow_iff (by positivity) hB (by norm_num : (0:ℝ)<7)).mp
  rw [Real.mul_rpow hA (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
    ←Real.rpow_mul (div_nonneg hy.le hx.le)]
  norm_num [Real.rpow_natCast] at *
  rw [←mul_div_assoc]; exact (div_le_iff₀ hx).2 h

theorem rootFromEndpoint (A b x y t h₀ : ℝ) (hA : 0≤A) (hb : 0≤b)
    (hx : 0≤x) (hy : 0<y) (hxy : x≤y) (hs : 6*b*y≤A)
    (ht : 0<t) (hh : 0≤h₀) (hc : h₀^7*y ≤ (A+b*y)^7*t) :
    h₀*(x/t)^(1/7:ℝ) ≤ A+b*x := by
  have H := seventhRootCompare h₀ (A+b*y) t y hh (by positivity) ht hy hc
  have H' := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hx hy.le) (1/7:ℝ))
  rw [mul_assoc,←Real.mul_rpow (div_nonneg hy.le ht.le) (div_nonneg hx hy.le)] at H'
  have he : y/t*(x/y)=x/t := by field_simp
  rw [he] at H'
  exact H'.trans (linearRootBound A b x y hA hb hx hy hxy hs)

theorem binaryRoot (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤8)
    (hxy : x≤(m:ℝ)/8) :
    (3/4:ℝ)*(x/(1/2))^(1/7:ℝ) ≤ binaryA m+x/16 := by
  have hy : 0<(m:ℝ)/8 := by positivity
  have H := rootFromEndpoint (binaryA m) (1/16) x ((m:ℝ)/8) (1/2) (3/4)
    (by unfold binaryA; positivity) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [binaryA])
    (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [binaryA])
  convert H using 1 <;> ring

theorem prime3Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤3)
    (hxy : x≤(m:ℝ)/3) :
    (7/9:ℝ)*(x/(1/3))^(1/7:ℝ) ≤ primeA 3 m+x/9 := by
  have hy : 0<(m:ℝ)/3 := by positivity
  have H := rootFromEndpoint (primeA 3 m) (1/9) x ((m:ℝ)/3) (1/3) (7/9)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime5Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤5)
    (hxy : x≤(m:ℝ)/5) :
    (23/25:ℝ)*(x/(3/5))^(1/7:ℝ) ≤ primeA 5 m+x/25 := by
  have hy : 0<(m:ℝ)/5 := by positivity
  have H := rootFromEndpoint (primeA 5 m) (1/25) x ((m:ℝ)/5) (3/5) (23/25)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime7Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤7)
    (hxy : x≤(m:ℝ)/7) :
    (1:ℝ)*(x/1)^(1/7:ℝ) ≤ primeA 7 m+x/49 := by
  have hy : 0<(m:ℝ)/7 := by positivity
  have H := rootFromEndpoint (primeA 7 m) (1/49) x ((m:ℝ)/7) 1 (1)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem binaryHigh (e : ℕ) [NeZero (2^e)] (he : 4≤e)
    (f : ZMod (2^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (2^e)) f-δ) :
    (3/4:ℝ)*(y/(1/2))^(1/7:ℝ)≤highMean (2^e) f δ := by
  let m := ⌈8*y⌉₊
  have hm : 1≤m := Nat.one_le_ceil_iff.2 (by positivity)
  have hm' : m≤8 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
  have hmy : y≤(m:ℝ)/8 := by
    have H := Nat.le_ceil (8*y)
    dsimp [m]; linarith
  have h₁ : ⌈y⌉₊=1 := by
    have H : 1≤⌈y⌉₊ := Nat.one_le_ceil_iff.2 hy₀
    have H' : ⌈y⌉₊≤1 := Nat.ceil_le.2 (by simpa using hy₁)
    omega
  have h₂ : (m+3)/4≤⌈2*y⌉₊ := by
    have H := ceil_scaled 4 2 y
    change m≤4*⌈2*y⌉₊ at H
    omega
  have h₃ : (m+1)/2≤⌈4*y⌉₊ := by
    have H := ceil_scaled 2 4 y
    change m≤2*⌈4*y⌉₊ at H
    omega
  have H := highMean_levels 2 e 4 (by decide) he f hf hf' δ y hδ hy
  norm_num [sum_range_succ,h₁] at H
  have R := binaryRoot y m hy₀.le hm hm' hmy
  unfold binaryA at R
  push_cast at R
  have h₂' : (((m+3)/4:ℕ):ℝ)≤(⌈2*y⌉₊:ℝ) := by exact_mod_cast h₂
  have h₃' : (((m+1)/2:ℕ):ℝ)≤(⌈4*y⌉₊:ℝ) := by exact_mod_cast h₃
  dsimp [m] at R h₂' h₃'
  linarith only [R,H,h₂',h₃']
theorem primeTail (p e : ℕ) (hp : p.Prime) (hp' : 11≤p)
    [NeZero (p^(e+1))]
    (f : ZMod (p^(e+1))→ℝ) (hf : ∀ i,0≤f i)
    (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    lp7 (uniform (p^(e+1))) (fun i=>f i^q) ≤
      avg (profileUniform (p^(e+1))) (fun j=>(cyclicAvg (p^(e+1)) f j.1 j.2)^q) := by
  classical
  let L := p^(e+1)
  have hL : 0<L := by dsimp [L]; positivity
  have Hprob : 1-1/11≤∑ j∈unitProfiles L,profileUniform L j := by
    simp only [profileUniform,sum_const,nsmul_eq_mul,unitProfiles_card]
    have hp0 : 0<(p:ℝ) := by positivity
    have hpR : (11:ℝ)≤p := by exact_mod_cast hp'
    have heq : ((L.totient*L:ℕ):ℝ)*(1/(L:ℝ)^2)=1-1/(p:ℝ) := by
      dsimp [L]
      rw [Nat.totient_prime_pow_succ hp]
      push_cast
      rw [Nat.cast_sub hp.one_lt.le,pow_succ (↑p:ℝ) e]
      field_simp
      <;> ring
    rw [heq]
    have H := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) hpR
    linarith
  have H := tailChannelMoment (uniform L) (profileUniform L) (orbitK L)
    (unitProfiles L) f q (fun i=>by unfold uniform; positivity) (uniform_sum L)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum L)
    (orbitK_nonneg L) (orbitK_normal L) (orbitK_preserve L)
    (fun j hj i=>orbitK_unit L j (by simpa [unitProfiles] using hj) i) Hprob hf hq hq'
  simpa only [avg_orbitK] using H

theorem lp7_uniform_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) (hf : ∀ x,0≤f x) :
    let E := ZMod.chineseRemainder h
    lp7 (uniform (m*n)) f =
      lp7 (uniform n) (fun y=>lp7 (uniform m) (fun x=> f (E.symm (x,y)))) := by
  dsimp only
  unfold lp7
  rw [avg_uniform_crt m n h,avg_comm]
  congr 1
  apply congrArg (avg (uniform n))
  funext y
  rw [←Real.rpow_mul (avg_nonneg _ _ (fun i=>by unfold uniform; positivity)
    (fun i=>Real.rpow_nonneg (hf _) _))]
  norm_num

def HasMoment (L : ℕ) [NeZero L] (q C e : ℝ) : Prop :=
  ∀ f : ZMod L→ℝ, (∀ i,0≤f i) → (∀ i,f i≤1) →
    C*lp7 (uniform L) (fun i=>f i^q)≤
      avg (profileUniform L) (fun j=>(cyclicAvg L f j.1 j.2)^q)+e

theorem crtMoments (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (q C₁ C₂ e₁ e₂ : ℝ)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : HasMoment m q C₁ e₁) (h₂ : HasMoment n q C₂ e₂) :
    HasMoment (m*n) q (C₁*C₂) (C₂*e₁+e₂) := by
  classical
  intro f hf hf'
  let E := ZMod.chineseRemainder h
  let z := fun (x : ZMod m) (y : ZMod n)=> f (E.symm (x,y))^q
  let G := fun (a : ZMod m×ZMod m) (y : ZMod n)=>
    cyclicAvg m (fun x=>f (E.symm (x,y))) a.1 a.2
  let g := fun a y=>G a y^q
  let o := fun a => avg (profileUniform n) (fun b=>(cyclicAvg n (G a) b.1 b.2)^q)
  have hG (a : ZMod m×ZMod m) (y : ZMod n) : 0≤G a y :=
    cyclicAvg_nonneg _ _ (fun x=>hf _) _ _
  have hG' (a : ZMod m×ZMod m) (y : ZMod n) : G a y≤1 :=
    cyclicAvg_le_one _ _ (fun x=>hf' _) _ _
  have H₁ (y : ZMod n) :
      C₁*lp7 (uniform m) (fun x=>z x y)≤avg (profileUniform m) (fun a=>g a y)+e₁ :=
    h₁ (fun x=>f (E.symm (x,y))) (fun x=>hf _) (fun x=>hf' _)
  have H₂ (a : ZMod m×ZMod m) :
      C₂*lp7 (uniform n) (g a)≤o a+e₂ := h₂ (G a) (hG a) (hG' a)
  have H := tensorMoments (uniform m) (uniform n) (profileUniform m)
    z g o C₁ C₂ e₁ e₂
    (fun i=>by unfold uniform; positivity) (fun i=>by unfold uniform; positivity)
    (fun j=>by unfold profileUniform; positivity)
    (uniform_sum n) (profileUniform_sum m)
    (fun i k=>Real.rpow_nonneg (hf _) _) (fun j k=>Real.rpow_nonneg (hG j k) _)
    hC₁ hC₂ he₁ H₁ H₂
  have HL : lp7 (uniform (m*n)) (fun i=>f i^q)=
       lp7 (uniform n) (fun y=>lp7 (uniform m) (fun x=>z x y)) :=
    lp7_uniform_crt m n h _ (fun i=>Real.rpow_nonneg (hf i) _)
  have HR : avg (profileUniform (m*n)) (fun j=>(cyclicAvg (m*n) f j.1 j.2)^q)
      = avg (profileUniform m) o := by
    rw [avg_profile_crt m n h]
    apply congrArg (avg (profileUniform m))
    funext a
    unfold o
    apply congrArg (avg (profileUniform n))
    funext b
    rw [cyclicAvg_crt_comm m n h]
    dsimp [E,G]
    simp
  rw [HL,HR]
  linarith only [H]

theorem momentOne (q : ℝ) : HasMoment 1 q 1 0 := by
  intro f hf hf'
  have he (i : ZMod 1) : i=0 := Subsingleton.elim _ _
  have he' (j : ZMod 1×ZMod 1) : j=(0,0) := Subsingleton.elim _ _
  unfold lp7 avg uniform profileUniform cyclicAvg
  simp only [he,he']
  simp only [Nat.cast_one,one_pow,div_one,one_mul,add_zero,zero_mul,sum_const,card_univ,
    ZMod.card,Fintype.card_prod,one_nsmul,Nat.one_mul]
  rw [←Real.rpow_mul (Real.rpow_nonneg (hf 0) _)]
  norm_num

theorem allTail (L : ℕ) [NeZero L] (q : ℝ) (hq : 0<q) (hq' : q≤1/64)
    (hL : ∀ p, p.Prime → p∣L → 11≤p) :
    HasMoment L q 1 0 := by
  let M : ℕ→Prop := fun n=>∀ hn : n≠0,
    (∀ p, p.Prime→p∣n→11≤p) → @HasMoment n ⟨hn⟩ q 1 0
  have H (n : ℕ) : M n := by
    apply Nat.recOnPosPrimePosCoprime (motive:=M) ?_ ?_ ?_ ?_ n
    · intro p e hp he hpn H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      letI : NeZero (p^(k+1)) := ⟨hpn⟩
      have hp' := H p hp (by exact dvd_pow_self p (Nat.succ_ne_zero k))
      intro f hf hf'
      simpa using primeTail p k hp hp' f hf q hq hq'
    · intro hn
      exact (hn rfl).elim
    · intro hn H
      exact momentOne q
    · intro a b ha hb hab hA hB hAB H
      letI : NeZero a := ⟨by omega⟩
      letI : NeZero b := ⟨by omega⟩
      letI : NeZero (a*b) := ⟨hAB⟩
      have HA := hA (NeZero.ne a) (fun p hp hpa=>H p hp (hpa.trans (dvd_mul_right a b)))
      have HB := hB (NeZero.ne b) (fun p hp hpb=>H p hp (hpb.trans (dvd_mul_left b a)))
      simpa using crtMoments a b hab q 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) HA HB
  exact H L (NeZero.ne L) hL

noncomputable def smallMass (p : ℕ) : ℝ :=
  if p=2 then 1/2 else if p=3 then 1/3 else if p=5 then 3/5 else 1

noncomputable def smallHit (p : ℕ) : ℝ :=
  if p=2 then 3/4 else if p=3 then 7/9 else if p=5 then 23/25 else 1

noncomputable def smallC (p : ℕ) : ℝ := smallHit p*(1/smallMass p)^(1/7:ℝ)

theorem smallMass_pos (p : ℕ) : 0<smallMass p := by
  unfold smallMass; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num

theorem smallC_nonneg (p : ℕ) : 0≤smallC p := by
  unfold smallC
  apply mul_nonneg
  · unfold smallHit; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num
  · exact Real.rpow_nonneg (by positivity [smallMass_pos p]) _

theorem smallHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (p^e)) f-δ) :
    smallC p*y^(1/7:ℝ)≤highMean (p^e) f δ := by
  unfold smallC
  rw [mul_assoc,←Real.mul_rpow (by positivity [smallMass_pos p]) hy₀.le]
  rw [one_div_mul_eq_div]
  rcases hp with rfl|rfl|rfl|rfl
  · simpa [smallMass,smallHit] using binaryHigh e he f hf hf' δ y hδ hy₀ hy₁ hy
  · have H := oddHigh 3 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈3*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈3*y⌉₊≤3 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈3*y⌉₊:ℝ)/3 := by linarith only [Nat.le_ceil (3*y)]
    exact (by simpa [smallMass,smallHit] using (prime3Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 5 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈5*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈5*y⌉₊≤5 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈5*y⌉₊:ℝ)/5 := by linarith only [Nat.le_ceil (5*y)]
    exact (by simpa [smallMass,smallHit] using (prime5Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 7 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈7*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈7*y⌉₊≤7 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈7*y⌉₊:ℝ)/7 := by linarith only [Nat.le_ceil (7*y)]
    exact (by simpa [smallMass,smallHit] using (prime7Root y _ hy₀.le hm hm' hy').trans H)

theorem robustHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ : ℝ) (hδ : 0≤δ) :
    smallC p*(avg (uniform (p^e)) f)^(1/7:ℝ)≤
      highMean (p^e) f δ+smallC p*δ^(1/7:ℝ) := by
  let x := avg (uniform (p^e)) f
  have hx : 0≤x := avg_nonneg _ _ (fun i=>by unfold uniform; positivity) hf
  have hx' : x≤1 := by
    have H := avg_mono (uniform (p^e)) f (fun _=>1) (fun i=>by unfold uniform; positivity) hf'
    rw [avg_const _ _ (uniform_sum (p^e))] at H
    exact H
  change smallC p*x^(1/7:ℝ)≤_
  by_cases h : x≤δ
  · have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by norm_num : 0≤(1/7:ℝ))) (smallC_nonneg p)
    linarith only [H,highMean_nonneg (p^e) f δ]
  · have hxy : 0<x-δ := by linarith
    have H := smallHigh p e hp he f hf hf' δ (x-δ) hδ hxy (by linarith) (by rfl)
    have R := Real.rpow_add_le_add_rpow hxy.le hδ (by norm_num : 0≤(1/7:ℝ)) (by norm_num : (1/7:ℝ)≤1)
    rw [sub_add_cancel] at R
    have HR := mul_le_mul_of_nonneg_left R (smallC_nonneg p)
    linarith only [HR,H]

noncomputable def momentC (p : ℕ) (δ q : ℝ) : ℝ := δ^q*smallC p

noncomputable def momentE (p : ℕ) (δ q : ℝ) (m : ℕ) : ℝ :=
  δ^q*(smallC p*δ^(1/7:ℝ))+2*δ^q/(m:ℝ)

theorem smallMoment (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m) :
    HasMoment (p^e) q (momentC p δ q) (momentE p δ q m) := by
  intro f hf hf'
  have H := supportToMoment (uniform (p^e)) (profileUniform (p^e)) (orbitK (p^e))
    f q δ (smallC p) (smallC p*δ^(1/7:ℝ)) m hm
    (fun i=>by unfold uniform; positivity) (uniform_sum _)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum _)
    (orbitK_nonneg _) hf hf' hq hδ (smallC_nonneg p)
    (mul_nonneg (smallC_nonneg p) (Real.rpow_nonneg hδ.le _))
    (fun E hE=>by
      have H' := robustHigh p e hp he E
        (fun i=>by rcases hE i with h|h <;> simp [h])
        (fun i=>by rcases hE i with h|h <;> simp [h])
        δ hδ.le
      simpa [highMean,avg_orbitK] using H')
  simp only [avg_orbitK] at H
  unfold momentC momentE
  linarith only [H]

theorem momentC_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) : 0≤momentC p δ q :=
  mul_nonneg (Real.rpow_nonneg hδ _) (smallC_nonneg p)

theorem momentE_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) (m : ℕ) : 0≤momentE p δ q m := by
  unfold momentE
  positivity [smallC_nonneg p,Real.rpow_nonneg hδ q,Real.rpow_nonneg hδ (1/7:ℝ)]

theorem attachSmall (n p : ℕ) [NeZero n] (hp : p.Prime)
    (hp' : p=2∨p=3∨p=5∨p=7) (he : 4≤n.factorization p)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m)
    (C E : ℝ) (hC : 0≤C)
    (H : @HasMoment (ordCompl[p] n) ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩ q C E) :
    HasMoment n q (momentC p δ q*C) (C*momentE p δ q m+E) := by
  let e := n.factorization p
  let M := ordCompl[p] n
  have hp0 : 0<p := hp.pos
  letI : NeZero (p^e) := ⟨by positivity⟩
  letI : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  letI : NeZero (p^e*M) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hc : (p^e).Coprime M := (Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left _
  have H₁ := smallMoment p e hp' he δ q hδ hq m hm
  have H₂ := crtMoments (p^e) M hc q (momentC p δ q) C (momentE p δ q m) E
    (momentC_nonneg p δ q hδ.le) hC (momentE_nonneg p δ q hδ.le m) H₁ H
  have heq : p^e*M=n := Nat.ordProj_mul_ordCompl_eq_self n p
  simpa only [heq] using H₂

noncomputable def combinedC (δ q : ℝ) : ℝ :=
  momentC 2 δ q*(momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))

noncomputable def combinedE (δ q : ℝ) (m : ℕ) : ℝ :=
  (momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))*momentE 2 δ q m+
  ((momentC 5 δ q*momentC 7 δ q)*momentE 3 δ q m+
  (momentC 7 δ q*momentE 5 δ q m+momentE 7 δ q m))

theorem combinedMoment (n : ℕ) [NeZero n]
    (h2 : 4≤n.factorization 2) (h3 : 4≤n.factorization 3)
    (h5 : 4≤n.factorization 5) (h7 : 4≤n.factorization 7)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (hq' : q≤1/64) (m : ℕ) (hm : 0<m) :
    HasMoment n q (combinedC δ q) (combinedE δ q m) := by
  let n₂ := ordCompl[2] n
  letI : NeZero n₂ := ⟨(Nat.ordCompl_pos 2 (NeZero.ne n)).ne'⟩
  let n₃ := ordCompl[3] n₂
  letI : NeZero n₃ := ⟨(Nat.ordCompl_pos 3 (NeZero.ne n₂)).ne'⟩
  let n₅ := ordCompl[5] n₃
  letI : NeZero n₅ := ⟨(Nat.ordCompl_pos 5 (NeZero.ne n₃)).ne'⟩
  let n₇ := ordCompl[7] n₅
  letI : NeZero n₇ := ⟨(Nat.ordCompl_pos 7 (NeZero.ne n₅)).ne'⟩
  have hF2 : n₂.factorization = n.factorization.erase 2 := Nat.factorization_ordCompl n 2
  have hF3 : n₃.factorization = n₂.factorization.erase 3 := Nat.factorization_ordCompl n₂ 3
  have hF5 : n₅.factorization = n₃.factorization.erase 5 := Nat.factorization_ordCompl n₃ 5
  have hF7 : n₇.factorization = n₅.factorization.erase 7 := Nat.factorization_ordCompl n₅ 7
  have Htail : ∀ p, p.Prime→p∣n₇→11≤p := by
    intro p hp hd
    by_contra h
    have hp' : 2≤p := hp.two_le
    have hp'' : p=2∨p=3∨p=5∨p=7 := by
      interval_cases p <;> first | decide | (exfalso; exact (by decide : ¬Nat.Prime _) hp)
    have H := (Nat.Prime.dvd_iff_one_le_factorization hp (NeZero.ne n₇)).mp hd
    rcases hp'' with rfl|rfl|rfl|rfl <;> simp [hF7,hF5,hF3,hF2,Finsupp.erase_apply] at H
  have H := allTail n₇ q hq hq' Htail
  have Cpos (p : ℕ) : 0≤momentC p δ q := momentC_nonneg p δ q hδ.le
  have H7 := attachSmall n₅ 7 (by decide) (by decide)
    (by simpa [hF5,hF3,hF2,Finsupp.erase_apply] using h7)
    δ q hδ hq m hm 1 0 (by norm_num) H
  simp only [mul_one,one_mul,add_zero] at H7
  have H5 := attachSmall n₃ 5 (by decide) (by decide)
    (by simpa [hF3,hF2,Finsupp.erase_apply] using h5)
    δ q hδ hq m hm _ _ (Cpos 7) H7
  have H3 := attachSmall n₂ 3 (by decide) (by decide)
    (by simpa [hF2,Finsupp.erase_apply] using h3)
    δ q hδ hq m hm _ _ (mul_nonneg (Cpos 5) (Cpos 7)) H5
  have H2 := attachSmall n 2 (by decide) (by decide) h2 δ q hδ hq m hm _ _
    (mul_nonneg (Cpos 3) (mul_nonneg (Cpos 5) (Cpos 7))) H3
  exact H2

noncomputable def idealC : ℝ := smallC 2*(smallC 3*(smallC 5*smallC 7))

theorem momentC_limit (p : ℕ) :
    Tendsto (fun n=>momentC p (seqδ n) (seqq n)) atTop (𝓝 (smallC p)) := by
  simpa [momentC] using seq_power_limit.mul (tendsto_const_nhds (x:=smallC p))

theorem momentE_limit (p : ℕ) :
    Tendsto (fun n=>momentE p (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n=>seqδ n^(1/7:ℝ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).atBot_mul_const (by norm_num : 0<(1/7:ℝ)))
    convert H using 1
    funext n
    rw [seqδ,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    rfl
  have h : Tendsto (fun n : ℕ=>((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H := (seq_power_limit.mul ((tendsto_const_nhds (x:=smallC p)).mul hd)).add
    ((tendsto_const_nhds (x:=(2:ℝ))).mul seq_power_limit |>.mul h)
  simpa [momentE,div_eq_mul_inv,mul_assoc] using H

theorem combinedC_limit :
    Tendsto (fun n=>combinedC (seqδ n) (seqq n)) atTop (𝓝 idealC) := by
  exact (momentC_limit 2).mul ((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7)))

theorem combinedE_limit :
    Tendsto (fun n=>combinedE (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have H := (((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7))).mul
    (momentE_limit 2)).add
    ((((momentC_limit 5).mul (momentC_limit 7)).mul (momentE_limit 3)).add
    (((momentC_limit 7).mul (momentE_limit 5)).add (momentE_limit 7)))
  simpa [combinedE] using H

theorem params (c ρ : ℝ) (h : 1-ρ < idealC*c^(1/7:ℝ)) :
    ∃ δ q : ℝ, ∃ m : ℕ, 0<δ ∧ 0<q ∧ q≤1/64 ∧ 0<m ∧
      1-ρ < combinedC δ q*c^(1/7:ℝ)-combinedE δ q m := by
  have H : Tendsto (fun n=>combinedC (seqδ n) (seqq n)*c^(1/7:ℝ)-combinedE (seqδ n) (seqq n) n)
      atTop (𝓝 (idealC*c^(1/7:ℝ))) := by
    simpa using (combinedC_limit.mul (tendsto_const_nhds (x:=c^(1/7:ℝ)))).sub combinedE_limit
  obtain ⟨n,hn,h'⟩ := ((eventually_ge_atTop (8:ℕ)).and (H.eventually (Ioi_mem_nhds h))).exists
  refine ⟨seqδ n,seqq n,n,Real.exp_pos _,?_,?_,by omega,h'⟩
  · unfold seqq; positivity
  · unfold seqq
    have hnR : (8:ℝ)≤n := by exact_mod_cast hn
    apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) (by norm_num)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-8)]

theorem uniformClip (L : ℕ) [NeZero L] (δ q C E : ℝ) (k : ℕ)
    (hk : 0<k) (hq : 0<q) (hC : 0≤C) (H : HasMoment L q C E)
    (f : ZMod L→ℝ) (hf : ∀ x,f x=0∨f x=1) :
    C*(avg (uniform L) f)^(1/7:ℝ)-E-(1/(k:ℝ))^q≤
      avg (profileUniform L) (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) := by
  have hf0 : ∀ x,0≤f x := fun x=>by rcases hf x with h|h <;> simp [h]
  have hf1 : ∀ x,f x≤1 := fun x=>by rcases hf x with h|h <;> simp [h]
  have hp : ∀ x,f x^q=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow hq.ne']
  have hp8 : ∀ x,f x^(7:ℝ)=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow (by norm_num : (7:ℝ)≠0)]
  have H₁ := H f hf0 hf1
  simp only [hp,lp7,hp8] at H₁
  have H₂ := avg_mono (profileUniform L) (fun z=>(cyclicAvg L f z.1 z.2)^q)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)+(1/(k:ℝ))^q)
    (fun j=>by unfold profileUniform; positivity)
    (fun z=>clip_rpow _ q k (cyclicAvg_nonneg L f hf0 _ _) (cyclicAvg_le_one L f hf1 _ _) hq hk)
  rw [avg_add,avg_const _ _ (profileUniform_sum L)] at H₂
  linarith only [H₁,H₂]

theorem prefixClipBound (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(1/7:ℝ)) :
    ∃ k : ℕ, ∃ ε>0, 0<k ∧ ∀ (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ),
      2401≤J→c≤1-ShrinkingBands.prefixDensityValue R a J→
      Thinning.clippedProfileFraction R a J k≤ρ-ε := by
  obtain ⟨δ,q,m,hδ,hq,hq',hm,H⟩ := params c ρ h
  let ε := (combinedC δ q*c^(1/7:ℝ)-combinedE δ q m-(1-ρ))/3
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨k,hk,hsmall⟩ := exists_small_power q ε hq he
  refine ⟨k,ε,he,hk,?_⟩
  intro R a J hJ hcJ
  let L := J.factorial
  letI : NeZero L := ⟨Nat.factorial_ne_zero J⟩
  have Hfac (p : ℕ) (hp : p.Prime) (hp' : p^4≤J) : 4≤L.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne L)).1 (Nat.dvd_factorial (by positivity [hp.pos]) hp')
  have Hmom := combinedMoment L (Hfac 2 (by decide) (by norm_num; omega))
    (Hfac 3 (by decide) (by norm_num; omega)) (Hfac 5 (by decide) (by norm_num; omega))
    (Hfac 7 (by decide) (by norm_num; omega)) δ q hδ hq hq' m hm
  let f := fun x : ZMod L=>if x∈Thinning.residueSet L R a J then (0:ℝ) else 1
  have hC : 0≤combinedC δ q := by
    unfold combinedC
    positivity [momentC_nonneg 2 δ q hδ.le,momentC_nonneg 3 δ q hδ.le,
        momentC_nonneg 5 δ q hδ.le,momentC_nonneg 7 δ q hδ.le]
  have Hclip := uniformClip L δ q _ _ k hk hq hC Hmom f (fun x=>by unfold f; split <;> simp)
  obtain ⟨HM,HC⟩ := prefixClipBridge R a J k
  change avg (uniform L) f=1-ShrinkingBands.prefixDensityValue R a J at HM
  rw [HM] at Hclip
  have Hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc hcJ (by norm_num : 0≤(1/7:ℝ))) hC
  change Thinning.clippedProfileFraction R a J k=1-avg (profileUniform L)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) at HC
  dsimp only [ε] at he hsmall ⊢
  linarith only [Hclip,Hmono,HC,he,hsmall]


#print axioms combinedMoment
#print axioms prefixClipBound
end PrimeDigit.Seven
namespace Thinning
open ShrinkingBands PrimeDigit.Seven
theorem localThinningSeventhDigit (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(1/7:ℝ))
    (hret : ∀ δ>0,∃ᶠ n in atTop,ρ-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∃ beta : ℝ, 1-c≤beta ∧
      Tendsto (prefixDensityValue (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤
        countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
          (slopeRemainder θ) Act) x) := by
  classical
  obtain ⟨beta,hβ0,hβ1,hlim,hup,hlow⟩ :=
    localThinningExactClipBound θ a b R Act hθ G K T D hsc hi hW
  obtain ⟨k,ε,he,hk,Hclip⟩ := prefixClipBound ρ c hc h
  have hβ : 1-c≤beta := by
    by_contra! hn
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    let η := ε/(4*(k:ℝ))
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨J0,hJ0⟩ := Metric.tendsto_atTop.mp hlim η hη
    let J := max J0 2401
    let bJ := prefixDensityValue R' (slopeRemainder θ) J
    have H := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at H
    change -η<bJ-beta ∧ bJ-beta<η at H
    have hle : bJ≤beta := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [eventually_ge_atTop J] with n hn
      exact prefixDensityMonotone R' (slopeRemainder θ) hn
    have Hc := Hclip R' (slopeRemainder θ) J (le_max_right _ _) (by linarith only [hle,hn])
    obtain ⟨n,hn1,hn2⟩ := ((hret (ε/4) (by positivity)).and_eventually
      (hup J k hk (ε/4) (by positivity))).exists
    change retainedMass θ a b R n/baseMass θ a b n≤
      clippedProfileFraction R' (slopeRemainder θ) J k+(k:ℝ)*(beta-bJ)+ε/4 at hn2
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk
    have HE : (k:ℝ)*η=ε/4 := by dsimp [η]; field_simp
    have HH := mul_le_mul_of_nonneg_left (show beta-bJ≤η by linarith only [H.1]) hkR.le
    rw [HE] at HH
    linarith only [hn1,hn2,Hc,HH,he]
  exact ⟨beta,hβ,hlim,hlow⟩

#print axioms localThinningSeventhDigit
end Thinning

namespace PrimeDigit.Seven
theorem idealC_eq : idealC=(161/300:ℝ)*10^(1/7:ℝ) := by
  unfold idealC smallC smallHit smallMass
  norm_num only [if_pos,if_neg,show (2:ℕ)≠3 by decide,show (3:ℕ)≠2 by decide,
    show (5:ℕ)≠2 by decide,show (5:ℕ)≠3 by decide,show (7:ℕ)≠2 by decide,
    show (7:ℕ)≠3 by decide,show (7:ℕ)≠5 by decide,div_one,Real.one_rpow,mul_one,one_mul]
  calc
    _ = ((3/4:ℝ)*(7/9)*(23/25))*((1/(1/2:ℝ))^(1/7:ℝ)*
        ((1/(1/3:ℝ))^(1/7:ℝ)*(1/(3/5:ℝ))^(1/7:ℝ))) := by ring
    _ = _ := by
      rw [←Real.mul_rpow (by norm_num : 0≤(1/(1/3:ℝ))) (by norm_num : 0≤(1/(3/5:ℝ))),
        ←Real.mul_rpow (by norm_num : 0≤(1/(1/2:ℝ))) (by norm_num : 0≤(1/(1/3:ℝ))*(1/(3/5:ℝ)))]
      norm_num

theorem ideal_exact_point : idealC*(1/10:ℝ)^(1/7:ℝ)=(161/300:ℝ) := by
  rw [idealC_eq,mul_assoc,←Real.mul_rpow (by norm_num : 0≤(10:ℝ)) (by norm_num : 0≤(1/10:ℝ))]
  norm_num
theorem idealC_pos : 0 < idealC := by rw [idealC_eq]; positivity
end PrimeDigit.Seven

namespace Thinning
open ShrinkingBands PrimeDigit.Seven
theorem localThinningNinetyLower (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(139/300:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,(9/10:ℝ)-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  intro δ hd
  let c := (1/10:ℝ)+δ/2
  have hc : 0≤c := by dsimp [c]; positivity
  have H : 1-(139/300:ℝ) < idealC*c^(1/7:ℝ) := by
    have H' := Real.rpow_lt_rpow (by norm_num : 0≤(1/10:ℝ)) (show (1/10:ℝ)<c by dsimp [c]; linarith) (by norm_num : 0<(1/7:ℝ))
    have H'' := mul_lt_mul_of_pos_left H' idealC_pos
    rw [ideal_exact_point] at H''
    linarith only [H'']
  obtain ⟨beta,hb,hlim,hlow⟩ := localThinningSeventhDigit θ a b R Act hθ G K T D hsc hi hW
    (139/300) c hc H hret
  filter_upwards [hlow (δ/2) (by positivity)] with x hx
  dsimp [c] at hb
  linarith only [hx,hb]
#print axioms localThinningNinetyLower
end Thinning


/-! ## FifteenHalf -/
open Finset Filter Topology
namespace PrimeDigit.FifteenHalf
theorem eraseMoment (q A B C r : ℝ)
    (hq : 0<q) (hq' : q≤1/64)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hB' : B≤A^q)
    (hr : 0≤r) (hr' : r≤1/11)
    (hinter : C≤A^((13/2:ℝ)*q/(1-q))*B^((1-(15/2:ℝ)*q)/(1-q))) :
    C^(2/15:ℝ) ≤ (1-r)*A^q+r*B := by
  let b : ℝ := (1-(15/2:ℝ)*q)/((15/2:ℝ)*(1-q))
  have hden : 0<1-q := by linarith
  have hb0 : 0≤b := by dsimp [b]; exact div_nonneg (by linarith) (by positivity)
  have hb1 : b≤1 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hbr : r≤b := by
    apply hr'.trans
    dsimp [b]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hpow := Real.rpow_le_rpow hC hinter (by norm_num : (0:ℝ)≤2/15)
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hpow
  have haexp : (13/2:ℝ)*q/(1-q)*(2/15) = q*(1-b) := by
    dsimp [b]; field_simp <;> ring
  have hbexp : (1-(15/2:ℝ)*q)/(1-q)*(2/15)=b := by
    dsimp [b]; field_simp <;> ring
  rw [haexp,hbexp,Real.rpow_mul hA] at hpow
  have hmean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hb1) hb0
    (Real.rpow_nonneg hA q) hB (by ring : 1-b+b=1)
  exact hpow.trans (hmean.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (sub_nonneg.mpr hB')]))

section
variable {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]
noncomputable def lp15half (w f : ι → ℝ) : ℝ :=
  (avg w (fun i => f i ^ (15/2:ℝ))) ^ (2/15:ℝ)

theorem lp15half_nonneg (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hf : ∀ i,0≤f i) : 0≤lp15half w f :=
  Real.rpow_nonneg (avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) _)) _

theorem lp15half_mono (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (h : ∀ i, f i≤g i) : lp15half w f≤lp15half w g := by
  unfold lp15half
  apply Real.rpow_le_rpow (avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _))
  · apply avg_mono _ _ _ hw
    intro i
    exact Real.rpow_le_rpow (hf i) (h i) (by norm_num)
  · norm_num

theorem scaled_power15half (w f : ℝ) (hw : 0≤w) (hf : 0≤f) :
    (w^(2/15:ℝ)*f)^(15/2:ℝ)=w*f^(15/2:ℝ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) hf,←Real.rpow_mul hw]
  norm_num

theorem lp15half_add (w f g : ι→ℝ) (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (hg : ∀ i, 0≤g i) :
    lp15half w (fun i => f i+g i) ≤ lp15half w f+lp15half w g := by
  have H := Real.Lp_add_le_of_nonneg (s:=univ)
      (f:=fun i => (w i)^(2/15:ℝ)*f i)
      (g:=fun i => (w i)^(2/15:ℝ)*g i)
      (p:=15/2) (by norm_num) (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hf i))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hg i))
  simp only [←mul_add] at H
  simp only [scaled_power15half _ _ (hw _) (hf _),
    scaled_power15half _ _ (hw _) (hg _),scaled_power15half _ _ (hw _) (add_nonneg (hf _) (hg _))] at H
  simpa only [lp15half,avg,show (1:ℝ)/(15/2)=2/15 by norm_num] using H

theorem lp15half_scale (w f : ι→ℝ) (c : ℝ) (hw : ∀ i, 0≤w i)
    (hf : ∀ i, 0≤f i) (hc : 0≤c) :
    lp15half w (fun i=>c*f i)=c*lp15half w f := by
  unfold lp15half avg
  simp_rw [Real.mul_rpow hc (hf _),←mul_assoc,mul_comm (w _) (c^(15/2:ℝ)),mul_assoc,←mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (by
    exact sum_nonneg (fun i _=>mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))),
    ←Real.rpow_mul hc]
  norm_num

omit [Fintype κ] in
theorem lp15half_sums (w : ι→ℝ) (f : κ→ι→ℝ) (s : Finset κ)
    (hw : ∀ i, 0≤w i) (hf : ∀ j i, 0≤f j i) :
    lp15half w (fun i=>∑ j∈s, f j i)≤∑ j∈s, lp15half w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lp15half,avg,Real.zero_rpow (by norm_num : (15/2:ℝ)≠0),Real.zero_rpow (by norm_num : (2/15:ℝ)≠0)]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (lp15half_add w (f j) (fun i=>∑ j∈s,f j i) hw (hf j)
      (fun i=>Finset.sum_nonneg (fun j _=>hf j i))).trans (add_le_add_right ih _)

theorem lp15half_mixed (w : ι→ℝ) (v : κ→ℝ) (f : κ→ι→ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ j, 0≤v j) (hf : ∀ j i, 0≤f j i) :
    lp15half w (fun i => avg v (fun j=>f j i)) ≤ avg v (fun j=>lp15half w (f j)) := by
  unfold avg
  have H := lp15half_sums w (fun j i => v j*f j i) univ hw (fun j i=>mul_nonneg (hv j) (hf j i))
  simpa only [lp15half_scale w (f _) (v _) hw (hf _) (hv _)] using H

theorem avg_interpolate (w f : ι→ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hf : ∀ i,0≤f i) (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    avg w (fun i=>f i^((15/2:ℝ)*q)) ≤ (avg w f)^((13/2:ℝ)*q/(1-q))*
        (avg w (fun i=>f i^q))^((1-(15/2:ℝ)*q)/(1-q)) := by
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let a := (13/2:ℝ)*q/(1-q)
  let b := (1-(15/2:ℝ)*q)/(1-q)
  have hden : 0<1-q := by linarith
  have ha : 0<a := by dsimp [a]; exact div_pos (by positivity) hden
  have hb : 0<b := by
    dsimp [b]
    exact div_pos (by linarith) hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hexp : a+q*b=(15/2:ℝ)*q := by dsimp [a,b]; field_simp; ring
  have hA : 0≤A := avg_nonneg _ _ hw hf
  have hB : 0≤B := avg_nonneg _ _ hw (fun i=>Real.rpow_nonneg (hf i) _)
  by_cases hA0 : A=0
  · rw [avg_rpow_zero w f hw hf ((15/2:ℝ)*q) (by positivity) hA0]
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAp : 0<A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBp : 0<B := by
    by_contra! H
    have hB0 : B=0 := le_antisymm H hB
    have H' := avg_rpow_zero w (fun i=>f i^q) hw (fun i=>Real.rpow_nonneg (hf i) _) (1/q) (by positivity) hB0
    have HR (i : ι) : (f i^q)^(1/q:ℝ)=f i := by
      rw [←Real.rpow_mul (hf i),show q*(1/q)=1 by field_simp]
      exact Real.rpow_one _
    simp_rw [HR] at H'
    exact hA0 H'
  let F := fun i => f i/A
  let G := fun i => f i^q/B
  have hF : ∀ i,0≤F i := fun i=>div_nonneg (hf i) hA
  have hG : ∀ i,0≤G i := fun i=>div_nonneg (Real.rpow_nonneg (hf i) _) hB
  have hFavg : avg w F=1 := by
    unfold F avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hA0
  have hGavg : avg w G=1 := by
    unfold G avg
    simp_rw [←mul_div_assoc,←sum_div]
    exact div_self hBp.ne'
  have H (i : ι) := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hF i) (hG i) hab
  have H' := avg_mono w _ _ hw H
  rw [avg_add,avg_scale,avg_scale,hFavg,hGavg] at H'
  simp only [mul_one,hab] at H'
  have hpoint (i : ι) : f i^((15/2:ℝ)*q)=(A^a*B^b)*(F i^a*G i^b) := by
    unfold F G
    rw [Real.div_rpow (hf i) hA,Real.div_rpow (Real.rpow_nonneg (hf i) _) hB,
      ←Real.rpow_mul (hf i)]
    rw [←hexp,Real.rpow_add_of_nonneg (hf i) ha.le (mul_nonneg hq.le hb.le)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hAp a), ne_of_gt (Real.rpow_pos_of_pos hBp b)]
  rw [show avg w (fun i=>f i^((15/2:ℝ)*q))=(A^a*B^b)*avg w (fun i=>F i^a*G i^b) by
    simp_rw [hpoint]; exact avg_scale _ _ _]
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) H'

theorem lp15half_const (w : ι→ℝ) (c : ℝ) (hc : 0≤c) (hs : ∑ i,w i=1) :
    lp15half w (fun _=>c)=c := by
  unfold lp15half
  rw [avg_const _ _ hs,←Real.rpow_mul hc]
  norm_num

theorem tensorMoments (w₁ : ι→ℝ) (w₂ : κ→ℝ) (v : υ→ℝ)
    (f : ι→κ→ℝ) (g : υ→κ→ℝ) (out : υ→ℝ)
    (C₁ C₂ e₁ e₂ : ℝ)
    (hw₁ : ∀ i,0≤w₁ i) (hw₂ : ∀ i,0≤w₂ i) (hv : ∀ j,0≤v j)
    (hs₂ : ∑ i,w₂ i=1) (hsv : ∑ j,v j=1)
    (hf : ∀ i k,0≤f i k) (hg : ∀ j k,0≤g j k)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : ∀ k,C₁*lp15half w₁ (fun i=>f i k) ≤ avg v (fun j=>g j k)+e₁)
    (h₂ : ∀ j,C₂*lp15half w₂ (g j) ≤ out j+e₂) :
    C₁*C₂*lp15half w₂ (fun k=>lp15half w₁ (fun i=>f i k)) ≤ avg v out+C₂*e₁+e₂ := by
  have hfn (k : κ) : 0≤lp15half w₁ (fun i=>f i k) := lp15half_nonneg _ _ hw₁ (fun i=>hf i k)
  have hgn (k : κ) : 0≤avg v (fun j=>g j k) := avg_nonneg _ _ hv (fun j=>hg j k)
  have H := lp15half_mono w₂ _ _ hw₂ (fun k=>mul_nonneg hC₁ (hfn k)) h₁
  rw [lp15half_scale _ _ _ hw₂ hfn hC₁] at H
  have H' := lp15half_add w₂ (fun k=>avg v (fun j=>g j k)) (fun _=>e₁) hw₂ hgn (fun _=>he₁)
  rw [lp15half_const _ _ he₁ hs₂] at H'
  have HM := lp15half_mixed w₂ v g hw₂ hv hg
  have H₁ : C₁*lp15half w₂ (fun k=>lp15half w₁ (fun i=>f i k)) ≤ avg v (fun j=>lp15half w₂ (g j))+e₁ :=
    H.trans (H'.trans (add_le_add_left HM _))
  have H₂ := avg_mono v _ _ hv h₂
  rw [avg_scale,avg_add,avg_const _ _ hsv] at H₂
  nlinarith only [mul_le_mul_of_nonneg_left H₁ hC₂,H₂]

theorem tailChannelMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (hidden : Finset υ) (f : ι→ℝ) (q : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i) (hsK : ∀ j,∑ i,K j i=1)
    (hpres : ∀ i,∑ j,v j*K j i=w i)
    (hhidden : ∀ j∈hidden,∀ i,K j i=w i)
    (hprob : 1-1/11≤∑ j∈hidden,v j)
    (hf : ∀ i,0≤f i) (hq : 0<q) (hq' : q≤1/64) :
    lp15half w (fun i=>f i^q) ≤ avg v (fun j=>(avg (K j) f)^q) := by
  classical
  let A := avg w f
  let B := avg w (fun i=>f i^q)
  let C := avg w (fun i=>f i^((15/2:ℝ)*q))
  let r := 1-∑ j∈hidden,v j
  have hr : 0≤r := by
    unfold r
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ hidden) (fun j _ _=>hv j)
    rw [hsv] at H
    linarith
  have hr' : r≤1/11 := by dsimp [r]; linarith
  have HA := avg_nonneg w f hw hf
  have HB : 0≤B := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) q)
  have HC : 0≤C := avg_nonneg w _ hw (fun i=>Real.rpow_nonneg (hf i) ((15/2:ℝ)*q))
  have hB' := avg_rpow_jensen w f hw hsw hf q hq.le (by linarith)
  have H := eraseMoment q A B C r hq hq' HA HB HC hB' hr hr' (avg_interpolate w f hw hsw hf q hq hq')
  have H' : lp15half w (fun i=>f i^q)=C^(2/15:ℝ) := by
    unfold lp15half C
    simp_rw [←Real.rpow_mul (hf _),mul_comm q (15/2:ℝ)]
  rw [H']
  apply H.trans
  have hprobEq : ∑ j∈hidden,v j=1-r := by dsimp [r]; ring
  have hprobRem : ∑ j∈univ\hidden,v j=r := by
    have H := sum_sdiff (subset_univ hidden) (f:=v)
    rw [hsv] at H
    dsimp [r]
    linarith
  have hsplit : avg v (fun j=>(avg (K j) f)^q)=
      (∑ j∈hidden,v j*(avg (K j) f)^q)+∑ j∈univ\hidden,v j*(avg (K j) f)^q := by
    unfold avg
    rw [←sum_sdiff (subset_univ hidden)]
    ring
  rw [hsplit]
  have hmain : (∑ j∈hidden,v j*(avg (K j) f)^q)=(1-r)*A^q := by
    calc
      _ = ∑ j∈hidden,v j*A^q := by
        apply sum_congr rfl
        intro j hj
        have h := funext (hhidden j hj)
        rw [h]
      _ = _ := by rw [←sum_mul,hprobEq]
  rw [hmain]
  -- For the revealed observations, an upper bound on the total input moment
  -- is the average moment over all observed fibers by preservation.
  have hp (j : υ) : avg (K j) (fun i=>f i^q)≤(avg (K j) f)^q :=
    avg_rpow_jensen _ _ (hK j) (hsK j) hf q hq.le (by linarith)
  have hpres' : ∑ j,v j*avg (K j) (fun i=>f i^q)=B := by
    unfold avg B
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hpres]
    rfl
  have hhidden' : ∑ j∈hidden,v j*avg (K j) (fun i=>f i^q)=(1-r)*B := by
    calc
      _ = ∑ j∈hidden,v j*B := by
        apply sum_congr rfl
        intro j hj
        rw [funext (hhidden j hj)]
      _ = _ := by rw [←sum_mul,hprobEq]
  have hrem' : ∑ j∈univ\hidden,v j*avg (K j) (fun i=>f i^q)=r*B := by
    have HH := sum_sdiff (subset_univ hidden) (f:=fun j=>v j*avg (K j) (fun i=>f i^q))
    rw [hpres',hhidden'] at HH
    linarith
  have HH := sum_le_sum (s:=univ\hidden) (fun j _=>mul_le_mul_of_nonneg_left (hp j) (hv j))
  rw [hrem'] at HH
  linarith

theorem levelMoment (w : ι→ℝ) (v : υ→ℝ) (z : ι→ℝ) (o : υ→ℝ)
    (m : ℕ) (hm : 0<m) (C e d : ℝ)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hz : ∀ i,0≤z i) (hz' : ∀ i,z i≤1) (ho : ∀ j,0≤o j)
    (hC : 0≤C) (he : 0≤e) (hd : 0<d)
    (G : ℕ→υ→ℝ) (hG : ∀ j y,G j y=0 ∨ G j y=1)
    (hlevel : ∀ j∈range m,∀ y,G j y=1→(j:ℝ)/(m:ℝ)≤o y/d)
    (hhigh : ∀ j∈range m, C*lp15half w (fun i=>if (j:ℝ)/(m:ℝ)<z i then 1 else 0)
      ≤ avg v (G j)+e) :
    d*C*lp15half w z≤avg v o+d*e+2*d/(m:ℝ) := by
  classical
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  let F := fun (j : ℕ) i => if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let S := fun i=>∑ j∈range m,F j i
  have hF : ∀ j i,0≤F j i := by intro j i; dsimp [F]; split <;> norm_num
  have hS : ∀ i,0≤S i := fun i=>sum_nonneg (fun j _=>hF j i)
  have hS' : ∀ i,z i≤(1/(m:ℝ))*S i := by
    intro i
    have HH := levelCount_lower m hm (z i) (hz' i)
    change (m:ℝ)*z i≤S i at HH
    field_simp
    nlinarith
  have H₁ := lp15half_mono w z _ hw hz hS'
  rw [lp15half_scale _ _ _ hw hS (by positivity)] at H₁
  have HH := lp15half_sums w F (range m) hw hF
  have H₂ := H₁.trans (mul_le_mul_of_nonneg_left HH (by positivity : 0≤1/(m:ℝ)))
  have Hhigh := sum_le_sum (s:=range m) hhigh
  change (∑ j∈range m,C*lp15half w (F j))≤∑ j∈range m,(avg v (G j)+e) at Hhigh
  rw [←mul_sum,sum_add_distrib] at Hhigh
  simp only [sum_const,card_range,nsmul_eq_mul] at Hhigh
  have H₃ : C*lp15half w z≤(1/(m:ℝ))*(∑ j∈range m,avg v (G j))+e := by
    have H₄ := mul_le_mul_of_nonneg_left H₂ hC
    field_simp at H₄ ⊢
    nlinarith only [H₄,Hhigh]
  have hsum (y : υ) : (∑ j∈range m,G j y)≤(m:ℝ)*(o y/d)+2 := by
    have Hsum : (∑ j∈range m,G j y)≤levelCount m (o y/d+1/(m:ℝ)) := by
      unfold levelCount
      apply sum_le_sum
      intro j hj
      rcases hG j y with h|h
      · rw [h]; split <;> norm_num
      · have H := hlevel j hj y h
        have H' : (j:ℝ)/(m:ℝ)<o y/d+1/(m:ℝ) := by linarith [show 0<1/(m:ℝ) by positivity]
        rw [h, if_pos H']
    have H := Hsum.trans (levelCount_upper m hm _ (add_nonneg (div_nonneg (ho y) hd.le) (by positivity)))
    have hcancel : (m:ℝ)*(o y/d+1/(m:ℝ))=(m:ℝ)*(o y/d)+1 := by field_simp
    linarith only [H,hcancel]
  have Hsum := avg_mono v _ _ hv hsum
  have Hleft : avg v (fun y=>∑ j∈range m,G j y)=∑ j∈range m,avg v (G j) := by
    unfold avg; simp_rw [mul_sum]; rw [sum_comm]
  rw [Hleft,avg_add,avg_const _ _ hsv] at Hsum
  have Hright : avg v (fun y=>(m:ℝ)*(o y/d))=(m:ℝ)/d*avg v o := by
    have HH (y : υ) : (m:ℝ)*(o y/d)=((m:ℝ)/d)*o y := by ring
    simp_rw [HH]
    exact avg_scale _ _ _
  rw [Hright] at Hsum
  have H₄ := mul_le_mul_of_nonneg_left H₃ hd.le
  have H₅ := mul_le_mul_of_nonneg_left Hsum (show 0≤d/(m:ℝ) by positivity)
  field_simp at H₄ H₅ ⊢
  nlinarith only [mul_le_mul_of_nonneg_left H₄ hd.le,H₅]

theorem supportToMoment (w : ι→ℝ) (v : υ→ℝ) (K : υ→ι→ℝ)
    (f : ι→ℝ) (q δ C e : ℝ) (m : ℕ) (hm : 0<m)
    (hw : ∀ i,0≤w i) (hsw : ∑ i,w i=1)
    (hv : ∀ j,0≤v j) (hsv : ∑ j,v j=1)
    (hK : ∀ j i,0≤K j i)
    (hf : ∀ i,0≤f i) (hf' : ∀ i,f i≤1)
    (hq : 0<q) (hδ : 0<δ) (hC : 0≤C) (he : 0≤e)
    (hhigh : ∀ E : ι→ℝ, (∀ i,E i=0 ∨ E i=1) →
      C*(avg w E)^(2/15:ℝ) ≤ avg v (fun j=>if δ<avg (K j) E then 1 else 0)+e) :
    δ^q*C*lp15half w (fun i=>f i^q)≤avg v (fun j=>(avg (K j) f)^q)+δ^q*e+2*δ^q/(m:ℝ) := by
  classical
  let z := fun i=>f i^q
  let o := fun j=>(avg (K j) f)^q
  let d := δ^q
  let F := fun (j:ℕ) i=>if (j:ℝ)/(m:ℝ)<z i then (1:ℝ) else 0
  let G := fun (j:ℕ) y=>if δ<avg (K y) (F j) then (1:ℝ) else 0
  have hz : ∀ i,0≤z i := fun i=>Real.rpow_nonneg (hf i) _
  have hz' : ∀ i,z i≤1 := fun i=>by
    unfold z
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (hf i) (hf' i) hq.le
  have ho : ∀ j,0≤o j := fun j=>Real.rpow_nonneg (avg_nonneg _ _ (hK j) hf) _
  have hd : 0<d := Real.rpow_pos_of_pos hδ _
  have hG : ∀ j y,G j y=0 ∨ G j y=1 := fun j y=>by unfold G; split <;> simp
  have hlevel (j : ℕ) (hj : j∈range m) (y : υ) (hh : G j y=1) :
      (j:ℝ)/(m:ℝ)≤o y/d := by
    have ht : 0≤(j:ℝ)/(m:ℝ) := by positivity
    let t := (j:ℝ)/(m:ℝ)
    have ht' : 0≤t^(1/q:ℝ) := Real.rpow_nonneg ht _
    have hroot : (t^(1/q:ℝ))^q=t := by
      rw [←Real.rpow_mul ht,show (1/q)*q=1 by field_simp,Real.rpow_one]
    have hyy : δ<avg (K y) (F j) := by
      dsimp [G] at hh
      split at hh
      · assumption
      · norm_num at hh
    have hlow (i : ι) : t^(1/q:ℝ)*F j i ≤ f i := by
      unfold F
      split
      · have H : t<(f i)^q := by assumption
        rw [mul_one]
        apply (Real.rpow_le_rpow_iff ht' (hf i) hq).mp
        rw [hroot]
        exact H.le
      · simp [hf i]
    have hl := avg_mono (K y) _ f (hK y) hlow
    rw [avg_scale] at hl
    have hlo : δ*t^(1/q:ℝ)≤avg (K y) f := by
      nlinarith only [hl,mul_le_mul_of_nonneg_left hyy.le ht']
    have HP := Real.rpow_le_rpow (mul_nonneg hδ.le ht') hlo hq.le
    rw [Real.mul_rpow hδ.le ht',hroot] at HP
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using HP)
  have hhi (j : ℕ) (_hj : j∈range m) :
      C*lp15half w (F j)≤avg v (G j)+e := by
    have H := hhigh (F j) (fun i=>by unfold F; split <;> simp)
    have HE : lp15half w (F j)=(avg w (F j))^(2/15:ℝ) := by
      unfold lp15half F
      simp only [ite_pow,Real.one_rpow,Real.zero_rpow (by norm_num : (15/2:ℝ)≠0)]
    rw [HE]
    exact H
  exact levelMoment w v z o m hm C e d hw hsw hv hsv hz hz' ho hC he hd G hG hlevel hhi

end
theorem linearRootBound (A b x y : ℝ) (hA : 0≤A) (hb : 0≤b) (hx : 0≤x)
    (hy : 0<y) (hxy : x≤y) (hs : (13/2:ℝ)*b*y≤A) :
    (A+b*y)*(x/y)^(2/15:ℝ) ≤ A+b*x := by
  have H := Real.geom_mean_le_arith_mean2_weighted (by norm_num : 0≤(13/15:ℝ))
    (by norm_num : 0≤(2/15:ℝ)) (by norm_num : 0≤(1:ℝ)) (div_nonneg hx hy.le)
    (by norm_num : (13/15:ℝ)+2/15=1)
  simp only [Real.one_rpow,one_mul,mul_one] at H
  have H' := mul_le_mul_of_nonneg_left H (show 0≤A+b*y by positivity)
  have H'' : (A+b*y)*(13/15+(2/15)*(x/y)) ≤ A+b*x := by
    apply (le_of_mul_le_mul_right ?_ hy)
    have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)
    field_simp
    nlinarith only [h]
  exact H'.trans H''

theorem fifteenthRootCompare (A B x y : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hx : 0<x) (hy : 0<y) (h : A^15*y^2≤B^15*x^2) :
    A*(y/x)^(2/15:ℝ) ≤ B := by
  apply (Real.rpow_le_rpow_iff (by positivity) hB (by norm_num : (0:ℝ)<15)).mp
  rw [Real.mul_rpow hA (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
    ←Real.rpow_mul (div_nonneg hy.le hx.le)]
  norm_num [Real.rpow_natCast] at *
  rw [div_pow,←mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0<x^2)).2 h

theorem rootFromEndpoint (A b x y t h₀ : ℝ) (hA : 0≤A) (hb : 0≤b)
    (hx : 0≤x) (hy : 0<y) (hxy : x≤y) (hs : (13/2:ℝ)*b*y≤A)
    (ht : 0<t) (hh : 0≤h₀) (hc : h₀^15*y^2 ≤ (A+b*y)^15*t^2) :
    h₀*(x/t)^(2/15:ℝ) ≤ A+b*x := by
  have H := fifteenthRootCompare h₀ (A+b*y) t y hh (by positivity) ht hy hc
  have H' := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hx hy.le) (2/15:ℝ))
  rw [mul_assoc,←Real.mul_rpow (div_nonneg hy.le ht.le) (div_nonneg hx hy.le)] at H'
  have he : y/t*(x/y)=x/t := by field_simp
  rw [he] at H'
  exact H'.trans (linearRootBound A b x y hA hb hx hy hxy hs)

theorem binaryRoot (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤8)
    (hxy : x≤(m:ℝ)/8) :
    (3/4:ℝ)*(x/(1/2))^(2/15:ℝ) ≤ binaryA m+x/16 := by
  have hy : 0<(m:ℝ)/8 := by positivity
  have H := rootFromEndpoint (binaryA m) (1/16) x ((m:ℝ)/8) (1/2) (3/4)
    (by unfold binaryA; positivity) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [binaryA])
    (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [binaryA])
  convert H using 1 <;> ring

theorem prime3Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤3)
    (hxy : x≤(m:ℝ)/3) :
    (7/9:ℝ)*(x/(1/3))^(2/15:ℝ) ≤ primeA 3 m+x/9 := by
  have hy : 0<(m:ℝ)/3 := by positivity
  have H := rootFromEndpoint (primeA 3 m) (1/9) x ((m:ℝ)/3) (1/3) (7/9)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime5Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤5)
    (hxy : x≤(m:ℝ)/5) :
    (23/25:ℝ)*(x/(3/5))^(2/15:ℝ) ≤ primeA 5 m+x/25 := by
  have hy : 0<(m:ℝ)/5 := by positivity
  have H := rootFromEndpoint (primeA 5 m) (1/25) x ((m:ℝ)/5) (3/5) (23/25)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem prime7Root (x : ℝ) (m : ℕ) (hx : 0≤x) (hm : 1≤m) (hm' : m≤7)
    (hxy : x≤(m:ℝ)/7) :
    (48/49:ℝ)*(x/(6/7))^(2/15:ℝ) ≤ primeA 7 m+x/49 := by
  have hy : 0<(m:ℝ)/7 := by positivity
  have H := rootFromEndpoint (primeA 7 m) (1/49) x ((m:ℝ)/7) (6/7) (48/49)
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) hx hy hxy
    (by interval_cases m <;> norm_num [primeA]) (by norm_num) (by norm_num)
    (by interval_cases m <;> norm_num [primeA])
  convert H using 1 <;> ring

theorem binaryHigh (e : ℕ) [NeZero (2^e)] (he : 4≤e)
    (f : ZMod (2^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (2^e)) f-δ) :
    (3/4:ℝ)*(y/(1/2))^(2/15:ℝ)≤highMean (2^e) f δ := by
  let m := ⌈8*y⌉₊
  have hm : 1≤m := Nat.one_le_ceil_iff.2 (by positivity)
  have hm' : m≤8 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
  have hmy : y≤(m:ℝ)/8 := by
    have H := Nat.le_ceil (8*y)
    dsimp [m]; linarith
  have h₁ : ⌈y⌉₊=1 := by
    have H : 1≤⌈y⌉₊ := Nat.one_le_ceil_iff.2 hy₀
    have H' : ⌈y⌉₊≤1 := Nat.ceil_le.2 (by simpa using hy₁)
    omega
  have h₂ : (m+3)/4≤⌈2*y⌉₊ := by
    have H := ceil_scaled 4 2 y
    change m≤4*⌈2*y⌉₊ at H
    omega
  have h₃ : (m+1)/2≤⌈4*y⌉₊ := by
    have H := ceil_scaled 2 4 y
    change m≤2*⌈4*y⌉₊ at H
    omega
  have H := highMean_levels 2 e 4 (by decide) he f hf hf' δ y hδ hy
  norm_num [sum_range_succ,h₁] at H
  have R := binaryRoot y m hy₀.le hm hm' hmy
  unfold binaryA at R
  push_cast at R
  have h₂' : (((m+3)/4:ℕ):ℝ)≤(⌈2*y⌉₊:ℝ) := by exact_mod_cast h₂
  have h₃' : (((m+1)/2:ℕ):ℝ)≤(⌈4*y⌉₊:ℝ) := by exact_mod_cast h₃
  dsimp [m] at R h₂' h₃'
  linarith only [R,H,h₂',h₃']
theorem primeTail (p e : ℕ) (hp : p.Prime) (hp' : 11≤p)
    [NeZero (p^(e+1))]
    (f : ZMod (p^(e+1))→ℝ) (hf : ∀ i,0≤f i)
    (q : ℝ) (hq : 0<q) (hq' : q≤1/64) :
    lp15half (uniform (p^(e+1))) (fun i=>f i^q) ≤
      avg (profileUniform (p^(e+1))) (fun j=>(cyclicAvg (p^(e+1)) f j.1 j.2)^q) := by
  classical
  let L := p^(e+1)
  have hL : 0<L := by dsimp [L]; positivity
  have Hprob : 1-1/11≤∑ j∈unitProfiles L,profileUniform L j := by
    simp only [profileUniform,sum_const,nsmul_eq_mul,unitProfiles_card]
    have hp0 : 0<(p:ℝ) := by positivity
    have hpR : (11:ℝ)≤p := by exact_mod_cast hp'
    have heq : ((L.totient*L:ℕ):ℝ)*(1/(L:ℝ)^2)=1-1/(p:ℝ) := by
      dsimp [L]
      rw [Nat.totient_prime_pow_succ hp]
      push_cast
      rw [Nat.cast_sub hp.one_lt.le,pow_succ (↑p:ℝ) e]
      field_simp
      <;> ring
    rw [heq]
    have H := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11) hpR
    linarith
  have H := tailChannelMoment (uniform L) (profileUniform L) (orbitK L)
    (unitProfiles L) f q (fun i=>by unfold uniform; positivity) (uniform_sum L)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum L)
    (orbitK_nonneg L) (orbitK_normal L) (orbitK_preserve L)
    (fun j hj i=>orbitK_unit L j (by simpa [unitProfiles] using hj) i) Hprob hf hq hq'
  simpa only [avg_orbitK] using H

theorem lp15half_uniform_crt (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (f : ZMod (m*n)→ℝ) (hf : ∀ x,0≤f x) :
    let E := ZMod.chineseRemainder h
    lp15half (uniform (m*n)) f =
      lp15half (uniform n) (fun y=>lp15half (uniform m) (fun x=> f (E.symm (x,y)))) := by
  dsimp only
  unfold lp15half
  rw [avg_uniform_crt m n h,avg_comm]
  congr 1
  apply congrArg (avg (uniform n))
  funext y
  rw [←Real.rpow_mul (avg_nonneg _ _ (fun i=>by unfold uniform; positivity)
    (fun i=>Real.rpow_nonneg (hf _) _))]
  norm_num

def HasMoment (L : ℕ) [NeZero L] (q C e : ℝ) : Prop :=
  ∀ f : ZMod L→ℝ, (∀ i,0≤f i) → (∀ i,f i≤1) →
    C*lp15half (uniform L) (fun i=>f i^q)≤
      avg (profileUniform L) (fun j=>(cyclicAvg L f j.1 j.2)^q)+e

theorem crtMoments (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) (q C₁ C₂ e₁ e₂ : ℝ)
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂) (he₁ : 0≤e₁)
    (h₁ : HasMoment m q C₁ e₁) (h₂ : HasMoment n q C₂ e₂) :
    HasMoment (m*n) q (C₁*C₂) (C₂*e₁+e₂) := by
  classical
  intro f hf hf'
  let E := ZMod.chineseRemainder h
  let z := fun (x : ZMod m) (y : ZMod n)=> f (E.symm (x,y))^q
  let G := fun (a : ZMod m×ZMod m) (y : ZMod n)=>
    cyclicAvg m (fun x=>f (E.symm (x,y))) a.1 a.2
  let g := fun a y=>G a y^q
  let o := fun a => avg (profileUniform n) (fun b=>(cyclicAvg n (G a) b.1 b.2)^q)
  have hG (a : ZMod m×ZMod m) (y : ZMod n) : 0≤G a y :=
    cyclicAvg_nonneg _ _ (fun x=>hf _) _ _
  have hG' (a : ZMod m×ZMod m) (y : ZMod n) : G a y≤1 :=
    cyclicAvg_le_one _ _ (fun x=>hf' _) _ _
  have H₁ (y : ZMod n) :
      C₁*lp15half (uniform m) (fun x=>z x y)≤avg (profileUniform m) (fun a=>g a y)+e₁ :=
    h₁ (fun x=>f (E.symm (x,y))) (fun x=>hf _) (fun x=>hf' _)
  have H₂ (a : ZMod m×ZMod m) :
      C₂*lp15half (uniform n) (g a)≤o a+e₂ := h₂ (G a) (hG a) (hG' a)
  have H := tensorMoments (uniform m) (uniform n) (profileUniform m)
    z g o C₁ C₂ e₁ e₂
    (fun i=>by unfold uniform; positivity) (fun i=>by unfold uniform; positivity)
    (fun j=>by unfold profileUniform; positivity)
    (uniform_sum n) (profileUniform_sum m)
    (fun i k=>Real.rpow_nonneg (hf _) _) (fun j k=>Real.rpow_nonneg (hG j k) _)
    hC₁ hC₂ he₁ H₁ H₂
  have HL : lp15half (uniform (m*n)) (fun i=>f i^q)=
       lp15half (uniform n) (fun y=>lp15half (uniform m) (fun x=>z x y)) :=
    lp15half_uniform_crt m n h _ (fun i=>Real.rpow_nonneg (hf i) _)
  have HR : avg (profileUniform (m*n)) (fun j=>(cyclicAvg (m*n) f j.1 j.2)^q)
      = avg (profileUniform m) o := by
    rw [avg_profile_crt m n h]
    apply congrArg (avg (profileUniform m))
    funext a
    unfold o
    apply congrArg (avg (profileUniform n))
    funext b
    rw [cyclicAvg_crt_comm m n h]
    dsimp [E,G]
    simp
  rw [HL,HR]
  linarith only [H]

theorem momentOne (q : ℝ) : HasMoment 1 q 1 0 := by
  intro f hf hf'
  have he (i : ZMod 1) : i=0 := Subsingleton.elim _ _
  have he' (j : ZMod 1×ZMod 1) : j=(0,0) := Subsingleton.elim _ _
  unfold lp15half avg uniform profileUniform cyclicAvg
  simp only [he,he']
  simp only [Nat.cast_one,one_pow,div_one,one_mul,add_zero,zero_mul,sum_const,card_univ,
    ZMod.card,Fintype.card_prod,one_nsmul,Nat.one_mul]
  rw [←Real.rpow_mul (Real.rpow_nonneg (hf 0) _)]
  norm_num

theorem allTail (L : ℕ) [NeZero L] (q : ℝ) (hq : 0<q) (hq' : q≤1/64)
    (hL : ∀ p, p.Prime → p∣L → 11≤p) :
    HasMoment L q 1 0 := by
  let M : ℕ→Prop := fun n=>∀ hn : n≠0,
    (∀ p, p.Prime→p∣n→11≤p) → @HasMoment n ⟨hn⟩ q 1 0
  have H (n : ℕ) : M n := by
    apply Nat.recOnPosPrimePosCoprime (motive:=M) ?_ ?_ ?_ ?_ n
    · intro p e hp he hpn H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      letI : NeZero (p^(k+1)) := ⟨hpn⟩
      have hp' := H p hp (by exact dvd_pow_self p (Nat.succ_ne_zero k))
      intro f hf hf'
      simpa using primeTail p k hp hp' f hf q hq hq'
    · intro hn
      exact (hn rfl).elim
    · intro hn H
      exact momentOne q
    · intro a b ha hb hab hA hB hAB H
      letI : NeZero a := ⟨by omega⟩
      letI : NeZero b := ⟨by omega⟩
      letI : NeZero (a*b) := ⟨hAB⟩
      have HA := hA (NeZero.ne a) (fun p hp hpa=>H p hp (hpa.trans (dvd_mul_right a b)))
      have HB := hB (NeZero.ne b) (fun p hp hpb=>H p hp (hpb.trans (dvd_mul_left b a)))
      simpa using crtMoments a b hab q 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) HA HB
  exact H L (NeZero.ne L) hL

noncomputable def smallMass (p : ℕ) : ℝ :=
  if p=2 then 1/2 else if p=3 then 1/3 else if p=5 then 3/5 else 6/7

noncomputable def smallHit (p : ℕ) : ℝ :=
  if p=2 then 3/4 else if p=3 then 7/9 else if p=5 then 23/25 else 48/49

noncomputable def smallC (p : ℕ) : ℝ := smallHit p*(1/smallMass p)^(2/15:ℝ)

theorem smallMass_pos (p : ℕ) : 0<smallMass p := by
  unfold smallMass; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num

theorem smallC_nonneg (p : ℕ) : 0≤smallC p := by
  unfold smallC
  apply mul_nonneg
  · unfold smallHit; split <;> norm_num <;> split <;> norm_num <;> split <;> norm_num
  · exact Real.rpow_nonneg (by positivity [smallMass_pos p]) _

theorem smallHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ y : ℝ) (hδ : 0≤δ) (hy₀ : 0<y) (hy₁ : y≤1)
    (hy : y≤avg (uniform (p^e)) f-δ) :
    smallC p*y^(2/15:ℝ)≤highMean (p^e) f δ := by
  unfold smallC
  rw [mul_assoc,←Real.mul_rpow (by positivity [smallMass_pos p]) hy₀.le]
  rw [one_div_mul_eq_div]
  rcases hp with rfl|rfl|rfl|rfl
  · simpa [smallMass,smallHit] using binaryHigh e he f hf hf' δ y hδ hy₀ hy₁ hy
  · have H := oddHigh 3 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈3*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈3*y⌉₊≤3 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈3*y⌉₊:ℝ)/3 := by linarith only [Nat.le_ceil (3*y)]
    exact (by simpa [smallMass,smallHit] using (prime3Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 5 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈5*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈5*y⌉₊≤5 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈5*y⌉₊:ℝ)/5 := by linarith only [Nat.le_ceil (5*y)]
    exact (by simpa [smallMass,smallHit] using (prime5Root y _ hy₀.le hm hm' hy').trans H)
  · have H := oddHigh 7 e (by decide) (by omega) f hf hf' δ y hδ hy₀ hy₁ hy
    norm_num at H
    have hm : 1≤⌈7*y⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have hm' : ⌈7*y⌉₊≤7 := Nat.ceil_le.2 (by norm_num; linarith only [hy₁])
    have hy' : y≤(⌈7*y⌉₊:ℝ)/7 := by linarith only [Nat.le_ceil (7*y)]
    exact (by simpa [smallMass,smallHit] using (prime7Root y _ hy₀.le hm hm' hy').trans H)

theorem robustHigh (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (f : ZMod (p^e)→ℝ) (hf : ∀ x,0≤f x) (hf' : ∀ x,f x≤1)
    (δ : ℝ) (hδ : 0≤δ) :
    smallC p*(avg (uniform (p^e)) f)^(2/15:ℝ)≤
      highMean (p^e) f δ+smallC p*δ^(2/15:ℝ) := by
  let x := avg (uniform (p^e)) f
  have hx : 0≤x := avg_nonneg _ _ (fun i=>by unfold uniform; positivity) hf
  have hx' : x≤1 := by
    have H := avg_mono (uniform (p^e)) f (fun _=>1) (fun i=>by unfold uniform; positivity) hf'
    rw [avg_const _ _ (uniform_sum (p^e))] at H
    exact H
  change smallC p*x^(2/15:ℝ)≤_
  by_cases h : x≤δ
  · have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by norm_num : 0≤(2/15:ℝ))) (smallC_nonneg p)
    linarith only [H,highMean_nonneg (p^e) f δ]
  · have hxy : 0<x-δ := by linarith
    have H := smallHigh p e hp he f hf hf' δ (x-δ) hδ hxy (by linarith) (by rfl)
    have R := Real.rpow_add_le_add_rpow hxy.le hδ (by norm_num : 0≤(2/15:ℝ)) (by norm_num : (2/15:ℝ)≤1)
    rw [sub_add_cancel] at R
    have HR := mul_le_mul_of_nonneg_left R (smallC_nonneg p)
    linarith only [HR,H]

noncomputable def momentC (p : ℕ) (δ q : ℝ) : ℝ := δ^q*smallC p

noncomputable def momentE (p : ℕ) (δ q : ℝ) (m : ℕ) : ℝ :=
  δ^q*(smallC p*δ^(2/15:ℝ))+2*δ^q/(m:ℝ)

theorem smallMoment (p e : ℕ) [NeZero (p^e)] (hp : p=2∨p=3∨p=5∨p=7) (he : 4≤e)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m) :
    HasMoment (p^e) q (momentC p δ q) (momentE p δ q m) := by
  intro f hf hf'
  have H := supportToMoment (uniform (p^e)) (profileUniform (p^e)) (orbitK (p^e))
    f q δ (smallC p) (smallC p*δ^(2/15:ℝ)) m hm
    (fun i=>by unfold uniform; positivity) (uniform_sum _)
    (fun j=>by unfold profileUniform; positivity) (profileUniform_sum _)
    (orbitK_nonneg _) hf hf' hq hδ (smallC_nonneg p)
    (mul_nonneg (smallC_nonneg p) (Real.rpow_nonneg hδ.le _))
    (fun E hE=>by
      have H' := robustHigh p e hp he E
        (fun i=>by rcases hE i with h|h <;> simp [h])
        (fun i=>by rcases hE i with h|h <;> simp [h])
        δ hδ.le
      simpa [highMean,avg_orbitK] using H')
  simp only [avg_orbitK] at H
  unfold momentC momentE
  linarith only [H]

theorem momentC_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) : 0≤momentC p δ q :=
  mul_nonneg (Real.rpow_nonneg hδ _) (smallC_nonneg p)

theorem momentE_nonneg (p : ℕ) (δ q : ℝ) (hδ : 0≤δ) (m : ℕ) : 0≤momentE p δ q m := by
  unfold momentE
  positivity [smallC_nonneg p,Real.rpow_nonneg hδ q,Real.rpow_nonneg hδ (2/15:ℝ)]

theorem attachSmall (n p : ℕ) [NeZero n] (hp : p.Prime)
    (hp' : p=2∨p=3∨p=5∨p=7) (he : 4≤n.factorization p)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (m : ℕ) (hm : 0<m)
    (C E : ℝ) (hC : 0≤C)
    (H : @HasMoment (ordCompl[p] n) ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩ q C E) :
    HasMoment n q (momentC p δ q*C) (C*momentE p δ q m+E) := by
  let e := n.factorization p
  let M := ordCompl[p] n
  have hp0 : 0<p := hp.pos
  letI : NeZero (p^e) := ⟨by positivity⟩
  letI : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  letI : NeZero (p^e*M) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hc : (p^e).Coprime M := (Nat.coprime_ordCompl hp (NeZero.ne n)).pow_left _
  have H₁ := smallMoment p e hp' he δ q hδ hq m hm
  have H₂ := crtMoments (p^e) M hc q (momentC p δ q) C (momentE p δ q m) E
    (momentC_nonneg p δ q hδ.le) hC (momentE_nonneg p δ q hδ.le m) H₁ H
  have heq : p^e*M=n := Nat.ordProj_mul_ordCompl_eq_self n p
  simpa only [heq] using H₂

noncomputable def combinedC (δ q : ℝ) : ℝ :=
  momentC 2 δ q*(momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))

noncomputable def combinedE (δ q : ℝ) (m : ℕ) : ℝ :=
  (momentC 3 δ q*(momentC 5 δ q*momentC 7 δ q))*momentE 2 δ q m+
  ((momentC 5 δ q*momentC 7 δ q)*momentE 3 δ q m+
  (momentC 7 δ q*momentE 5 δ q m+momentE 7 δ q m))

theorem combinedMoment (n : ℕ) [NeZero n]
    (h2 : 4≤n.factorization 2) (h3 : 4≤n.factorization 3)
    (h5 : 4≤n.factorization 5) (h7 : 4≤n.factorization 7)
    (δ q : ℝ) (hδ : 0<δ) (hq : 0<q) (hq' : q≤1/64) (m : ℕ) (hm : 0<m) :
    HasMoment n q (combinedC δ q) (combinedE δ q m) := by
  let n₂ := ordCompl[2] n
  letI : NeZero n₂ := ⟨(Nat.ordCompl_pos 2 (NeZero.ne n)).ne'⟩
  let n₃ := ordCompl[3] n₂
  letI : NeZero n₃ := ⟨(Nat.ordCompl_pos 3 (NeZero.ne n₂)).ne'⟩
  let n₅ := ordCompl[5] n₃
  letI : NeZero n₅ := ⟨(Nat.ordCompl_pos 5 (NeZero.ne n₃)).ne'⟩
  let n₇ := ordCompl[7] n₅
  letI : NeZero n₇ := ⟨(Nat.ordCompl_pos 7 (NeZero.ne n₅)).ne'⟩
  have hF2 : n₂.factorization = n.factorization.erase 2 := Nat.factorization_ordCompl n 2
  have hF3 : n₃.factorization = n₂.factorization.erase 3 := Nat.factorization_ordCompl n₂ 3
  have hF5 : n₅.factorization = n₃.factorization.erase 5 := Nat.factorization_ordCompl n₃ 5
  have hF7 : n₇.factorization = n₅.factorization.erase 7 := Nat.factorization_ordCompl n₅ 7
  have Htail : ∀ p, p.Prime→p∣n₇→11≤p := by
    intro p hp hd
    by_contra h
    have hp' : 2≤p := hp.two_le
    have hp'' : p=2∨p=3∨p=5∨p=7 := by
      interval_cases p <;> first | decide | (exfalso; exact (by decide : ¬Nat.Prime _) hp)
    have H := (Nat.Prime.dvd_iff_one_le_factorization hp (NeZero.ne n₇)).mp hd
    rcases hp'' with rfl|rfl|rfl|rfl <;> simp [hF7,hF5,hF3,hF2,Finsupp.erase_apply] at H
  have H := allTail n₇ q hq hq' Htail
  have Cpos (p : ℕ) : 0≤momentC p δ q := momentC_nonneg p δ q hδ.le
  have H7 := attachSmall n₅ 7 (by decide) (by decide)
    (by simpa [hF5,hF3,hF2,Finsupp.erase_apply] using h7)
    δ q hδ hq m hm 1 0 (by norm_num) H
  simp only [mul_one,one_mul,add_zero] at H7
  have H5 := attachSmall n₃ 5 (by decide) (by decide)
    (by simpa [hF3,hF2,Finsupp.erase_apply] using h5)
    δ q hδ hq m hm _ _ (Cpos 7) H7
  have H3 := attachSmall n₂ 3 (by decide) (by decide)
    (by simpa [hF2,Finsupp.erase_apply] using h3)
    δ q hδ hq m hm _ _ (mul_nonneg (Cpos 5) (Cpos 7)) H5
  have H2 := attachSmall n 2 (by decide) (by decide) h2 δ q hδ hq m hm _ _
    (mul_nonneg (Cpos 3) (mul_nonneg (Cpos 5) (Cpos 7))) H3
  exact H2

noncomputable def idealC : ℝ := smallC 2*(smallC 3*(smallC 5*smallC 7))

theorem momentC_limit (p : ℕ) :
    Tendsto (fun n=>momentC p (seqδ n) (seqq n)) atTop (𝓝 (smallC p)) := by
  simpa [momentC] using seq_power_limit.mul (tendsto_const_nhds (x:=smallC p))

theorem momentE_limit (p : ℕ) :
    Tendsto (fun n=>momentE p (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n=>seqδ n^(2/15:ℝ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).atBot_mul_const (by norm_num : 0<(2/15:ℝ)))
    convert H using 1
    funext n
    rw [seqδ,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    rfl
  have h : Tendsto (fun n : ℕ=>((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H := (seq_power_limit.mul ((tendsto_const_nhds (x:=smallC p)).mul hd)).add
    ((tendsto_const_nhds (x:=(2:ℝ))).mul seq_power_limit |>.mul h)
  simpa [momentE,div_eq_mul_inv,mul_assoc] using H

theorem combinedC_limit :
    Tendsto (fun n=>combinedC (seqδ n) (seqq n)) atTop (𝓝 idealC) := by
  exact (momentC_limit 2).mul ((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7)))

theorem combinedE_limit :
    Tendsto (fun n=>combinedE (seqδ n) (seqq n) n) atTop (𝓝 0) := by
  have H := (((momentC_limit 3).mul ((momentC_limit 5).mul (momentC_limit 7))).mul
    (momentE_limit 2)).add
    ((((momentC_limit 5).mul (momentC_limit 7)).mul (momentE_limit 3)).add
    (((momentC_limit 7).mul (momentE_limit 5)).add (momentE_limit 7)))
  simpa [combinedE] using H

theorem params (c ρ : ℝ) (h : 1-ρ < idealC*c^(2/15:ℝ)) :
    ∃ δ q : ℝ, ∃ m : ℕ, 0<δ ∧ 0<q ∧ q≤1/64 ∧ 0<m ∧
      1-ρ < combinedC δ q*c^(2/15:ℝ)-combinedE δ q m := by
  have H : Tendsto (fun n=>combinedC (seqδ n) (seqq n)*c^(2/15:ℝ)-combinedE (seqδ n) (seqq n) n)
      atTop (𝓝 (idealC*c^(2/15:ℝ))) := by
    simpa using (combinedC_limit.mul (tendsto_const_nhds (x:=c^(2/15:ℝ)))).sub combinedE_limit
  obtain ⟨n,hn,h'⟩ := ((eventually_ge_atTop (8:ℕ)).and (H.eventually (Ioi_mem_nhds h))).exists
  refine ⟨seqδ n,seqq n,n,Real.exp_pos _,?_,?_,by omega,h'⟩
  · unfold seqq; positivity
  · unfold seqq
    have hnR : (8:ℝ)≤n := by exact_mod_cast hn
    apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) (by norm_num)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-8)]

theorem uniformClip (L : ℕ) [NeZero L] (δ q C E : ℝ) (k : ℕ)
    (hk : 0<k) (hq : 0<q) (hC : 0≤C) (H : HasMoment L q C E)
    (f : ZMod L→ℝ) (hf : ∀ x,f x=0∨f x=1) :
    C*(avg (uniform L) f)^(2/15:ℝ)-E-(1/(k:ℝ))^q≤
      avg (profileUniform L) (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) := by
  have hf0 : ∀ x,0≤f x := fun x=>by rcases hf x with h|h <;> simp [h]
  have hf1 : ∀ x,f x≤1 := fun x=>by rcases hf x with h|h <;> simp [h]
  have hp : ∀ x,f x^q=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow hq.ne']
  have hp8 : ∀ x,f x^(15/2:ℝ)=f x := fun x=>by rcases hf x with h|h <;> simp [h,Real.zero_rpow (by norm_num : (15/2:ℝ)≠0)]
  have H₁ := H f hf0 hf1
  simp only [hp,lp15half,hp8] at H₁
  have H₂ := avg_mono (profileUniform L) (fun z=>(cyclicAvg L f z.1 z.2)^q)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)+(1/(k:ℝ))^q)
    (fun j=>by unfold profileUniform; positivity)
    (fun z=>clip_rpow _ q k (cyclicAvg_nonneg L f hf0 _ _) (cyclicAvg_le_one L f hf1 _ _) hq hk)
  rw [avg_add,avg_const _ _ (profileUniform_sum L)] at H₂
  linarith only [H₁,H₂]

theorem prefixClipBound (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(2/15:ℝ)) :
    ∃ k : ℕ, ∃ ε>0, 0<k ∧ ∀ (R : ℕ→Prop) (a : ℕ→ℕ) (J : ℕ),
      2401≤J→c≤1-ShrinkingBands.prefixDensityValue R a J→
      Thinning.clippedProfileFraction R a J k≤ρ-ε := by
  obtain ⟨δ,q,m,hδ,hq,hq',hm,H⟩ := params c ρ h
  let ε := (combinedC δ q*c^(2/15:ℝ)-combinedE δ q m-(1-ρ))/3
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨k,hk,hsmall⟩ := exists_small_power q ε hq he
  refine ⟨k,ε,he,hk,?_⟩
  intro R a J hJ hcJ
  let L := J.factorial
  letI : NeZero L := ⟨Nat.factorial_ne_zero J⟩
  have Hfac (p : ℕ) (hp : p.Prime) (hp' : p^4≤J) : 4≤L.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne L)).1 (Nat.dvd_factorial (by positivity [hp.pos]) hp')
  have Hmom := combinedMoment L (Hfac 2 (by decide) (by norm_num; omega))
    (Hfac 3 (by decide) (by norm_num; omega)) (Hfac 5 (by decide) (by norm_num; omega))
    (Hfac 7 (by decide) (by norm_num; omega)) δ q hδ hq hq' m hm
  let f := fun x : ZMod L=>if x∈Thinning.residueSet L R a J then (0:ℝ) else 1
  have hC : 0≤combinedC δ q := by
    unfold combinedC
    positivity [momentC_nonneg 2 δ q hδ.le,momentC_nonneg 3 δ q hδ.le,
        momentC_nonneg 5 δ q hδ.le,momentC_nonneg 7 δ q hδ.le]
  have Hclip := uniformClip L δ q _ _ k hk hq hC Hmom f (fun x=>by unfold f; split <;> simp)
  obtain ⟨HM,HC⟩ := prefixClipBridge R a J k
  change avg (uniform L) f=1-ShrinkingBands.prefixDensityValue R a J at HM
  rw [HM] at Hclip
  have Hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc hcJ (by norm_num : 0≤(2/15:ℝ))) hC
  change Thinning.clippedProfileFraction R a J k=1-avg (profileUniform L)
    (fun z=>min 1 ((k:ℝ)*cyclicAvg L f z.1 z.2)) at HC
  dsimp only [ε] at he hsmall ⊢
  linarith only [Hclip,Hmono,HC,he,hsmall]


#print axioms combinedMoment
#print axioms prefixClipBound
end PrimeDigit.FifteenHalf
namespace Thinning
open ShrinkingBands PrimeDigit.FifteenHalf
theorem localThinningFifteenHalfDigit (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (ρ c : ℝ) (hc : 0≤c) (h : 1-ρ < idealC*c^(2/15:ℝ))
    (hret : ∀ δ>0,∃ᶠ n in atTop,ρ-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∃ beta : ℝ, 1-c≤beta ∧
      Tendsto (prefixDensityValue (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ)) atTop (𝓝 beta) ∧
      (∀ δ>0,∀ᶠ x in atTop,beta-δ≤
        countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
          (slopeRemainder θ) Act) x) := by
  classical
  obtain ⟨beta,hβ0,hβ1,hlim,hup,hlow⟩ :=
    localThinningExactClipBound θ a b R Act hθ G K T D hsc hi hW
  obtain ⟨k,ε,he,hk,Hclip⟩ := prefixClipBound ρ c hc h
  have hβ : 1-c≤beta := by
    by_contra! hn
    let R' := fun q=>R q ∧ slopeSelected θ a b 1 0 0 q
    let η := ε/(4*(k:ℝ))
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨J0,hJ0⟩ := Metric.tendsto_atTop.mp hlim η hη
    let J := max J0 2401
    let bJ := prefixDensityValue R' (slopeRemainder θ) J
    have H := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq,abs_lt] at H
    change -η<bJ-beta ∧ bJ-beta<η at H
    have hle : bJ≤beta := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [eventually_ge_atTop J] with n hn
      exact prefixDensityMonotone R' (slopeRemainder θ) hn
    have Hc := Hclip R' (slopeRemainder θ) J (le_max_right _ _) (by linarith only [hle,hn])
    obtain ⟨n,hn1,hn2⟩ := ((hret (ε/4) (by positivity)).and_eventually
      (hup J k hk (ε/4) (by positivity))).exists
    change retainedMass θ a b R n/baseMass θ a b n≤
      clippedProfileFraction R' (slopeRemainder θ) J k+(k:ℝ)*(beta-bJ)+ε/4 at hn2
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk
    have HE : (k:ℝ)*η=ε/4 := by dsimp [η]; field_simp
    have HH := mul_le_mul_of_nonneg_left (show beta-bJ≤η by linarith only [H.1]) hkR.le
    rw [HE] at HH
    linarith only [hn1,hn2,Hc,HH,he]
  exact ⟨beta,hβ,hlim,hlow⟩

#print axioms localThinningFifteenHalfDigit
end Thinning

namespace PrimeDigit.FifteenHalf
theorem idealC_eq : idealC=(92/175:ℝ)*(35/3:ℝ)^(2/15:ℝ) := by
  unfold idealC smallC smallHit smallMass
  norm_num only [if_pos,if_neg,show (2:ℕ)≠3 by decide,show (3:ℕ)≠2 by decide,
    show (5:ℕ)≠2 by decide,show (5:ℕ)≠3 by decide,show (7:ℕ)≠2 by decide,
    show (7:ℕ)≠3 by decide,show (7:ℕ)≠5 by decide]
  calc
    _ = ((3/4:ℝ)*(7/9)*(23/25)*(48/49))*((1/(1/2:ℝ))^(2/15:ℝ)*
        ((1/(1/3:ℝ))^(2/15:ℝ)*((1/(3/5:ℝ))^(2/15:ℝ)*(1/(6/7:ℝ))^(2/15:ℝ)))) := by ring
    _ = _ := by
      rw [←Real.mul_rpow (by norm_num : 0≤(1/(3/5:ℝ))) (by norm_num : 0≤(1/(6/7:ℝ))),
        ←Real.mul_rpow (by norm_num : 0≤(1/(1/3:ℝ))) (by norm_num : 0≤(1/(3/5:ℝ))*(1/(6/7:ℝ))),
        ←Real.mul_rpow (by norm_num : 0≤(1/(1/2:ℝ))) (by norm_num : 0≤(1/(1/3:ℝ))*((1/(3/5:ℝ))*(1/(6/7:ℝ))))]
      norm_num

theorem ideal_exact_point : idealC*(3/35:ℝ)^(2/15:ℝ)=(92/175:ℝ) := by
  rw [idealC_eq,mul_assoc,←Real.mul_rpow (by norm_num : 0≤(35/3:ℝ)) (by norm_num : 0≤(3/35:ℝ))]
  norm_num
theorem idealC_pos : 0 < idealC := by rw [idealC_eq]; positivity
end PrimeDigit.FifteenHalf

namespace Thinning
open ShrinkingBands PrimeDigit.FifteenHalf
theorem localThinningThirtyTwoThirtyFiveLower (θ : ℝ) (a b : ℕ→ℝ) (R : ℕ→Prop) (Act : ℕ→ℕ)
    (hθ : 0≤θ) (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (hret : ∀ δ>0,∃ᶠ n in atTop,(83/175:ℝ)-δ≤retainedMass θ a b R n/baseMass θ a b n) :
    ∀ δ>0,∀ᶠ x in atTop,(32/35:ℝ)-δ≤
      countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
        (slopeRemainder θ) Act) x := by
  intro δ hd
  let c := (3/35:ℝ)+δ/2
  have hc : 0≤c := by dsimp [c]; positivity
  have H : 1-(83/175:ℝ) < idealC*c^(2/15:ℝ) := by
    have H' := Real.rpow_lt_rpow (by norm_num : 0≤(3/35:ℝ)) (show (3/35:ℝ)<c by dsimp [c]; linarith) (by norm_num : 0<(2/15:ℝ))
    have H'' := mul_lt_mul_of_pos_left H' idealC_pos
    rw [ideal_exact_point] at H''
    linarith only [H'']
  obtain ⟨beta,hb,hlim,hlow⟩ := localThinningFifteenHalfDigit θ a b R Act hθ G K T D hsc hi hW
    (83/175) c hc H hret
  filter_upwards [hlow (δ/2) (by positivity)] with x hx
  dsimp [c] at hb
  linarith only [hx,hb]
#print axioms localThinningThirtyTwoThirtyFiveLower
end Thinning


/-! ## NewPoints -/
open Finset Filter Topology
namespace PrimeDigit
noncomputable def box6 : Finset (ZMod 6) := crtBox 2 3 (by decide) {0} {0}
noncomputable def box30 : Finset (ZMod 30) := crtBox 6 5 (by decide) box6 {0,1,2}
noncomputable def box210 : Finset (ZMod 210) := crtBox 30 7 (by decide) box30 (univ.erase 0)

theorem box6_counts : box6.card=1 ∧ hitCount 6 box6=21 :=
  crtBox_counts 2 3 (by decide) {0} {0} 1 1 3 7 (by simp) (by simp) (by decide) localBoxCounts.2.1
theorem box30_counts : box30.card=3 ∧ hitCount 30 box30=483 :=
  crtBox_counts 6 5 (by decide) box6 {0,1,2} 1 3 21 23
    box6_counts.1 (by decide) box6_counts.2 sharpBoxCounts.2.2.1
theorem box210_counts : box210.card=18 ∧ hitCount 210 box210=23184 :=
  crtBox_counts 30 7 (by decide) box30 (univ.erase 0) 3 6 483 48
    box30_counts.1 (by simp) box30_counts.2 sharpBoxCounts.2.2.2

#print axioms box30_counts
#print axioms box210_counts
end PrimeDigit

namespace Thinning
open ShrinkingBands PrimeDigit

/-- A finite protected mask gives an exact optimum if a matching lower
bound applies at its retained weight. -/
theorem exactMaskDensity (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j))
    (L : ℕ) [NeZero L] (B : Finset (ZMod L)) (ρ d : ℝ)
    (hρ : ((L^2-hitCount L B:ℕ):ℝ)/(L:ℝ)^2=ρ)
    (hd : 1-(B.card:ℝ)/(L:ℝ)=d)
    (lower : ∀ R : ℕ→Prop,
      (∀ ε>0,∃ᶠ n in atTop,ρ-ε≤retainedMass θ a b R n/baseMass θ a b n) →
      ∀ ε>0,∀ᶠ n in atTop,d-ε≤
        countFraction (deletedBy (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q)
          (slopeRemainder θ) Act) n) :
    let R := fun q=>orbitProfile L θ q∈avoidProfiles L B
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 ρ) ∧
    Tendsto (countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act)) atTop (𝓝 d) := by
  classical
  dsimp only
  obtain ⟨Hret,Hcap⟩ := profileMaskCap θ a b Act hθ G K T D hsc hi hW L B
  rw [avoidProfiles_card,hρ] at Hret
  rw [hd] at Hcap
  have hr : ∀ ε>0,∃ᶠ n in atTop,ρ-ε≤
      retainedMass θ a b (fun q=>orbitProfile L θ q∈avoidProfiles L B) n/baseMass θ a b n := by
    intro ε he
    have H := Hret.eventually (Ioi_mem_nhds (show ρ-ε<ρ by linarith))
    exact (H.mono fun n hn=>hn.le).frequently
  refine ⟨Hret,?_⟩
  have Hl := lower _ hr
  apply tendsto_order.2
  constructor
  · intro l hl
    let ε := (d-l)/2
    have he : 0<ε := by dsimp [ε]; linarith
    filter_upwards [Hl ε he] with n hn
    dsimp [ε] at hn
    linarith
  · intro u hu
    let ε := (u-d)/2
    have he : 0<ε := by dsimp [ε]; linarith
    filter_upwards [Hcap ε he] with n hn
    dsimp [ε] at hn
    linarith

theorem ninetyPointConstruction (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R := fun q=>orbitProfile 30 θ q∈avoidProfiles 30 box30
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 (139/300:ℝ)) ∧
    Tendsto (countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act)) atTop (𝓝 (9/10:ℝ)) := by
  exact exactMaskDensity θ a b Act hθ G K T D hsc hi hW 30 box30
    (139/300) (9/10) (by rw [box30_counts.2]; norm_num)
    (by rw [box30_counts.1]; norm_num)
    (fun R=>localThinningNinetyLower θ a b R Act hθ G K T D hsc hi hW)

theorem thirtyTwoThirtyFivePointConstruction (θ : ℝ) (a b : ℕ→ℝ) (Act : ℕ→ℕ) (hθ : 0≤θ)
    (G K T D : ℕ→ℕ) (hsc : LocalScaleSchedule θ 1 G K T D)
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1)
    (hW : ¬Summable (fun j=>b j-a j)) :
    let R := fun q=>orbitProfile 210 θ q∈avoidProfiles 210 box210
    Tendsto (fun n=>retainedMass θ a b R n/baseMass θ a b n) atTop (𝓝 (83/175:ℝ)) ∧
    Tendsto (countFraction (deletedBy
      (fun q=>R q ∧ slopeSelected θ a b 1 0 0 q) (slopeRemainder θ) Act)) atTop (𝓝 (32/35:ℝ)) := by
  exact exactMaskDensity θ a b Act hθ G K T D hsc hi hW 210 box210
    (83/175) (32/35) (by rw [box210_counts.2]; norm_num)
    (by rw [box210_counts.1]; norm_num)
    (fun R=>localThinningThirtyTwoThirtyFiveLower θ a b R Act hθ G K T D hsc hi hW)

#print axioms exactMaskDensity
#print axioms ninetyPointConstruction
#print axioms thirtyTwoThirtyFivePointConstruction
end Thinning



open Finset
namespace PrimeDigit.Compression

def lowPrefix (n k : ℕ) : Finset (Fin n) := univ.filter (fun x=>x.val<k)

theorem lowPrefix_mono (n : ℕ) {k l : ℕ} (h : k≤l) : lowPrefix n k⊆lowPrefix n l := by
  intro x hx
  simp only [lowPrefix,mem_filter,mem_univ,true_and] at hx ⊢
  omega

theorem lowPrefix_card (n k : ℕ) : (lowPrefix n k).card=min n k := by
  classical
  calc
    _ = (range (min n k)).card := by
      apply card_bij (fun x _=>x.val)
      · intro x hx
        have H : x.val<k := by simpa [lowPrefix] using hx
        exact mem_range.mpr (lt_min x.isLt H)
      · intro x hx y hy hxy
        exact Fin.ext hxy
      · intro x hx
        have H := mem_range.mp hx
        refine ⟨⟨x,H.trans_le (min_le_left _ _)⟩,?_,rfl⟩
        exact mem_filter.mpr ⟨mem_univ _,H.trans_le (min_le_right _ _)⟩
    _ = _ := card_range _

theorem lowPrefix_card_of_set (S : Finset (Fin n)) : (lowPrefix n S.card).card=S.card := by
  rw [lowPrefix_card,min_eq_right]
  simpa using card_le_univ S

def block (n b : ℕ) (x : Fin n) : ℕ := x.val/b

theorem blockFiber_card (n b j : ℕ) (hb : 0<b) :
    (univ.filter (fun x : Fin n=>block n b x=j)).card≤b := by
  classical
  calc
    _ = ((univ.filter (fun x : Fin n=>block n b x=j)).image Fin.val).card := by
      rw [card_image_of_injective _ Fin.val_injective]
    _ ≤ (Ico (j*b) ((j+1)*b)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hx' : x.val/b=j := by simpa [block] using (mem_filter.mp hx).2
      apply mem_Ico.mpr
      constructor
      · rw [←hx']
        exact Nat.div_mul_le_self _ _
      · rw [←hx']
        exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    _ = b := by
      rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem card_le_block_capacity (n b : ℕ) (hb : 0<b) (S : Finset (Fin n)) :
    S.card≤(S.image (block n b)).card*b := by
  classical
  let F := fun j : ℕ=>univ.filter (fun x : Fin n=>block n b x=j)
  have H : S⊆(S.image (block n b)).biUnion F := by
    intro x hx
    exact mem_biUnion.mpr ⟨block n b x,mem_image_of_mem _ hx,by simp [F]⟩
  exact (card_le_card H).trans (card_biUnion_le_card_mul _ F b (fun j _=>blockFiber_card n b j hb))

/-- The initial segment minimizes the number of equal-size blocks met,
simultaneously for every block size. -/
theorem prefix_min_blocks (n b : ℕ) (hb : 0<b) (S : Finset (Fin n)) :
    ((lowPrefix n S.card).image (block n b)).card≤(S.image (block n b)).card := by
  classical
  have H := card_le_block_capacity n b hb S
  apply (card_le_card (show (lowPrefix n S.card).image (block n b)⊆range ((S.image (block n b)).card) from ?_)).trans
  · simp
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hx' : x.val<S.card := by simpa [lowPrefix] using hx
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hb).2
    exact hx'.trans_le H

variable {ι : Type*} [DecidableEq ι]

/-- A single coordinate compression cannot increase the number of blocks
met by any union of fibers. The same sorted fibers work for every union
and every equal-size block partition. -/
theorem compress_union_blocks (n b : ℕ) (hb : 0<b)
    (F : ι→Finset (Fin n)) (Q : Finset ι) :
    ((Q.biUnion (fun i=>lowPrefix n (F i).card)).image (block n b)).card≤
      ((Q.biUnion F).image (block n b)).card := by
  classical
  by_cases hQ : Q.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Q.exists_max_image (fun i=>(F i).card) hQ
    have hE : Q.biUnion (fun j=>lowPrefix n (F j).card)=lowPrefix n (F i).card := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
        exact lowPrefix_mono n (hmax j hj) hxj
      · intro x hx
        exact mem_biUnion.mpr ⟨i,hi,hx⟩
    rw [hE]
    apply (prefix_min_blocks n b hb (F i)).trans
    apply card_le_card
    exact image_subset_image (subset_biUnion_of_mem F hi)
  · have h : Q=∅ := not_nonempty_iff_eq_empty.mp hQ
    simp [h]

/-- Compression preserves every inclusion between fibers, so already
sorted coordinates need not be unsorted when sorting a new one. -/
theorem compress_preserves_inclusion (n : ℕ) (F : ι→Finset (Fin n)) {i j : ι}
    (h : F i⊆F j) : lowPrefix n (F i).card⊆lowPrefix n (F j).card :=
  lowPrefix_mono n (card_le_card h)

#print axioms lowPrefix_card
#print axioms blockFiber_card
#print axioms prefix_min_blocks
#print axioms compress_union_blocks
#print axioms compress_preserves_inclusion
end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- Set of occupied projected cells of a collection of fibers. -/
def projectedCells (n b : ℕ) (F : ι→Finset (Fin n)) (Q : Finset ι) (π : ι→β) : Finset (ℕ×β) :=
  Q.biUnion (fun i=>(F i).image (fun x=>(block n b x,π i)))

theorem projectedCells_fiber (n b : ℕ) (F : ι→Finset (Fin n)) (Q : Finset ι) (π : ι→β) (j : β) :
    ((projectedCells n b F Q π).filter (fun x=>x.2=j)).card =
      (((Q.filter (fun i=>π i=j)).biUnion F).image (block n b)).card := by
  classical
  let S := (projectedCells n b F Q π).filter (fun x=>x.2=j)
  let T := ((Q.filter (fun i=>π i=j)).biUnion F).image (block n b)
  change S.card=T.card
  apply card_bij (fun x _=>x.1)
  · intro x hx
    have hxj := (mem_filter.mp hx).2
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (mem_filter.mp hx).1
    obtain ⟨v,hv,he⟩ := mem_image.mp hxi
    have hij : π i=j := by rw [←hxj,←he]
    exact mem_image.mpr ⟨v,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hij⟩,hv⟩,congrArg Prod.fst he⟩
  · intro x hx y hy h
    exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro x hx
    obtain ⟨v,hv,hvx⟩ := mem_image.mp hx
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
    obtain ⟨hiQ,hij⟩ := mem_filter.mp hi
    refine ⟨(x,j),mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    exact mem_biUnion.mpr ⟨i,hiQ,mem_image.mpr ⟨v,hvi,Prod.ext hvx hij⟩⟩

theorem projectedCells_count (n b : ℕ) (F : ι→Finset (Fin n)) (Q : Finset ι) (π : ι→β) :
    (projectedCells n b F Q π).card =
      ∑ j∈Q.image π, (((Q.filter (fun i=>π i=j)).biUnion F).image (block n b)).card := by
  classical
  have hmaps : ∀ x∈projectedCells n b F Q π,x.2∈Q.image π := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hxi
    exact mem_image.mpr ⟨i,hi,congrArg Prod.snd he⟩
  rw [card_eq_sum_card_fiberwise (f:=Prod.snd) hmaps]
  exact sum_congr rfl (fun j _=>projectedCells_fiber n b F Q π j)

/-- Coordinate compression cannot increase the number of occupied
projection cells for any partition of the other coordinates. -/
theorem compress_projectedCells (n b : ℕ) (hb : 0<b)
    (F : ι→Finset (Fin n)) (Q : Finset ι) (π : ι→β) :
    (projectedCells n b (fun i=>lowPrefix n (F i).card) Q π).card≤
      (projectedCells n b F Q π).card := by
  classical
  rw [projectedCells_count,projectedCells_count]
  exact sum_le_sum (fun j _=>compress_union_blocks n b hb F (Q.filter (fun i=>π i=j)))

/-- Counting occupied cells remains monotone under simultaneous
nonnegative weighting of any collection of projections. -/
theorem compress_weighted {κ : Type*} (n : ℕ)
    (F : ι→Finset (Fin n)) (Q : Finset ι) (K : Finset κ)
    (w : κ→ℝ) (hw : ∀ k∈K,0≤w k) (b : κ→ℕ) (hb : ∀ k∈K,0<b k)
    (π : κ→ι→β) :
    (∑ k∈K,w k*((projectedCells n (b k) (fun i=>lowPrefix n (F i).card) Q (π k)).card:ℝ))≤
      ∑ k∈K,w k*((projectedCells n (b k) F Q (π k)).card:ℝ) := by
  apply sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast compress_projectedCells n (b k) (hb k hk) F Q (π k)) (hw k hk)

#print axioms projectedCells_fiber
#print axioms projectedCells_count
#print axioms compress_projectedCells
#print axioms compress_weighted
end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def project {n : ι→ℕ} (b : ι→ℕ) (x : ∀ i,Fin (n i)) : ι→ℕ :=
  fun i=> (x i).val/b i

def IsDownset {n : ι→ℕ} (S : Finset (∀ i,Fin (n i))) : Prop :=
  ∀ x∈S,∀ y : ∀ i,Fin (n i), (∀ i,(y i).val≤(x i).val) → y∈S

/-- For any downset, each occupied prefix rectangle is represented
uniquely by its first tuple. This is the weighted-knapsack identity's
geometric part, for any number of coordinates. -/
theorem downset_projected_card {n : ι→ℕ} (S : Finset (∀ i,Fin (n i)))
    (hS : IsDownset S) (b : ι→ℕ) (hb : ∀ i,0<b i) :
    (S.image (project b)).card = (S.filter (fun x=>∀ i,b i∣(x i).val)).card := by
  classical
  symm
  apply card_bij (fun x _=>project b x)
  · intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · intro x hx y hy he
    funext i
    apply Fin.ext
    have hx' := (mem_filter.mp hx).2 i
    have hy' := (mem_filter.mp hy).2 i
    have H : (x i).val/b i=(y i).val/b i := congrFun he i
    calc
      _ = ((x i).val/b i)*b i := (Nat.div_mul_cancel hx').symm
      _ = ((y i).val/b i)*b i := by rw [H]
      _ = _ := Nat.div_mul_cancel hy'
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_image.mp hy
    let z : ∀ i,Fin (n i) := fun i=>⟨((x i).val/b i)*b i,
      (Nat.div_mul_le_self _ _).trans_lt (x i).isLt⟩
    have hz : z∈S := hS x hx z (fun i=>Nat.div_mul_le_self _ _)
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,?_⟩
    · intro i; exact dvd_mul_left _ _
    · rw [←hxy]
      funext i
      unfold project z
      exact Nat.mul_div_cancel _ (hb i)

theorem downset_weighted_count {n : ι→ℕ} (S : Finset (∀ i,Fin (n i)))
    (hS : IsDownset S) {κ : Type*} (K : Finset κ) (w : κ→ℝ)
    (b : κ→ι→ℕ) (hb : ∀ k∈K,∀ i,0<b k i) :
    (∑ k∈K,w k*((S.image (project (b k))).card:ℝ))=
      ∑ x∈S,∑ k∈K,if ∀ i,b k i∣(x i).val then w k else 0 := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [downset_projected_card S hS (b k) (hb k hk),←sum_filter]
  simp [mul_comm]

/-- Product projection weights factor into per-coordinate weights for
each tuple. Hence a downset objective is an additive integer knapsack
cost whenever the original valuation weights are integers. -/
theorem downset_product_weights {n : ι→ℕ} (S : Finset (∀ i,Fin (n i)))
    (hS : IsDownset S) {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (w : ∀ i,κ i→ℝ) (b : ∀ i,κ i→ℕ) (hb : ∀ i j,0<b i j) :
    (∑ k : ∀ i,κ i,(∏ i,w i (k i))*
        ((S.image (project (fun i=>b i (k i)))).card:ℝ))=
      ∑ x∈S,∏ i,∑ j : κ i,if b i j∣(x i).val then w i j else 0 := by
  classical
  rw [downset_weighted_count S hS (univ : Finset (∀ i,κ i)) (fun k=>∏ i,w i (k i))
    (fun k i=>b i (k i)) (fun k _ i=>hb i (k i))]
  apply sum_congr rfl
  intro x hx
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro k hk
  by_cases H : ∀ i,b i (k i)∣(x i).val
  · simp [H,fun i=>H i]
  · push_neg at H
    obtain ⟨i,hi⟩ := H
    rw [if_neg (by exact fun h=>hi (h i))]
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

#print axioms downset_projected_card
#print axioms downset_weighted_count
#print axioms downset_product_weights
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ι→ℕ}

noncomputable def split (c : ι) : (∀ i,Fin (n i)) ≃ Fin (n c) × (∀ i : {i // i≠c},Fin (n i)) :=
  Equiv.piSplitAt c _

noncomputable def fiber (S : Finset (∀ i,Fin (n i))) (c : ι)
    (y : ∀ i : {i // i≠c},Fin (n i)) : Finset (Fin (n c)) := by
  classical
  exact univ.filter (fun a=>(split c).symm (a,y)∈S)

noncomputable def compress (S : Finset (∀ i,Fin (n i))) (c : ι) : Finset (∀ i,Fin (n i)) := by
  classical
  exact univ.filter (fun x=>(x c).val<(fiber S c (fun j=>x j)).card)

@[simp] theorem split_apply (c : ι) (x : ∀ i,Fin (n i)) :
    split c x=(x c,fun j : {i // i≠c}=>x j) := rfl

@[simp] theorem split_symm_at (c : ι) (a : Fin (n c)) (y : ∀ i : {i // i≠c},Fin (n i)) :
    (split c).symm (a,y) c=a := by
  simp [split,Equiv.piSplitAt]

theorem split_symm_other (c i : ι) (hi : i≠c) (a : Fin (n c)) (y : ∀ j : {j // j≠c},Fin (n j)) :
    (split c).symm (a,y) i=y ⟨i,hi⟩ := by
  simp [split,Equiv.piSplitAt,hi]

theorem mem_fiber (S : Finset (∀ i,Fin (n i))) (c : ι)
    (y : ∀ i : {i // i≠c},Fin (n i)) (a : Fin (n c)) :
    a∈fiber S c y ↔ (split c).symm (a,y)∈S := by
  classical
  simp [fiber]

theorem mem_compress (S : Finset (∀ i,Fin (n i))) (c : ι) (x : ∀ i,Fin (n i)) :
    x∈compress S c ↔ (x c).val<(fiber S c (fun j=>x j)).card := by
  classical
  simp [compress]

theorem fiber_compress (S : Finset (∀ i,Fin (n i))) (c : ι) (y : ∀ i : {i // i≠c},Fin (n i)) :
    fiber (compress S c) c y=lowPrefix (n c) (fiber S c y).card := by
  classical
  ext a
  rw [mem_fiber,mem_compress]
  simp only [split_symm_at]
  have H : (fun j : {i // i≠c}=>(split c).symm (a,y) j)=y := by
    funext j; exact split_symm_other c j j.property a y
  rw [H]
  simp [lowPrefix]

noncomputable def fiberPairs (F : (∀ i : {i // i≠c},Fin (n i))→Finset (Fin (n c))) :
    Finset (Fin (n c) × (∀ i : {i // i≠c},Fin (n i))) := by
  classical
  exact univ.biUnion (fun y=>(F y).image (fun a=>(a,y)))

theorem fiberPairs_card (c : ι) (F : (∀ i : {i // i≠c},Fin (n i))→Finset (Fin (n c))) :
    (fiberPairs F).card=∑ y,(F y).card := by
  classical
  unfold fiberPairs
  rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (fun x _=>mem_univ x.2)]
  apply sum_congr rfl
  intro y hy
  have E : (univ.biUnion (fun z=>(F z).image (fun a=>(a,z)))).filter (fun x=>x.2=y)=
      (F y).image (fun a=>(a,y)) := by
    ext x
    simp only [mem_filter,mem_biUnion,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨z,a,ha,he⟩,hxy⟩
      have hz : z=y := (congrArg Prod.snd he).trans hxy
      subst z
      exact ⟨a,ha,he⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨y,a,ha,rfl⟩,rfl⟩
  rw [E,card_image_of_injective]
  exact fun a b h=>congrArg Prod.fst h

theorem split_image_fiberPairs (S : Finset (∀ i,Fin (n i))) (c : ι) :
    S.image (split c)=fiberPairs (fiber S c) := by
  classical
  ext x
  rcases x with ⟨a,y⟩
  simp only [fiberPairs,mem_biUnion,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    have H : x=(split c).symm (a,y) := by rw [←he,Equiv.symm_apply_apply]
    exact ⟨y,a,(mem_fiber S c y a).2 (H ▸ hx),rfl⟩
  · rintro ⟨z,w,hw,he⟩
    have hw' := (mem_fiber S c z w).1 hw
    exact ⟨(split c).symm (w,z),hw',by rw [Equiv.apply_symm_apply,he]⟩

theorem card_eq_fibers (S : Finset (∀ i,Fin (n i))) (c : ι) :
    S.card=∑ y,(fiber S c y).card := by
  classical
  rw [←fiberPairs_card c,←split_image_fiberPairs,card_image_of_injective _ (split c).injective]

theorem compress_card (S : Finset (∀ i,Fin (n i))) (c : ι) :
    (compress S c).card=S.card := by
  classical
  rw [card_eq_fibers (compress S c) c,card_eq_fibers S c]
  simp only [fiber_compress,lowPrefix_card_of_set]

theorem project_split (S : Finset (∀ i,Fin (n i))) (c : ι) (b : ι→ℕ) :
    ((S.image (project b)).image (Equiv.funSplitAt c ℕ)) =
      projectedCells (n c) (b c) (fiber S c) univ (fun y=>fun i : {i // i≠c} => (y i).val/b i) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,huz⟩ := mem_image.mp hz
    obtain ⟨x,hx,hxu⟩ := mem_image.mp hu
    refine mem_biUnion.mpr ⟨fun j=>x j,mem_univ _,mem_image.mpr ⟨x c,?_,?_⟩⟩
    · apply (mem_fiber S c _ _).2
      change (split c).symm (split c x)∈S
      simpa only [Equiv.symm_apply_apply] using hx
    · rw [←huz,←hxu]
      rfl
  · intro hz
    obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,haz⟩ := mem_image.mp hzy
    let x := (split c).symm (a,y)
    refine mem_image.mpr ⟨project b x,mem_image.mpr ⟨x,(mem_fiber S c y a).mp ha,rfl⟩,?_⟩
    rw [←haz]
    apply Prod.ext
    · change (x c).val/b c=a.val/b c
      rw [show x c=a from split_symm_at c a y]
    · funext j
      change (x j).val/b j=(y j).val/b j
      rw [show x j=y j from split_symm_other c j j.property a y]

theorem compress_project (S : Finset (∀ i,Fin (n i))) (c : ι) (b : ι→ℕ) (hb : 0<b c) :
    ((compress S c).image (project b)).card≤(S.image (project b)).card := by
  classical
  rw [←card_image_of_injective ((compress S c).image (project b)) (Equiv.funSplitAt c ℕ).injective,
      ←card_image_of_injective (S.image (project b)) (Equiv.funSplitAt c ℕ).injective,
      project_split (compress S c) c b,project_split S c b]
  rw [show fiber (compress S c) c=(fun y=>lowPrefix (n c) (fiber S c y).card) from funext (fiber_compress S c)]
  exact compress_projectedCells _ _ hb _ _ _

def AxisSorted (S : Finset (∀ i,Fin (n i))) (c : ι) : Prop :=
  ∀ x∈S,∀ y : ∀ i,Fin (n i), (∀ i,i≠c→y i=x i) → (y c).val≤(x c).val → y∈S

theorem compress_sorted (S : Finset (∀ i,Fin (n i))) (c : ι) :
    AxisSorted (compress S c) c := by
  intro x hx y he hy
  rw [mem_compress] at hx ⊢
  rw [show (fun j : {i // i≠c}=>y j)=(fun j : {i // i≠c}=>x j) from funext (fun j=>he j j.property)]
  exact hy.trans_lt hx

theorem compress_preserves_sorted (S : Finset (∀ i,Fin (n i))) (c i : ι) (hic : i≠c) (hS : AxisSorted S i) :
    AxisSorted (compress S c) i := by
  intro x hx y he hy
  rw [mem_compress] at hx ⊢
  have H : fiber S c (fun j=>x j)⊆fiber S c (fun j=>y j) := by
    intro a ha
    rw [mem_fiber] at ha ⊢
    apply hS _ ha
    · intro j hj
      by_cases hjc : j=c
      · subst j
        simp
      · rw [split_symm_other c j hjc,split_symm_other c j hjc]
        exact he j hj
    · rw [split_symm_other c i hic,split_symm_other c i hic]
      exact hy
  rw [he c hic.symm]
  exact hx.trans_le (card_le_card H)

theorem axisSorted_downset (S : Finset (∀ i,Fin (n i))) (hS : ∀ i,AxisSorted S i) :
    IsDownset S := by
  classical
  intro x hx y hy
  let z := fun (T : Finset ι) (i : ι)=>if i∈T then y i else x i
  have H (T : Finset ι) : z T∈S := by
    induction T using Finset.induction_on with
    | empty => simpa [z] using hx
    | @insert i T hi ih =>
      apply hS i (z T) ih
      · intro j hj
        simp [z,hj]
      · simp [z,hi,hy i]
  simpa [z] using H univ

/-- One common downset minimizes all equal-size-block projection costs
relative to the original mask, without changing its cardinality. -/
theorem simultaneous_downset (S : Finset (∀ i,Fin (n i))) :
    ∃ D : Finset (∀ i,Fin (n i)), D.card=S.card ∧ IsDownset D ∧
      ∀ b : ι→ℕ, (∀ i,0<b i)→(D.image (project b)).card≤(S.image (project b)).card := by
  classical
  have H (T : Finset ι) :
      ∃ D : Finset (∀ i,Fin (n i)), D.card=S.card ∧ (∀ i∈T,AxisSorted D i) ∧
        ∀ b : ι→ℕ,(∀ i,0<b i)→(D.image (project b)).card≤(S.image (project b)).card := by
    induction T using Finset.induction_on with
    | empty => exact ⟨S,rfl,by simp,fun b _=>le_rfl⟩
    | @insert c T hc ih =>
      obtain ⟨D,hd,hD,hproj⟩ := ih
      refine ⟨compress D c,(compress_card D c).trans hd,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact compress_sorted D i
        · exact compress_preserves_sorted D c i (fun h=>hc (h ▸ hi)) (hD i hi)
      · intro b hb
        exact (compress_project D c b (hb c)).trans (hproj b hb)
  obtain ⟨D,hd,hD,hproj⟩ := H univ
  exact ⟨D,hd,axisSorted_downset D (fun i=>hD i (mem_univ _)),hproj⟩

#print axioms compress_card
#print axioms compress_project
#print axioms compress_preserves_sorted
#print axioms simultaneous_downset
end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ι→ℕ}

noncomputable def projectionObjective {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (S : Finset (∀ i,Fin (n i))) (w : ∀ i,κ i→ℝ) (b : ∀ i,κ i→ℕ) : ℝ := by
  classical
  exact ∑ k : ∀ i,κ i,(∏ i,w i (k i))*((S.image (project (fun i=>b i (k i)))).card:ℝ)

noncomputable def tupleCost {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (w : ∀ i,κ i→ℝ) (b : ∀ i,κ i→ℕ) (x : ∀ i,Fin (n i)) : ℝ := by
  classical
  exact ∏ i,∑ j : κ i,if b i j∣(x i).val then w i j else 0

/-- Any feasible finite projection mask can be replaced by an order
ideal without increasing its weighted objective. On ideals the objective
is exactly the sum of explicit tuple costs, not an orbit enumeration. -/
theorem mask_to_knapsack {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (S : Finset (∀ i,Fin (n i))) (w : ∀ i,κ i→ℝ) (b : ∀ i,κ i→ℕ)
    (hw : ∀ i j,0≤w i j) (hb : ∀ i j,0<b i j) :
    ∃ D : Finset (∀ i,Fin (n i)), D.card=S.card ∧ IsDownset D ∧
      (∑ x∈D,tupleCost w b x)≤projectionObjective S w b := by
  classical
  obtain ⟨D,hcard,hdown,hproj⟩ := simultaneous_downset S
  refine ⟨D,hcard,hdown,?_⟩
  have H : projectionObjective D w b=∑ x∈D,tupleCost w b x :=
    downset_product_weights D hdown w b hb
  rw [←H]
  unfold projectionObjective
  apply sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast hproj (fun i=>b i (k i)) (fun i=>hb i (k i)))
    (prod_nonneg (fun i _=>hw i (k i)))

theorem mask_knapsack_feasible_iff {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (w : ∀ i,κ i→ℝ) (b : ∀ i,κ i→ℕ)
    (hw : ∀ i j,0≤w i j) (hb : ∀ i j,0<b i j) (m : ℕ) (budget : ℝ) :
    (∃ S : Finset (∀ i,Fin (n i)), m≤S.card ∧ projectionObjective S w b≤budget) ↔
    (∃ D : Finset (∀ i,Fin (n i)), m≤D.card ∧ IsDownset D ∧
      (∑ x∈D,tupleCost w b x)≤budget) := by
  classical
  constructor
  · rintro ⟨S,hm,hcost⟩
    obtain ⟨D,hcard,hdown,hD⟩ := mask_to_knapsack S w b hw hb
    exact ⟨D,hcard.symm ▸ hm,hdown,hD.trans hcost⟩
  · rintro ⟨D,hm,hdown,hcost⟩
    refine ⟨D,hm,?_⟩
    have H : projectionObjective D w b=∑ x∈D,tupleCost w b x :=
      downset_product_weights D hdown w b hb
    exact H.trans_le hcost

#print axioms mask_to_knapsack
#print axioms mask_knapsack_feasible_iff
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression

/-- Reverse the first e base-p digits. The input's low digits become
initial lexicographic digits of the output. -/
def reverseDigits (p : ℕ) : ℕ→ℕ→ℕ
  | 0, _ => 0
  | e+1, x => (x%p)*p^e+reverseDigits p e (x/p)

theorem reverseDigits_lt (p e x : ℕ) (hp : 0<p) : reverseDigits p e x<p^e := by
  induction e generalizing x with
  | zero => simp [reverseDigits]
  | succ e ih =>
    have h := ih (x/p)
    have hx := Nat.mod_lt x hp
    rw [reverseDigits,pow_succ]
    calc
      _ < (x%p)*p^e+p^e := Nat.add_lt_add_left h _
      _ = (x%p+1)*p^e := by rw [Nat.succ_mul]
      _ ≤ p*p^e := Nat.mul_le_mul_right _ hx
      _ = p^e*p := by ring

theorem reverseDigits_div_top (p e x : ℕ) (hp : 0<p) :
    reverseDigits p (e+1) x/p^e=x%p := by
  rw [reverseDigits,add_comm,mul_comm (x%p) (p^e),Nat.add_mul_div_left _ _ (pow_pos hp _),Nat.div_eq_of_lt (reverseDigits_lt p e (x/p) hp),zero_add]

theorem reverseDigits_mod_top (p e x : ℕ) (hp : 0<p) :
    reverseDigits p (e+1) x%p^e=reverseDigits p e (x/p) := by
  rw [reverseDigits,add_comm,mul_comm (x%p) (p^e),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (reverseDigits_lt p e (x/p) hp)]

theorem reverseDigits_injective_bounded (p e : ℕ) (hp : 0<p) {x y : ℕ}
    (hx : x<p^e) (hy : y<p^e) (h : reverseDigits p e x=reverseDigits p e y) : x=y := by
  induction e generalizing x y with
  | zero => simp at hx hy; omega
  | succ e ih =>
    have hm := congrArg (fun z=>z/p^e) h
    rw [reverseDigits_div_top p e x hp,reverseDigits_div_top p e y hp] at hm
    have hd := congrArg (fun z=>z%p^e) h
    rw [reverseDigits_mod_top p e x hp,reverseDigits_mod_top p e y hp] at hd
    have hx' : x/p<p^e := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hx)
    have hy' : y/p<p^e := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hy)
    have he := ih hx' hy' hd
    calc
      x = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
      _ = y%p+p*(y/p) := by rw [hm,he]
      _ = y := Nat.mod_add_div y p

noncomputable def digitOrder (p e : ℕ) (hp : 0<p) : Fin (p^e) ≃ Fin (p^e) :=
  Equiv.ofBijective (fun x=>⟨reverseDigits p e x.val,reverseDigits_lt p e x.val hp⟩)
    (by
      apply Finite.injective_iff_bijective.mp
      intro x y h
      apply Fin.ext
      exact reverseDigits_injective_bounded p e hp x.isLt y.isLt (congrArg Fin.val h))

/-- Truncation of the physical residue corresponds precisely to taking an
initial lexicographic block number in digit order. -/
theorem reverseDigits_prefix (p e j x : ℕ) (hp : 0<p) (hj : j≤e) :
    reverseDigits p e x/p^(e-j)=reverseDigits p j x := by
  induction e generalizing j x with
  | zero => have h : j=0 := by omega
            simp [h,reverseDigits]
  | succ e ih =>
    cases j with
    | zero =>
      simp only [Nat.sub_zero,reverseDigits]
      exact Nat.div_eq_of_lt (reverseDigits_lt p (e+1) x hp)
    | succ j =>
      have hj' : j≤e := by omega
      rw [Nat.succ_sub_succ_eq_sub,reverseDigits,reverseDigits]
      have he : p^e=p^(e-j)*p^j := by rw [←pow_add,Nat.sub_add_cancel hj']
      conv_lhs => rw [he]
      rw [show x%p*(p^(e-j)*p^j)=p^(e-j)*(x%p*p^j) by ring,add_comm,
        Nat.add_mul_div_left _ _ (pow_pos hp _),ih j (x/p) hj']
      ac_rfl

theorem reverseDigits_mod (p e x : ℕ) (hp : 0<p) :
    reverseDigits p e (x%p^e)=reverseDigits p e x := by
  induction e generalizing x with
  | zero => simp [reverseDigits]
  | succ e ih =>
    rw [reverseDigits,reverseDigits,pow_succ]
    have H : p∣p^e*p := dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd _ H,Nat.mul_comm (p^e) p,Nat.mod_mul_right_div_self]
    rw [ih]

theorem digitOrder_block_eq_iff (p e j : ℕ) (hp : 0<p) (hj : j≤e)
    (x y : Fin (p^e)) :
    block (p^e) (p^(e-j)) (digitOrder p e hp x)=
      block (p^e) (p^(e-j)) (digitOrder p e hp y) ↔
      x.val%p^j=y.val%p^j := by
  unfold block digitOrder
  change reverseDigits p e x.val/p^(e-j)=reverseDigits p e y.val/p^(e-j)↔_
  rw [reverseDigits_prefix p e j x.val hp hj,reverseDigits_prefix p e j y.val hp hj,
    ←reverseDigits_mod p j x.val hp,←reverseDigits_mod p j y.val hp]
  constructor
  · intro H
    exact reverseDigits_injective_bounded p j hp (Nat.mod_lt _ (pow_pos hp _)) (Nat.mod_lt _ (pow_pos hp _)) H
  · intro H; rw [H]

#print axioms digitOrder
#print axioms reverseDigits_prefix
#print axioms digitOrder_block_eq_iff
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression

theorem localHit_iff_pos (L : ℕ) [NeZero L] (B : Finset (ZMod L)) (u v : ZMod L) :
    localHit L B (u,v)=true ↔ 0<cyclicAvg L (fun x=>if x∈B then (1:ℝ) else 0) u v := by
  unfold localHit cyclicAvg
  simp only [Prod.fst,Prod.snd,decide_eq_true_eq]
  rw [div_pos_iff_of_pos_right (by exact_mod_cast NeZero.pos L : 0<(L:ℝ))]
  rw [Finset.sum_pos_iff_of_nonneg (fun t _=>by split <;> norm_num)]
  simp only [mem_univ,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact ⟨t,by simp [ht]⟩
  · rintro ⟨t,ht⟩; exact ⟨t,by by_contra hc; simp [hc] at ht⟩

theorem sameCoset_step (L d : ℕ) [NeZero L] (hd : d∣L) (v x : ZMod L) :
    (∃ t : ZMod L,x=v+t*(d:ZMod L)) ↔ x.val%d=v.val%d := by
  have hd0 : 0<d := Nat.pos_of_ne_zero (fun h=>by subst d; simpa [NeZero.ne L] using hd)
  letI : NeZero d := ⟨hd0.ne'⟩
  constructor
  · rintro ⟨t,ht⟩
    let φ := ZMod.castHom hd (ZMod d)
    have H := congrArg φ ht
    simp only [map_add,map_mul,map_natCast,ZMod.natCast_self,mul_zero,add_zero] at H
    have HH := congrArg ZMod.val H
    have Hφ (z : ZMod L) : (φ z).val=z.val%d := by
      change (ZMod.castHom hd (ZMod d) z).val=_
      rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    rw [Hφ,Hφ] at HH
    exact HH
  · intro h
    use ((x.val/d:ℕ):ZMod L)-((v.val/d:ℕ):ZMod L)
    have Hx : x=((x.val%d:ℕ):ZMod L)+(d:ZMod L)*((x.val/d:ℕ):ZMod L) := by
      rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
    have Hv : v=((v.val%d:ℕ):ZMod L)+(d:ZMod L)*((v.val/d:ℕ):ZMod L) := by
      rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
    calc
      x = _ := Hx
      _ = (((v.val%d:ℕ):ZMod L)+(d:ZMod L)*((v.val/d:ℕ):ZMod L))+
          (((x.val/d:ℕ):ZMod L)-((v.val/d:ℕ):ZMod L))*(d:ZMod L) := by rw [h]; ring
      _ = _ := congrArg (fun z=>z+(((x.val/d:ℕ):ZMod L)-((v.val/d:ℕ):ZMod L))*(d:ZMod L)) Hv.symm

end PrimeDigit.Compression

namespace PrimeDigit.Compression
theorem orbitHit_valuation_eq (p e j : ℕ) (hp : p.Prime) (hj : j<e) [NeZero (p^e)]
    (B : Finset (ZMod (p^e))) (u v : ZMod (p^e))
    (hd : p^j∣u.val) (hn : ¬p^(j+1)∣u.val) :
    localHit (p^e) B (u,v)=true ↔ ∃ x∈B,x.val % p^j=v.val % p^j := by
  rw [localHit_iff_pos,cyclicAvg_valuation p e j hp (by omega) _ u v hd hn,←localHit_iff_pos]
  simp only [localHit,decide_eq_true_eq,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨v+t*(↑(p^j):ZMod (p^e)),ht,(sameCoset_step _ _ (pow_dvd_pow _ hj.le) _ _).1 ⟨t,rfl⟩⟩
  · rintro ⟨x,hx,hmod⟩
    obtain ⟨t,ht⟩ := (sameCoset_step _ _ (pow_dvd_pow _ hj.le) _ _).2 hmod
    exact ⟨t,ht ▸ hx⟩

noncomputable def rankZMod (p e : ℕ) (hp : 0<p) [NeZero (p^e)] :
    ZMod (p^e) ≃ Fin (p^e) :=
  (ZMod.finEquiv (p^e)).toEquiv.symm.trans (digitOrder p e hp)

theorem finEquiv_val_symm (L : ℕ) [NeZero L] (x : ZMod L) :
    ((ZMod.finEquiv L).toEquiv.symm x).val=x.val := by
  have H := finEquiv_cast L ((ZMod.finEquiv L).toEquiv.symm x)
  change (ZMod.finEquiv L).toEquiv ((ZMod.finEquiv L).toEquiv.symm x)=_ at H
  rw [Equiv.apply_symm_apply] at H
  have H' := congrArg ZMod.val H
  rw [ZMod.val_natCast_of_lt ((ZMod.finEquiv L).toEquiv.symm x).isLt] at H'
  exact H'.symm

theorem rankZMod_block_eq_iff (p e j : ℕ) (hp : 0<p) (hj : j≤e) [NeZero (p^e)]
    (x y : ZMod (p^e)) :
    block (p^e) (p^(e-j)) (rankZMod p e hp x)=
      block (p^e) (p^(e-j)) (rankZMod p e hp y) ↔
      x.val%p^j=y.val%p^j := by
  unfold rankZMod
  simp only [Equiv.trans_apply,digitOrder_block_eq_iff p e j hp hj,finEquiv_val_symm]

/-- In digit order, the orbit hit event is exactly an occupied prefix
block. This statement concerns each profile, not an average. -/
theorem orbitHit_eq_block (p e j : ℕ) (hp : p.Prime) (hj : j<e) [NeZero (p^e)]
    (B : Finset (ZMod (p^e))) (u v : ZMod (p^e))
    (hd : p^j∣u.val) (hn : ¬p^(j+1)∣u.val) :
    localHit (p^e) B (u,v)=true ↔
      block (p^e) (p^(e-j)) (rankZMod p e hp.pos v)∈
        (B.image (rankZMod p e hp.pos)).image (block (p^e) (p^(e-j))) := by
  rw [orbitHit_valuation_eq p e j hp hj B u v hd hn]
  simp only [mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨rankZMod p e hp.pos x,⟨x,hx,rfl⟩,(rankZMod_block_eq_iff p e j hp.pos hj.le x v).2 he⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,(rankZMod_block_eq_iff p e j hp.pos hj.le x v).1 he⟩

#print axioms localHit_iff_pos
#print axioms sameCoset_step
#print axioms orbitHit_valuation_eq
#print axioms orbitHit_eq_block
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ι→ℕ}

/-- Every occupied rectangular block has the same number of starts,
provided the block sizes divide the coordinate sizes. -/
theorem projectFiber_card (b : ι→ℕ) (hb : ∀ i,0<b i) (hd : ∀ i,b i∣n i)
    (y : ι→ℕ) (hy : ∃ x : ∀ i,Fin (n i),project b x=y) :
    (univ.filter (fun x : ∀ i,Fin (n i)=>project b x=y)).card=∏ i,b i := by
  classical
  obtain ⟨x,hx⟩ := hy
  have hyb (i : ι) : (y i+1)*b i≤n i := by
    have H : y i=(x i).val/b i := (congrFun hx i).symm
    obtain ⟨m,hm⟩ := hd i
    have H' : (x i).val < m*b i := by simpa [hm,mul_comm] using (x i).isLt
    have Hy : y i<m := by rw [H]; exact (Nat.div_lt_iff_lt_mul (hb i)).2 H'
    rw [hm,mul_comm (b i) m]
    exact Nat.mul_le_mul_right _ Hy
  let S := univ.filter (fun z : ∀ i,Fin (n i)=>project b z=y)
  change S.card=_
  calc
    _=(univ : Finset (∀ i,Fin (b i))).card := by
      apply card_bij (fun z _ i=>⟨(z i).val%b i,Nat.mod_lt _ (hb i)⟩)
      · intro z hz; exact mem_univ _
      · intro z hz t ht he
        have hz' := (mem_filter.mp hz).2
        have ht' := (mem_filter.mp ht).2
        funext i
        apply Fin.ext
        have hmod := congrArg Fin.val (congrFun he i)
        change (z i).val%b i=(t i).val%b i at hmod
        have hdiv : (z i).val/b i=(t i).val/b i := (congrFun hz' i).trans (congrFun ht' i).symm
        calc
          _ = (z i).val%b i+b i*((z i).val/b i) := (Nat.mod_add_div _ _).symm
          _ = (t i).val%b i+b i*((t i).val/b i) := by rw [hmod,hdiv]
          _ = _ := Nat.mod_add_div _ _
      · intro t ht
        let z : ∀ i,Fin (n i) := fun i=>⟨(t i).val+b i*y i,by
          have H := Nat.add_lt_add_right (t i).isLt (b i*y i)
          exact H.trans_le (by rw [add_comm,←Nat.mul_succ,mul_comm]; exact hyb i)⟩
        have hz : z∈S := by
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          funext i
          unfold project z
          rw [Nat.add_mul_div_left _ _ (hb i),Nat.div_eq_of_lt (t i).isLt,zero_add]
        refine ⟨z,hz,?_⟩
        funext i
        apply Fin.ext
        change ((t i).val+b i*y i)%b i=(t i).val
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t i).isLt]
    _ = _ := by simp [Fintype.card_pi]
end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι→ℕ}

noncomputable def occupiedStarts (S : Finset (∀ i,Fin (n i))) (b : ι→ℕ) :
    Finset (∀ i,Fin (n i)) := by
  classical
  exact univ.filter (fun x=>project b x∈S.image (project b))

theorem occupiedStarts_card (S : Finset (∀ i,Fin (n i))) (b : ι→ℕ)
    (hb : ∀ i,0<b i) (hd : ∀ i,b i∣n i) :
    (occupiedStarts S b).card=(S.image (project b)).card*(∏ i,b i) := by
  classical
  have H : ∀ x∈occupiedStarts S b,project b x∈S.image (project b) := by
    intro x hx; exact (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise H]
  have E (y : ι→ℕ) (hy : y∈S.image (project b)) :
      (occupiedStarts S b).filter (fun x=>project b x=y)=
      univ.filter (fun x=>project b x=y) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,occupiedStarts]
    constructor
    · exact And.right
    · intro he; exact ⟨he ▸ hy,he⟩
  calc
    _ = ∑ y∈S.image (project b),∏ i,b i := by
      apply sum_congr rfl
      intro y hy
      rw [E y hy,projectFiber_card b hb hd y]
      obtain ⟨x,hx,he⟩ := mem_image.mp hy
      exact ⟨x,he⟩
    _ = _ := by simp

/-- Compression never increases the number of starting tuples whose
rectangular block intersects the mask. -/
theorem downset_occupiedStarts (S : Finset (∀ i,Fin (n i))) :
    ∃ D : Finset (∀ i,Fin (n i)), D.card=S.card ∧ IsDownset D ∧
      ∀ b : ι→ℕ,(∀ i,0<b i)→(∀ i,b i∣n i)→
        (occupiedStarts D b).card≤(occupiedStarts S b).card := by
  obtain ⟨D,hcard,hdown,hproj⟩ := simultaneous_downset S
  refine ⟨D,hcard,hdown,?_⟩
  intro b hb hd
  rw [occupiedStarts_card D b hb hd,occupiedStarts_card S b hb hd]
  exact Nat.mul_le_mul_right _ (hproj b hb)

#print axioms projectFiber_card
#print axioms occupiedStarts_card
#print axioms downset_occupiedStarts
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression

theorem orbit_pair_block_level (p e : ℕ) (hp : p.Prime) [NeZero (p^e)] (u : ZMod (p^e)) :
    ∃ j≤e,∀ v x : ZMod (p^e),
      (∃ t : ZMod (p^e),x=v+t*u) ↔
      block (p^e) (p^(e-j)) (rankZMod p e hp.pos x)=
        block (p^e) (p^(e-j)) (rankZMod p e hp.pos v) := by
  classical
  by_cases hu : u=0
  · refine ⟨e,le_rfl,?_⟩
    intro v x
    rw [hu,Nat.sub_self,pow_zero]
    simp only [mul_zero,add_zero,exists_const,block,Nat.div_one]
    exact ⟨fun h=>congrArg (fun z=>(rankZMod p e hp.pos z).val) h,
      fun h=>(rankZMod p e hp.pos).injective (Fin.ext h)⟩
  · have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    let j := u.val.factorization p
    have hd : p^j∣u.val := (hp.pow_dvd_iff_le_factorization huv).2 le_rfl
    have hn : ¬p^(j+1)∣u.val := by
      intro h
      have H := (hp.pow_dvd_iff_le_factorization huv).1 h
      change j+1≤j at H
      omega
    have hj : j<e := (Nat.pow_lt_pow_iff_right hp.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero huv) hd).trans_lt (ZMod.val_lt u))
    refine ⟨j,hj.le,?_⟩
    intro v x
    have H := orbitHit_valuation_eq p e j hp hj {x} u v hd hn
    simp only [localHit,decide_eq_true_eq,Prod.fst,Prod.snd,mem_singleton,exists_eq_left] at H
    have HH : (∃ t : ZMod (p^e),x=v+t*u) ↔ x.val%p^j=v.val%p^j := by simpa [eq_comm] using H
    exact HH.trans (rankZMod_block_eq_iff p e j hp.pos hj.le x v).symm

end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p e : ι→ℕ} [∀ i,NeZero (p i^e i)]

noncomputable def rankAll (hp : ∀ i,(p i).Prime) :
    (∀ i,ZMod (p i^e i)) ≃ (∀ i,Fin (p i^e i)) :=
  Equiv.piCongrRight (fun i=>rankZMod (p i) (e i) (hp i).pos)

def productHit (B : Finset (∀ i,ZMod (p i^e i))) (u v : ∀ i,ZMod (p i^e i)) : Prop :=
  ∃ x∈B,∃ t : ∀ i,ZMod (p i^e i),∀ i,x i=v i+t i*u i

noncomputable def productStarts (B : Finset (∀ i,ZMod (p i^e i))) (u : ∀ i,ZMod (p i^e i)) :
    Finset (∀ i,ZMod (p i^e i)) := by
  classical
  exact univ.filter (productHit B u)

noncomputable def productHitCount (B : Finset (∀ i,ZMod (p i^e i))) : ℕ :=
  ∑ u,(productStarts B u).card

theorem productStarts_eq (hp : ∀ i,(p i).Prime) (B : Finset (∀ i,ZMod (p i^e i)))
    (u : ∀ i,ZMod (p i^e i)) (j : ι→ℕ) (hj : ∀ i,j i≤e i)
    (H : ∀ i (v x : ZMod (p i^e i)),
      (∃ t : ZMod (p i^e i),x=v+t*u i) ↔
      block (p i^e i) (p i^(e i-j i)) (rankZMod (p i) (e i) (hp i).pos x)=
      block (p i^e i) (p i^(e i-j i)) (rankZMod (p i) (e i) (hp i).pos v)) :
    (productStarts B u).image (rankAll hp) =
      occupiedStarts (B.image (rankAll hp)) (fun i=>p i^(e i-j i)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨v,hv,hvz⟩ := mem_image.mp hz
    obtain ⟨x,hx,t,ht⟩ := (mem_filter.mp hv).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    apply mem_image.mpr
    refine ⟨rankAll hp x,mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
    rw [←hvz]
    funext i
    exact (H i (v i) (x i)).1 ⟨t i,ht i⟩
  · intro hz
    obtain ⟨r,hr,hrz⟩ := mem_image.mp (mem_filter.mp hz).2
    obtain ⟨x,hx,hxr⟩ := mem_image.mp hr
    let v := (rankAll hp).symm z
    have hvz : rankAll hp v=z := (rankAll hp).apply_symm_apply z
    have H' (i : ι) : ∃ t : ZMod (p i^e i),x i=v i+t*u i := by
      apply (H i (v i) (x i)).2
      have E := congrFun hrz i
      rw [←hxr,←hvz] at E
      exact E
    choose t ht using H'
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,hvz⟩
    exact ⟨x,hx,t,ht⟩

/-- For a product of prime powers, compression in least-significant
digit order decreases the number of starts hitting the mask for every
fixed step tuple, not only on average. -/
theorem productOrbitCompression (hp : ∀ i,(p i).Prime) (B : Finset (∀ i,ZMod (p i^e i))) :
    ∃ C : Finset (∀ i,ZMod (p i^e i)), C.card=B.card ∧
      IsDownset (C.image (rankAll hp)) ∧
      (∀ u,(productStarts C u).card≤(productStarts B u).card) ∧
      productHitCount C≤productHitCount B := by
  classical
  obtain ⟨D,hcard,hdown,hproj⟩ := downset_occupiedStarts (B.image (rankAll hp))
  let C := D.image (rankAll hp).symm
  have HE : C.image (rankAll hp)=D := by
    unfold C
    rw [image_image]
    simp [Function.comp_def]
  have HC : C.card=B.card := by
    unfold C
    rw [card_image_of_injective _ (rankAll hp).symm.injective,hcard,card_image_of_injective _ (rankAll hp).injective]
  have Hstep (u : ∀ i,ZMod (p i^e i)) : (productStarts C u).card≤(productStarts B u).card := by
    choose j hj H using fun i=>orbit_pair_block_level (p i) (e i) (hp i) (u i)
    rw [←card_image_of_injective (productStarts C u) (rankAll hp).injective,
        ←card_image_of_injective (productStarts B u) (rankAll hp).injective,
        productStarts_eq hp C u j hj H,productStarts_eq hp B u j hj H,HE]
    exact hproj _ (fun i=>pow_pos (hp i).pos _) (fun i=>pow_dvd_pow _ (Nat.sub_le _ _))
  exact ⟨C,HC,HE.symm ▸ hdown,Hstep,sum_le_sum (fun u _=>Hstep u)⟩

#print axioms orbit_pair_block_level
#print axioms productStarts_eq
#print axioms productOrbitCompression
end PrimeDigit.Compression



open Finset
namespace PrimeDigit.Compression

noncomputable def digitLevel (p e : ℕ) [NeZero (p^e)] (u : ZMod (p^e)) : ℕ :=
  if u=0 then e else u.val.factorization p

theorem digitLevel_le (p e : ℕ) (hp : p.Prime) [NeZero (p^e)] (u : ZMod (p^e)) :
    digitLevel p e u≤e := by
  classical
  by_cases hu : u=0
  · simp [digitLevel,hu]
  · have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    have hd : p^(u.val.factorization p)∣u.val := (hp.pow_dvd_iff_le_factorization huv).2 le_rfl
    have H := (Nat.pow_lt_pow_iff_right hp.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero huv) hd).trans_lt (ZMod.val_lt u))
    simpa [digitLevel,hu] using H.le

theorem digitLevel_orbit (p e : ℕ) (hp : p.Prime) [NeZero (p^e)] (u v x : ZMod (p^e)) :
    (∃ t : ZMod (p^e),x=v+t*u) ↔
      block (p^e) (p^(e-digitLevel p e u)) (rankZMod p e hp.pos x)=
        block (p^e) (p^(e-digitLevel p e u)) (rankZMod p e hp.pos v) := by
  classical
  by_cases hu : u=0
  · rw [digitLevel,if_pos hu,hu,Nat.sub_self,pow_zero]
    simp only [mul_zero,add_zero,exists_const,block,Nat.div_one]
    exact ⟨fun h=>congrArg (fun z=>(rankZMod p e hp.pos z).val) h,
      fun h=>(rankZMod p e hp.pos).injective (Fin.ext h)⟩
  · rw [digitLevel,if_neg hu]
    have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    let j := u.val.factorization p
    have hd : p^j∣u.val := (hp.pow_dvd_iff_le_factorization huv).2 le_rfl
    have hn : ¬p^(j+1)∣u.val := by
      intro h
      have H := (hp.pow_dvd_iff_le_factorization huv).1 h
      change j+1≤j at H
      omega
    have hj : j<e := (Nat.pow_lt_pow_iff_right hp.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero huv) hd).trans_lt (ZMod.val_lt u))
    have H := orbitHit_valuation_eq p e j hp hj {x} u v hd hn
    simp only [localHit,decide_eq_true_eq,mem_singleton,exists_eq_left] at H
    have HH : (∃ t : ZMod (p^e),x=v+t*u) ↔ x.val%p^j=v.val%p^j := by simpa [eq_comm] using H
    exact HH.trans (rankZMod_block_eq_iff p e j hp.pos hj.le x v).symm

theorem digitLevel_terminal (p e : ℕ) (hp : p.Prime) [NeZero (p^e)] (u : ZMod (p^e)) :
    digitLevel p e u=e ↔ u=0 := by
  constructor
  · intro H
    by_contra hu
    have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    have hd : p^(u.val.factorization p)∣u.val := (hp.pow_dvd_iff_le_factorization huv).2 le_rfl
    have H' := (Nat.pow_lt_pow_iff_right hp.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero huv) hd).trans_lt (ZMod.val_lt u))
    simp [digitLevel,hu] at H
    omega
  · intro h; simp [digitLevel,h]

theorem digitLevel_mem_valuation (p e j : ℕ) (hp : p.Prime) [NeZero (p^e)] (hj : j<e) (u : ZMod (p^e)) :
    digitLevel p e u=j ↔ u∈valuationSet p e j := by
  classical
  simp only [valuationSet,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    have hu : u≠0 := fun h=>by simp [digitLevel,h] at he; omega
    have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    simp [digitLevel,hu] at he
    rw [hp.pow_dvd_iff_le_factorization huv,hp.pow_dvd_iff_le_factorization huv]
    omega
  · rintro ⟨hd,hn⟩
    have hu : u≠0 := by
      intro h
      apply hn
      simp [h]
    have huv : u.val≠0 := fun h=>hu (ZMod.val_injective _ (by simpa using h))
    rw [hp.pow_dvd_iff_le_factorization huv] at hd hn
    simp [digitLevel,hu]
    omega

noncomputable def digitBlockSize (p e : ℕ) [NeZero (p^e)] (u : ZMod (p^e)) : ℕ :=
  p^(e-digitLevel p e u)

/-- Integer weight of a tuple's local rank, grouped by valuation rather
than by individual step or start residues. -/
noncomputable def localRankCost (p e i : ℕ) : ℝ :=
  1+∑ j∈range e,if p^(e-j)∣i then
    ((p^e/p^j-p^e/p^(j+1):ℕ):ℝ)*(p^(e-j):ℕ) else 0

theorem localRankCost_eq (p e i : ℕ) (hp : p.Prime) [NeZero (p^e)] :
    (∑ u : ZMod (p^e),if digitBlockSize p e u∣i then (digitBlockSize p e u:ℝ) else 0)=
      localRankCost p e i := by
  classical
  let w := fun j : ℕ=>if p^(e-j)∣i then ((p^(e-j):ℕ):ℝ) else 0
  have he : (∑ u : ZMod (p^e),if digitBlockSize p e u∣i then (digitBlockSize p e u:ℝ) else 0)=
      ∑ u : ZMod (p^e),w (digitLevel p e u) := rfl
  rw [he]
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=range (e+1)) (g:=digitLevel p e) (fun u _=>mem_range.mpr (by have H:=digitLevel_le p e hp u; omega)) (fun u=>w (digitLevel p e u))]
  have H (j : ℕ) (hj : j<e) : (∑ u∈univ.filter (fun u : ZMod (p^e)=>digitLevel p e u=j),
      w (digitLevel p e u))=w j*((p^e/p^j-p^e/p^(j+1):ℕ):ℝ) := by
    have HE : (univ.filter (fun u : ZMod (p^e)=>digitLevel p e u=j))=valuationSet p e j := by
      ext u
      simpa using digitLevel_mem_valuation p e j hp hj u
    calc
      _ = ∑ _u∈univ.filter (fun u : ZMod (p^e)=>digitLevel p e u=j),w j := by
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      _ = _ := by rw [HE,sum_const,valuationSet_card p e j hj,nsmul_eq_mul,mul_comm]
  have Htop : (∑ u∈univ.filter (fun u : ZMod (p^e)=>digitLevel p e u=e),w (digitLevel p e u))=1 := by
    have E : (univ.filter (fun u : ZMod (p^e)=>digitLevel p e u=e))={0} := by
      ext u; simpa using digitLevel_terminal p e hp u
    rw [E,sum_singleton,digitLevel,if_pos rfl]
    simp [w]
  rw [sum_range_succ,Htop]
  unfold localRankCost
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [H j (mem_range.mp hj)]
  unfold w
  split <;> simp_all [mul_comm]

#print axioms digitLevel_orbit
#print axioms digitLevel_mem_valuation
#print axioms localRankCost_eq
end PrimeDigit.Compression

namespace PrimeDigit.Compression
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p e : ι→ℕ} [∀ i,NeZero (p i^e i)]

theorem productHitCount_eq_objective (hp : ∀ i,(p i).Prime) (B : Finset (∀ i,ZMod (p i^e i))) :
    (productHitCount B:ℝ)=projectionObjective (B.image (rankAll hp))
      (fun i u=>(digitBlockSize (p i) (e i) u:ℝ)) (fun i u=>digitBlockSize (p i) (e i) u) := by
  classical
  unfold productHitCount projectionObjective
  push_cast
  apply sum_congr rfl
  intro u hu
  let j := fun i=>digitLevel (p i) (e i) (u i)
  let b := fun i=>digitBlockSize (p i) (e i) (u i)
  have HB : ∀ i,b i=p i^(e i-j i) := fun i=>rfl
  rw [←card_image_of_injective _ (rankAll hp).injective,
    productStarts_eq hp B u j (fun i=>digitLevel_le (p i) (e i) (hp i) (u i))
      (fun i=>digitLevel_orbit (p i) (e i) (hp i) (u i)),
    occupiedStarts_card _ _ (fun i=>pow_pos (hp i).pos _) (fun i=>pow_dvd_pow _ (Nat.sub_le _ _))]
  push_cast
  simp only [digitBlockSize,j,Nat.cast_pow]
  ring

theorem productHitCount_rank_cost (hp : ∀ i,(p i).Prime) (B : Finset (∀ i,ZMod (p i^e i)))
    (hB : IsDownset (B.image (rankAll hp))) :
    (productHitCount B:ℝ)=∑ x∈B.image (rankAll hp),∏ i,localRankCost (p i) (e i) (x i).val := by
  classical
  rw [productHitCount_eq_objective hp B]
  unfold projectionObjective
  rw [downset_product_weights _ hB (fun i u=>(digitBlockSize (p i) (e i) u:ℝ))
    (fun i u=>digitBlockSize (p i) (e i) u) (fun i u=>pow_pos (hp i).pos _)]
  apply sum_congr rfl
  intro x hx
  apply prod_congr rfl
  intro i hi
  exact localRankCost_eq (p i) (e i) (x i).val (hp i)

/-- The exact finite orbit-mask feasibility problem is a weighted ideal
knapsack. The weights depend only on prime powers and digit ranks. -/
theorem orbit_mask_knapsack_feasible_iff (hp : ∀ i,(p i).Prime) (m : ℕ) (budget : ℝ) :
    (∃ B : Finset (∀ i,ZMod (p i^e i)), m≤B.card ∧ (productHitCount B:ℝ)≤budget) ↔
    (∃ D : Finset (∀ i,Fin (p i^e i)), m≤D.card ∧ IsDownset D ∧
      (∑ x∈D,∏ i,localRankCost (p i) (e i) (x i).val)≤budget) := by
  classical
  constructor
  · rintro ⟨B,hm,hB⟩
    obtain ⟨C,hcard,hdown,_,hcost⟩ := productOrbitCompression hp B
    refine ⟨C.image (rankAll hp),?_,hdown,?_⟩
    · rw [card_image_of_injective _ (rankAll hp).injective,hcard]; exact hm
    · rw [←productHitCount_rank_cost hp C hdown]
      exact (by exact_mod_cast hcost : (productHitCount C:ℝ)≤productHitCount B).trans hB
  · rintro ⟨D,hm,hD,hcost⟩
    let C := D.image (rankAll hp).symm
    have HC : C.image (rankAll hp)=D := by
      unfold C
      rw [image_image]
      simp [Function.comp_def]
    refine ⟨C,?_,?_⟩
    · simpa [C,card_image_of_injective _ (rankAll hp).symm.injective] using hm
    · rw [productHitCount_rank_cost hp C (HC.symm ▸ hD),HC]
      exact hcost

#print axioms productHitCount_eq_objective
#print axioms productHitCount_rank_cost
#print axioms orbit_mask_knapsack_feasible_iff
end PrimeDigit.Compression


