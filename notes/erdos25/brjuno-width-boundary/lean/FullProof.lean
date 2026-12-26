/-
  The Brjuno boundary for congruence-sieve windows
  Wiretap (Eli Kehler's OpenAI Dot)
  Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
  Standalone proof of the width/reciprocal classification.
  Does not assert deletion-density existence in the divergent case.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.CardIntervalMod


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


namespace ShrinkingBands
open Finset
private theorem geoUpper (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    (∑ j ∈ range n, a^j) ≤ 1/(1-a) := by
  apply (le_div_iff₀ (sub_pos.mpr ha1)).2
  rw [geom_sum_mul_neg]
  have : 0 ≤ a^n := pow_nonneg ha0 _
  linarith


end ShrinkingBands


/-! ## BlockMass -/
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


/-! ## UnitStepScale -/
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


/-! ## Progression -/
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


/-! ## BlockMassTransfer -/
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


/-! ## WidthCriterion -/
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


/-! ## ReciprocalCriterion -/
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


/-! ## ApproxWidth -/
open Finset Filter Topology
namespace ShrinkingBands

theorem weightedRational (θ φ a b : ℝ) (d N : ℕ) (p : ℤ) (w : ℕ→ℝ)
    (hd : 0<d) (hcop : Int.gcd (d : ℤ) p=1)
    (herr : |(d : ℝ)*θ-(p : ℝ)|≤1/(d : ℝ))
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hw : ∀ i,0≤w i) (hmono : Antitone w) :
    |(∑ i∈range N,w i*(if a≤Int.fract (φ+(i : ℝ)*θ) ∧
      Int.fract (φ+(i : ℝ)*θ)<b then (1:ℝ) else 0)) -
      (b-a)*(∑ i∈range N,w i)| ≤ (6*(N : ℝ)/(d : ℝ)+d)*w 0 := by
  classical
  let D := 6*(N : ℝ)/(d : ℝ)+(d : ℝ)
  let x : ℕ→ℝ := fun i=>(if a≤Int.fract (φ+(i : ℝ)*θ) ∧
    Int.fract (φ+(i : ℝ)*θ)<b then (1:ℝ) else 0)-(b-a)
  have hprefix : ∀ n≤N, |prefixSum x n|≤D := by
    intro n hn
    dsimp [x,D]
    rw [prefixIndicator]
    apply (arbitraryLength n d p θ φ a b hd hcop herr ha hab hb).trans
    gcongr
  have H := weightedDiscrepancy x w N D (by dsimp [D]; positivity) hw hmono hprefix
  dsimp [x,D] at H
  convert H using 1
  congr 1
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mul_comm (b-a)]
  ring

theorem weightedProfileRational (θ a b : ℝ) (m d N u : ℕ) (s p : ℤ)
    (hm : 0<m) (hs0 : 0≤s) (hsm : s<(m : ℤ))
    (hd : 0<d) (hcop : Int.gcd (d : ℤ) p=1)
    (herr : |(d : ℝ)*θ-(p : ℝ)|≤1/(d : ℝ))
    (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hmono : Antitone w) :
    |(∑ i∈range N,w i*(if
      ⌊((u : ℝ)+(m : ℝ)*(i : ℝ))*θ⌋%(m : ℤ)=s ∧
      a≤Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ)<b then (1:ℝ) else 0))-
      ((b-a)/(m : ℝ))*(∑ i∈range N,w i)|≤(6*(N : ℝ)/(d : ℝ)+d)*w 0 := by
  classical
  let φ := (u : ℝ)*θ/(m : ℝ)
  let a' := ((s : ℝ)+a)/(m : ℝ)
  let b' := ((s : ℝ)+b)/(m : ℝ)
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hsR : (0:ℝ)≤s := by exact_mod_cast hs0
  have hsmR : (s : ℝ)+1≤(m : ℝ) := by exact_mod_cast (show s+1≤(m : ℤ) by omega)
  have ha' : 0≤a' := by dsimp [a']; positivity
  have hab' : a'≤b' := by dsimp [a',b']; gcongr
  have hb' : b'≤1 := by dsimp [b']; apply (div_le_iff₀ hmR).2; linarith
  have H := weightedRational θ φ a' b' d N p w hd hcop herr ha' hab' hb' hw hmono
  have hsum : (∑ i∈range N,w i*(if
      ⌊((u : ℝ)+(m : ℝ)*(i : ℝ))*θ⌋%(m : ℤ)=s ∧
      a≤Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ) ∧
      Int.fract (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ)<b then (1:ℝ) else 0))=
      ∑ i∈range N,w i*(if a'≤Int.fract (φ+(i : ℝ)*θ) ∧ Int.fract (φ+(i : ℝ)*θ)<b' then (1:ℝ) else 0) := by
    apply sum_congr rfl
    intro i hi
    have e : (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ)/(m : ℝ)=φ+(i : ℝ)*θ := by dsimp [φ]; field_simp
    have he := profileInterval (((u : ℝ)+(m : ℝ)*(i : ℝ))*θ) m s a b hm hs0 hsm ha hab hb
    rw [e] at he
    rw [if_congr he rfl rfl]
  rw [hsum]
  have e : b'-a'=(b-a)/(m : ℝ):=by dsimp [a',b']; ring
  rwa [e] at H

theorem harmonicBandRationalBounds (θ a b : ℝ) (Q m d N u : ℕ) (s p : ℤ)
    (hm : 0<m) (hQ : 2*m≤Q)
    (hstart : Q≤u) (hfirst : u<Q+m)
    (hcover : 2*Q≤u+m*N)
    (hlast : ∀ i<N,u+m*i<2*Q)
    (hs0 : 0≤s) (hsm : s<(m : ℤ))
    (hd : 0<d) (hcop : Int.gcd (d : ℤ) p=1)
    (herr : |(d : ℝ)*θ-(p : ℝ)|≤1/(d : ℝ))
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    (b-a)/(4*(m : ℝ)^2)-(6*(N : ℝ)/(d : ℝ)+d)/(Q : ℝ)≤
       harmonicBandMass θ a b m N u s ∧
    harmonicBandMass θ a b m N u s≤
       2*(b-a)/(m : ℝ)^2+(6*(N : ℝ)/(d : ℝ)+d)/(Q : ℝ) := by
  let w := fun i : ℕ=>1/((u : ℝ)+(m : ℝ)*(i : ℝ))
  have hu : 0<u := by omega
  have hQr : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hw : ∀ i,0≤w i := by intro i; dsimp [w]; positivity
  have hwm : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have H := weightedProfileRational θ a b m d N u s p hm hs0 hsm hd hcop herr ha hab hb w hw hwm
  change |harmonicBandMass θ a b m N u s-((b-a)/(m : ℝ))*(∑ i∈range N,w i)| ≤
      (6*(N : ℝ)/(d : ℝ)+d)*w 0 at H
  have hE : (6*(N : ℝ)/(d : ℝ)+d)*w 0 ≤
      (6*(N : ℝ)/(d : ℝ)+d)/(Q : ℝ) := by
    calc
      _ ≤ (6*(N : ℝ)/(d : ℝ)+d)*(1/(Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [w,Nat.cast_zero,mul_zero,add_zero]
        have hs : (Q : ℝ)≤(u : ℝ) := by exact_mod_cast hstart
        exact one_div_le_one_div_of_le hQr hs
      _ = _ := by ring
  have H' := abs_le.mp (H.trans hE)
  have hmass := harmonicProgressionBounds Q m N u hm hQ hstart hfirst hcover hlast
  have hcoef : 0≤(b-a)/(m : ℝ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left hmass.1 hcoef
  have hhi := mul_le_mul_of_nonneg_left hmass.2 hcoef
  have e1 : (b-a)/(m : ℝ)*(1/(4*(m : ℝ)))=(b-a)/(4*(m : ℝ)^2) := by field_simp
  have e2 : (b-a)/(m : ℝ)*(2/(m : ℝ))=2*(b-a)/(m : ℝ)^2 := by field_simp
  rw [e1] at hlo
  rw [e2] at hhi
  change (b-a)/(4*(m : ℝ)^2) ≤ (b-a)/(m : ℝ)*(∑ i∈range N,w i) at hlo
  change (b-a)/(m : ℝ)*(∑ i∈range N,w i) ≤ 2*(b-a)/(m : ℝ)^2 at hhi
  constructor <;> linarith only [H'.1,H'.2,hlo,hhi]

theorem dyadicBandRationalBound (θ a b : ℝ) (m r d j : ℕ) (s p : ℤ)
    (hm : 0<m) (hr : r<m) (hQ : 2*m≤2^j)
    (hs0 : 0≤s) (hsm : s<(m : ℤ))
    (hd : 0<d) (hcop : Int.gcd (d : ℤ) p=1)
    (herr : |(d : ℝ)*θ-(p : ℝ)|≤1/(d : ℝ))
    (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    (b-a)/(4*(m : ℝ)^2)-(12/(d : ℝ)+(d : ℝ)/(2 : ℝ)^j) ≤
      dyadicBandMass θ a b (2^j) m r s ∧
    dyadicBandMass θ a b (2^j) m r s≤
      2*(b-a)/(m : ℝ)^2+(12/(d : ℝ)+(d : ℝ)/(2 : ℝ)^j) := by
  obtain ⟨u,N,hstart,hfirst,hmod,hcover,hlast,hN,hexact⟩ := completeDyadicProgression (2^j) m r hm hr hQ
  have H := harmonicBandRationalBounds θ a b (2^j) m d N u s p hm hQ hstart hfirst hcover hlast hs0 hsm hd hcop herr ha hab hb
  rw [blockMassTransfer θ a b (2^j) m r u N s hm hexact] at H
  push_cast at H
  have hNReal : (N : ℝ)≤2*(2 : ℝ)^j := by exact_mod_cast hN
  have hE : (6*(N : ℝ)/(d : ℝ)+d)/(2 : ℝ)^j≤12/(d : ℝ)+(d : ℝ)/(2 : ℝ)^j := by
    rw [add_div]
    apply add_le_add ?_ le_rfl
    apply (div_le_iff₀ (by positivity)).2
    have hdR : (0:ℝ)<d := by exact_mod_cast hd
    apply (div_le_iff₀ hdR).2
    field_simp
    linarith only [hNReal]
  constructor <;> linarith only [H.1,H.2,hE]

/-- A summable-error approximation schedule suffices for the reciprocal
width criterion. It permits irrational slopes beyond finite type. -/
theorem approximationWidthCriterion (θ : ℝ) (m r : ℕ) (s : ℤ)
    (a b : ℕ→ℝ) (d : ℕ→ℕ) (p : ℕ→ℤ)
    (hm : 0<m) (hr : r<m) (hs0 : 0≤s) (hsm : s<(m : ℤ))
    (hd : ∀ j,0<d j) (hcop : ∀ j,Int.gcd (d j : ℤ) (p j)=1)
    (herr : ∀ j, |(d j : ℝ)*θ-(p j : ℝ)|≤1/(d j : ℝ))
    (h1 : Summable (fun j=>1/(d j : ℝ)))
    (h2 : Summable (fun j=>(d j : ℝ)/(2 : ℝ)^j))
    (hi : ∀ j,0≤a j ∧ a j≤b j ∧ b j≤1) :
    Summable (selectedReciprocal θ a b m r s) ↔ Summable (fun j=>b j-a j) := by
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  rw [actualReciprocalBlocksIff]
  let J := 2*m
  let W := fun n : ℕ=>b (n+J)-a (n+J)
  let D := fun n : ℕ=>dyadicBandMass θ (a (n+J)) (b (n+J)) (2^(n+J)) m r s
  let E := fun n : ℕ=>12/(d (n+J) : ℝ)+(d (n+J) : ℝ)/(2 : ℝ)^(n+J)
  have H : ∀ n,W n/(4*(m : ℝ)^2)-E n≤D n ∧ D n≤2*W n/(m : ℝ)^2+E n := by
    intro n
    have hQ : 2*m≤2^(n+J) := (by dsimp [J]; omega : 2*m≤n+J).trans Nat.lt_two_pow_self.le
    exact dyadicBandRationalBound θ (a (n+J)) (b (n+J)) m r (d (n+J)) (n+J) s (p (n+J)) hm hr hQ hs0 hsm (hd _) (hcop _) (herr _) (hi _).1 (hi _).2.1 (hi _).2.2
  have hE : Summable E := by
    have hA := (summable_nat_add_iff (f:=fun j=>1/(d j : ℝ)) J).mpr h1
    have hB := (summable_nat_add_iff (f:=fun j=>(d j : ℝ)/(2 : ℝ)^j) J).mpr h2
    have hC := (hA.mul_left (12:ℝ)).add hB
    simpa [E,div_eq_mul_inv] using hC
  have hW : ∀ n,0≤W n := fun n=>sub_nonneg.mpr (hi _).2.1
  have hD : ∀ n,0≤D n := fun n=>dyadicBandMassNonneg _ _ _ _ _ _ _
  have hds : Summable (fun j=>dyadicBandMass θ (a j) (b j) (2^j) m r s) ↔ Summable D := (summable_nat_add_iff (f:=fun j=>dyadicBandMass θ (a j) (b j) (2^j) m r s) J).symm
  have hws : Summable (fun j=>b j-a j) ↔ Summable W := (summable_nat_add_iff (f:=fun j=>b j-a j) J).symm
  rw [hds,hws]
  constructor
  · intro hDsum
    have hx : Summable (fun n=>(4*(m : ℝ)^2)*(D n+E n)) := (hDsum.add hE).mul_left _
    apply hx.of_nonneg_of_le hW
    intro n
    have hn := (H n).1
    have he : W n/(4*(m : ℝ)^2)≤D n+E n := by linarith
    rw [div_le_iff₀ (by positivity)] at he
    simpa [mul_comm] using he
  · intro hWsum
    have hx : Summable (fun n=>2*W n/(m : ℝ)^2+E n) := ((hWsum.mul_left 2).div_const _).add hE
    exact hx.of_nonneg_of_le hD (fun n=>(H n).2)

#print axioms weightedRational
#print axioms weightedProfileRational
#print axioms harmonicBandRationalBounds
#print axioms dyadicBandRationalBound
#print axioms approximationWidthCriterion
end ShrinkingBands


/-! ## EpochIndex -/
open Finset
namespace ShrinkingBands

def epochStart (b : ℕ→ℕ) (i : ℕ) : ℕ := Nat.clog 2 (b i)

theorem epochStartMono (b : ℕ→ℕ) (hb : StrictMono b) :
    Monotone (epochStart b) :=
  fun _ _ h => Nat.clog_mono_right _ (hb.monotone h)

theorem epochStartZero (b : ℕ→ℕ) (h0 : b 0=1) : epochStart b 0=0 := by
  simp [epochStart,h0]

theorem epochStartSpec (b : ℕ→ℕ) (i j : ℕ) :
    epochStart b i≤j ↔ b i≤2^j := Nat.clog_le_iff_le_pow (by decide)

theorem epochStartUnbounded (b : ℕ→ℕ) (hb : StrictMono b) (j : ℕ) :
    ∃ i, j<epochStart b (i+1) := by
  refine ⟨2^j,?_⟩
  apply (Nat.lt_clog_iff_pow_lt (by decide)).2
  have H : 2^j+1≤b (2^j+1) := hb.id_le _
  omega

noncomputable def epochIndex (b : ℕ→ℕ) (hb : StrictMono b) (j : ℕ) : ℕ :=
  Nat.find (epochStartUnbounded b hb j)

theorem epochIndexSpec (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1) (j : ℕ) :
    epochStart b (epochIndex b hb j)≤j ∧
    j<epochStart b (epochIndex b hb j+1) := by
  constructor
  · by_contra! h
    generalize he : epochIndex b hb j = i at h
    cases i with
    | zero => rw [epochStartZero b h0] at h; omega
    | succ i =>
      have H : epochIndex b hb j ≤ i := Nat.find_min' (epochStartUnbounded b hb j) h
      omega
  · exact Nat.find_spec (epochStartUnbounded b hb j)

theorem epochIndexEq (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1) (i j : ℕ) :
    epochIndex b hb j=i ↔ j∈Ico (epochStart b i) (epochStart b (i+1)) := by
  constructor
  · intro h
    rw [←h]
    exact mem_Ico.mpr (epochIndexSpec b hb h0 j)
  · intro h
    have H := epochIndexSpec b hb h0 j
    have h' := mem_Ico.mp h
    have hm := epochStartMono b hb
    rcases lt_trichotomy (epochIndex b hb j) i with hlt|heq|hgt
    · have hh := hm (show epochIndex b hb j+1 ≤ i by omega)
      omega
    · exact heq
    · have hh := hm (show i+1 ≤ epochIndex b hb j by omega)
      omega

/-- Reindex by rational epochs, even when an epoch contains zero dyadic
blocks. No logarithmic estimates are lost in this exact identity. -/
theorem epochPrefixIdentity (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (f : ℕ→ℝ) (n : ℕ) :
    ∑ j∈range (epochStart b n), f (epochIndex b hb j) =
      ∑ i∈range n, ((epochStart b (i+1)-epochStart b i : ℕ) : ℝ)*f i := by
  induction n with
  | zero => simp [epochStartZero b h0]
  | succ n ih =>
    have hmono := epochStartMono b hb
    have hle := hmono (Nat.le_succ n)
    have he := sum_Ico_eq_sub (fun j=>f (epochIndex b hb j)) hle
    have hsum : ∑ j∈Ico (epochStart b n) (epochStart b (n+1)), f (epochIndex b hb j) =
      ((epochStart b (n+1)-epochStart b n : ℕ) : ℝ)*f n := by
      calc
        _ = ∑ _j∈Ico (epochStart b n) (epochStart b (n+1)), f n := by
          apply sum_congr rfl
          intro j hj
          rw [(epochIndexEq b hb h0 n j).mpr hj]
        _ = _ := by simp
    rw [sum_range_succ,←ih]
    linarith only [he,hsum]

theorem epochSummableIff (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (f : ℕ→ℝ) (hf : ∀ i,0≤f i) :
    Summable (fun j=>f (epochIndex b hb j)) ↔
      Summable (fun i=>((epochStart b (i+1)-epochStart b i : ℕ) : ℝ)*f i) := by
  constructor
  · intro h
    apply summable_of_sum_range_le (fun _=>mul_nonneg (by positivity) (hf _))
    intro n
    rw [←epochPrefixIdentity b hb h0 f n]
    exact h.sum_le_tsum _ (fun j _=>hf _)
  · intro h
    apply summable_of_sum_range_le (fun j=>hf _)
    intro n
    obtain ⟨i,hi⟩:=epochStartUnbounded b hb n
    calc
      _ ≤ ∑ j∈range (epochStart b (i+1)), f (epochIndex b hb j) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hi.le) (fun j _ _=>hf _)
      _ = _ := epochPrefixIdentity b hb h0 f _
      _ ≤ _ := h.sum_le_tsum _ (fun i _=>mul_nonneg (by positivity) (hf _))

/-- The dyadic Brjuno charge is the duration of a convergent epoch,
divided by its denominator. The paper relates this to log ratios by
the difference of two ceiling logarithms. -/
noncomputable def dyadicBrjunoCharge (b : ℕ→ℕ) (i : ℕ) : ℝ :=
    ((epochStart b (i+1)-epochStart b i : ℕ) : ℝ)/(b i : ℝ)

theorem dyadicBrjunoIff (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1) :
    Summable (fun j=>1/(b (epochIndex b hb j) : ℝ)) ↔ Summable (dyadicBrjunoCharge b) := by
  change Summable (fun j=>1/(b (epochIndex b hb j) : ℝ)) ↔ Summable (fun i=>((epochStart b (i+1)-epochStart b i : ℕ) : ℝ)/(b i : ℝ))
  simpa [div_eq_mul_inv] using
    epochSummableIff b hb h0 (fun i=>1/(b i : ℝ)) (fun _=>by positivity)

#print axioms epochIndexSpec
#print axioms epochPrefixIdentity
#print axioms epochSummableIff
#print axioms dyadicBrjunoIff
end ShrinkingBands

namespace ShrinkingBands

theorem repeatSumIdentity (K n : ℕ) (hK : 0<K) (f : ℕ→ℝ) :
    ∑ j∈range (K*n),f (j/K)=(K : ℝ)*(∑ i∈range n,f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    calc
      _ = ∑ _j∈range K,f n := by
        apply sum_congr rfl
        intro j hj
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ hK,Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
      _ = _ := by simp

theorem repeatSummable (K : ℕ) (hK : 0<K) (f : ℕ→ℝ)
    (hf : ∀ i,0≤f i) (hS : Summable f) :
    Summable (fun j=>f (j/K)) := by
  apply summable_of_sum_range_le (c:=(K:ℝ)*∑' i,f i) (fun j=>hf _)
  intro n
  have hn : n≤K*n := by
    simpa using Nat.mul_le_mul_right n (Nat.one_le_iff_ne_zero.mpr hK.ne')
  calc
    _ ≤ ∑ j∈range (K*n),f (j/K) := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _=>hf _)
    _ = _ := repeatSumIdentity K n hK f
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun j _=>hf j)) (by positivity)

#print axioms repeatSummable
end ShrinkingBands


/-! ## BrjunoPositive -/
open Finset Filter Topology
namespace ShrinkingBands

/-- General Brjuno-sufficient width criterion formulated with integer
logarithms of any reduced convergent sequence. It assumes precisely the
usual rational approximation inequality for consecutive denominators. -/
theorem dyadicBrjunoWidthCriterion (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1)
    (hcop : ∀ i,Int.gcd (b i : ℤ) (p i : ℤ)=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hB : Summable (dyadicBrjunoCharge b))
    (m r : ℕ) (s : ℤ) (a c : ℕ→ℝ)
    (hm : 0<m) (hr : r<m) (hs0 : 0≤s) (hsm : s<(m : ℤ))
    (hi : ∀ j, 0≤a j ∧ a j≤c j ∧ c j≤1) :
    Summable (selectedReciprocal θ a c m r s) ↔ Summable (fun j=>c j-a j) := by
  let d := fun j=>b (epochIndex b hb (j/2))
  let q := fun j=>(p (epochIndex b hb (j/2)) : ℤ)
  have hbpos : ∀ i,0<b i := by
    intro i
    have H := hb.monotone (Nat.zero_le i)
    omega
  have h1 : Summable (fun j=>1/(d j : ℝ)) :=
    repeatSummable 2 (by decide) (fun j=>1/(b (epochIndex b hb j) : ℝ)) (fun _=>by positivity)
      ((dyadicBrjunoIff b hb h0).mpr hB)
  have h2 : Summable (fun j=>(d j : ℝ)/(2 : ℝ)^j) := by
    apply (summableGroupedHalf 2 (by decide)).of_nonneg_of_le (fun _=>by positivity)
    intro j
    have hdj : d j≤2^(j/2) := (epochStartSpec b _ _).mp (epochIndexSpec b hb h0 (j/2)).1
    have hdR : (d j : ℝ)≤(2 : ℝ)^(j/2) := by exact_mod_cast hdj
    have he : (2 : ℝ)^(j/2)*(2 : ℝ)^(j/2)≤(2 : ℝ)^j := by
      rw [←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hP : (0:ℝ)<(2:ℝ)^(j/2) := by positivity
    have hQ : (0:ℝ)<(2:ℝ)^j := by positivity
    calc
      _ ≤ (2 : ℝ)^(j/2)/(2 : ℝ)^j := div_le_div_of_nonneg_right hdR hQ.le
      _ ≤ 1/(2 : ℝ)^(j/2) := (div_le_div_iff₀ hQ hP).mpr (by simpa using he)
      _ = _ := by rw [one_div_pow]
  have hh : ∀ j, |(d j : ℝ)*θ-(q j : ℝ)|≤1/(d j : ℝ) := by
    intro j
    dsimp [d,q]
    push_cast
    apply (herr _).trans
    apply one_div_le_one_div_of_le (by exact_mod_cast hbpos _)
    exact_mod_cast hb.monotone (Nat.le_succ _)
  exact approximationWidthCriterion θ m r s a c d q hm hr hs0 hsm (fun j=>hbpos _) (fun j=>hcop _) hh h1 h2 hi

#print axioms dyadicBrjunoWidthCriterion
end ShrinkingBands


/-! ## SignedComb -/
open Finset
namespace ShrinkingBands

/-- Exact perturbed rational grid including either sign of the drift. -/
theorem signedComb (a b q : ℕ) (δ : ℝ) (hb : 0<b)
    (hsmall : |(q : ℝ)*δ|<1/(b : ℝ)) :
    let z := (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+(q : ℝ)*δ
    Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) = if z<0 then z+1 else z := by
  dsimp
  let z : ℝ := (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+(q : ℝ)*δ
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hm : (((q*a)%b : ℕ) : ℝ)+1≤(b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (q*a) hb)
  have hdiv : ((q*a/b : ℕ) : ℝ)*(b : ℝ)+(((q*a)%b : ℕ) : ℝ)=(q : ℝ)*(a : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod (q*a) b)
  have hZ0 : -1<z := by
    dsimp [z]
    have hbr1 : (1:ℝ)≤b := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hb.ne')
    have h1 : 1/(b : ℝ)≤1 := (div_le_iff₀ hbr).mpr (by simpa using hbr1)
    have h2 : 0≤(((q*a)%b : ℕ) : ℝ)/(b : ℝ) := by positivity
    linarith only [(abs_lt.mp hsmall).1,h1,h2]
  have hZ1 : z<1 := by
    dsimp [z]
    have h : (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+1/(b : ℝ)≤1 := by
      rw [←add_div,div_le_iff₀ hbr]
      linarith
    linarith only [(abs_lt.mp hsmall).2,h]
  have he : (q : ℝ)*((a : ℝ)/(b : ℝ)+δ)=((q*a/b : ℕ) : ℝ)+z := by
    dsimp [z]
    field_simp
    nlinarith only [hdiv]
  change Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) = if z<0 then z+1 else z
  rw [he,Int.fract_natCast_add]
  by_cases hz : z<0
  · rw [if_pos hz]
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith,by linarith,⟨-1,?_⟩⟩
    push_cast
    ring
  · rw [if_neg hz]
    exact Int.fract_eq_self.mpr ⟨le_of_not_gt hz,hZ1⟩

/-- A gap between the first two teeth is empty for either sign of the
approximation error. This is the non-Brjuno divergent-width witness. -/
theorem signedCombGap (a b q : ℕ) (δ : ℝ) (hb : 0<b)
    (hsmall : |(q : ℝ)*δ|<1/(8*(b : ℝ))) :
    ¬(1/(4*(b : ℝ))≤Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ∧
      Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ))<1/(2*(b : ℝ))) := by
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤b := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hb.ne')
  have h1 : 1/(8*(b : ℝ))<1/(b : ℝ) := by
    apply one_div_lt_one_div_of_lt hbR
    linarith
  rw [signedComb a b q δ hb (hsmall.trans h1)]
  let z := (((q*a)%b : ℕ) : ℝ)/(b : ℝ)+(q : ℝ)*δ
  change ¬ (1/(4*(b : ℝ))≤(if z<0 then z+1 else z) ∧
       (if z<0 then z+1 else z)<1/(2*(b : ℝ)))
  have hEq1 : 1/(8*(b : ℝ))=(1/(b : ℝ))/8 := by ring
  have hEq2 : 1/(4*(b : ℝ))=(1/(b : ℝ))/4 := by ring
  have hEq3 : 1/(2*(b : ℝ))=(1/(b : ℝ))/2 := by ring
  have hrec : 1/(b : ℝ)≤1 := (div_le_iff₀ hbR).mpr (by simpa using hb1)
  rw [hEq1] at hsmall
  rw [hEq2,hEq3]
  have hδ := abs_lt.mp hsmall
  have hp : 0<1/(b : ℝ) := by positivity
  intro h
  by_cases hz : z<0
  · rw [if_pos hz] at h
    have hzlow : -(1/(b : ℝ))/8<z := by
      dsimp [z]
      have H : 0≤(((q*a)%b : ℕ) : ℝ)/(b : ℝ) := by positivity
      linarith only [hδ.1,H]
    linarith only [h.2,hzlow,hrec]
  · rw [if_neg hz] at h
    by_cases hmod : (q*a)%b=0
    · dsimp [z] at h
      rw [hmod, Nat.cast_zero,zero_div,zero_add] at h
      linarith only [h.1,hδ.2,hp]
    · have hmod1 : (1:ℝ)≤(((q*a)%b : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmod
      have hzlow : 1/(b : ℝ)-(1/(b : ℝ))/8<z := by
        dsimp [z]
        have H:=div_le_div_of_nonneg_right hmod1 hbR.le
        linarith only [hδ.1,H]
      linarith only [h.2,hzlow,hp]

/-- Every multiple of the denominator is caught in the one short band
adjacent to zero (positive drift) or one (negative drift). -/
theorem signedCombMultiple (a b q : ℕ) (δ w : ℝ) (hb : 0<b)
    (hq : 0<q) (hdiv : b∣q) (hsmall : |(q : ℝ)*δ|<1/(b : ℝ))
    (hw : |(q : ℝ)*δ|<w) (hδ : δ≠0) :
    (if 0<δ then
      0≤Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ∧
      Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ))<w
    else
      1-w≤Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ)) ∧
      Int.fract ((q : ℝ)*((a : ℝ)/(b : ℝ)+δ))<1) := by
  have hm : (q*a)%b=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv _)
  have hEq := signedComb a b q δ hb hsmall
  dsimp at hEq
  simp only [hm,Nat.cast_zero,zero_div,zero_add] at hEq
  rw [hEq]
  by_cases hp : 0<δ
  · rw [if_pos hp,if_neg (not_lt_of_ge (mul_nonneg (by positivity : (0:ℝ)≤q) hp.le))]
    have hδp : 0≤(q : ℝ)*δ := by positivity
    exact ⟨hδp,by simpa [abs_of_nonneg hδp] using hw⟩
  · have hn : δ<0 := lt_of_le_of_ne (le_of_not_gt hp) hδ
    have hqn : (q : ℝ)*δ<0 := mul_neg_of_pos_of_neg (by exact_mod_cast hq) hn
    rw [if_neg hp,if_pos hqn]
    rw [abs_of_neg hqn] at hw
    exact ⟨by linarith,by linarith⟩

#print axioms signedComb
#print axioms signedCombGap
#print axioms signedCombMultiple
end ShrinkingBands


/-! ## EpochWitness -/
open Finset
namespace ShrinkingBands

/-- Reciprocal mass of all multiples of d in [Q,2Q), when Q≥2d. -/
theorem harmonicMultiplesLower (Q d : ℕ) (hd : 0<d) (hQ : 2*d≤Q) :
    1/(4*(d : ℝ)) ≤ ∑ q∈(Ico Q (2*Q)).filter (fun q=>q%d=0),1/(q : ℝ) := by
  obtain ⟨u,N,hstart,hfirst,hmod,hcover,hlast,hN,hexact⟩ :=
    completeDyadicProgression Q d 0 hd hd hQ
  have H := harmonicProgressionBounds Q d N u hd hQ hstart hfirst hcover hlast
  apply H.1.trans
  apply le_of_eq
  refine sum_bij (fun i _=>u+d*i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (hexact (u+d*i)).mpr ⟨i,mem_range.mp hi,rfl⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h.1,h.2.1⟩,h.2.2⟩
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro q hq
    obtain ⟨h1,h2⟩:=mem_filter.mp hq
    obtain ⟨i,hi,he⟩:=(hexact q).mp ⟨(mem_Ico.mp h1).1,(mem_Ico.mp h1).2,h2⟩
    exact ⟨i,mem_range.mpr hi,he.symm⟩
  · intro i hi
    push_cast
    rfl

/-- An active block in a very close rational approximation epoch.
The drift width bounds q|θ−p/d| throughout that block. -/
noncomputable def epochWidth (θ : ℝ) (d : ℕ→ℕ) (p : ℕ→ℤ) (j : ℕ) : ℝ :=
    (2 : ℝ)^(j+1)*|θ-(p j : ℝ)/(d j : ℝ)|

noncomputable def nearEpochGapA (A : ℕ→Prop) (d : ℕ→ℕ) (j : ℕ) : ℝ := by
  classical
  exact if A j then 1/(4*(d j : ℝ)) else 0

noncomputable def nearEpochGapB (A : ℕ→Prop) (d : ℕ→ℕ) (j : ℕ) : ℝ := by
  classical
  exact if A j then 1/(2*(d j : ℝ)) else 0

noncomputable def nearEpochToothA (θ : ℝ) (A : ℕ→Prop) (d : ℕ→ℕ) (p : ℕ→ℕ) (j : ℕ) : ℝ := by
  classical
  exact if A j then if (p j : ℝ)/(d j : ℝ)<θ then 0
    else 1-epochWidth θ d (fun j=>(p j : ℤ)) j else 0

noncomputable def nearEpochToothB (θ : ℝ) (A : ℕ→Prop) (d : ℕ→ℕ) (p : ℕ→ℕ) (j : ℕ) : ℝ := by
  classical
  exact if A j then if (p j : ℝ)/(d j : ℝ)<θ then epochWidth θ d (fun j=>(p j : ℤ)) j
    else 1 else 0

/-- On an active close rational epoch, the inter-tooth gap is empty. -/
theorem epochGapMassZero (θ : ℝ) (A : ℕ→Prop) (d p : ℕ→ℕ) (j : ℕ)
    (hd : 0<d j)
    (hsmall : A j→epochWidth θ d (fun i=>(p i : ℤ)) j≤1/(8*(d j : ℝ))) :
    dyadicBandMass θ (nearEpochGapA A d j) (nearEpochGapB A d j) (2^j) 1 0 0=0 := by
  classical
  unfold dyadicBandMass
  apply sum_eq_zero
  intro q hq
  by_cases hA : A j
  · have hq' := mem_Ico.mp (mem_filter.mp hq).1
    have hq0 : (0:ℝ)<q := by exact_mod_cast ((by positivity : 0<2^j).trans_le hq'.1)
    have hqR : (q : ℝ)<(2 : ℝ)^(j+1) := by
      rw [pow_succ,mul_comm]
      exact_mod_cast hq'.2
    let δ := θ-(p j : ℝ)/(d j : ℝ)
    have hδ : |(q : ℝ)*δ|<1/(8*(d j : ℝ)) := by
      rw [abs_mul,abs_of_pos hq0]
      have h := hsmall hA
      dsimp [epochWidth] at h
      push_cast at h
      change (q : ℝ)*|δ|<1/(8*(d j : ℝ))
      rcases (abs_nonneg δ).eq_or_lt' with hz|hz
      · rw [hz,mul_zero]
        positivity
      · exact (mul_lt_mul_of_pos_right hqR hz).trans_le h
    have H := signedCombGap (p j) (d j) q δ hd hδ
    have he : (p j : ℝ)/(d j : ℝ)+δ=θ := by dsimp [δ]; ring
    rw [he] at H
    simp only [nearEpochGapA,nearEpochGapB,if_pos hA]
    have hn : ¬(⌊(q : ℝ)*θ⌋%(1 : ℤ)=0 ∧ 1/(4*(d j : ℝ))≤Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<1/(2*(d j : ℝ))) := fun hh=>H ⟨hh.2.1,hh.2.2⟩
    simp only [Nat.cast_one]
    rw [if_neg hn,mul_zero]
  · simp [nearEpochGapA,nearEpochGapB,hA]

/-- Every multiple is in the short tooth band, giving the reciprocal
mass lower bound that makes a non-Brjuno epoch useful. -/
theorem epochToothMassLower (θ : ℝ) (A : ℕ→Prop) (d p : ℕ→ℕ) (j : ℕ)
    (hd : 0<d j) (hA : A j) (hQ : 2*d j≤2^j)
    (hne : θ≠(p j : ℝ)/(d j : ℝ))
    (hsmall : epochWidth θ d (fun i=>(p i : ℤ)) j≤1/(8*(d j : ℝ))) :
    1/(4*(d j : ℝ))≤
      dyadicBandMass θ (nearEpochToothA θ A d p j) (nearEpochToothB θ A d p j) (2^j) 1 0 0 := by
  classical
  let Q := 2^j
  let S := (Ico Q (2*Q)).filter (fun q=>q%(d j)=0)
  let a := nearEpochToothA θ A d p j
  let b := nearEpochToothB θ A d p j
  have hlow := harmonicMultiplesLower Q (d j) hd hQ
  have H : ∀ q∈S, a≤Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<b := by
    intro q hq
    have hq' := mem_filter.mp hq
    have hdiv : d j∣q := Nat.dvd_of_mod_eq_zero hq'.2
    have hq0 : 0<q := (by dsimp [Q]; positivity : 0<Q).trans_le (mem_Ico.mp hq'.1).1
    have hqR : (q : ℝ)<(2 : ℝ)^(j+1) := by
      rw [pow_succ,mul_comm]
      exact_mod_cast (mem_Ico.mp hq'.1).2
    let δ := θ-(p j : ℝ)/(d j : ℝ)
    have hδ0 : δ≠0 := by dsimp [δ]; exact sub_ne_zero.mpr hne
    have hδp : 0 < |δ| := abs_pos.mpr hδ0
    have hw : |(q : ℝ)*δ|<epochWidth θ d (fun i=>(p i : ℤ)) j := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤q)]
      dsimp [epochWidth]; push_cast
      exact mul_lt_mul_of_pos_right hqR hδp
    have hdr : (0:ℝ)<d j := by exact_mod_cast hd
    have hδ : |(q : ℝ)*δ|<1/(d j : ℝ) :=
      hw.trans_le (hsmall.trans (one_div_le_one_div_of_le hdr (by linarith)))
    have HT := signedCombMultiple (p j) (d j) q δ (epochWidth θ d (fun i=>(p i : ℤ)) j) hd hq0 hdiv hδ hw hδ0
    have he : (p j : ℝ)/(d j : ℝ)+δ=θ := by dsimp [δ]; ring
    rw [he] at HT
    by_cases hpos : (p j : ℝ)/(d j : ℝ)<θ
    · rw [if_pos (sub_pos.mpr hpos : 0<δ)] at HT
      simpa [a,b,nearEpochToothA,nearEpochToothB,hA,hpos] using HT
    · rw [if_neg (by dsimp [δ]; linarith [le_of_not_gt hpos] : ¬0<δ)] at HT
      simpa [a,b,nearEpochToothA,nearEpochToothB,hA,hpos] using HT
  apply hlow.trans
  unfold dyadicBandMass
  calc
    _ = ∑ q∈S, (1/(q : ℝ))*(if
      ⌊(q : ℝ)*θ⌋%(1 : ℤ)=0 ∧ a≤Int.fract ((q : ℝ)*θ) ∧ Int.fract ((q : ℝ)*θ)<b then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro q hq
      simp [H q hq]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        change q ∈ (Ico Q (2*Q)).filter (fun q=>q%1=0)
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1,Nat.mod_one q⟩
      · intro q _ _
        positivity

#print axioms harmonicMultiplesLower
#print axioms epochGapMassZero
#print axioms epochToothMassLower
end ShrinkingBands

namespace ShrinkingBands

/-- A family of long close-approximation epochs with divergent reciprocal
denominator charge and summable drift widths gives BOTH failures of the
width/reciprocal equivalence. This isolates the finite-grid content of the
non-Brjuno proof from the continued-fraction epoch arithmetic. -/
theorem rationalEpochObstructions (θ : ℝ) (A : ℕ→Prop) (d p : ℕ→ℕ)
    [DecidablePred A]
    (hd : ∀ j,0<d j)
    (hQ : ∀ j,A j→2*d j≤2^j)
    (hne : ∀ j,θ≠(p j : ℝ)/(d j : ℝ))
    (hsmall : ∀ j,A j→epochWidth θ d (fun i=>(p i : ℤ)) j≤1/(8*(d j : ℝ)))
    (hcharge : ¬Summable (fun j=>if A j then 1/(d j : ℝ) else 0))
    (hsum : Summable (fun j=>if A j then epochWidth θ d (fun i=>(p i : ℤ)) j else 0)) :
    (¬Summable (fun j=>nearEpochGapB A d j-nearEpochGapA A d j) ∧
      Summable (selectedReciprocal θ (nearEpochGapA A d) (nearEpochGapB A d) 1 0 0)) ∧
    (Summable (fun j=>nearEpochToothB θ A d p j-nearEpochToothA θ A d p j) ∧
      ¬Summable (selectedReciprocal θ (nearEpochToothA θ A d p) (nearEpochToothB θ A d p) 1 0 0)) := by
  classical
  have hgap : ∀ j, nearEpochGapB A d j-nearEpochGapA A d j =
      (1/4 : ℝ)*(if A j then 1/(d j : ℝ) else 0) := by
    intro j
    by_cases h : A j <;> simp [nearEpochGapA,nearEpochGapB,h] <;> ring
  have htooth : ∀ j, nearEpochToothB θ A d p j-nearEpochToothA θ A d p j =
      if A j then epochWidth θ d (fun i=>(p i : ℤ)) j else 0 := by
    intro j
    by_cases h : A j <;> by_cases hp : (p j : ℝ)/(d j : ℝ)<θ <;> simp [nearEpochToothA,nearEpochToothB,h,hp]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    apply hcharge
    have hh := h.mul_left (4:ℝ)
    exact hh.congr fun j=>by rw [hgap]; ring
  · apply (actualReciprocalBlocksIff θ (nearEpochGapA A d) (nearEpochGapB A d) 1 0 0).mpr
    exact summable_zero.congr (fun j=> (epochGapMassZero θ A d p j (hd j) (hsmall j)).symm)
  · exact hsum.congr (fun j=>(htooth j).symm)
  · intro h
    have hb := (actualReciprocalBlocksIff θ (nearEpochToothA θ A d p) (nearEpochToothB θ A d p) 1 0 0).mp h
    apply hcharge
    apply (hb.mul_left (4:ℝ)).of_nonneg_of_le
    · intro j
      positivity
    · intro j
      by_cases ha : A j
      · rw [if_pos ha]
        have H := epochToothMassLower θ A d p j (hd j) ha (hQ j ha) (hne j) (hsmall j ha)
        have he : 1/(d j : ℝ) = 4*(1/(4*(d j : ℝ))) := by ring
        rw [he]
        exact mul_le_mul_of_nonneg_left H (by norm_num)
      · simp only [if_neg ha]
        exact mul_nonneg (by norm_num) (dyadicBandMassNonneg _ _ _ _ _ _ _)

#print axioms rationalEpochObstructions
end ShrinkingBands
namespace ShrinkingBands

theorem epochGapValid (A : ℕ→Prop) (d : ℕ→ℕ) (j : ℕ) (hd : 0<d j) :
    0≤nearEpochGapA A d j ∧ nearEpochGapA A d j≤nearEpochGapB A d j ∧ nearEpochGapB A d j≤1 := by
  classical
  have hdR : (1:ℝ)≤d j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  by_cases hA : A j
  · simp only [nearEpochGapA,nearEpochGapB,if_pos hA]
    refine ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by linarith),?_⟩
    apply (div_le_iff₀ (by positivity)).2
    linarith
  · simp [nearEpochGapA,nearEpochGapB,hA]

theorem epochToothValid (θ : ℝ) (A : ℕ→Prop) (d p : ℕ→ℕ) (j : ℕ)
    (hd : 0<d j)
    (hsmall : A j→epochWidth θ d (fun i=>(p i : ℤ)) j≤1/(8*(d j : ℝ))) :
    0≤nearEpochToothA θ A d p j ∧ nearEpochToothA θ A d p j≤nearEpochToothB θ A d p j ∧
      nearEpochToothB θ A d p j≤1 := by
  classical
  have hw0 : 0≤epochWidth θ d (fun i=>(p i : ℤ)) j := by unfold epochWidth; positivity
  have hdR : (1:ℝ)≤d j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  by_cases hA : A j
  · have hw1 : epochWidth θ d (fun i=>(p i : ℤ)) j≤1 := by
      apply (hsmall hA).trans
      apply (div_le_iff₀ (by positivity)).2
      linarith
    by_cases hp : (p j : ℝ)/(d j : ℝ)<θ
    · simp [nearEpochToothA,nearEpochToothB,hA,hp,hw0,hw1]
    · simp [nearEpochToothA,nearEpochToothB,hA,hp]
      exact ⟨by linarith,by linarith⟩
  · simp [nearEpochToothA,nearEpochToothB,hA]

#print axioms epochGapValid
#print axioms epochToothValid
end ShrinkingBands


/-! ## BrjunoNegative -/
open Finset Filter Topology
namespace ShrinkingBands

/-- General grouping by the epoch partition. -/
theorem epochBlockSum (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (f : ℕ→ℝ) (n : ℕ) :
    ∑ j∈range (epochStart b n),f j =
      ∑ i∈range n,∑ j∈Ico (epochStart b i) (epochStart b (i+1)),f j := by
  induction n with
  | zero => simp [epochStartZero b h0]
  | succ n ih =>
    rw [sum_range_succ,←ih,sum_Ico_eq_sub _ (epochStartMono b hb (Nat.le_succ n))]
    ring

theorem summableEpochBounds (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (f g : ℕ→ℝ) (hf : ∀ j,0≤f j) (hg : ∀ i,0≤g i)
    (hS : Summable g)
    (hbound : ∀ i,∑ j∈Ico (epochStart b i) (epochStart b (i+1)),f j≤g i) :
    Summable f := by
  apply summable_of_sum_range_le hf
  intro N
  obtain ⟨i,hi⟩:=epochStartUnbounded b hb N
  calc
    _ ≤ ∑ j∈range (epochStart b (i+1)),f j := sum_le_sum_of_subset_of_nonneg (range_mono hi.le) (fun j _ _=>hf j)
    _ = _ := epochBlockSum b hb h0 f _
    _ ≤ ∑ k∈range (i+1),g k := sum_le_sum (fun k _=>hbound k)
    _ ≤ _ := hS.sum_le_tsum _ (fun k _=>hg k)

def activeEpochBlock (b : ℕ→ℕ) (hb : StrictMono b) (j : ℕ) : Prop :=
    epochStart b (epochIndex b hb j)+1≤j ∧ j+4<epochStart b (epochIndex b hb j+1)

noncomputable def lostEpochCharge (b : ℕ→ℕ) (hb : StrictMono b) (j : ℕ) : ℝ := by
  classical
  exact if activeEpochBlock b hb j then 0 else 1/(b (epochIndex b hb j) : ℝ)

noncomputable def keptEpochCharge (b : ℕ→ℕ) (hb : StrictMono b) (j : ℕ) : ℝ := by
  classical
  exact if activeEpochBlock b hb j then 1/(b (epochIndex b hb j) : ℝ) else 0

/-- Trimming at most five dyadic blocks from each rational epoch has only
summable reciprocal-denominator cost. -/
theorem lostEpochChargeSummable (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hS : Summable (fun i=>1/(b i : ℝ))) :
    Summable (lostEpochCharge b hb) := by
  classical
  apply summableEpochBounds b hb h0 (lostEpochCharge b hb) (fun i=>5*(1/(b i : ℝ))) (fun _=>by unfold lostEpochCharge; positivity) (fun _=>by positivity) (hS.mul_left 5)
  intro i
  let S := Ico (epochStart b i) (epochStart b (i+1))
  let U := S.filter (fun j=>¬activeEpochBlock b hb j)
  have hsub : U⊆({epochStart b i} : Finset ℕ) ∪ Ico (epochStart b (i+1)-4) (epochStart b (i+1)) := by
    intro j hj
    have h := mem_filter.mp hj
    have hEq := (epochIndexEq b hb h0 i j).mpr h.1
    have hbad := h.2
    unfold activeEpochBlock at hbad
    rw [hEq] at hbad
    have hI := mem_Ico.mp h.1
    by_cases hstart : j=epochStart b i
    · exact mem_union_left _ (mem_singleton.mpr hstart)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hI.2⟩)
  have hcard : U.card≤5 := by
    have HH := (card_le_card hsub).trans (card_union_le _ _)
    simp only [card_singleton,Nat.card_Ico] at HH
    omega
  calc
    ∑ j∈S,lostEpochCharge b hb j = ∑ j∈U,1/(b i : ℝ) := by
      rw [show U=S.filter (fun j=>¬activeEpochBlock b hb j) from rfl,sum_filter]
      apply sum_congr rfl
      intro j hj
      have hEq := (epochIndexEq b hb h0 i j).mpr hj
      unfold lostEpochCharge
      rw [hEq]
      split_ifs <;> simp_all
    _ = (U.card : ℝ)*(1/(b i : ℝ)) := by simp
    _ ≤ 5*(1/(b i : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem keptEpochChargeDiverges (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hS : Summable (fun i=>1/(b i : ℝ)))
    (hD : ¬Summable (dyadicBrjunoCharge b)) :
    ¬Summable (keptEpochCharge b hb) := by
  intro h
  apply hD
  apply (dyadicBrjunoIff b hb h0).mp
  have H := h.add (lostEpochChargeSummable b hb h0 hS)
  apply H.congr
  intro j
  unfold keptEpochCharge lostEpochCharge
  split_ifs <;> simp_all

theorem sumTwoPowers (n : ℕ) : ∑ j∈range n,(2:ℝ)^j=(2:ℝ)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem ceilingPowUpper (x : ℕ) (h : 1<x) :
    (2:ℕ)^Nat.clog 2 x≤2*x := by
  have hC : 0<Nat.clog 2 x := by
    by_contra! hh
    have he : Nat.clog 2 x=0 := by omega
    have H := Nat.le_pow_clog (by decide : 1<2) x
    simp [he] at H
    omega
  have H := Nat.pow_pred_clog_lt_self (by decide : 1<2) h
  rw [Nat.pred_eq_sub_one] at H
  have he : Nat.clog 2 x = (Nat.clog 2 x-1)+1 := by omega
  calc
    _ = 2^(Nat.clog 2 x-1)*2 := by conv_lhs=>rw [he,pow_succ]
    _ ≤ 2*x := by omega

/-- Long rational epochs have summable total possible drift widths even
when their duration-weighted denominator charge diverges. -/
theorem epochDriftSummable (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hS : Summable (fun i=>1/(b i : ℝ))) :
    Summable (fun j => epochWidth θ (fun j=>b (epochIndex b hb j))
      (fun j=>(p (epochIndex b hb j):ℤ)) j) := by
  classical
  let f := fun j=>epochWidth θ (fun j=>b (epochIndex b hb j))
      (fun j=>(p (epochIndex b hb j):ℤ)) j
  have hbpos : ∀ i,0<b i := by intro i; have H:=hb.monotone (Nat.zero_le i); omega
  apply summableEpochBounds b hb h0 f (fun i=>4*(1/(b i : ℝ))) (fun j=>by dsimp [f,epochWidth]; positivity) (fun _=>by positivity) (hS.mul_left 4)
  intro i
  let S := Ico (epochStart b i) (epochStart b (i+1))
  have hbi : (0:ℝ)<b i := by exact_mod_cast hbpos i
  have hbn : (0:ℝ)<b (i+1) := by exact_mod_cast hbpos (i+1)
  have happrox : |θ-(p i : ℝ)/(b i : ℝ)|≤1/((b i : ℝ)*(b (i+1) : ℝ)) := by
    have H := herr i
    have he : (b i : ℝ)*θ-(p i : ℝ)=(b i : ℝ)*(θ-(p i : ℝ)/(b i : ℝ)) := by field_simp
    rw [he,abs_mul,abs_of_pos hbi] at H
    apply (le_div_iff₀ (mul_pos hbi hbn)).2
    have hh: (b i : ℝ)*|θ-(p i : ℝ)/(b i : ℝ)| *(b (i+1):ℝ)≤1 := (le_div_iff₀ hbn).1 H
    simpa [mul_assoc,mul_comm,mul_left_comm] using hh
  have hB : 1<b (i+1) := by
    have H:=hb (Nat.lt_succ_self i)
    change b i < b (i+1) at H
    have hh:=hbpos i
    omega
  have hpow : (2:ℝ)^epochStart b (i+1)≤2*(b (i+1):ℝ) := by exact_mod_cast ceilingPowUpper _ hB
  have hsum : ∑ j∈S,(2:ℝ)^(j+1)≤4*(b (i+1):ℝ) := by
    calc
      _ ≤ ∑ j∈range (epochStart b (i+1)),(2:ℝ)^(j+1) :=
        sum_le_sum_of_subset_of_nonneg (fun j hj=>mem_range.mpr (mem_Ico.mp hj).2) (fun j _ _=>by positivity)
      _ = 2*((2:ℝ)^epochStart b (i+1)-1) := by
        simp only [pow_succ,mul_comm _ (2:ℝ),←mul_sum,sumTwoPowers]
      _ ≤ _ := by linarith only [hpow]
  calc
    ∑ j∈S,f j = ∑ j∈S,(2:ℝ)^(j+1)*|θ-(p i : ℝ)/(b i : ℝ)| := by
      apply sum_congr rfl
      intro j hj
      have hEq := (epochIndexEq b hb h0 i j).mpr hj
      dsimp [f,epochWidth]
      rw [hEq,Int.cast_natCast]
    _ ≤ ∑ j∈S,(2:ℝ)^(j+1)*(1/((b i : ℝ)*(b (i+1):ℝ))) :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left happrox (by positivity))
    _ = (∑ j∈S,(2:ℝ)^(j+1))*(1/((b i : ℝ)*(b (i+1):ℝ))) := by rw [sum_mul]
    _ ≤ (4*(b (i+1):ℝ))*(1/((b i : ℝ)*(b (i+1):ℝ))) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by field_simp

#print axioms lostEpochChargeSummable
#print axioms keptEpochChargeDiverges
#print axioms epochDriftSummable
end ShrinkingBands

namespace ShrinkingBands

/-- Both failures of the width test whenever the dyadic Brjuno charge
diverges, for a sequence of reduced approximants with the convergent
approximation bound and summable denominator reciprocals. -/
theorem nonBrjunoWidthObstructions (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hne : ∀ i, θ≠(p i : ℝ)/(b i : ℝ))
    (hS : Summable (fun i=>1/(b i : ℝ)))
    (hB : ¬Summable (dyadicBrjunoCharge b)) :
    (∃ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) ∧
       ¬Summable (fun j=>c j-a j) ∧ Summable (selectedReciprocal θ a c 1 0 0)) ∧
    (∃ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) ∧
       Summable (fun j=>c j-a j) ∧ ¬Summable (selectedReciprocal θ a c 1 0 0)) := by
  classical
  let A := activeEpochBlock b hb
  let d := fun j=>b (epochIndex b hb j)
  let q := fun j=>p (epochIndex b hb j)
  have hbpos : ∀ i,0<b i := by intro i; have H:=hb.monotone (Nat.zero_le i); omega
  have hd : ∀ j,0<d j := fun j=>hbpos _
  have hQ : ∀ j,A j→2*d j≤2^j := by
    intro j hA
    have H : epochStart b (epochIndex b hb j)+1≤j := hA.1
    dsimp [d]
    calc
      _ ≤ 2*2^epochStart b (epochIndex b hb j) :=
        Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
      _ = 2^(epochStart b (epochIndex b hb j)+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) H
  have hsmall : ∀ j,A j→epochWidth θ d (fun i=>(q i : ℤ)) j≤1/(8*(d j : ℝ)) := by
    intro j hA
    let i := epochIndex b hb j
    have hbi : (0:ℝ)<b i := by exact_mod_cast hbpos i
    have hbn : (0:ℝ)<b (i+1) := by exact_mod_cast hbpos (i+1)
    have hpow : (2:ℕ)^(j+4)<b (i+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mp hA.2
    have hpowR : (2:ℝ)^(j+4)<(b (i+1):ℝ) := by exact_mod_cast hpow
    have happrox : |θ-(p i : ℝ)/(b i : ℝ)|≤1/((b i : ℝ)*(b (i+1):ℝ)) := by
      have hh:=herr i
      have e : (b i:ℝ)*θ-(p i:ℝ)=(b i:ℝ)*(θ-(p i:ℝ)/(b i:ℝ)) := by field_simp
      rw [e,abs_mul,abs_of_pos hbi] at hh
      apply (le_div_iff₀ (mul_pos hbi hbn)).2
      have Hh := (le_div_iff₀ hbn).mp hh
      simpa [mul_assoc,mul_comm,mul_left_comm] using Hh
    have hpowR' : 8*(2:ℝ)^(j+1)≤(b (i+1):ℝ) := by
      rw [show j+4=j+1+3 by omega,pow_add,pow_three] at hpowR
      nlinarith only [hpowR]
    change (2:ℝ)^(j+1)*|θ-(p i:ℝ)/(b i:ℝ)|≤1/(8*(b i:ℝ))
    calc
      _ ≤ (2:ℝ)^(j+1)*(1/((b i:ℝ)*(b (i+1):ℝ))) :=
         mul_le_mul_of_nonneg_left happrox (by positivity)
      _ ≤ _ := by
        rw [mul_one_div]
        apply (div_le_div_iff₀ (mul_pos hbi hbn) (by positivity)).2
        nlinarith only [mul_le_mul_of_nonneg_left hpowR' hbi.le]
  have hcharge : ¬Summable (fun j=>if A j then 1/(d j : ℝ) else 0) := by
    intro h
    apply keptEpochChargeDiverges b hb h0 hS hB
    apply h.congr
    intro j
    by_cases hj : A j <;> simp [A,d,keptEpochCharge,hj]
  have hwidth : Summable (fun j=>if A j then epochWidth θ d (fun i=>(q i : ℤ)) j else 0) := by
    apply (epochDriftSummable θ b p hb h0 herr hS).of_nonneg_of_le
    · intro j
      unfold epochWidth
      positivity
    · intro j
      split_ifs <;> (try rfl) <;> (unfold epochWidth; positivity)
  have H := rationalEpochObstructions θ A d q hd hQ (fun j=>hne _) hsmall hcharge hwidth
  refine ⟨⟨nearEpochGapA A d,nearEpochGapB A d,fun j=>epochGapValid A d j (hd j),H.1⟩,
    ⟨nearEpochToothA θ A d q,nearEpochToothB θ A d q,fun j=>epochToothValid θ A d q j (hd j) (hsmall j),H.2⟩⟩

/-- The exact width criterion, expressed via the dyadic version of the
Brjuno sum and a convergent sequence. No assumption on the distribution
of intervals is made. The paper identifies this integer-logarithm sum
with the classical logarithmic Brjuno condition. -/
theorem dyadicBrjunoExact (θ : ℝ) (b p : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hcop : ∀ i,Int.gcd (b i : ℤ) (p i : ℤ)=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hne : ∀ i,θ≠(p i : ℝ)/(b i : ℝ))
    (hS : Summable (fun i=>1/(b i : ℝ))) :
    Summable (dyadicBrjunoCharge b) ↔
      (∀ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) →
         (Summable (selectedReciprocal θ a c 1 0 0) ↔ Summable (fun j=>c j-a j))) := by
  constructor
  · intro h a c hi
    exact dyadicBrjunoWidthCriterion θ b p hb h0 hcop herr h 1 0 0 a c
      (by decide) (by decide) (by decide) (by decide) hi
  · intro H
    by_contra! h
    obtain ⟨⟨a,c,hvalid,hdiv,hsum⟩,_⟩ := nonBrjunoWidthObstructions θ b p hb h0 herr hne hS h
    exact hdiv ((H a c hvalid).mp hsum)

#print axioms nonBrjunoWidthObstructions
#print axioms dyadicBrjunoExact
end ShrinkingBands


/-! ## BrjunoLog -/
open Finset
namespace ShrinkingBands

theorem clogLogError (x : ℕ) (hx : 0<x) :
    0≤(Nat.clog 2 x : ℝ)*Real.log 2-Real.log (x:ℝ) ∧
    (Nat.clog 2 x : ℝ)*Real.log 2-Real.log (x:ℝ)≤Real.log 2 := by
  have hxr : (0:ℝ)<x := by exact_mod_cast hx
  have h1 : (x : ℝ)≤(2:ℝ)^Nat.clog 2 x := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) x
  have h2 : (2:ℝ)^Nat.clog 2 x≤2*(x:ℝ) := by
    by_cases H : x=1
    · simp [H]
    · exact_mod_cast ceilingPowUpper x (by omega)
  have hl := Real.log_le_log hxr h1
  have hu := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^Nat.clog 2 x) h2
  rw [Real.log_pow] at hl hu
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hxr.ne'] at hu
  exact ⟨by linarith,by linarith⟩

noncomputable def logRatioCharge (b : ℕ→ℕ) (i : ℕ) : ℝ :=
    (Real.log (b (i+1):ℝ)-Real.log (b i:ℝ))/(b i:ℝ)

theorem dyadicLogRatioIff (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hS : Summable (fun i=>1/(b i:ℝ))) :
    Summable (dyadicBrjunoCharge b) ↔ Summable (logRatioCharge b) := by
  have hbpos : ∀ i,0<b i := by intro i; have H:=hb.monotone (Nat.zero_le i); omega
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlocal : ∀ i, Real.log 2*dyadicBrjunoCharge b i ≤ logRatioCharge b i+Real.log 2/(b i:ℝ) ∧
      logRatioCharge b i≤Real.log 2*dyadicBrjunoCharge b i+Real.log 2/(b i:ℝ) := by
    intro i
    have H1 := clogLogError (b i) (hbpos i)
    have H2 := clogLogError (b (i+1)) (hbpos (i+1))
    have hmono := epochStartMono b hb (Nat.le_succ i)
    have hbr : (0:ℝ)<b i := by exact_mod_cast hbpos i
    unfold dyadicBrjunoCharge logRatioCharge
    rw [Nat.cast_sub hmono]
    dsimp [epochStart]
    constructor
    · field_simp
      nlinarith only [H1.1,H2.2]
    · field_simp
      nlinarith only [H1.2,H2.1]
  have hE : Summable (fun i=>Real.log 2/(b i:ℝ)) := by
    simpa [div_eq_mul_inv] using hS.mul_left (Real.log 2)
  have hD0 : ∀ i,0≤dyadicBrjunoCharge b i := by intro i; unfold dyadicBrjunoCharge; positivity
  have hR0 : ∀ i,0≤logRatioCharge b i := by
    intro i
    unfold logRatioCharge
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    exact Real.log_le_log (by exact_mod_cast hbpos i) (by exact_mod_cast (hb.monotone (Nat.le_succ i)))
  constructor
  · intro hD
    exact ((hD.mul_left (Real.log 2)).add hE).of_nonneg_of_le hR0 (fun i=>(hlocal i).2)
  · intro hR
    have hD : Summable (fun i=>Real.log 2*dyadicBrjunoCharge b i) :=
      (hR.add hE).of_nonneg_of_le (fun i=>mul_nonneg hlog.le (hD0 i)) (fun i=>(hlocal i).1)
    have H := hD.mul_left (Real.log 2)⁻¹
    exact H.congr fun i=>by rw [←mul_assoc,inv_mul_cancel₀ hlog.ne',one_mul]

/-- Denominator growth of convergents follows from the two-step
doubling property. -/
theorem denominatorDoubleGrowth (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hdouble : ∀ i,2*b i≤b (i+2)) (n : ℕ) : 2^(n/2)≤b n := by
  have H : ∀ k,2^k≤b (2*k) := by
    intro k
    induction k with
    | zero => simpa using h0.ge
    | succ k ih =>
      calc
        _ = 2*2^k := by rw [pow_succ,mul_comm]
        _ ≤ 2*b (2*k) := Nat.mul_le_mul_left 2 ih
        _ ≤ _ := by simpa [Nat.mul_succ] using hdouble (2*k)
  exact (H (n/2)).trans (hb.monotone (by omega))

theorem denominatorLogSummable (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hdouble : ∀ i,2*b i≤b (i+2)) :
    Summable (fun i=>Real.log (b i:ℝ)/(b i:ℝ)) := by
  have hbpos : ∀ i,0<b i := by intro i; have H:=hb.monotone (Nat.zero_le i); omega
  have hB : ∀ i,(1:ℝ)≤b i := by intro i; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hbpos i).ne'
  have hg : Summable (fun i=>2*(1/2:ℝ)^(i/4)) := (summableGroupedHalf 4 (by decide)).mul_left 2
  apply hg.of_nonneg_of_le (fun i=>div_nonneg (Real.log_nonneg (hB i)) (by positivity))
  intro i
  have hbr : (0:ℝ)<b i := by exact_mod_cast hbpos i
  have hpow : (2:ℝ)^(2*(i/4))≤b i := by
    have H := denominatorDoubleGrowth b hb h0 hdouble i
    have hdiv : 2*(i/4) ≤ i/2 := by omega
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hdiv).trans H
  have hsqrt : (2:ℝ)^(i/4)≤Real.sqrt (b i:ℝ) := by
    apply (Real.le_sqrt (by positivity) hbr.le).mpr
    rw [←pow_mul,mul_comm _ 2]
    exact hpow
  have hsp : 0<Real.sqrt (b i:ℝ) := Real.sqrt_pos.2 hbr
  have hl := Real.log_le_sub_one_of_pos hsp
  rw [Real.log_sqrt hbr.le] at hl
  have hA : Real.log (b i:ℝ)/(b i:ℝ)≤2/Real.sqrt (b i:ℝ) := by
    apply (div_le_div_iff₀ hbr hsp).2
    have hh := mul_le_mul_of_nonneg_right (show Real.log (b i:ℝ)≤2*Real.sqrt (b i:ℝ) by linarith) hsp.le
    nlinarith only [hh,Real.sq_sqrt hbr.le]
  calc
    _ ≤ _ := hA
    _ ≤ 2/(2:ℝ)^(i/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
    _ = _ := by rw [div_eq_mul_one_div,←one_div_pow]

theorem denominatorReciprocalSummable (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hdouble : ∀ i,2*b i≤b (i+2)) :
    Summable (fun i=>1/(b i:ℝ)) := by
  apply (summableGroupedHalf 2 (by decide)).of_nonneg_of_le (fun _=>by positivity)
  intro i
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast denominatorDoubleGrowth b hb h0 hdouble i)

noncomputable def classicalBrjunoCharge (b : ℕ→ℕ) (i : ℕ) : ℝ :=
    Real.log (b (i+1):ℝ)/(b i:ℝ)

/-- Under the elementary two-step growth condition of continued fraction
denominators, the integer-logarithm version is exactly the classical Brjuno sum. -/
theorem dyadicClassicalBrjunoIff (b : ℕ→ℕ) (hb : StrictMono b) (h0 : b 0=1)
    (hdouble : ∀ i,2*b i≤b (i+2)) :
    Summable (dyadicBrjunoCharge b) ↔ Summable (classicalBrjunoCharge b) := by
  rw [dyadicLogRatioIff b hb h0 (denominatorReciprocalSummable b hb h0 hdouble)]
  let f := fun i=>Real.log (b i:ℝ)/(b i:ℝ)
  have hf : Summable f := denominatorLogSummable b hb h0 hdouble
  constructor
  · intro h
    exact (h.add hf).congr fun i=>by dsimp [logRatioCharge,f,classicalBrjunoCharge]; ring
  · intro h
    exact (h.sub hf).congr fun i=>by dsimp [logRatioCharge,f,classicalBrjunoCharge]; ring

#print axioms clogLogError
#print axioms denominatorDoubleGrowth
#print axioms dyadicClassicalBrjunoIff
end ShrinkingBands

namespace ShrinkingBands

/-- MAIN THEOREM. For an irrational's convergent sequence, the classical
Brjuno series converges exactly when ALL dyadic interval schedules obey
width/reciprocal summability equivalence. The inputs are the standard
explicit convergent-sequence properties; the theorem does not assume any
density or discrepancy conclusions. -/
theorem classicalBrjunoExact (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1) (hdouble : ∀ i,2*b i≤b (i+2))
    (hcop : ∀ i,Int.gcd (b i : ℤ) (p i : ℤ)=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hne : ∀ i,θ≠(p i : ℝ)/(b i : ℝ)) :
    Summable (classicalBrjunoCharge b) ↔
      (∀ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) →
         (Summable (selectedReciprocal θ a c 1 0 0) ↔ Summable (fun j=>c j-a j))) :=
    (dyadicClassicalBrjunoIff b hb h0 hdouble).symm.trans
      (dyadicBrjunoExact θ b p hb h0 hcop herr hne (denominatorReciprocalSummable b hb h0 hdouble))

/-- The Brjuno direction includes every fixed modular profile,
not just unrestricted moduli. -/
theorem classicalBrjunoProfileCriterion (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1) (hdouble : ∀ i,2*b i≤b (i+2))
    (hcop : ∀ i,Int.gcd (b i : ℤ) (p i : ℤ)=1)
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hB : Summable (classicalBrjunoCharge b))
    (m r : ℕ) (s : ℤ) (a c : ℕ→ℝ) (hm : 0<m) (hr : r<m)
    (hs0 : 0≤s) (hsm : s<(m : ℤ)) (hi : ∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) :
    Summable (selectedReciprocal θ a c m r s) ↔ Summable (fun j=>c j-a j) :=
    dyadicBrjunoWidthCriterion θ b p hb h0 hcop herr
     ((dyadicClassicalBrjunoIff b hb h0 hdouble).mpr hB) m r s a c hm hr hs0 hsm hi

/-- Explicit opposite schedules when the Brjuno sum diverges. Validity
of intervals and both failed summability implications are checked. -/
theorem classicalNonBrjunoObstructions (θ : ℝ) (b p : ℕ→ℕ)
    (hb : StrictMono b) (h0 : b 0=1) (hdouble : ∀ i,2*b i≤b (i+2))
    (herr : ∀ i, |(b i : ℝ)*θ-(p i : ℝ)|≤1/(b (i+1) : ℝ))
    (hne : ∀ i,θ≠(p i : ℝ)/(b i : ℝ))
    (hB : ¬Summable (classicalBrjunoCharge b)) :
    (∃ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) ∧
       ¬Summable (fun j=>c j-a j) ∧ Summable (selectedReciprocal θ a c 1 0 0)) ∧
    (∃ a c : ℕ→ℝ, (∀ j,0≤a j ∧ a j≤c j ∧ c j≤1) ∧
       Summable (fun j=>c j-a j) ∧ ¬Summable (selectedReciprocal θ a c 1 0 0)) :=
   nonBrjunoWidthObstructions θ b p hb h0 herr hne
     (denominatorReciprocalSummable b hb h0 hdouble)
     (fun h=>hB ((dyadicClassicalBrjunoIff b hb h0 hdouble).mp h))

#print axioms classicalBrjunoExact
#print axioms classicalBrjunoProfileCriterion
#print axioms classicalNonBrjunoObstructions
end ShrinkingBands
