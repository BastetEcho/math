import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Deterministic pieces of the same-anchor coupling argument.
The Gaussian network estimates supplying the recurrence are not assumed as axioms;
they are explicit hypotheses of these lemmas. -/
namespace AnchorSampling

open scoped BigOperators

theorem sqrt_drop {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ≤ a - c * a * Real.sqrt a) :
    c * a / 2 ≤ Real.sqrt a - Real.sqrt b := by
  have hab : b ≤ a := by nlinarith [mul_nonneg (mul_nonneg hc ha) (Real.sqrt_nonneg a)]
  have ht := Real.sqrt_le_sqrt hab
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  by_cases hz : Real.sqrt a = 0
  · have hza : a = 0 := by simpa [hz] using ha'.symm
    have hzb : Real.sqrt b = 0 := le_antisymm (by simpa [hz] using ht) hsb
    simp [hza, hzb]
  · have hp : 0 < Real.sqrt a := lt_of_le_of_ne hsa (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)]

/-- The total angular deficit is controlled by the square root of its initial value. -/
theorem deficit_sum (a : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hn : ∀ k, 0 ≤ a k)
    (hs : ∀ k, a (k+1) ≤ a k - c * a k * Real.sqrt (a k)) (m : ℕ) :
    c / 2 * (∑ k ∈ Finset.range m, a k) ≤ Real.sqrt (a 0) - Real.sqrt (a m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [sqrt_drop (hn m) (hn (m+1)) hc (hs m)]

/-- For positive deficits the inverse square root grows at least linearly. -/
theorem inverse_sqrt_growth (a : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hn : ∀ k, 0 ≤ a k)
    (hs : ∀ k, a (k+1) ≤ a k - c * a k * Real.sqrt (a k))
    (m : ℕ) (hm : 0 < a m) :
    1 / Real.sqrt (a 0) + (m : ℝ) * (c / 2) ≤ 1 / Real.sqrt (a m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ham : a (m+1) ≤ a m := by
      nlinarith [hs m, mul_nonneg (mul_nonneg hc (hn m)) (Real.sqrt_nonneg (a m))]
    have hp : 0 < a m := hm.trans_le ham
    have hs0 := Real.sqrt_pos.2 hp
    have hs1 := Real.sqrt_pos.2 hm
    have hle := Real.sqrt_le_sqrt ham
    have step : 1 / Real.sqrt (a m) + c / 2 ≤ 1 / Real.sqrt (a (m+1)) := by
      apply (le_div_iff₀ hs1).2
      have hd := sqrt_drop (hn m) (hn (m+1)) hc (hs m)
      have hmono := mul_le_mul_of_nonneg_left hle (show 0 ≤ c / 2 * Real.sqrt (a m) by positivity)
      have haux : (1 / Real.sqrt (a m) + c / 2) * Real.sqrt (a (m+1)) *
          Real.sqrt (a m) ≤ Real.sqrt (a m) := by
        rw [show (1 / Real.sqrt (a m) + c / 2) * Real.sqrt (a (m+1)) *
            Real.sqrt (a m) = Real.sqrt (a (m+1)) + c / 2 * Real.sqrt (a m) *
              Real.sqrt (a (m+1)) by field_simp]
        nlinarith [Real.sq_sqrt (hn m)]
      exact le_of_mul_le_mul_right (by simpa using haux) hs0
    push_cast
    linarith [ih hp]

/-- Equal-length coupling turns summable angular deficit into bounded radial drift. -/
theorem radial_drift (a b : ℕ → ℝ) (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K)
    (hn : ∀ k, 0 ≤ a k)
    (hs : ∀ k, a (k+1) ≤ a k - c * a k * Real.sqrt (a k))
    (hr : ∀ k, b (k+1) - b k ≤ K * a k) (m : ℕ) :
    b m - b 0 ≤ (2 * K / c) * Real.sqrt (a 0) := by
  have htel : ∀ j, b j - b 0 ≤ K * ∑ k ∈ Finset.range j, a k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hr j]
  have hsum := deficit_sum a c hc.le hn hs m
  have hcoef : 0 ≤ 2 * K / c := by positivity
  apply (htel m).trans
  calc
    K * (∑ k ∈ Finset.range m, a k) =
        (2 * K / c) * (c / 2 * ∑ k ∈ Finset.range m, a k) := by field_simp
    _ ≤ (2 * K / c) * (Real.sqrt (a 0) - Real.sqrt (a m)) :=
        mul_le_mul_of_nonneg_left hsum hcoef
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hcoef


/-- Explicit positive lower bound for the arc-cosine kernel gap. -/
theorem angular_gap {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    (2/3 : ℝ) * (1 - Real.cos t) * Real.sqrt (1 - Real.cos t)
      ≤ Real.sin t - t * Real.cos t := by
  let F := fun x : ℝ => Real.sin x - x * Real.cos x -
    (8/3 : ℝ) * (Real.sin (x / 2)) ^ 3
  have hder (x : ℝ) : HasDerivAt F ((x - 2 * Real.sin (x / 2)) * Real.sin x) x := by
    have ha := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    have hh := (Real.hasDerivAt_sin (x/2)).comp x ((hasDerivAt_id x).div_const 2)
    have hb := (hh.pow 3).const_mul (8/3 : ℝ)
    have hs : Real.sin x = 2 * Real.sin (x/2) * Real.cos (x/2) := by
      conv_lhs => rw [show x = 2 * (x/2) by ring]
      exact Real.sin_two_mul (x/2)
    have he : (x - 2 * Real.sin (x / 2)) * Real.sin x =
        Real.cos x - (1 * Real.cos x + x * -Real.sin x) -
           (8/3 : ℝ) * (3 * Real.sin (x/2)^2 * (Real.cos (x/2) * (1/2))) := by
      rw [hs]
      ring
    rw [he]
    have h := ha.sub hb
    have hf : (Real.sin - id * Real.cos - fun y : ℝ => 8 / 3 * ((Real.sin ∘ fun x : ℝ => id x / 2) ^ 3) y) = F := by
      funext y
      rfl
    rw [hf] at h
    simpa [Function.comp_def] using h
  have hm : MonotoneOn F (Set.Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hder x).continuousAt.continuousWithinAt)
    · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(hder x).deriv]
    have hx' := Real.sin_le (show 0 ≤ x/2 by linarith [hx.1])
    exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show t ∈ Set.Icc 0 Real.pi from ⟨ht0, htπ⟩) ht0
  have hcos : 1 - Real.cos t = 2 * (Real.sin (t/2))^2 := by
    rw [show Real.cos t = Real.cos (2*(t/2)) by congr 1; ring, Real.cos_two_mul_eq_one_sub]
    ring
  have hsin : 0 ≤ Real.sin (t/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hsqrt : Real.sqrt (1 - Real.cos t) = Real.sqrt 2 * Real.sin (t/2) := by
    rw [hcos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hsin]
  simp [F] at h
  rw [hsqrt, hcos]
  have h₂' : Real.sqrt 2 ≤ 2 := by
    exact (Real.sqrt_le_iff).2 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h₂' (pow_nonneg hsin 3)
  nlinarith

#print axioms angular_gap
#print axioms deficit_sum
#print axioms inverse_sqrt_growth
#print axioms radial_drift

end AnchorSampling
