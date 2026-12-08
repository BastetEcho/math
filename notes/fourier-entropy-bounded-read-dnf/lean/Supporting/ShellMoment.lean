import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def shellTail (w : Ω → ℝ) (J : Ω → ℕ) (k : ℕ) : ℝ :=
  ∑ x, if k < J x then w x else 0

theorem exponent_as_tail_sum (b : ℝ) (n M : ℕ) (h : n ≤ M) :
    b^n = 1+(b-1)*∑ k ∈ Finset.range M, if k < n then b^k else 0 := by
  rw [← Finset.sum_filter]
  have he : (Finset.range M).filter (fun k => k < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hk => ⟨hk.trans_le h, hk⟩⟩
  rw [he, mul_comm (b-1), geom_sum_mul]
  ring

theorem shell_pow_expectation (w : Ω → ℝ) (J : Ω → ℕ) (M : ℕ) (hJ : ∀ x, J x ≤ M)
    (hw : ∑ x, w x = 1) (b : ℝ) :
    (∑ x, w x * b^J x) = 1 + (b-1)*∑ k ∈ Finset.range M, b^k*shellTail w J k := by
  simp_rw [exponent_as_tail_sum b _ M (hJ _), mul_add, mul_one, Finset.sum_add_distrib, hw]
  congr 1
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold shellTail
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : k < J x <;> simp [h]; ring

theorem expected_shell_le_log_tail (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1)
    (J : Ω → ℕ) (D : ℝ) (hD : 0 ≤ D)
    (ht : ∀ k, shellTail w J k ≤ D*(1/2 : ℝ)^k) :
    (∑ x, w x * (J x : ℝ)) ≤ Real.log (1+2*D) / Real.log (3/2) := by
  let M := Finset.univ.sup J
  have hJ (x : Ω) : J x ≤ M := Finset.le_sup (f := J) (Finset.mem_univ x)
  have hG : (∑ k ∈ Finset.range M, (3/4 : ℝ)^k) ≤ 4 := by
    have h := geom_sum_mul_neg (3/4 : ℝ) M
    have hn : 0 ≤ (3/4 : ℝ)^M := by positivity
    linarith
  have he : (∑ x, w x * (3/2 : ℝ)^J x) ≤ 1+2*D := by
    rw [shell_pow_expectation w J M hJ hW]
    have hs : (∑ k ∈ Finset.range M, (3/2 : ℝ)^k*shellTail w J k) ≤ 4*D := by
      calc
        _ ≤ ∑ k ∈ Finset.range M, D*(3/4 : ℝ)^k := by
          apply Finset.sum_le_sum
          intro k _
          have hh := mul_le_mul_of_nonneg_left (ht k) (by positivity : 0 ≤ (3/2 : ℝ)^k)
          rw [show D*(3/4 : ℝ)^k = (3/2 : ℝ)^k*(D*(1/2 : ℝ)^k) by
            rw [show (3/4 : ℝ) = (3/2)*(1/2) by norm_num, mul_pow]
            ring]
          exact hh
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hG hD).trans_eq (mul_comm _ _)
    linarith
  have hpos (x : Ω) : 0 < (3/2 : ℝ)^J x := by positivity
  have hE : 0 < ∑ x, w x * (3/2 : ℝ)^J x := by
    have hp : ∑ x, w x ≤ ∑ x, w x * (3/2 : ℝ)^J x :=
      Finset.sum_le_sum (fun x _ => by
        simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3/2)) (hw x))
    linarith
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset Ω)) (w := w) (p := fun x => (3/2 : ℝ)^J x)
    (fun x _ => hw x) hW (fun x _ => hpos x)
  have hh := hj.trans (Real.log_le_log hE he)
  simp only [smul_eq_mul, Real.log_pow, ← mul_assoc] at hh
  rw [← Finset.sum_mul] at hh
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))).2 hh

theorem tail_prefactor_log_le (L : ℝ) (hL : 0 ≤ L) :
    Real.log (1 + 2*((4/3 : ℝ)*Real.exp (2*L)*(Real.exp L-1))) ≤ (14/3 : ℝ)*L := by
  have he : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hh : 1 ≤ Real.exp (2*L) := Real.one_le_exp (by positivity)
  have hb := one_add_mul_self_le_rpow_one_add (s := Real.exp L-1)
    (by linarith) (p := (8/3 : ℝ)) (by norm_num)
  rw [show 1+(Real.exp L-1) = Real.exp L by ring, ← Real.exp_mul] at hb
  rw [← Real.log_exp ((14/3 : ℝ)*L)]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ Real.exp (2*L)*(1+(8/3 : ℝ)*(Real.exp L-1)) := by nlinarith
    _ ≤ Real.exp (2*L)*Real.exp (L*(8/3)) := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A tail of the exact form produced by the Fourier cover forces a mean
shell index linear in local budget, with no small/large split or integrals. -/
theorem expected_shell_le_local_budget (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1)
    (J : Ω → ℕ) (L : ℝ) (hL : 0 ≤ L)
    (ht : ∀ k, shellTail w J k ≤ (4/3 : ℝ)*Real.exp (2*L)*(Real.exp L-1)*Real.exp (-(k : ℝ))) :
    (∑ x, w x * (J x : ℝ)) ≤ ((14/3 : ℝ)*L) / Real.log (3/2) := by
  let D := (4/3 : ℝ)*Real.exp (2*L)*(Real.exp L-1)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp hL))
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have ht' (k : ℕ) : shellTail w J k ≤ D*(1/2 : ℝ)^k := by
    apply (ht k).trans
    apply mul_le_mul_of_nonneg_left _ hD
    rw [show -(k : ℝ) = (k : ℝ)*(-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) he _
  exact (expected_shell_le_log_tail w hw hW J D hD ht').trans
    (div_le_div_of_nonneg_right (tail_prefactor_log_le L hL)
      (Real.log_pos (by norm_num : (1 : ℝ) < 3/2)).le)

#print axioms expected_shell_le_local_budget
#print axioms expected_shell_le_log_tail
end
end BoundedReadFourier
