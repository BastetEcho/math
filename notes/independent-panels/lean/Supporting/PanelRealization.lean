import Supporting.PanelRationalBox
import Supporting.PanelSymmetry
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FunProp

open scoped BigOperators Classical
open PanelConjugateMajority PanelAveraging PanelRationalBox

namespace PanelRealization
noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [Algebra.IsSeparable ℚ K]

def coord (c : J → K) (σ : K →ₐ[ℚ] ℂ) (x : J → ℝ) : ℂ :=
  ∑ j, σ (c j) * (x j : ℂ)

def value (k : ℕ) (a : K) (c : J → K) (x : I → J → ℝ) : ℂ :=
  ∑ σ : K →ₐ[ℚ] ℂ, σ a * majority k (fun i => coord c σ (x i))

omit [DecidableEq J] [Algebra.IsSeparable ℚ K] in
theorem continuous_value (k : ℕ) (a : K) (c : J → K) :
    Continuous (value (I := I) k a c) := by
  classical
  unfold value
  apply continuous_finsetSum
  intro σ _
  apply Continuous.const_mul
  unfold majority
  apply continuous_finsetSum
  intro b _
  split_ifs
  · unfold packet
    apply continuous_finsetProd
    intro i _
    cases b i
    · simp only [Bool.false_eq_true, if_false]
      unfold coord
      fun_prop
    · simp only [if_true]
      unfold coord
      fun_prop
  · exact continuous_const

def payoff (k : ℕ) (a : K) (c : J → K) (x : I → J → ℚ) : ℚ :=
  Algebra.trace ℚ K (a * majority k (fun i => ∑ j, c j * algebraMap ℚ K (x i j)))

omit [DecidableEq J] in
theorem payoff_value (k : ℕ) (a : K) (c : J → K) (x : I → J → ℚ) :
    ((payoff k a c x : ℝ) : ℂ) = value k a c (fun i j => (x i j : ℝ)) := by
  classical
  unfold payoff value
  rw [Complex.ofReal_ratCast]
  change algebraMap ℚ ℂ (Algebra.trace ℚ K _) = _
  rw [trace_eq_sum_embeddings ℂ]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_mul]
  congr 1
  change σ.toRingHom (majority k _) = _
  rw [map_majority]
  congr 1
  funext i
  simp [coord, map_sum]

/-- Realize the conjugate packet using a finite alphabet with a positive common law
and rational payoffs in (0,1). A majority of panels left at this law suffices. -/
theorem rational_payoffs (k : ℕ) (a : K) (c : J → K) (v : J → ℝ)
    (σ₀ : K →ₐ[ℚ] ℂ) (t : ℝ) (ht : (t : ℂ) = σ₀ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hn : Fintype.card I = 2*k+1)
    (hc : ∀ σ, coord c σ v = if σ = σ₀ then 1 else 0) :
    ∃ (p : (J → Bool) → ℝ) (r : (I → J → Bool) → ℚ),
      (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧ (∀ x, 0 < r x ∧ r x < 1) ∧
      (∀ (e : Equiv.Perm I) x, r (x ∘ e) = r x) ∧
      ∀ (s : Finset I) (w : I → (J → Bool) → ℝ), k < s.card →
        (∀ i, ∑ x, w i x = 1) → (∀ i ∈ s, w i = p) →
        (∑ x, joint w x * (r x : ℝ)) = t := by
  classical
  have hcentre : value k a c (fun _ : I => v) = (t : ℂ) := by
    rw [ht]
    exact select_conjugate k (fun (_ : I) σ => coord c σ v) Finset.univ hn.le
      (by rw [Finset.card_univ, hn]; omega) (fun σ => σ a) σ₀ (fun _ _ => hc)
  obtain ⟨l, u, hlu, hbox⟩ := exists_box (fun x : I → J → ℝ => (value k a c x).re)
    (Complex.continuous_re.comp (continuous_value k a c)) v (by
      change (value k a c (fun _ : I => v)).re ∈ Set.Ioo 0 1
      simpa only [hcentre, Complex.ofReal_re, Set.mem_Ioo] using And.intro ht₀ ht₁)
  let r (x : I → J → Bool) := payoff k a c (fun i => vertex l u (x i))
  have hr (x : I → J → Bool) :
      ((r x : ℝ) : ℂ) = value k a c (fun i j => (vertex l u (x i) j : ℝ)) :=
    payoff_value k a c _
  refine ⟨boxWeight l u v, r, boxWeight_pos l u v hlu, boxWeight_sum l u v, ?_, ?_, ?_⟩
  · intro x
    have h := hbox x
    change 0 < (value k a c _).re ∧ (value k a c _).re < 1 at h
    rw [← hr x, Complex.ofReal_re] at h
    exact_mod_cast h
  · intro e x
    unfold r payoff
    rw [show (fun i => ∑ j, c j * algebraMap ℚ K (vertex l u ((x ∘ e) i) j)) =
      (fun i => ∑ j, c j * algebraMap ℚ K (vertex l u (x i) j)) ∘ e from rfl,
      PanelSymmetry.symm_majority]
  · intro s w hs hw hp
    let wc (i : I) (x : J → Bool) : ℂ := (w i x : ℂ)
    have hwc (i : I) : (∑ x, wc i x) = 1 := by
      simpa only [wc, ← Complex.ofReal_sum, Complex.ofReal_one] using
        congrArg Complex.ofReal (hw i)
    have hz (i : I) (hi : i ∈ s) (σ : K →ₐ[ℚ] ℂ) :
        (∑ x, wc i x * coord c σ (fun j => (vertex l u x j : ℝ))) =
          if σ = σ₀ then 1 else 0 := by
      rw [← hc σ]
      simp only [coord, Finset.mul_sum, wc, hp i hi]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [mul_left_comm (Complex.ofReal (boxWeight l u v _)) (σ (c j)), ← Finset.mul_sum,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, boxWeight_mean l u v hlu]
    have h := avg_selector k wc (fun i x σ => coord c σ (fun j => (vertex l u x j : ℝ)))
      hwc s hn.le hs (fun σ => σ a) σ₀ hz
    change (∑ x, joint wc x * value k a c (fun i j => (vertex l u (x i) j : ℝ))) = σ₀ a at h
    simp_rw [← hr, ← ht, joint, wc, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum] at h
    exact Complex.ofReal_injective h

#print axioms rational_payoffs
end
end PanelRealization
