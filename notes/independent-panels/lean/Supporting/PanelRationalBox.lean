import Supporting.PanelAveraging
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open PanelAveraging

namespace PanelRationalBox
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def vertex (l u : J → ℚ) (x : J → Bool) (j : J) : ℚ := if x j then u j else l j

/-- A common rational box can surround the mean vector without letting any tuple
of vertices leave the open set of legal payoffs. -/
theorem exists_box (G : (I → J → ℝ) → ℝ) (hG : Continuous G) (v : J → ℝ)
    (hv : G (fun _ => v) ∈ Set.Ioo 0 1) :
    ∃ l u : J → ℚ, (∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) ∧
      ∀ x : I → J → Bool, G (fun i j => (vertex l u (x i) j : ℝ)) ∈ Set.Ioo 0 1 := by
  classical
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hG) (fun _ => v) hv
  have hlo (j : J) : ∃ a : ℚ, v j - δ < (a : ℝ) ∧ (a : ℝ) < v j :=
    exists_rat_btwn (sub_lt_self _ hd)
  have hhi (j : J) : ∃ a : ℚ, v j < (a : ℝ) ∧ (a : ℝ) < v j + δ :=
    exists_rat_btwn (lt_add_of_pos_right _ hd)
  choose l hl using hlo
  choose u hu using hhi
  refine ⟨l, u, fun j => ⟨(hl j).2, (hu j).1⟩, fun x => hδ ?_⟩
  apply Metric.mem_ball.mpr
  apply (dist_pi_lt_iff hd).mpr
  intro i
  apply (dist_pi_lt_iff hd).mpr
  intro j
  rw [Real.dist_eq, abs_lt]
  unfold vertex
  split_ifs <;> constructor <;> linarith [(hl j).1, (hl j).2, (hu j).1, (hu j).2]

def rightWeight (l u : J → ℚ) (v : J → ℝ) (j : J) : ℝ :=
  (v j - l j) / ((u j : ℝ) - l j)

def coordWeight (l u : J → ℚ) (v : J → ℝ) (j : J) (b : Bool) : ℝ :=
  if b then rightWeight l u v j else 1 - rightWeight l u v j

def boxWeight (l u : J → ℚ) (v : J → ℝ) (x : J → Bool) : ℝ :=
  joint (coordWeight l u v) x

private theorem sum_bool (f : Bool → ℝ) : (∑ b, f b) = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [h]

omit [Fintype J] in
theorem coordWeight_sum (l u : J → ℚ) (v : J → ℝ) (j : J) :
    (∑ b, coordWeight l u v j b) = 1 := by
  rw [sum_bool]
  simp [coordWeight, sub_add_cancel]

variable [DecidableEq J]
theorem boxWeight_sum (l u : J → ℚ) (v : J → ℝ) :
    (∑ x, boxWeight l u v x) = 1 := by
  unfold boxWeight joint
  rw [← Fintype.prod_sum]
  simp only [coordWeight_sum, Finset.prod_const_one]

omit [DecidableEq J] in
theorem boxWeight_pos (l u : J → ℚ) (v : J → ℝ)
    (h : ∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) (x : J → Bool) :
    0 < boxWeight l u v x := by
  classical
  apply Finset.prod_pos
  intro j _
  have hd : 0 < (u j : ℝ) - l j := sub_pos.mpr ((h j).1.trans (h j).2)
  have hp : 0 < rightWeight l u v j := div_pos (sub_pos.mpr (h j).1) hd
  have hq : rightWeight l u v j < 1 := (div_lt_one hd).mpr (by linarith [(h j).2])
  unfold coordWeight
  split_ifs
  · exact hp
  · exact sub_pos.mpr hq

theorem boxWeight_mean (l u : J → ℚ) (v : J → ℝ)
    (h : ∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) (j : J) :
    (∑ x, boxWeight l u v x * (vertex l u x j : ℝ)) = v j := by
  classical
  let f (i : J) (b : Bool) : ℝ := if i = j then
    (if b then (u j : ℝ) else l j) else 1
  have hprod (x : J → Bool) : (∏ i, f i (x i)) = (vertex l u x j : ℝ) := by
    simp only [f, vertex]
    rw [Finset.prod_ite_eq']
    cases x j <;> simp
  simp_rw [← hprod, boxWeight]
  rw [avg_product]
  have hp (i : J) (hi : i ≠ j) : (∑ a, coordWeight l u v i a * f i a) = 1 := by
    simpa only [f, hi, if_false, mul_one] using coordWeight_sum l u v i
  rw [Finset.prod_eq_single j (fun i _ hi => hp i hi) (by simp)]
  rw [sum_bool]
  simp only [coordWeight, f, if_pos, Bool.false_eq_true, if_false]
  unfold rightWeight
  have hd : (u j : ℝ) - l j ≠ 0 := ne_of_gt (sub_pos.mpr ((h j).1.trans (h j).2))
  field_simp
  ring

#print axioms exists_box
#print axioms boxWeight_mean
end
end PanelRationalBox
