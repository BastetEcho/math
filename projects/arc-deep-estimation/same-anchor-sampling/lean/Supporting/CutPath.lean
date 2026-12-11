import Supporting.PathSplit

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
noncomputable section

def cutPath {n : ℕ} (d : ℕ) : (j : ℕ) → Paths n (d+j) → Paths n d × Paths n j
  | 0,w => (w,())
  | j+1,w =>
    let z := cutPath d j w.1
    (z.1,(z.2,w.2))

theorem cut_append {n : ℕ} (d j : ℕ) (p : Paths n d) (q : Paths n j) :
    cutPath d j (appendPath d p j q) = (p,q) := by
  induction j with
  | zero => cases q; rfl
  | succ j ih =>
    change ((cutPath d j (appendPath d p j q.1)).1,
      ((cutPath d j (appendPath d p j q.1)).2,q.2)) = _
    rw [ih]
    rfl

theorem append_cut {n : ℕ} (d j : ℕ) (p : Paths n (d+j)) :
    appendPath d (cutPath d j p).1 j (cutPath d j p).2 = p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (appendPath d (cutPath d j p.1).1 j (cutPath d j p.1).2,p.2) = _
    rw [ih]
    rfl

theorem cutPath_measurable {n : ℕ} (d j : ℕ) : Measurable (cutPath (n := n) d j) := by
  induction j with
  | zero => exact measurable_id.prodMk measurable_const
  | succ j ih =>
    let u : Paths n (d+j) × Weights n → Paths n d × Paths n j := (cutPath d j) ∘ Prod.fst
    have h : Measurable u := ih.comp measurable_fst
    exact (measurable_fst.comp h).prodMk ((measurable_snd.comp h).prodMk measurable_snd)

theorem cutPath_preserving {n : ℕ} (d j : ℕ) :
    MeasurePreserving (cutPath (n := n) d j) (pathLaw n (d+j))
      ((pathLaw n d).prod (pathLaw n j)) := by
  let e : Paths n d × Paths n j ≃ᵐ Paths n (d+j) :=
    { toFun := fun z => appendPath d z.1 j z.2
      invFun := cutPath d j
      left_inv := fun z => cut_append d j z.1 z.2
      right_inv := append_cut d j
      measurable_toFun := (appendPath_preserving d j).measurable
      measurable_invFun := cutPath_measurable d j }
  have hm : MeasurePreserving e ((pathLaw n d).prod (pathLaw n j)) (pathLaw n (d+j)) :=
    appendPath_preserving d j
  exact hm.symm

def firstPath {n : ℕ} {D : ℕ} (p : Paths n D) (d : ℕ) (hd : d ≤ D) : Paths n d :=
  (cutPath d (D-d) (cast (congrArg (Paths n) (Nat.add_sub_of_le hd).symm) p)).1

theorem firstPath_at_append {n : ℕ} (d j : ℕ) (p : Paths n d) (q : Paths n j)
    (hd : d ≤ d+j) :
    firstPath (appendPath d p j q) d hd = p := by
  unfold firstPath
  have H (k : ℕ) (hk : k = j) (he : d+j = d+k) :
      (cutPath d k (cast (congrArg (Paths n) he) (appendPath d p j q))).1 = p := by
    subst k
    exact congrArg Prod.fst (cut_append d j p q)
  exact H _ (by omega) (by omega)

#print axioms cutPath_preserving
#print axioms firstPath_at_append
end
end AnchorSampling
