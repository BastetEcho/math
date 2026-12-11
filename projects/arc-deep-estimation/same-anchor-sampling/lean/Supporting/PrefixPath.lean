import Supporting.CutPath

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
noncomputable section

def prefixPath {n : ℕ} (d : ℕ) : (D : ℕ) → Paths n D → d ≤ D → Paths n d
  | 0,p,h => cast (congrArg (Paths n) (Nat.eq_zero_of_le_zero h).symm) p
  | D+1,p,h =>
    if e : d = D+1 then cast (congrArg (Paths n) e.symm) p
    else prefixPath d D p.1 (by omega)

theorem prefixPath_self {n D : ℕ} (p : Paths n D) (h : D ≤ D) :
    prefixPath D D p h = p := by
  cases D <;> simp [prefixPath]

theorem prefixPath_append {n d k j : ℕ} (p : Paths n d) (q : Paths n j)
    (h : k ≤ d) :
    prefixPath k (d+j) (appendPath d p j q) (by omega) = prefixPath k d p h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change prefixPath k ((d+j)+1) (appendPath d p (j+1) q) _ = _
    rw [prefixPath, dif_neg (by omega : k ≠ d+j+1)]
    exact ih q.1

theorem prefixPath_at_append {n d j : ℕ} (p : Paths n d) (q : Paths n j)
    (h : d ≤ d+j) : prefixPath d (d+j) (appendPath d p j q) h = p := by
  rw [prefixPath_append p q (le_refl _), prefixPath_self]

theorem prefixPath_measurable {n : ℕ} (d D : ℕ) (h : d ≤ D) :
    Measurable (fun p : Paths n D => prefixPath d D p h) := by
  induction D with
  | zero =>
    have : d = 0 := by omega
    subst d
    exact measurable_id
  | succ D ih =>
    by_cases he : d = D+1
    · subst d
      simp only [prefixPath_self]; exact measurable_id
    · simp only [prefixPath, dif_neg he]
      exact (ih (by omega)).comp measurable_fst

#print axioms prefixPath_at_append
#print axioms prefixPath_measurable
end
end AnchorSampling
