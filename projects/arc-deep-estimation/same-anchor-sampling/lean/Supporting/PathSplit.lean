import Supporting.FixedPath

namespace AnchorSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
noncomputable section

def appendPath {n : ℕ} (d : ℕ) (p : Paths n d) : (j : ℕ) → Paths n j → Paths n (d+j)
  | 0, _ => p
  | j+1, w => (appendPath d p j w.1, w.2)

theorem runPath_append {n : ℕ} (u : Vec n) (d j : ℕ) (p : Paths n d) (w : Paths n j) :
    runPath u (d+j) (appendPath d p j w) = runPath (runPath u d p) j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change fresh w.2 (runPath u (d+j) (appendPath d p j w.1)) =
      fresh w.2 (runPath (runPath u d p) j w.1)
    rw [ih]

theorem appendPath_preserving {n : ℕ} (d j : ℕ) :
    MeasurePreserving (fun z : Paths n d × Paths n j => appendPath d z.1 j z.2)
      ((pathLaw n d).prod (pathLaw n j)) (pathLaw n (d+j)) := by
  induction j with
  | zero => exact measurePreserving_fst
  | succ j ih =>
    let e : (Paths n d × (Paths n j × Weights n)) ≃ᵐ ((Paths n d × Paths n j) × Weights n) :=
      MeasurableEquiv.prodAssoc.symm
    let f (z : (Paths n d × Paths n j) × Weights n) :
        Paths n (d+j) × Weights n := (appendPath d z.1.1 j z.1.2,z.2)
    have he : MeasurePreserving e
        ((pathLaw n d).prod ((pathLaw n j).prod (heLaw n)))
        (((pathLaw n d).prod (pathLaw n j)).prod (heLaw n)) :=
      (measurePreserving_prodAssoc (pathLaw n d) (pathLaw n j) (heLaw n)).symm
    have hf : MeasurePreserving f (((pathLaw n d).prod (pathLaw n j)).prod (heLaw n)) ((pathLaw n (d+j)).prod (heLaw n)) := by
      exact ih.prod (MeasurePreserving.id (heLaw n))
    exact hf.comp he

#print axioms runPath_append
#print axioms appendPath_preserving
end
end AnchorSampling
