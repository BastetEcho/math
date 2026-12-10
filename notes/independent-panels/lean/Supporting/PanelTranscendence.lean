import Mathlib.FieldTheory.Differential.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.LinearMap.Rat

noncomputable section
open scoped nonZeroDivisors

namespace PanelTranscendence
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

variable {I : Type*}

local notation "P" => MvPolynomial I ℚ
local notation "F" => FractionRing (MvPolynomial I ℚ)

theorem fraction_derivation (i : I) :
    ∃ D : Derivation ℚ F F, D (algebraMap P F (MvPolynomial.X i)) = 1 := by
  classical
  let v (j : I) : TrivSqZeroExt F F := ⟨algebraMap P F (MvPolynomial.X j), if j = i then 1 else 0⟩
  let f : P →ₐ[ℚ] TrivSqZeroExt F F := MvPolynomial.aeval v
  let proj : TrivSqZeroExt F F →ₐ[ℚ] F := TrivSqZeroExt.fstHom ℚ F F
  have hproj : proj.comp f = Algebra.algHom ℚ P F := by
    ext j
    change (f (MvPolynomial.X j)).fst = _
    rw [show f (MvPolynomial.X j) = v j by exact MvPolynomial.aeval_X v j]
    rfl
  have hfst (x : P) : (f x).fst = algebraMap P F x := AlgHom.congr_fun hproj x
  have fu (s : P⁰) : IsUnit (f s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
      ((IsFractionRing.injective P F) (h.trans (map_zero _).symm))
  let g : F →ₐ[ℚ] TrivSqZeroExt F F := IsLocalization.liftAlgHom fu
  have hg (x : P) : g (algebraMap P F x) = f x := IsLocalization.lift_eq fu x
  have hp : proj.comp g = AlgHom.id ℚ F := by
    apply IsLocalization.algHom_ext (P⁰)
    apply AlgHom.ext
    intro x
    change (g (algebraMap P F x)).fst = _
    rw [hg]
    exact hfst x
  have hp' (x : F) : (g x).fst = x := AlgHom.congr_fun hp x
  let T : F →+ F := {
    toFun := fun x => (g x).snd
    map_zero' := by simp
    map_add' := by simp }
  let D : Derivation ℚ F F := {
    toLinearMap := T.toRatLinearMap
    map_one_eq_zero' := by change (g 1).snd = 0; simp
    leibniz' := fun x y => by
      change (g (x*y)).snd = x • (g y).snd + y • (g x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hp', hp']
      simp [smul_eq_mul, mul_comm, add_comm] }
  refine ⟨D, ?_⟩
  change (g (algebraMap P F (MvPolynomial.X i))).snd = 1
  rw [hg]
  rw [show f (MvPolynomial.X i) = v i by exact MvPolynomial.aeval_X v i]
  simp [v]

#print axioms fraction_derivation

open IntermediateField

private def derivationInt {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) : Derivation ℤ A A where
  toLinearMap := D.toLinearMap.toAddMonoidHom.toIntLinearMap
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- A transcendental element of a finitely generated field can be differentiated to 1. -/
theorem derivation_of_transcendental
    {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] (t : K) (ht : Transcendental ℚ t)
    (s : Set K) (hs : s.Finite) (hgen : IntermediateField.adjoin ℚ s = ⊤) :
    ∃ D : Derivation ℚ K K, D t = 1 := by
  classical
  have ht' : AlgebraicIndepOn ℚ id ({t} : Set K) :=
    (algebraicIndependent_singleton_iff (R := ℚ)
      (x := fun i : ({t} : Set K) => (i : K)) ⟨t, by simp⟩).2 ht
  obtain ⟨b, htb, hb⟩ := exists_isTranscendenceBasis_superset ht'
  let i : b := ⟨t, htb (by simp)⟩
  let x : b → K := Subtype.val
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let E := FractionRing (MvPolynomial b ℚ)
  let e := hb.1.aevalEquivField
  let z : E := algebraMap (MvPolynomial b ℚ) E (MvPolynomial.X i)
  have hz : algebraMap L K (e z) = t := by
    change (e z : K) = t
    dsimp only [e, z]
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  obtain ⟨D, hD⟩ := fraction_derivation i
  letI : Differential E := ⟨derivationInt D⟩
  letI : Differential L := Differential.equiv e.symm.toRingEquiv
  have hL : Differential.deriv (e z) = (1 : L) := by
    change e (D (e.symm (e z))) = 1
    rw [AlgEquiv.symm_apply_apply, show D z = 1 from hD, map_one]
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := hb.isAlgebraic
  let inc := Subalgebra.inclusion (show Algebra.adjoin ℚ (Set.range x) ≤ L.toSubalgebra from
      Algebra.adjoin_le (fun _ ha => subset_adjoin _ _ ha))
  letI : Algebra (Algebra.adjoin ℚ (Set.range x)) L := inc.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range x)) L K :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic L K :=
    Algebra.IsAlgebraic.extendScalars
      (show Function.Injective (algebraMap (Algebra.adjoin ℚ (Set.range x)) L) from
        Subalgebra.inclusion_injective _)
  haveI : Finite s := hs.to_subtype
  have htop : IntermediateField.adjoin L s = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ hgen
  haveI : FiniteDimensional L K := by
    haveI := IntermediateField.finiteDimensional_adjoin
      (K := L) (S := s) (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
    exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  letI : Differential K := Differential.differentialFiniteDimensional L K
  letI : DifferentialAlgebra L K := Differential.differentialAlgebraFiniteDimensional
  let DK : Derivation ℚ K K := {
    toLinearMap := (Differential.deriv : Derivation ℤ K K).toLinearMap.toAddMonoidHom.toRatLinearMap
    map_one_eq_zero' := Differential.deriv.map_one_eq_zero
    leibniz' := Differential.deriv.leibniz }
  exact ⟨DK, by
    change Differential.deriv t = 1
    rw [← hz, deriv_algebraMap, hL, map_one]⟩

#print axioms derivation_of_transcendental
end PanelTranscendence
