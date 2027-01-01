import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
open Finset
namespace RefinedCRT
set_option maxHeartbeats 0

abbrev p : Fin 5 → ℕ := ![2,3,5,7,13]
abbrev e (a b : ℕ) : Fin 5 → ℕ := ![2,1,1,1+a,1+b]
abbrev n (a b : ℕ) (i : Fin 5) := p i ^ e a b i
def M (a b : ℕ) : ℕ := 60*7^(1+a)*13^(1+b)

theorem prime (i : Fin 5) : (p i).Prime := by fin_cases i <;> decide
instance (a b : ℕ) (i : Fin 5) : NeZero (n a b i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩
instance (a b : ℕ) : NeZero (M a b) := ⟨by unfold M; positivity⟩

theorem M_eq (a b : ℕ) : M a b = 5460*7^a*13^b := by
  rw [M,pow_add,pow_add]; norm_num; ring

theorem n_dvd (a b : ℕ) (i : Fin 5) : n a b i ∣ M a b := by
  fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4∣60) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3∣60) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5∣60) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

def crtHom (a b : ℕ) : ZMod (M a b) →+* (∀ i : Fin 5, ZMod (n a b i)) :=
  RingHom.pi (fun i => ZMod.castHom (n_dvd a b i) (ZMod (n a b i)))

theorem crt_injective (a b : ℕ) : Function.Injective (crtHom a b) := by
  intro x y h
  have H (i : Fin 5) : x.val ≡ y.val [MOD n a b i] := by
    have hh := congrArg (fun z : ∀ i : Fin 5, ZMod (n a b i) => (z i).val) h
    change (ZMod.castHom (n_dvd a b i) (ZMod (n a b i)) x).val =
      (ZMod.castHom (n_dvd a b i) (ZMod (n a b i)) y).val at hh
    rw [ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val,ZMod.val_natCast,ZMod.val_natCast] at hh
    exact hh
  have h4 : x.val ≡ y.val [MOD 4] := H 0
  have h3 : x.val ≡ y.val [MOD 3] := H 1
  have h5 : x.val ≡ y.val [MOD 5] := H 2
  have h7 : x.val ≡ y.val [MOD 7^(1+a)] := H 3
  have h13 : x.val ≡ y.val [MOD 13^(1+b)] := H 4
  have h12 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 3)).1 ⟨h4,h3⟩
  have h60 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 12 5)).1 ⟨h12,h5⟩
  have cp7 : Nat.Coprime 60 (7^(1+a)) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 60 7)
  have cp13 : Nat.Coprime (60*7^(1+a)) (13^(1+b)) := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.pow_right _ (by decide : Nat.Coprime 60 13),
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 7 13))⟩
  have h7' := (Nat.modEq_and_modEq_iff_modEq_mul cp7).1 ⟨h60,h7⟩
  have hM : x.val ≡ y.val [MOD M a b] := (Nat.modEq_and_modEq_iff_modEq_mul cp13).1 ⟨h7',h13⟩
  exact ZMod.val_injective _ (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_eq_of_lt (ZMod.val_lt y)] using hM)

theorem crt_surjective (a b : ℕ) : Function.Surjective (crtHom a b) := by
  refine ((Fintype.bijective_iff_injective_and_card (crtHom a b)).2 ⟨crt_injective a b,?_⟩).2
  rw [ZMod.card,Fintype.card_pi]
  have H : (∏ i : Fin 5, Fintype.card (ZMod (n a b i))) = ∏ i : Fin 5,n a b i := by
    apply prod_congr rfl
    intro i _
    exact ZMod.card (n a b i)
  rw [H,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  change M a b = 4*(3*(5*(7^(1+a)*(13^(1+b)*1))))
  unfold M
  ring

noncomputable def crtEquiv (a b : ℕ) : ZMod (M a b) ≃+* (∀ i : Fin 5, ZMod (n a b i)) :=
  RingEquiv.ofBijective (crtHom a b) ⟨crt_injective a b,crt_surjective a b⟩

noncomputable def cyclicStarts (a b : ℕ) (B : Finset (ZMod (M a b))) (u : ZMod (M a b)) : Finset (ZMod (M a b)) := by
  classical
  exact univ.filter (fun v => ∃ x ∈ B, ∃ t : ZMod (M a b), x = v+t*u)

noncomputable def cyclicHitCount (a b : ℕ) (B : Finset (ZMod (M a b))) : ℕ :=
  ∑ u,(cyclicStarts a b B u).card

theorem half_budget (a b : ℕ) : 2*(7^(2*a)*13^(2*b)*14905800) = (M a b)^2 := by
  rw [M_eq,show 2*a=a+a by omega,show 2*b=b+b by omega,pow_add,pow_add]
  ring

#print axioms crtEquiv
#print axioms half_budget
end RefinedCRT

