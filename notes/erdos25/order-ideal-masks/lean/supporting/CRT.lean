import OrderIdeal
open Finset
namespace Board5460CRT
set_option maxHeartbeats 0

abbrev p : Fin 5 → ℕ := ![2,3,5,7,13]
abbrev e : Fin 5 → ℕ := ![2,1,1,1,1]
abbrev n (i : Fin 5) := p i ^ e i

theorem prime (i : Fin 5) : (p i).Prime := by fin_cases i <;> decide

instance (i : Fin 5) : NeZero (n i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩

theorem n_dvd (i : Fin 5) : n i ∣ 5460 := by fin_cases i <;> decide

def crtHom : ZMod 5460 →+* (∀ i : Fin 5, ZMod (n i)) :=
  RingHom.pi (fun i => ZMod.castHom (n_dvd i) (ZMod (n i)))

theorem crt_injective : Function.Injective crtHom := by
  intro x y h
  have H (i : Fin 5) : x.val ≡ y.val [MOD n i] := by
    have hh := congrArg (fun z : ∀ i : Fin 5, ZMod (n i) => (z i).val) h
    change (ZMod.castHom (n_dvd i) (ZMod (n i)) x).val =
      (ZMod.castHom (n_dvd i) (ZMod (n i)) y).val at hh
    rw [ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val,ZMod.val_natCast,ZMod.val_natCast] at hh
    exact hh
  have h4 : x.val ≡ y.val [MOD 4] := H 0
  have h3 : x.val ≡ y.val [MOD 3] := H 1
  have h5 : x.val ≡ y.val [MOD 5] := H 2
  have h7 : x.val ≡ y.val [MOD 7] := H 3
  have h13 : x.val ≡ y.val [MOD 13] := H 4
  have h12 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 3)).1 ⟨h4,h3⟩
  have h60 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 12 5)).1 ⟨h12,h5⟩
  have h420 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 60 7)).1 ⟨h60,h7⟩
  have h5460 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 420 13)).1 ⟨h420,h13⟩
  exact ZMod.val_injective _ (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_eq_of_lt (ZMod.val_lt y)] using h5460)

theorem crt_surjective : Function.Surjective crtHom := by
  refine ((Fintype.bijective_iff_injective_and_card crtHom).2 ⟨crt_injective,?_⟩).2
  rw [ZMod.card,Fintype.card_pi]
  have H : (∏ i : Fin 5, Fintype.card (ZMod (n i))) = ∏ i : Fin 5,n i := by
    apply prod_congr rfl
    intro i _
    exact ZMod.card (n i)
  rw [H]
  decide

noncomputable def crtEquiv : ZMod 5460 ≃+* (∀ i : Fin 5, ZMod (n i)) :=
  RingEquiv.ofBijective crtHom ⟨crt_injective,crt_surjective⟩

end Board5460CRT

namespace Board5460CRT
open PrimeDigit.Compression

noncomputable def cyclicStarts (B : Finset (ZMod 5460)) (u : ZMod 5460) : Finset (ZMod 5460) := by
  classical
  exact univ.filter (fun v => ∃ x ∈ B, ∃ t : ZMod 5460, x = v+t*u)

noncomputable def cyclicHitCount (B : Finset (ZMod 5460)) : ℕ :=
  ∑ u,(cyclicStarts B u).card

theorem starts_transfer (B : Finset (ZMod 5460)) (u : ZMod 5460) :
    (cyclicStarts B u).image crtEquiv =
      productStarts (p:=p) (e:=e) (B.image crtEquiv) (crtEquiv u) := by
  classical
  ext z
  simp only [mem_image,cyclicStarts,mem_filter,mem_univ,true_and,productStarts,productHit]
  constructor
  · rintro ⟨v,⟨x,hx,t,rfl⟩,rfl⟩
    refine ⟨crtEquiv (v+t*u),⟨v+t*u,hx,rfl⟩,crtEquiv t,?_⟩
    intro i
    exact congrFun (by simp only [map_add,map_mul] : crtEquiv (v+t*u)=crtEquiv v+crtEquiv t*crtEquiv u) i
  · rintro ⟨x,⟨y,hy,rfl⟩,t,ht⟩
    let v := crtEquiv.symm z
    let s := crtEquiv.symm t
    have hv : crtEquiv v = z := crtEquiv.apply_symm_apply z
    have hs : crtEquiv s = t := crtEquiv.apply_symm_apply t
    refine ⟨v,⟨y,hy,s,?_⟩,hv⟩
    apply crtEquiv.injective
    rw [map_add,map_mul,hv,hs]
    funext i
    exact ht i

theorem hit_transfer (B : Finset (ZMod 5460)) :
    cyclicHitCount B = productHitCount (p:=p) (e:=e) (B.image crtEquiv) := by
  classical
  unfold cyclicHitCount productHitCount
  apply Fintype.sum_equiv crtEquiv.toEquiv
  intro u
  change (cyclicStarts B u).card = (productStarts (p:=p) (e:=e) (B.image crtEquiv) (crtEquiv u)).card
  rw [← starts_transfer,card_image_of_injective _ crtEquiv.injective]

#print axioms hit_transfer
end Board5460CRT
