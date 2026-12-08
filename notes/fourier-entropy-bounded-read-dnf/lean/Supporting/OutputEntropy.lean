import Supporting.PivotalFiber
import Supporting.RestrictionPotential

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem entropyTerm_nonneg_unit (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 ≤ entropyTerm t := by
  unfold entropyTerm
  exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h₀
    (Real.log_nonpos h₀ h₁))) (Real.log_nonneg (by norm_num))

theorem entropyTerm_one : entropyTerm 1 = 0 := by simp [entropyTerm]

theorem ordered_entropy_gap (p u v : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    entropyTerm ((1-p)*u+p*v) - ((1-p)*entropyTerm u+p*entropyTerm v) ≤
      (v-u)/Real.log 2 := by
  let m := (1-p)*u+p*v
  have h₁ : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hm₀ : 0 ≤ m := add_nonneg (mul_nonneg h₁ hu) (mul_nonneg hp (hu.trans huv))
  have hum : u ≤ m := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr huv)]
  have hmv : m ≤ v := by
    nlinarith [mul_nonneg h₁ (sub_nonneg.mpr huv)]
  rcases hm₀.eq_or_lt with hz | hm
  · change entropyTerm m - _ ≤ _
    rw [← hz, entropyTerm_zero]
    exact (sub_nonpos.mpr (add_nonneg (mul_nonneg h₁ (entropyTerm_nonneg_unit u hu (huv.trans hv)))
      (mul_nonneg hp (entropyTerm_nonneg_unit v (hu.trans huv) hv)))).trans
      (div_nonneg (sub_nonneg.mpr huv) (Real.log_nonneg (by norm_num)))
  have hlow : (1-p)*u*(Real.log u-Real.log m) ≤ 0 := by
    rcases hu.eq_or_lt with hz|hpos
    · rw [← hz]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₁ hu)
        (sub_nonpos.mpr (Real.log_le_log hpos hum))
  have hhigh : p*v*(Real.log v-Real.log m) ≤ v-m := by
    have hvp : 0 < v := hm.trans_le hmv
    have hdiv : 0 ≤ v/m-1 := sub_nonneg.mpr ((one_le_div hm).2 hmv)
    have hpv : p*v ≤ m := le_add_of_nonneg_left (mul_nonneg h₁ hu)
    calc
      _ = p*v*Real.log (v/m) := by rw [Real.log_div hvp.ne' hm.ne']
      _ ≤ p*v*(v/m-1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hvp hm)) (mul_nonneg hp hvp.le)
      _ ≤ m*(v/m-1) := mul_le_mul_of_nonneg_right hpv hdiv
      _ = _ := by field_simp [hm.ne']
  change entropyTerm m - _ ≤ _
  calc
    _ = ((1-p)*u*(Real.log u-Real.log m)+p*v*(Real.log v-Real.log m))/Real.log 2 := by
      unfold entropyTerm
      dsimp [m]
      ring
    _ ≤ (v-u)/Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

theorem entropyTerm_mix_gap (p u v : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    entropyTerm ((1-p)*u+p*v) ≤
      (1-p)*entropyTerm u+p*entropyTerm v + |v-u|/Real.log 2 := by
  by_cases h : u ≤ v
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ordered_entropy_gap p u v hp hp' hu h hv']
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr h')]
    have he := ordered_entropy_gap (1-p) v u (by linarith) (by linarith) hv h' hu'
    rw [show (1-(1-p))*v+(1-p)*u = (1-p)*u+p*v by ring] at he
    rw [show -(v-u)=u-v by ring]
    linarith

theorem influence_fixedBit_exact {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (f : Assignment n → ℝ) (i : Fin n) :
    influence p f =
      (1-p i)*influence p (fixedBit f i false)+p i*influence p (fixedBit f i true) +
        ∑ x : Assignment n, assignmentMass p x * bitDerivative p f i x ^ 2 := by
  rw [fixedBit_influence, fixedBit_influence, derivative_energy p hp]
  unfold influence
  rw [sum_mask_pairs i, sum_mask_pairs i, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hi := (mem_masksAway i s).1 hs
  have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
  rw [if_neg hi, if_pos hi', zero_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
  rw [show (1-p i)*((s.card:ℝ)*sliceFourier p f s i false^2)+
      p i*((s.card:ℝ)*sliceFourier p f s i true^2) =
      (s.card:ℝ)*((1-p i)*sliceFourier p f s i false^2+p i*sliceFourier p f s i true^2) by ring]
  rw [← projected_spectral_mass p f s i hi (hp i).1 (hp i).2]
  ring

theorem indicator_mass_eq_mean {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Assignment n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    spectralMass p f = ∑ x : Assignment n, assignmentMass p x * f x := by
  exact (indicator_spectral_mass p hp f hf).trans (fourier_empty p f)

theorem indicator_mass_bounds {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (f : Assignment n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    0 ≤ spectralMass p f ∧ spectralMass p f ≤ 1 := by
  refine ⟨spectralMass_nonnegative p f, ?_⟩
  rw [indicator_mass_eq_mean p hp f hf, ← assignmentMass_sum p]
  apply Finset.sum_le_sum
  intro x _
  have hx : 0 ≤ assignmentMass p x := Finset.prod_nonneg (fun i _ =>
    bitMass_nonneg _ _ (hp i).1.le (hp i).2.le)
  rcases hf x with h|h <;> simp [h, hx]

theorem indicator_mass_diff_cost {n : ℕ} (p : Fin n → ℝ)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (f : Assignment n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (i : Fin n) :
    η^2 * |spectralMass p (fixedBit f i true) - spectralMass p (fixedBit f i false)| ≤
      ∑ x : Assignment n, assignmentMass p x * bitDerivative p f i x ^ 2 := by
  have hp' (j : Fin n) : 0 < p j ∧ p j < 1 :=
    ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩
  have hw (x : Assignment n) : 0 ≤ assignmentMass p x := Finset.prod_nonneg (fun j _ =>
    bitMass_nonneg _ _ (hp' j).1.le (hp' j).2.le)
  have hs (b : Bool) (x : Assignment n) : fixedBit f i b x = 0 ∨ fixedBit f i b x = 1 := hf _
  let Δ := fun x => fixedBit f i true x - fixedBit f i false x
  have hdiff : spectralMass p (fixedBit f i true) - spectralMass p (fixedBit f i false) =
      ∑ x : Assignment n, assignmentMass p x * Δ x := by
    rw [indicator_mass_eq_mean p hp' _ (hs true), indicator_mass_eq_mean p hp' _ (hs false),
      ← Finset.sum_sub_distrib]
    simp only [Δ, mul_sub]
  have hδ (x : Assignment n) : |Δ x| = (Δ x)^2 := by
    rcases hs true x with h | h <;> rcases hs false x with h' | h' <;> norm_num [Δ, h, h']
  have hbound : |∑ x : Assignment n, assignmentMass p x * Δ x| ≤
      ∑ x : Assignment n, assignmentMass p x * (Δ x)^2 := by
    have hh := Finset.abs_sum_le_sum_abs (fun x : Assignment n => assignmentMass p x * Δ x) Finset.univ
    simpa only [abs_mul, abs_of_nonneg (hw _), hδ] using hh
  have hprod : η^2 ≤ p i*(1-p i) := by
    rw [pow_two]
    exact mul_le_mul (hp i).1 (by linarith [(hp i).2]) hη.le (hp' i).1.le
  rw [hdiff]
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hsqrt := Real.sq_sqrt (mul_nonneg (hp' i).1.le (show 0 ≤ 1-p i by linarith [(hp' i).2]))
  rw [show bitDerivative p f i x = Real.sqrt (p i*(1-p i))*Δ x by rfl, mul_pow, hsqrt]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)) (hw x)

theorem mean_entropy_le_mix_plus_energy {n : ℕ} (p : Fin n → ℝ)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (f : Assignment n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (i : Fin n) :
    entropyTerm (spectralMass p f) ≤
      (1-p i)*entropyTerm (spectralMass p (fixedBit f i false)) +
        p i*entropyTerm (spectralMass p (fixedBit f i true))+
        (∑ x : Assignment n, assignmentMass p x * bitDerivative p f i x ^ 2) /
          (η^2*Real.log 2) := by
  have hp' (j : Fin n) : 0 < p j ∧ p j < 1 :=
    ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩
  have hb (b : Bool) := indicator_mass_bounds p hp' (fixedBit f i b) (fun x => hf _)
  rw [spectralMass_mix_fixedBit p f i (hp' i).1 (hp' i).2]
  refine (entropyTerm_mix_gap (p i) _ _ (hp' i).1.le (hp' i).2.le
    (hb false).1 (hb false).2 (hb true).1 (hb true).2).trans ?_
  apply add_le_add_right
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact (le_div_iff₀ (by positivity : 0 < η^2)).2
    (by simpa only [mul_comm] using indicator_mass_diff_cost p η hη hp f hf i)

theorem entropy_of_indicator_le_influence {n : ℕ} (p : Fin n → ℝ)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (f : Assignment n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    entropyTerm (spectralMass p f) ≤ influence p f / (η^2*Real.log 2) := by
  classical
  have hp' (j : Fin n) : 0 < p j ∧ p j < 1 :=
    ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩
  have hgen (S : Finset (Fin n)) :
      ∀ f : Assignment n → ℝ, SupportedOn S f → (∀ x, f x = 0 ∨ f x = 1) →
        entropyTerm (spectralMass p f) ≤ influence p f / (η^2*Real.log 2) := by
    induction S using Finset.induction_on with
    | empty =>
      intro f hs hf
      let c := f (fun _ => false)
      have hc (x : Assignment n) : f x = c := hs x _ (by simp)
      have he : spectralMass p f = c := by
        rw [indicator_mass_eq_mean p hp' f hf]
        simp_rw [hc, ← Finset.sum_mul, assignmentMass_sum, one_mul]
      rw [he]
      have hzero : entropyTerm c = 0 := by
        change entropyTerm (f (fun _ => false)) = 0
        rcases hf (fun _ => false) with h|h <;> rw [h]
        · exact entropyTerm_zero
        · exact entropyTerm_one
      rw [hzero]
      exact div_nonneg (influence_nonnegative_RE p f) (by positivity)
    | @insert i S hi ih =>
      intro f hs hf
      have hfS (b : Bool) : SupportedOn S (fixedBit f i b) := by
        intro x y hxy
        apply hs
        intro j hj
        by_cases he : j=i
        · subst j; simp
        · rw [joinBit_away i j he, joinBit_away i j he]
          exact hxy j ((Finset.mem_insert.mp hj).resolve_left he)
      have hm := mean_entropy_le_mix_plus_energy p η hη hp f hf i
      apply hm.trans
      calc
        _ ≤ (1-p i)*(influence p (fixedBit f i false)/(η^2*Real.log 2))+
            p i*(influence p (fixedBit f i true)/(η^2*Real.log 2))+
            (∑ x : Assignment n, assignmentMass p x*bitDerivative p f i x^2)/(η^2*Real.log 2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left
            (ih _ (hfS false) (fun x => hf _)) (show 0 ≤ 1-p i by linarith [(hp' i).2]))
            (mul_le_mul_of_nonneg_left (ih _ (hfS true) (fun x => hf _)) (hp' i).1.le)) le_rfl
        _ = _ := by
          rw [influence_fixedBit_exact p hp' f i]
          ring
  exact hgen Finset.univ f
    (fun x y h => congrArg f (funext (fun j => h j (Finset.mem_univ j)))) hf

theorem influence_one_sub {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) :
    influence p (fun x => 1-f x) = influence p f := by
  unfold influence
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s = ∅
  · subst s; simp
  · rw [fourier_sub, fourier_one, if_neg h]
    ring

theorem influence_one_sub_two {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) :
    influence p (fun x => 1-2*f x) = 4*influence p f := by
  unfold influence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s = ∅
  · subst s; simp
  · rw [fourier_one_sub_double, if_neg h]
    ring

theorem indicator_entropy_along_signed {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n)
    (η : ℝ) (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    let β := spectralMass p (falseDNF d)
    entropyTerm β ≤ influence p (signedDNF d) / (η^2*Real.log 2) ∧
    entropyTerm (1-β) ≤ influence p (signedDNF d) / (η^2*Real.log 2) := by
  dsimp only
  let f := falseDNF d
  let g := fun x => 1-f x
  have hp' (i : Fin n) : 0 < p i ∧ p i < 1 :=
    ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  have hf := falseDNF_indicator d
  have hg (x : Assignment n) : g x = 0 ∨ g x = 1 := by
    rcases hf x with h|h <;> simp [g, f, h]
  have hmass : spectralMass p g = 1-spectralMass p f := by
    rw [indicator_mass_eq_mean p hp' g hg, indicator_mass_eq_mean p hp' f hf,
      ← assignmentMass_sum p]
    simp [g, mul_sub, Finset.sum_sub_distrib]
  have h1 := entropy_of_indicator_le_influence p η hη hp f hf
  have h2 := entropy_of_indicator_le_influence p η hη hp g hg
  have hI : influence p f ≤ influence p (signedDNF d) := by
    rw [signedDNF_eq_one_sub_false, influence_one_sub_two]
    have hn := influence_nonnegative_RE p f
    change influence p f ≤ 4*influence p f
    linarith
  have h := div_le_div_of_nonneg_right hI (by positivity : 0 ≤ η^2*Real.log 2)
  rw [hmass, show influence p g = influence p f from influence_one_sub p f] at h2
  exact ⟨h1.trans h, h2.trans h⟩

#print axioms indicator_entropy_along_signed
#print axioms entropy_of_indicator_le_influence
#print axioms entropyTerm_mix_gap
#print axioms influence_fixedBit_exact
end
end BoundedReadFourier
