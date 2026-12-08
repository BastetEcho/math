import Supporting.ConditionalMoment
import Supporting.FourierEntropy

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section
variable {ι : Type*} {n : ℕ}

def avoidIndicator {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (x : Fin n → Ω) : ℝ :=
  if avoidProp E J x then 1 else 0

def hitSet {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (x : Fin n → Ω) : Finset ι :=
  J.filter fun i => E i x

def truncatedAvoid {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (a : ι → ℝ) (t : ℝ) (x : Fin n → Ω) : ℝ :=
  ∑ V ∈ J.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
    (-1 : ℝ)^V.card * (if allHit E V x then 1 else 0)

theorem allHit_pow_filter {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (x : Fin n → Ω) :
    J.powerset.filter (fun V => allHit E V x) = (hitSet E J x).powerset := by
  apply Finset.ext
  intro V
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · rintro ⟨hJ, hE⟩ i hi
    exact Finset.mem_filter.mpr ⟨hJ hi, hE i hi⟩
  · intro h
    exact ⟨fun i hi => (Finset.mem_filter.mp (h hi)).1,
      fun i hi => (Finset.mem_filter.mp (h hi)).2⟩

theorem truncatedAvoid_hits {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (a : ι → ℝ) (t : ℝ) (x : Fin n → Ω) :
    truncatedAvoid E J a t x =
      ∑ V ∈ (hitSet E J x).powerset.filter (fun V => ∑ i ∈ V, a i ≤ t), (-1 : ℝ)^V.card := by
  simp_rw [truncatedAvoid, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [Finset.filter_comm, allHit_pow_filter]

theorem all_avoid_expansion {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (x : Fin n → Ω) :
    avoidIndicator E J x = ∑ V ∈ (hitSet E J x).powerset, (-1 : ℝ)^V.card := by
  let H := hitSet E J x
  have he : avoidProp E J x ↔ H = ∅ := by
    simp [H, hitSet, avoidProp, Finset.filter_eq_empty_iff]
  rw [avoidIndicator, if_congr he rfl rfl]
  have hi := Finset.prod_one_add (f := fun _ : ι => (-1 : ℝ)) H
  simp only [Finset.prod_const] at hi
  rw [← hi]
  by_cases h : H = ∅
  · simp [h]
  · rw [if_neg h]
    have hc : H.card ≠ 0 := fun e => h (Finset.card_eq_zero.mp e)
    simp [hc]

/-- If all clauses matching at an input together cost at most the cutoff,
the truncated inclusion–exclusion expansion is exact at that input. -/
theorem truncatedAvoid_exact {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) (x : Fin n → Ω)
    (hcost : ∑ i ∈ hitSet E J x, a i ≤ t) :
    truncatedAvoid E J a t x = avoidIndicator E J x := by
  rw [truncatedAvoid_hits, all_avoid_expansion]
  have he : (hitSet E J x).powerset.filter (fun V => ∑ i ∈ V, a i ≤ t) =
      (hitSet E J x).powerset := by
    apply Finset.filter_true_of_mem
    intro V hV
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hV)
      (fun i _ _ => ha i)).trans hcost
  rw [he]

theorem truncatedAvoid_abs_le {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (a : ι → ℝ) (t : ℝ) (x : Fin n → Ω) :
    |truncatedAvoid E J a t x| ≤ (2 : ℝ)^(hitSet E J x).card := by
  rw [truncatedAvoid_hits]
  calc
    _ ≤ ∑ V ∈ (hitSet E J x).powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
        |(-1 : ℝ)^V.card| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ V ∈ (hitSet E J x).powerset, |(-1 : ℝ)^V.card| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ = _ := by simp [abs_pow, Finset.card_powerset]

/-- Pointwise error bound in Section 2. If the truncation fails to be exact,
some clause matches and hence the untruncated avoidance indicator is zero. -/
theorem truncatedAvoid_pointwise_error {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (J : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t)
    (x : Fin n → Ω) :
    |avoidIndicator E J x - truncatedAvoid E J a t x| ≤
      if ∑ i ∈ hitSet E J x, a i ≤ t then 0 else (2 : ℝ)^(hitSet E J x).card := by
  by_cases h : ∑ i ∈ hitSet E J x, a i ≤ t
  · simp [h, truncatedAvoid_exact E J a ha t x h]
  · rw [if_neg h]
    have hn : ¬ avoidProp E J x := by
      intro hb
      have he : hitSet E J x = ∅ := Finset.filter_eq_empty_iff.mpr hb
      exact h (by simpa [he] using ht)
    simpa [avoidIndicator, hn] using truncatedAvoid_abs_le E J a t x

theorem fourier_sum {α : Type*} (p : Fin n → ℝ) (s : Finset (Fin n))
    (V : Finset α) (F : α → Assignment n → ℝ) :
    fourier p (fun x => ∑ j ∈ V, F j x) s =
      ∑ j ∈ V, fourier p (F j) s := by
  unfold fourier
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem avoidIndicator_supported {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (scope : ι → Finset (Fin n)) (hs : ∀ j, HasScope (E j) (scope j)) (J : Finset ι) :
    SupportedOn (J.biUnion scope) (avoidIndicator E J) := by
  intro x y hxy
  simp only [avoidIndicator, avoidProp_hasScope E scope hs J x y hxy]

theorem hitIndicator_supported {Ω : Type*} (E : ι → (Fin n → Ω) → Prop)
    (scope : ι → Finset (Fin n)) (hs : ∀ j, HasScope (E j) (scope j)) (J : Finset ι) :
    SupportedOn (J.biUnion scope)
      (fun x => if allHit E J x then (1 : ℝ) else 0) := by
  intro x y hxy
  simp only [allHit_hasScope E scope hs J x y hxy]

/-- An uncovered band mask has zero coefficient in the truncated
inclusion–exclusion approximation multiplied by the far avoidance factor. -/
theorem truncatedAvoid_fourier_zero (p : Fin n → ℝ)
    (E : ι → Assignment n → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ j, HasScope (E j) (scope j))
    (far near : Finset ι) (B s : Finset (Fin n)) (a : ι → ℝ) (t : ℝ)
    (hfar : Disjoint B (far.biUnion scope))
    (hbad : ∀ V ∈ near.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
      ∃ i ∈ s, i ∈ B ∧ i ∉ V.biUnion scope) :
    fourier p (fun x => avoidIndicator E far x * truncatedAvoid E near a t x) s = 0 := by
  simp only [truncatedAvoid, Finset.mul_sum, fourier_sum]
  apply Finset.sum_eq_zero
  intro V hV
  obtain ⟨i, hi, hiB, hiV⟩ := hbad V hV
  have hiF : i ∉ far.biUnion scope := Finset.disjoint_left.mp hfar hiB
  apply fourier_zero_of_ignores_bit p _ s i hi
  intro y
  have hf : avoidIndicator E far (joinBit i false y) =
      avoidIndicator E far (joinBit i true y) := by
    apply avoidIndicator_supported E scope hs far
    intro j hj
    have hji : j ≠ i := fun e => hiF (e ▸ hj)
    simp only [joinBit_away i j hji]
  have hVeq : (if allHit E V (joinBit i false y) then (1 : ℝ) else 0) =
      (if allHit E V (joinBit i true y) then 1 else 0) := by
    apply hitIndicator_supported E scope hs V
    intro j hj
    have hji : j ≠ i := fun e => hiV (e ▸ hj)
    simp only [joinBit_away i j hji]
  rw [hf, hVeq]

/-- The total spectrum of uncovered band masks is controlled by the
pointwise error of the local truncated cover. -/
theorem truncatedAvoid_fourier_tail (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (E : ι → Assignment n → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ j, HasScope (E j) (scope j))
    (far near : Finset ι) (B : Finset (Fin n)) (bad : Finset (Finset (Fin n)))
    (a : ι → ℝ) (t : ℝ)
    (hfar : Disjoint B (far.biUnion scope))
    (hbad : ∀ s ∈ bad, ∀ V ∈ near.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
      ∃ i ∈ s, i ∈ B ∧ i ∉ V.biUnion scope) :
    (∑ s ∈ bad, fourier p (fun x => avoidIndicator E far x * avoidIndicator E near x) s ^ 2) ≤
      ∑ x : Assignment n, assignmentMass p x *
        (avoidIndicator E far x * (avoidIndicator E near x - truncatedAvoid E near a t x)) ^ 2 := by
  simp only [mul_sub]
  exact spectral_tail_le_l2 p hp _ _ bad (fun s h =>
    truncatedAvoid_fourier_zero p E scope hs far near B s a t hfar (hbad s h))

theorem hit_exp_product (E : ι → Assignment n → Prop) (near : Finset ι)
    (a : ι → ℝ) (rate : ℝ) (x : Assignment n) :
    (∏ j ∈ near, eventFactor (E j) (4*Real.exp (rate * a j)-1) x) =
      4^(hitSet E near x).card * Real.exp (rate * ∑ i ∈ hitSet E near x, a i) := by
  have h (j : ι) : eventFactor (E j) (4*Real.exp (rate*a j)-1) x =
      if E j x then 4*Real.exp (rate*a j) else 1 := by
    by_cases he : E j x <;> simp [eventFactor, he]
  simp_rw [h]
  rw [← Finset.prod_filter]
  change (∏ j ∈ hitSet E near x, 4 * Real.exp (rate * a j)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]

theorem local_exp_pointwise (E : ι → Assignment n → Prop) (near : Finset ι)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t rate : ℝ) (ht : 0 ≤ t) (hrate : 0 ≤ rate)
    (x : Assignment n) :
    (avoidIndicator E near x - truncatedAvoid E near a t x)^2 ≤
      (4/3 : ℝ) * Real.exp (-rate*t) *
       ((∏ j ∈ near, eventFactor (E j) (4*Real.exp (rate * a j)-1) x)-1) := by
  let H := hitSet E near x
  let T := ∑ i ∈ H, a i
  let M := H.card
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => ha j)
  have hZ : 1 ≤ (4 : ℝ)^M * Real.exp (rate*T) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_exp (mul_nonneg hrate hT))
  rw [hit_exp_product]
  change _ ≤ (4/3 : ℝ) * Real.exp (-rate*t) * (4^M * Real.exp (rate*T)-1)
  by_cases hc : T ≤ t
  · rw [truncatedAvoid_exact E near a ha t x hc, sub_self, zero_pow (by norm_num)]
    positivity
  · have hne : H ≠ ∅ := fun h => hc (by simpa [T, h] using ht)
    have hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr
      (fun e => hne (Finset.card_eq_zero.mp e))
    have hM : (4 : ℝ) ≤ 4^M := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm)
    have hZ4 : (4 : ℝ) ≤ 4^M * Real.exp (rate*T) :=
      hM.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hrate hT)))
    have hmoment : (4 : ℝ)^M * Real.exp (rate*T) ≤
        (4/3 : ℝ) * ((4 : ℝ)^M * Real.exp (rate*T)-1) := by linarith
    have hErr := truncatedAvoid_pointwise_error E near a ha t ht x
    rw [if_neg hc] at hErr
    calc
      _ ≤ ((2 : ℝ)^M)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hErr _
      _ = (4 : ℝ)^M := by rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
      _ ≤ (4 : ℝ)^M * Real.exp (rate * (T-t)) :=
        le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (mul_nonneg hrate (sub_nonneg.mpr (le_of_not_ge hc))))
      _ = Real.exp (-rate*t) * ((4 : ℝ)^M * Real.exp (rate*T)) := by
        rw [show rate*(T-t) = -rate*t + rate*T by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hmoment (Real.exp_nonneg (-rate*t))
        linarith

theorem cubeMean_sub {Ω : Type*} [Fintype Ω] (w : Fin n → Ω → ℝ)
    (F G : (Fin n → Ω) → ℝ) :
    cubeMean w (fun x => F x - G x) = cubeMean w F - cubeMean w G := by
  simp only [cubeMean, mul_sub, Finset.sum_sub_distrib]

theorem cubeMean_mul_scalar {Ω : Type*} [Fintype Ω] (w : Fin n → Ω → ℝ)
    (c : ℝ) (F : (Fin n → Ω) → ℝ) :
    cubeMean w (fun x => c * F x) = c * cubeMean w F := by
  simp only [cubeMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- An exponential tail bound for uncovered Fourier masks, before dividing by
the full avoidance probability. This keeps the subtractive `exp(L)-1` factor
that matters in bands with small weight. -/
theorem truncatedAvoid_exponential_fourier_tail [Fintype ι]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (E : ι → Assignment n → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ j, HasScope (E j) (scope j)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hf : ∀ i, eventMass (fun i => bitMass (p i)) (E i) ≤
      q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (far near : Finset ι) (B : Finset (Fin n)) (bad : Finset (Finset (Fin n)))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t rate : ℝ) (ht : 0 ≤ t) (hrate : 0 ≤ rate)
    (r : ℕ) (hr : 0 < r) (hc : ∀ i, (near.filter fun j => i ∈ scope j).card ≤ r)
    (hfar : Disjoint B (far.biUnion scope))
    (hbad : ∀ s ∈ bad, ∀ V ∈ near.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
      ∃ i ∈ s, i ∈ B ∧ i ∉ V.biUnion scope) :
    let w := fun i => bitMass (p i)
    let u := fun j => 4 * Real.exp (rate*a j)-1
    let L := ∑ j ∈ near, eventMass w (E j) *
      ((1 + u j * inflation scope far q j)^r - 1)
    (∑ s ∈ bad, fourier p (fun x => avoidIndicator E far x * avoidIndicator E near x) s ^ 2)
      ≤ (4/3 : ℝ) * Real.exp (-rate*t) * eventMass w (avoidProp E far) * (Real.exp L - 1) := by
  dsimp only
  let w := fun i => bitMass (p i)
  let u := fun j => 4 * Real.exp (rate*a j)-1
  let Z := fun x => ∏ j ∈ near, eventFactor (E j) (u j) x
  let k : ℝ := (4/3) * Real.exp (-rate*t)
  let g := avoidIndicator E far
  let β := eventMass w (avoidProp E far)
  let L := ∑ j ∈ near, eventMass w (E j) * ((1+u j*inflation scope far q j)^r - 1)
  have hw : ∀ i b, 0 ≤ w i b := fun i b => bitMass_nonneg (p i) b (hp i).1.le (hp i).2.le
  have hu (j : ι) (_ : j ∈ near) : 0 ≤ u j := by
    have he := Real.one_le_exp (mul_nonneg hrate (ha j))
    dsimp [u]
    linarith
  have hnear := scoped_conditional_exp_moment w hw (fun i => bitMass_sum (p i))
    E scope hs q hq hf far near u hu r hr hc
  have hm : cubeMean w (fun x => Z x * g x) ≤ β * Real.exp L := hnear
  have hk : 0 ≤ k := by positivity
  have hbnd := truncatedAvoid_fourier_tail p hp E scope hs far near B bad a t hfar hbad
  refine hbnd.trans ?_
  change (cubeMean w (fun x =>
    (g x * (avoidIndicator E near x - truncatedAvoid E near a t x))^2)) ≤ _
  have hpoint (x : Assignment n) :
      (g x * (avoidIndicator E near x - truncatedAvoid E near a t x))^2 ≤
        k * (Z x * g x - g x) := by
    by_cases h : avoidProp E far x
    · simpa [g, avoidIndicator, h, k, Z, u] using local_exp_pointwise E near a ha t rate ht hrate x
    · simp [g, avoidIndicator, h]
  apply (cubeMean_mono w hw hpoint).trans
  rw [cubeMean_mul_scalar, cubeMean_sub]
  have hmean : cubeMean w g = β := rfl
  rw [hmean]
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub_right hm β) hk
  change _ ≤ k * β * (Real.exp L - 1)
  exact hs.trans_eq (by ring)

theorem avoidIndicator_union (E : ι → Assignment n → Prop)
    (far near : Finset ι) (x : Assignment n) :
    avoidIndicator E (far ∪ near) x = avoidIndicator E far x * avoidIndicator E near x := by
  have hu : avoidProp E (far ∪ near) x ↔ avoidProp E far x ∧ avoidProp E near x := by
    simp only [avoidProp, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
    · rintro ⟨hf, hn⟩ j hj
      exact hj.elim (hf j) (hn j)
  simp only [avoidIndicator, hu]
  by_cases h : avoidProp E far x <;> by_cases h' : avoidProp E near x <;> simp [h, h']

/-- The normalized local Fourier-cover tail bound, with the exact factor
`exp L - 1` and a separate avoidance-ratio term. -/
theorem normalized_cover_tail [Fintype ι]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (E : ι → Assignment n → Prop) (scope : ι → Finset (Fin n))
    (hs : ∀ j, HasScope (E j) (scope j)) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2)
    (hf : ∀ i, eventMass (fun i => bitMass (p i)) (E i) ≤
      q i * ∏ j ∈ overlapNeighbors scope i, (1-q j))
    (far near : Finset ι) (B : Finset (Fin n)) (bad : Finset (Finset (Fin n)))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t rate : ℝ) (ht : 0 ≤ t) (hrate : 0 ≤ rate)
    (r : ℕ) (hr : 0 < r) (hc : ∀ i, (near.filter fun j => i ∈ scope j).card ≤ r)
    (hfar : Disjoint B (far.biUnion scope))
    (hbad : ∀ s ∈ bad, ∀ V ∈ near.powerset.filter (fun V => ∑ i ∈ V, a i ≤ t),
      ∃ i ∈ s, i ∈ B ∧ i ∉ V.biUnion scope) :
    let w := fun i => bitMass (p i)
    let u := fun j => 4 * Real.exp (rate*a j)-1
    let L := ∑ j ∈ near, eventMass w (E j) *
      ((1 + u j * inflation scope far q j)^r - 1)
    let β := eventMass w (avoidProp E (far ∪ near))
    (∑ s ∈ bad, (fourier p (avoidIndicator E (far ∪ near)) s ^ 2) / β)
      ≤ Real.exp (2 * ∑ j ∈ near, q j) * (4/3 : ℝ) * (Real.exp L - 1) * Real.exp (-rate*t) := by
  dsimp only
  let w := fun i => bitMass (p i)
  let u := fun j => 4 * Real.exp (rate*a j)-1
  let L := ∑ j ∈ near, eventMass w (E j) * ((1+u j*inflation scope far q j)^r - 1)
  let β := eventMass w (avoidProp E (far ∪ near))
  have hw : ∀ i b, 0 ≤ w i b := fun i b => bitMass_nonneg (p i) b (hp i).1.le (hp i).2.le
  have hw' : ∀ i, ∑ b, w i b = 1 := fun i => bitMass_sum (p i)
  have hq' (i : ι) : 0 ≤ q i ∧ q i < 1 := ⟨(hq i).1, by linarith [(hq i).2]⟩
  have hβ : 0 < β := (scoped_event_conditional_bound w hw hw' E scope hs q hq' hf
    (fun _ => True) ∅ (fun _ _ _ => Iff.rfl) (far ∪ near)).1
  have hD := avoidance_ratio_le_exp w hw hw' E scope hs q hq hf far (far ∪ near)
    Finset.subset_union_left
  have hratio : eventMass w (avoidProp E far) / β ≤ Real.exp (2 * ∑ j ∈ near, q j) := by
    refine hD.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro j hj
        have hm := Finset.mem_sdiff.mp hj
        exact (Finset.mem_union.mp hm.1).resolve_left hm.2)
      (fun j _ _ => (hq j).1)
  have hL : 0 ≤ L := by
    apply Finset.sum_nonneg
    intro j _
    have hu : 0 ≤ u j := by
      dsimp [u]
      linarith [Real.one_le_exp (mul_nonneg hrate (ha j))]
    have hd : 0 ≤ inflation scope far q j := Finset.prod_nonneg (fun k _ =>
      inv_nonneg.mpr (by linarith [(hq k).2]))
    exact mul_nonneg (eventMass_nonneg w hw _) (sub_nonneg.mpr
      (one_le_pow₀ (by linarith [mul_nonneg hu hd])))
  have he := truncatedAvoid_exponential_fourier_tail p hp E scope hs q hq' hf far near B bad
    a ha t rate ht hrate r hr hc hfar hbad
  simp only [← avoidIndicator_union] at he
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right he hβ.le).trans ?_
  have hk : 0 ≤ (4/3 : ℝ) * (Real.exp L - 1) * Real.exp (-rate*t) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hL)))
      (Real.exp_nonneg _)
  have h := mul_le_mul_of_nonneg_right hratio hk
  convert h using 1 <;> ring

#print axioms normalized_cover_tail
#print axioms truncatedAvoid_exponential_fourier_tail
#print axioms local_exp_pointwise
#print axioms truncatedAvoid_fourier_tail
#print axioms truncatedAvoid_pointwise_error
end
end BoundedReadFourier
