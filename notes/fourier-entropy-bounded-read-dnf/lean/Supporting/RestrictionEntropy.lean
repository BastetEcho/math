import Supporting.RestrictionPotential
import Supporting.CrossEntropy
import Supporting.ClauseCosts

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

theorem entropyTerm_add_le_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropyTerm (a+b) ≤ entropyTerm a + entropyTerm b := by
  have hc : ∀ x : ℝ, 0 ≤ x → x ≤ a+b →
      x*Real.log x ≤ x*Real.log (a+b) := by
    intro x hx hx'
    rcases hx.eq_or_lt with h | h
    · simp [←h]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h hx') hx
  unfold entropyTerm
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  nlinarith [hc a ha (by linarith), hc b hb (by linarith)]

theorem entropyTerm_split_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropyTerm a + entropyTerm b ≤ entropyTerm (a+b) + (a+b) := by
  have h := entropyTerm_concave.2 (show a ∈ Set.Ici 0 from ha)
    (show b ∈ Set.Ici 0 from hb) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ)+(1/2)=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*a+(1/2)*b=(1/2)*(a+b) by ring,
    entropyTerm_mul _ _ (by norm_num) (by linarith)] at h
  have hh : entropyTerm (1/2)=1/2 := by
    unfold entropyTerm
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [hh] at h
  nlinarith

/-- Entropy of a finite measure with its total-mass term removed. -/
def unnormalizedEntropy {ι : Type*} (T : Finset ι) (a : ι → ℝ) : ℝ :=
  (∑ i ∈ T, entropyTerm (a i)) - entropyTerm (∑ i ∈ T, a i)

theorem unnormalizedEntropy_mul {ι : Type*} (T : Finset ι) (a : ι → ℝ)
    (c : ℝ) (ha : ∀ i ∈ T, 0 ≤ a i) (hc : 0 ≤ c) :
    unnormalizedEntropy T (fun i => c*a i) = c*unnormalizedEntropy T a := by
  unfold unnormalizedEntropy
  have hsum : 0 ≤ ∑ i ∈ T, a i := Finset.sum_nonneg ha
  rw [← Finset.mul_sum, entropyTerm_mul c _ hc hsum]
  have h : (∑ i ∈ T, entropyTerm (c*a i)) =
      ∑ i ∈ T, (c * entropyTerm (a i) + a i*entropyTerm c) :=
    Finset.sum_congr rfl fun i hi => entropyTerm_mul c _ hc (ha i hi)
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem paired_unnormalized_entropy_le {ι : Type*} (T : Finset ι) (A B C D : ι → ℝ)
    (ha : ∀ i ∈ T, 0 ≤ A i) (hb : ∀ i ∈ T, 0 ≤ B i)
    (hc : ∀ i ∈ T, 0 ≤ C i) (hd : ∀ i ∈ T, 0 ≤ D i)
    (hpair : ∀ i ∈ T, A i + B i = C i + D i) :
    (∑ i ∈ T, (entropyTerm (A i)+entropyTerm (B i))) -
      entropyTerm (∑ i ∈ T, (A i+B i)) ≤
      unnormalizedEntropy T C + unnormalizedEntropy T D + 2*(∑ i ∈ T, (A i+B i)) := by
  have hterm (i : ι) (hi : i ∈ T) :
      entropyTerm (A i)+entropyTerm (B i) ≤
        (entropyTerm (C i)+entropyTerm (D i)) + (A i+B i) := by
    apply (entropyTerm_split_le_add _ _ (ha i hi) (hb i hi)).trans
    rw [hpair i hi]
    linarith [entropyTerm_add_le_split _ _ (hc i hi) (hd i hi)]
  have hsum := Finset.sum_le_sum hterm
  have heq : (∑ i ∈ T, (A i+B i)) = (∑ i ∈ T, C i)+(∑ i ∈ T, D i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpair
  have htot := entropyTerm_split_le_add (∑ i ∈ T, C i) (∑ i ∈ T, D i)
    (Finset.sum_nonneg hc) (Finset.sum_nonneg hd)
  rw [← heq] at htot
  simp only [Finset.sum_add_distrib] at hsum
  unfold unnormalizedEntropy
  simp only [Finset.sum_add_distrib] at htot ⊢
  linarith

/-- Restrict one bit and lift the result back to the original cube. -/
def fixedBit {n : ℕ} (f : Assignment n → ℝ) (i : Fin n) (b : Bool)
    (x : Assignment n) : ℝ := f (joinBit i b (fun j => x j))

@[simp] theorem fixedBit_join {n : ℕ} (f : Assignment n → ℝ) (i : Fin n) (b c : Bool)
    (y : OtherBits i) : fixedBit f i b (joinBit i c y) = f (joinBit i b y) := by
  unfold fixedBit
  congr 2
  funext j
  exact joinBit_away i j j.property c y

theorem fourier_fixedBit_away {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (b : Bool) (s : Finset (Fin n)) (hi : i ∉ s) :
    fourier p (fixedBit f i b) s = sliceFourier p f s i b := by
  rw [fourier_away_bit p (fixedBit f i b) s i hi]
  have he (c : Bool) : sliceFourier p (fixedBit f i b) s i c = sliceFourier p f s i b := by
    simp only [sliceFourier, fixedBit_join]
  simp only [he, ← Finset.sum_mul, bitMass_sum, one_mul]

theorem fourier_fixedBit_with {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (b : Bool) (s : Finset (Fin n)) (hi : i ∈ s) :
    fourier p (fixedBit f i b) s = 0 := by
  apply fourier_zero_of_ignores_bit p _ s i hi
  simp

def masksAway {n : ℕ} (i : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s => i ∉ s)

theorem mem_masksAway {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    s ∈ masksAway i ↔ i ∉ s := by
  simp [masksAway]

theorem sum_mask_pairs {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) :
    (∑ s, F s) = ∑ s ∈ masksAway i, (F s + F (insert i s)) := by
  classical
  have hs : (∑ s ∈ masksAway i, F (insert i s)) = ∑ s ∈ Finset.univ.filter (fun s => i ∈ s), F s := by
    apply Finset.sum_bij (fun s _ => insert i s)
    · intro s _
      simp
    · intro s hs t ht he
      have h := congrArg (fun v : Finset (Fin n) => v.erase i) he
      simpa [Finset.erase_insert (mem_masksAway _ _ |>.1 hs),
        Finset.erase_insert (mem_masksAway _ _ |>.1 ht)] using h
    · intro s hs
      have h : i ∈ s := (Finset.mem_filter.1 hs).2
      exact ⟨s.erase i, (mem_masksAway _ _).2 (Finset.notMem_erase _ _),
        Finset.insert_erase h⟩
    · intros
      rfl
  rw [Finset.sum_add_distrib, hs]
  unfold masksAway
  exact (Finset.sum_filter_not_add_sum_filter _ _ _).symm

/-- Spectral entropy of a finite, unnormalized Fourier-square law. -/
def spectralPotential {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) : ℝ :=
  unnormalizedEntropy Finset.univ (fun s => fourier p f s ^ 2)

def spectralMass {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) : ℝ :=
  ∑ s, fourier p f s ^ 2

theorem fix_spectralPerspective {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (b : Bool) :
    spectralPotential p (fixedBit f i b) =
      unnormalizedEntropy (masksAway i) (fun s => sliceFourier p f s i b ^ 2) := by
  unfold spectralPotential unnormalizedEntropy
  congr 1
  · rw [sum_mask_pairs i]
    apply Finset.sum_congr rfl
    intro s hs
    dsimp only
    rw [fourier_fixedBit_away _ _ _ _ _ ((mem_masksAway _ _).mp hs),
      fourier_fixedBit_with _ _ _ _ _ (Finset.mem_insert_self _ _)]
    simp [entropyTerm_zero]
  · congr 1
    rw [sum_mask_pairs i]
    apply Finset.sum_congr rfl
    intro s hs
    dsimp only
    rw [fourier_fixedBit_away _ _ _ _ _ ((mem_masksAway _ _).mp hs),
      fourier_fixedBit_with _ _ _ _ _ (Finset.mem_insert_self _ _)]
    ring

theorem fixedBit_entropyBound {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (hp : 0 < p i) (hp' : p i < 1) :
    spectralPotential p f ≤
      (1-p i) * spectralPotential p (fixedBit f i false) +
        p i * spectralPotential p (fixedBit f i true) + 2*spectralMass p f := by
  let A (s : Finset (Fin n)) := fourier p f s ^ 2
  let B (s : Finset (Fin n)) := fourier p f (insert i s) ^ 2
  let X (b : Bool) (s : Finset (Fin n)) := sliceFourier p f s i b ^ 2
  have hh := paired_unnormalized_entropy_le (masksAway i) A B
    (fun s => (1-p i)*X false s) (fun s => p i*X true s)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => mul_nonneg (by linarith) (sq_nonneg _))
    (fun _ _ => mul_nonneg hp.le (sq_nonneg _))
    (fun s hs => projected_spectral_mass p f s i ((mem_masksAway _ _).mp hs) hp hp')
  rw [unnormalizedEntropy_mul _ _ _ (fun _ _ => sq_nonneg _) (by linarith),
    unnormalizedEntropy_mul _ _ _ (fun _ _ => sq_nonneg _) hp.le] at hh
  simp only [fix_spectralPerspective]
  unfold spectralPotential spectralMass unnormalizedEntropy
  simp only [sum_mask_pairs i]
  exact hh

theorem fixedBit_spectralMass {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (b : Bool) :
    spectralMass p (fixedBit f i b) = ∑ s ∈ masksAway i, sliceFourier p f s i b ^ 2 := by
  unfold spectralMass
  rw [sum_mask_pairs i]
  apply Finset.sum_congr rfl
  intro s hs
  rw [fourier_fixedBit_away _ _ _ _ _ ((mem_masksAway _ _).mp hs),
    fourier_fixedBit_with _ _ _ _ _ (Finset.mem_insert_self _ _)]
  ring

theorem spectralMass_mix_fixedBit {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (hp : 0 < p i) (hp' : p i < 1) :
    spectralMass p f = (1-p i) * spectralMass p (fixedBit f i false) +
      p i * spectralMass p (fixedBit f i true) := by
  rw [fixedBit_spectralMass, fixedBit_spectralMass]
  unfold spectralMass
  rw [sum_mask_pairs i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs =>
    projected_spectral_mass p f s i ((mem_masksAway _ _).mp hs) hp hp'

theorem fixedBit_influence {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (b : Bool) :
    influence p (fixedBit f i b) =
      ∑ s ∈ masksAway i, (s.card : ℝ) * sliceFourier p f s i b ^ 2 := by
  unfold influence
  rw [sum_mask_pairs i]
  apply Finset.sum_congr rfl
  intro s hs
  rw [fourier_fixedBit_away _ _ _ _ _ ((mem_masksAway _ _).mp hs),
    fourier_fixedBit_with _ _ _ _ _ (Finset.mem_insert_self _ _)]
  ring

theorem influence_mix_fixedBit_le {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (i : Fin n) (hp : 0 < p i) (hp' : p i < 1) :
    (1-p i) * influence p (fixedBit f i false) +
      p i * influence p (fixedBit f i true) ≤ influence p f := by
  rw [fixedBit_influence, fixedBit_influence]
  unfold influence
  rw [sum_mask_pairs i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  have hpairs := projected_spectral_mass p f s i ((mem_masksAway _ _).mp hs) hp hp'
  have hcard : (s.card : ℝ) ≤ ((insert i s).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_insert i s)
  calc
    _ = (s.card : ℝ) * ((1-p i) * sliceFourier p f s i false ^ 2 +
        p i * sliceFourier p f s i true ^ 2) := by ring
    _ ≤ _ := by
      rw [← hpairs, mul_add]
      gcongr

def blockFix {n : ℕ} (f : Assignment n → ℝ) (S : Finset (Fin n)) (z : Assignment n) :
    Assignment n → ℝ := fun x => f (fun i => if i ∈ S then z i else x i)

@[simp] theorem blockFix_empty {n : ℕ} (f : Assignment n → ℝ) (z : Assignment n) :
    blockFix f ∅ z = f := by ext x; simp [blockFix]

theorem joinBit_apply_eq {n : ℕ} (i j : Fin n) (b : Bool) (x : Assignment n) :
    joinBit i b (fun u => x u) j = if j = i then b else x j := by
  by_cases h : j=i
  · subst j; simp
  · simp [h, joinBit_away i j h]

theorem blockFix_insert {n : ℕ} (f : Assignment n → ℝ) (S : Finset (Fin n))
    (i : Fin n) (z : Assignment n) :
    blockFix f (insert i S) z = blockFix (fixedBit f i (z i)) S z := by
  funext x
  unfold blockFix fixedBit
  congr 1
  funext j
  rw [joinBit_apply_eq i j (z i) (fun k => if k ∈ S then z k else x k)]
  by_cases h : j = i <;> simp [h]

theorem blockFix_slice_agree {n : ℕ} (f : Assignment n → ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (b : Bool) (z : Assignment n) :
    blockFix f S (joinBit i b (fun j => z j)) = blockFix f S z := by
  funext x
  unfold blockFix
  congr 1
  funext j
  by_cases h : j ∈ S
  · simp [h, joinBit_away i j (fun hj => hi (hj ▸ h))]
  · simp [h]

def cubeMeanRE {n : ℕ} (p : Fin n → ℝ) (F : Assignment n → ℝ) : ℝ :=
  ∑ z, assignmentMass p z * F z

theorem cubeMeanRE_mono {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (F G : Assignment n → ℝ) (h : ∀ z, F z ≤ G z) :
    cubeMeanRE p F ≤ cubeMeanRE p G := by
  unfold cubeMeanRE
  refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (h z) ?_)
  exact Finset.prod_nonneg fun j _ => bitMass_nonneg _ _ (hp j).1.le (hp j).2.le

theorem cubeMeanRE_split {n : ℕ} (p : Fin n → ℝ) (F : Assignment n → ℝ) (i : Fin n) :
    cubeMeanRE p F = (1-p i)*cubeMeanRE p (fixedBit F i false) +
      p i*cubeMeanRE p (fixedBit F i true) := by
  unfold cubeMeanRE
  simp_rw [← fourier_empty]
  rw [fourier_away_bit _ _ ∅ i (Finset.notMem_empty _),
    fourier_fixedBit_away _ _ _ _ _ (Finset.notMem_empty _),
    fourier_fixedBit_away _ _ _ _ _ (Finset.notMem_empty _)]
  simp [bitMass]
  ring

theorem cubeMeanRE_const {n : ℕ} (p : Fin n → ℝ) (c : ℝ) :
    cubeMeanRE p (fun _ => c) = c := by
  unfold cubeMeanRE
  rw [← Finset.sum_mul, assignmentMass_sum, one_mul]

theorem blockFix_average_split {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (F : (Assignment n → ℝ) → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    cubeMeanRE p (fun z => F (blockFix f (insert i S) z)) =
      (1-p i)*cubeMeanRE p (fun z => F (blockFix (fixedBit f i false) S z)) +
      p i*cubeMeanRE p (fun z => F (blockFix (fixedBit f i true) S z)) := by
  rw [cubeMeanRE_split p _ i]
  have he (b : Bool) :
      fixedBit (fun z => F (blockFix f (insert i S) z)) i b =
      fun z => F (blockFix (fixedBit f i b) S z) := by
    funext z
    unfold fixedBit
    dsimp only
    rw [blockFix_insert]
    simp only [joinBit_at, blockFix_slice_agree _ _ _ hi]
    rfl
  rw [he, he]

/-- Iterate any one-bit averaging inequality with additive cost proportional
to spectral total mass. The fixed-coordinate representation needs no
reindexing of the cube. -/
theorem blockFix_telescope {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (F : (Assignment n → ℝ) → ℝ) (c : ℝ)
    (hstep : ∀ f i, F f ≤ (1-p i)*F (fixedBit f i false) +
      p i*F (fixedBit f i true) + c*spectralMass p f)
    (S : Finset (Fin n)) (f : Assignment n → ℝ) :
    F f ≤ cubeMeanRE p (fun z => F (blockFix f S z)) + c*(S.card : ℝ)*spectralMass p f := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
      simp only [blockFix_empty, cubeMeanRE_const, Finset.card_empty, Nat.cast_zero,
        mul_zero, zero_mul, add_zero, le_refl]
  | @insert i S hi ih =>
      have hf := ih (fixedBit f i false)
      have ht := ih (fixedBit f i true)
      have he := add_le_add
        (mul_le_mul_of_nonneg_left hf (show 0 ≤ 1-p i by linarith [(hp i).2]))
        (mul_le_mul_of_nonneg_left ht (hp i).1.le)
      have hm := spectralMass_mix_fixedBit p f i (hp i).1 (hp i).2
      rw [blockFix_average_split _ _ _ _ _ hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ _ := (hstep f i).trans (add_le_add he le_rfl)
        _ = _ := by rw [hm]; ring

theorem block_entropyBound {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (S : Finset (Fin n)) (f : Assignment n → ℝ) :
    spectralPotential p f ≤ cubeMeanRE p (fun z => spectralPotential p (blockFix f S z)) +
      2*(S.card : ℝ)*spectralMass p f :=
  blockFix_telescope p hp (spectralPotential p) 2
    (fun f i => fixedBit_entropyBound p f i (hp i).1 (hp i).2) S f

theorem block_influenceBound {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (S : Finset (Fin n)) (f : Assignment n → ℝ) :
    cubeMeanRE p (fun z => influence p (blockFix f S z)) ≤ influence p f := by
  have h := blockFix_telescope p hp (fun f => -influence p f) 0
    (fun f i => by linarith [influence_mix_fixedBit_le p f i (hp i).1 (hp i).2]) S f
  simp only [cubeMeanRE, mul_neg, Finset.sum_neg_distrib, zero_mul, add_zero] at h ⊢
  linarith

theorem block_spectralMass {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (S : Finset (Fin n)) (f : Assignment n → ℝ) :
    cubeMeanRE p (fun z => spectralMass p (blockFix f S z)) = spectralMass p f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [cubeMeanRE_const]
  | @insert i S hi ih =>
      rw [blockFix_average_split _ _ _ _ _ hi, ih, ih]
      exact (spectralMass_mix_fixedBit p f i (hp i).1 (hp i).2).symm

theorem forced_event_potential_drop {ι : Type*} [Fintype ι] (π β : ι → ℝ) (E : Finset ι)
    (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1) (hβ : ∀ i, 0 ≤ β i)
    (hz : ∀ i ∈ E, β i=0) (hremain : 0 < 1-(∑ i ∈ E, π i)) :
    let b := ∑ i, π i*β i
    (∑ i, π i*entropyTerm (β i)) ≤ entropyTerm b +
        b*Real.log (1-(∑ i ∈ E, π i))/Real.log 2 := by
  dsimp only
  let T := Finset.univ \ E
  let s := 1-(∑ i ∈ E, π i)
  let b := ∑ i, π i*β i
  have hT : (∑ i ∈ T, π i) = s := by
    unfold T s
    have hh := Finset.sum_sdiff (f := π) (Finset.subset_univ E)
    linarith
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hβ i)
  have hzero : (∑ i ∈ E, π i*β i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hz i hi, mul_zero]
  have hzero' : (∑ i ∈ E, π i*entropyTerm (β i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hz i hi, entropyTerm_zero, mul_zero]
  have hbT : (∑ i ∈ T, π i*β i) = b := by
    unfold T b
    have hh := Finset.sum_sdiff (f := (fun i => π i*β i)) (Finset.subset_univ E)
    linarith
  have hHT : (∑ i ∈ T, π i*entropyTerm (β i)) = ∑ i, π i*entropyTerm (β i) := by
    unfold T
    have hh := Finset.sum_sdiff (f := (fun i => π i*entropyTerm (β i))) (Finset.subset_univ E)
    linarith
  have hweights : (∑ i ∈ T, π i/s) = 1 := by
    rw [← Finset.sum_div, hT]
    exact div_self hremain.ne'
  have hj := entropyTerm_concave.le_map_sum (t := T) (w := fun i => π i/s) (p := β)
    (fun i _ => div_nonneg (hπ i) hremain.le) hweights (fun i _ => hβ i)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, hbT, hHT] at hj
  have hh := (div_le_iff₀ hremain).mp hj
  exact hh.trans_eq (by rw [mul_comm, entropyTerm_rescale s b hremain hb])

def falseDNF {n m : ℕ} (d : Fin m → Clause n) (x : Assignment n) : ℝ :=
  if Evaluates d x then 0 else 1

theorem falseDNF_indicator {n m : ℕ} (d : Fin m → Clause n) (x : Assignment n) :
    falseDNF d x = 0 ∨ falseDNF d x = 1 := by
  unfold falseDNF
  split <;> simp

theorem signedDNF_eq_one_sub_false {n m : ℕ} (d : Fin m → Clause n) :
    signedDNF d = fun x => 1 - 2*falseDNF d x := by
  funext x
  by_cases h : Evaluates d x <;> simp [signedDNF, falseDNF, h]; norm_num

theorem spectralMass_nonnegative {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) :
    0 ≤ spectralMass p f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spectralPotential_of_mass_zero {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ)
    (h : spectralMass p f = 0) : spectralPotential p f = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun _ _ => sq_nonneg _)).1 h
  unfold spectralPotential unnormalizedEntropy
  rw [show (∑ s, fourier p f s ^ 2) = 0 from h, entropyTerm_zero, sub_zero]
  exact Finset.sum_eq_zero fun s hs => by simp only [hz s hs, entropyTerm_zero]

theorem falseDNF_spectralMass_le_one {n m : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j ∧ p j < 1) (d : Fin m → Clause n) :
    spectralMass p (falseDNF d) ≤ 1 := by
  unfold spectralMass
  rw [parseval p hp, ← assignmentMass_sum p]
  apply Finset.sum_le_sum
  intro x _
  have hm : 0 ≤ assignmentMass p x := Finset.prod_nonneg fun i _ =>
    bitMass_nonneg _ _ (hp i).1.le (hp i).2.le
  rcases falseDNF_indicator d x with h|h <;> simp [h, hm]

/-- Clauses compatible with the assigned bits are kept, and all assigned
coordinates are erased from those clauses. -/
def blockEligible {n : ℕ} (c : Clause n) (S : Finset (Fin n)) (z : Assignment n) : Prop :=
  ∀ i ∈ S, ∀ b, c i = some b → z i = b

def eraseClause {n : ℕ} (c : Clause n) (S : Finset (Fin n)) : Clause n :=
  fun i => if i ∈ S then none else c i

abbrev eligibleIndex {n m : ℕ} (d : Fin m → Clause n) (S : Finset (Fin n)) (z : Assignment n) :=
  {j : Fin m // blockEligible (d j) S z}

noncomputable instance eligibleIndexFintype {n m : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z : Assignment n) : Fintype (eligibleIndex d S z) :=
  Fintype.ofFinite {j : Fin m // blockEligible (d j) S z}

def restrictedClauses {n m : ℕ} (d : Fin m → Clause n) (S : Finset (Fin n)) (z : Assignment n) :
    Fin (Fintype.card (eligibleIndex d S z)) → Clause n :=
  fun j => eraseClause (d ((Fintype.equivFin (eligibleIndex d S z)).symm j).val) S

theorem eraseClause_matches {n : ℕ} (c : Clause n) (S : Finset (Fin n))
    (z x : Assignment n) :
    c.Matches (fun i => if i ∈ S then z i else x i) ↔
      blockEligible c S z ∧ (eraseClause c S).Matches x := by
  constructor
  · intro h
    refine ⟨fun i hi b hb => ?_, fun i b hb => ?_⟩
    · simpa [hi] using h i b hb
    · by_cases hi : i ∈ S
      · simp [eraseClause, hi] at hb
      · have hb' : c i = some b := by simpa [eraseClause, hi] using hb
        simpa [hi] using h i b hb'
  · rintro ⟨hz,hx⟩ i b hb
    by_cases hi : i ∈ S
    · simpa [hi] using hz i hi b hb
    · have hb' : eraseClause c S i = some b := by simp [eraseClause, hi, hb]
      simpa [hi] using hx i b hb'

theorem evaluates_restrictedClauses {n m : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z x : Assignment n) :
    Evaluates d (fun i => if i ∈ S then z i else x i) ↔
      Evaluates (restrictedClauses d S z) x := by
  constructor
  · rintro ⟨j,hj⟩
    rcases (eraseClause_matches (d j) S z x).mp hj with ⟨he,hm⟩
    use (Fintype.equivFin (eligibleIndex d S z)) ⟨j,he⟩
    unfold restrictedClauses
    rw [Equiv.symm_apply_apply]
    exact hm
  · rintro ⟨j,hj⟩
    let k := (Fintype.equivFin (eligibleIndex d S z)).symm j
    exact ⟨k.val, (eraseClause_matches _ _ _ _).mpr ⟨k.property,hj⟩⟩

theorem blockFix_falseDNF {n m : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z : Assignment n) :
    blockFix (falseDNF d) S z = falseDNF (restrictedClauses d S z) := by
  funext x
  unfold blockFix falseDNF
  rw [evaluates_restrictedClauses]

theorem blockFix_signedDNF {n m : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z : Assignment n) :
    blockFix (signedDNF d) S z = signedDNF (restrictedClauses d S z) := by
  funext x
  unfold blockFix signedDNF
  rw [evaluates_restrictedClauses]

theorem restrictedClauses_read {n m r : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z : Assignment n) (hr : ReadAtMost d r) :
    ReadAtMost (restrictedClauses d S z) r := by
  intro i
  apply le_trans _ (hr i)
  apply Finset.card_le_card_of_injOn
    (fun j => ((Fintype.equivFin (eligibleIndex d S z)).symm j).val)
  · intro j hj
    unfold restrictedClauses eraseClause at hj
    split at hj <;> simp_all
  · intro a _ b _ h
    apply (Fintype.equivFin (eligibleIndex d S z)).symm.injective
    exact Subtype.ext h

def usedCoordinates {n m : ℕ} (d : Fin m → Clause n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j, (d j i).isSome

theorem usedCoordinates_restricted_subset {n m : ℕ} (d : Fin m → Clause n)
    (S : Finset (Fin n)) (z : Assignment n) :
    usedCoordinates (restrictedClauses d S z) ⊆ usedCoordinates d \ S := by
  intro i hi
  simp only [usedCoordinates, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨j,hj⟩ := hi
  unfold restrictedClauses eraseClause at hj
  split at hj
  · simp at hj
  · rename_i h
    exact ⟨⟨_,hj⟩,h⟩

theorem scope_subset_usedCoordinates {n m : ℕ} (d : Fin m → Clause n) (j : Fin m) :
    clauseScope (d j) ⊆ usedCoordinates d := by
  intro i hi
  simp only [clauseScope, usedCoordinates, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨j,hi⟩

theorem cubeMeanRE_affine {n : ℕ} (p : Fin n → ℝ) (a b : ℝ)
    (F G : Assignment n → ℝ) :
    cubeMeanRE p (fun x => a*F x + b*G x) = a*cubeMeanRE p F + b*cubeMeanRE p G := by
  unfold cubeMeanRE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem blockFix_falseDNF_zero_of_matches {n m : ℕ} (d : Fin m → Clause n)
    (j : Fin m) (z : Assignment n) (hz : (d j).Matches z) :
    blockFix (falseDNF d) (clauseScope (d j)) z = 0 := by
  funext x
  have h (i : Fin n) (b : Bool) (hb : d j i = some b) : i ∈ clauseScope (d j) := by
    simp [clauseScope, hb]
  have hx : Evaluates d (fun i => if i ∈ clauseScope (d j) then z i else x i) := by
    refine ⟨j,fun i b hb => ?_⟩
    simp [h i b hb, hz i b hb]
  simp [blockFix, falseDNF, hx]

theorem spectralMass_zero_function {n : ℕ} (p : Fin n → ℝ) :
    spectralMass p (0 : Assignment n → ℝ) = 0 := by
  simp [spectralMass, fourier]

theorem scope_nonempty_of_falseMass_pos {n m : ℕ} (p : Fin n → ℝ)
    (d : Fin m → Clause n) (j : Fin m) (h : 0 < spectralMass p (falseDNF d)) :
    (clauseScope (d j)).Nonempty := by
  by_contra hn
  have he : clauseScope (d j) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz : (d j).Matches (fun _ => false) := by
    intro i b hb
    have hi : i ∈ clauseScope (d j) := by simp [clauseScope, hb]
    rw [he] at hi
    exact (Finset.notMem_empty i hi).elim
  have hf := blockFix_falseDNF_zero_of_matches d j _ hz
  rw [he, blockFix_empty] at hf
  rw [hf, spectralMass_zero_function] at h
  exact (lt_irrefl 0 h)

theorem entropyTerm_nonnegative_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ entropyTerm x := by
  unfold entropyTerm
  exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h₀ (Real.log_nonpos h₀ h₁)))
    (Real.log_nonneg (by norm_num))

theorem influence_nonnegative_RE {n : ℕ} (p : Fin n → ℝ) (f : Assignment n → ℝ) :
    0 ≤ influence p f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem usedCoordinates_restricted_card_lt {n m : ℕ} (d : Fin m → Clause n)
    (j : Fin m) (z : Assignment n) (h : (clauseScope (d j)).Nonempty) :
    (usedCoordinates (restrictedClauses d (clauseScope (d j)) z)).card <
      (usedCoordinates d).card := by
  apply lt_of_le_of_lt (Finset.card_le_card (usedCoordinates_restricted_subset d _ z))
  apply Finset.card_lt_card
  obtain ⟨i,hi⟩ := h
  exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    ⟨i, scope_subset_usedCoordinates d j hi, by simp [hi]⟩

def shortClauseDrop (A : ℝ) : ℝ := -(Real.log (1-Real.exp (-A)))/Real.log 2

theorem shortClauseDrop_pos {A : ℝ} (hA : 0 < A) : 0 < shortClauseDrop A := by
  have hq : Real.exp (-A) < 1 := (Real.exp_lt_one_iff).mpr (neg_lt_zero.mpr hA)
  unfold shortClauseDrop
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith [Real.exp_pos (-A)])))
    (Real.log_pos (by norm_num))

theorem shortClause_averaged_potential {n m : ℕ} (p : Fin n → ℝ) (η A : ℝ)
    (hη : 0 < η) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (j : Fin m) (hc : clauseCost p (d j) ≤ A)
    (hb : 0 < spectralMass p (falseDNF d)) :
    cubeMeanRE p (fun z => entropyTerm (spectralMass p
      (blockFix (falseDNF d) (clauseScope (d j)) z))) ≤
      entropyTerm (spectralMass p (falseDNF d)) -
        spectralMass p (falseDNF d) * shortClauseDrop A := by
  have hp' : ∀ i, 0 < p i ∧ p i < 1 := fun i => ⟨hη.trans_le (hp i).1, by linarith [(hp i).2]⟩
  let E : Finset (Assignment n) := Finset.univ.filter (Clause.Matches (d j))
  let π := assignmentMass p
  let β (z : Assignment n) := spectralMass p (blockFix (falseDNF d) (clauseScope (d j)) z)
  have hπ (z) : 0 ≤ π z := Finset.prod_nonneg fun i _ =>
    bitMass_nonneg _ _ (hp' i).1.le (hp' i).2.le
  have hβ (z) : 0 ≤ β z := spectralMass_nonnegative _ _
  have hβu (z) : β z ≤ 1 := by
    unfold β
    rw [blockFix_falseDNF]
    exact falseDNF_spectralMass_le_one p hp' _
  have hz (z) (hz : z ∈ E) : β z = 0 := by
    have hm : (d j).Matches z := (Finset.mem_filter.mp hz).2
    unfold β
    rw [blockFix_falseDNF_zero_of_matches d j z hm, spectralMass_zero_function]
  have hsum : (∑ z, π z * β z) = spectralMass p (falseDNF d) :=
    block_spectralMass p hp' _ _
  have hrest : (∑ z ∈ Finset.univ \ E, π z) = 1-(∑ z ∈ E, π z) := by
    have hh := Finset.sum_sdiff (f := π) (Finset.subset_univ E)
    linarith [assignmentMass_sum p]
  have hzero : (∑ z ∈ E, π z * β z) = 0 :=
    Finset.sum_eq_zero fun z hz' => by rw [hz z hz', mul_zero]
  have hrestβ : (∑ z ∈ Finset.univ \ E, π z * β z) = spectralMass p (falseDNF d) := by
    have hh := Finset.sum_sdiff (f := fun z => π z*β z) (Finset.subset_univ E)
    linarith
  have hremain : 0 < 1-(∑ z ∈ E, π z) := by
    rw [← hrest]
    rw [← hrestβ] at hb
    exact hb.trans_le (Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hπ z) (hβu z))
  have hprob : (∑ z ∈ E, π z) = Real.exp (-clauseCost p (d j)) := by
    rw [← clause_matching_probability_exp_cost p (d j) η hη hp]
    simp [E, π, eventMass, cubeMean, assignmentMass, Finset.sum_filter, mul_ite]
  have hlog : Real.log (1-(∑ z ∈ E, π z)) ≤ Real.log (1-Real.exp (-A)) := by
    apply Real.log_le_log hremain
    rw [hprob]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hc)) 1
  have hj := forced_event_potential_drop π β E hπ (assignmentMass_sum p) hβ hz hremain
  dsimp only at hj
  rw [hsum] at hj
  change (∑ z, π z*entropyTerm (β z)) ≤ _
  refine hj.trans ?_
  unfold shortClauseDrop
  have hmul := mul_le_mul_of_nonneg_left hlog hb.le
  have hdiv := div_le_div_of_nonneg_right hmul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  convert add_le_add_left hdiv (entropyTerm (spectralMass p (falseDNF d))) using 1 <;> ring

def shortClausePenalty (η A : ℝ) : ℝ :=
  (2*A / (-Real.log (1-η)))/shortClauseDrop A

theorem shortClausePenalty_nonneg {η A : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (hA : 0 < A) : 0 ≤ shortClausePenalty η A := by
  have hc : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  exact div_nonneg (div_nonneg (by positivity) hc.le) (shortClauseDrop_pos hA).le

/-- Reduce the unnormalized entropy estimate for general bounded-read signed DNFs
to the estimate for formulas all of whose clauses have cost at least `A`. -/
theorem spectralPotential_of_wide_clauses {n r : ℕ} (p : Fin n → ℝ) (η A K : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (hA : 0 < A) (hK : 0 ≤ K)
    (hwide : ∀ (m : ℕ) (d : Fin m → Clause n), ReadAtMost d r →
      (∀ j, A ≤ clauseCost p (d j)) →
      spectralPotential p (falseDNF d) ≤ K*influence p (signedDNF d))
    (m : ℕ) (d : Fin m → Clause n) (hr : ReadAtMost d r) :
    spectralPotential p (falseDNF d) ≤ K*influence p (signedDNF d) +
      shortClausePenalty η A * entropyTerm (spectralMass p (falseDNF d)) := by
  have hp' : ∀ i, 0 < p i ∧ p i < 1 := fun i => ⟨hη.trans_le (hp i).1, by linarith [(hp i).2]⟩
  let P := shortClausePenalty η A
  have hP : 0 ≤ P := shortClausePenalty_nonneg hη hη' hA
  have hb₀ (m : ℕ) (d : Fin m → Clause n) : 0 ≤ spectralMass p (falseDNF d) :=
    spectralMass_nonnegative _ _
  have hE (m : ℕ) (d : Fin m → Clause n) :
      0 ≤ entropyTerm (spectralMass p (falseDNF d)) :=
    entropyTerm_nonnegative_unit (hb₀ m d) (falseDNF_spectralMass_le_one p hp' d)
  generalize ht : (usedCoordinates d).card = t
  induction t using Nat.strong_induction_on generalizing m with
  | h t ih =>
    by_cases hw : ∀ j, A ≤ clauseCost p (d j)
    · exact (hwide m d hr hw).trans (le_add_of_nonneg_right (mul_nonneg hP (hE m d)))
    by_cases hm : spectralMass p (falseDNF d) = 0
    · rw [spectralPotential_of_mass_zero _ _ hm]
      exact add_nonneg (mul_nonneg hK (influence_nonnegative_RE _ _)) (mul_nonneg hP (hE m d))
    have hmass : 0 < spectralMass p (falseDNF d) := lt_of_le_of_ne (hb₀ m d) (Ne.symm hm)
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    let f := falseDNF d
    let g := signedDNF d
    let S := clauseScope (d j)
    let b := spectralMass p f
    have hsmall : ∀ z, spectralPotential p (blockFix f S z) ≤
        K*influence p (blockFix g S z) + P*entropyTerm (spectralMass p (blockFix f S z)) := by
      intro z
      unfold f g
      rw [blockFix_falseDNF, blockFix_signedDNF]
      apply ih
      · exact (usedCoordinates_restricted_card_lt d j z
          (scope_nonempty_of_falseMass_pos p d j hmass)).trans_le ht.le
      · exact restrictedClauses_read d S z hr
      · rfl
    have hstep := block_entropyBound p hp' S f
    have havg := cubeMeanRE_mono p hp' _ _ hsmall
    rw [cubeMeanRE_affine] at havg
    have hI := mul_le_mul_of_nonneg_left (block_influenceBound p hp' S g) hK
    have hdrop := mul_le_mul_of_nonneg_left (shortClause_averaged_potential p η A hη hp d j
      (le_of_lt hj) hmass) hP
    have hwidth : 2*(S.card : ℝ) ≤ P*shortClauseDrop A := by
      have hlog : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
      have hprod := (clause_cost_lower p (d j) η hη hp).trans (le_of_lt hj)
      have hcard : (S.card : ℝ) ≤ A/(-Real.log (1-η)) := (le_div_iff₀ hlog).mpr hprod
      unfold P shortClausePenalty
      rw [div_mul_cancel₀ _ (shortClauseDrop_pos hA).ne']
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hcard (by norm_num)
    have hpay := mul_le_mul_of_nonneg_right hwidth hmass.le
    change spectralPotential p f ≤ K*influence p g + P*entropyTerm b
    calc
      _ ≤ cubeMeanRE p (fun z => spectralPotential p (blockFix f S z)) + 2*(S.card : ℝ)*b := hstep
      _ ≤ K*cubeMeanRE p (fun z => influence p (blockFix g S z)) +
          P*cubeMeanRE p (fun z => entropyTerm (spectralMass p (blockFix f S z))) +
          2*(S.card : ℝ)*b := add_le_add havg le_rfl
      _ ≤ K*influence p g + P*(entropyTerm b-b*shortClauseDrop A) +
          (P*shortClauseDrop A)*b :=
        add_le_add (add_le_add hI hdrop) hpay
      _ = _ := by ring

#print axioms spectralPotential_of_wide_clauses
#print axioms restrictedClauses_read
#print axioms forced_event_potential_drop
#print axioms block_entropyBound
#print axioms block_influenceBound
#print axioms block_spectralMass
#print axioms fixedBit_entropyBound
#print axioms influence_mix_fixedBit_le
#print axioms paired_unnormalized_entropy_le
#print axioms sum_mask_pairs
end
end BoundedReadFourier
