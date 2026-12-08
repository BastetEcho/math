import Supporting.BandTail
import Supporting.ShellMoment
import Supporting.CrossEntropy

namespace BoundedReadFourier
open scoped BigOperators
open Classical
noncomputable section

def coverOptions {ι : Type*} {n : ℕ} (J : Finset ι) (scope : ι → Finset (Fin n))
    (s : Finset (Fin n)) : Finset (Finset ι) :=
  J.powerset.filter fun V => s ⊆ V.biUnion scope

def cheapestCover {ι : Type*} {n : ℕ} (J : Finset ι) (scope : ι → Finset (Fin n))
    (a : ι → ℝ) (s : Finset (Fin n)) : ℝ :=
  let T := (coverOptions J scope s).image fun V => ∑ j ∈ V, a j
  if h : T.Nonempty then T.min' h else 0

theorem cheapestCover_spec {ι : Type*} {n : ℕ} (J : Finset ι) (scope : ι → Finset (Fin n))
    (a : ι → ℝ) (s : Finset (Fin n)) (hs : s ⊆ J.biUnion scope) :
    (∃ V ⊆ J, s ⊆ V.biUnion scope ∧ cheapestCover J scope a s = ∑ j ∈ V, a j) ∧
      ∀ V ⊆ J, s ⊆ V.biUnion scope → cheapestCover J scope a s ≤ ∑ j ∈ V, a j := by
  let T := (coverOptions J scope s).image fun V => ∑ j ∈ V, a j
  have hJ : J ∈ coverOptions J scope s := by simp [coverOptions, hs]
  have hT : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ hJ⟩
  have he : cheapestCover J scope a s = T.min' hT := by
    unfold cheapestCover
    change (if h : T.Nonempty then T.min' h else 0) = _
    exact dif_pos hT
  rw [he]
  constructor
  · obtain ⟨V,hV,hcost⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
    obtain ⟨hVJ, hSV⟩ := Finset.mem_filter.mp hV
    exact ⟨V, Finset.mem_powerset.mp hVJ, hSV, hcost.symm⟩
  · intro V hV hsV
    have hVm : V ∈ coverOptions J scope s := by
      simp [coverOptions, hV, hsV]
    exact Finset.min'_le T _ (Finset.mem_image_of_mem _ hVm)

theorem cheapestCover_nonneg {ι : Type*} {n : ℕ} (J : Finset ι) (scope : ι → Finset (Fin n))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin n)) (hs : s ⊆ J.biUnion scope) :
    0 ≤ cheapestCover J scope a s := by
  obtain ⟨V, -, -, hV⟩ := (cheapestCover_spec J scope a s hs).1
  rw [hV]
  exact Finset.sum_nonneg fun i _ => ha i

theorem cheapestCover_le_iff_coveredAt {ι : Type*} {n : ℕ} (J : Finset ι)
    (scope : ι → Finset (Fin n)) (B s : Finset (Fin n)) (a : ι → ℝ) (t : ℝ)
    (hs : s ∩ B ⊆ J.biUnion scope) :
    cheapestCover J scope a (s ∩ B) ≤ t ↔ coveredAt J scope B s a t := by
  constructor
  · intro h
    obtain ⟨V,hV,hsv,hcost⟩ := (cheapestCover_spec J scope a _ hs).1
    exact ⟨V,hV,hcost ▸ h,hsv⟩
  · rintro ⟨V,hV,hcost,hsv⟩
    exact ((cheapestCover_spec J scope a _ hs).2 V hV hsv).trans hcost


theorem cover_union_card_le {ι : Type*} {n : ℕ} (V : Finset ι)
    (scope : ι → Finset (Fin n)) (a : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hwidth : ∀ j ∈ V, c * (scope j).card ≤ a j) :
    (V.biUnion scope).card ≤ (∑ j ∈ V, a j)/c := by
  have h := Finset.card_biUnion_le (s := V) (t := scope)
  apply (le_div_iff₀ hc).2
  calc
    _ ≤ ((∑ j ∈ V, (scope j).card : ℕ) : ℝ)*c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc.le
    _ = ∑ j ∈ V, c * ((scope j).card : ℝ) := by push_cast; rw [Finset.sum_mul]; congr 1; funext j; ring
    _ ≤ _ := Finset.sum_le_sum hwidth

/-- The comparison partition function can be bounded directly by summing over
all covers, so no disjoint choice of optimal covers or shell counts is needed. -/
theorem cover_partition_le {ι : Type*} {n : ℕ} (J : Finset ι)
    (scope : ι → Finset (Fin n)) (B : Finset (Fin n)) (a : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hB : B ⊆ J.biUnion scope)
    (hwidth : ∀ j ∈ J, c * (scope j).card ≤ a j) :
    (∑ s ∈ B.powerset, Real.exp (-(1+Real.log 2/c)*cheapestCover J scope a s)) ≤
      Real.exp (∑ j ∈ J, Real.exp (-a j)) := by
  let γ := 1+Real.log 2/c
  let W := fun V : Finset ι => Real.exp (-γ*(∑ j ∈ V, a j))
  change (∑ s ∈ B.powerset, Real.exp (-γ*cheapestCover J scope a s)) ≤ _
  calc
    _ ≤ ∑ s ∈ B.powerset, ∑ V ∈ J.powerset, if s ⊆ V.biUnion scope then W V else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨V,hV,hsV,he⟩ := (cheapestCover_spec J scope a s ((Finset.mem_powerset.mp hs).trans hB)).1
      rw [he]
      have h := Finset.single_le_sum (f := fun V => if s ⊆ V.biUnion scope then W V else 0)
        (fun i _ => by split <;> positivity) (Finset.mem_powerset.mpr hV)
      simpa [hsV, W] using h
    _ = ∑ V ∈ J.powerset, ∑ s ∈ B.powerset, if s ⊆ V.biUnion scope then W V else 0 := Finset.sum_comm
    _ ≤ ∑ V ∈ J.powerset, Real.exp (-(∑ j ∈ V, a j)) := by
      apply Finset.sum_le_sum
      intro V hV
      have hsub : (B.powerset.filter fun s => s ⊆ V.biUnion scope) ⊆ (V.biUnion scope).powerset :=
        fun s hs => Finset.mem_powerset.mpr (Finset.mem_filter.mp hs).2
      have hcnt : ((B.powerset.filter fun s => s ⊆ V.biUnion scope).card : ℝ) ≤
          ((2:ℝ)^((V.biUnion scope).card)) := by
        have h := Finset.card_le_card hsub
        rw [Finset.card_powerset] at h
        exact_mod_cast h
      have hw := cover_union_card_le V scope a c hc
        (fun j hj => hwidth j (Finset.mem_powerset.mp hV hj))
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2:ℝ)^((V.biUnion scope).card) * W V :=
          mul_le_mul_of_nonneg_right hcnt (Real.exp_nonneg _)
        _ = Real.exp (((V.biUnion scope).card:ℝ)*Real.log 2 - γ*(∑ j ∈ V, a j)) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
          simp [W, div_eq_mul_inv, neg_mul, Real.exp_neg]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
          dsimp [γ]
          linarith [show ((∑ j ∈ V, a j)/c)*Real.log 2 =
            Real.log 2/c*(∑ j ∈ V, a j) by ring]
    _ = ∏ j ∈ J, (1+ Real.exp (-a j)) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro V _
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := Real.prod_one_add_le_exp_sum J (fun _ => Real.exp_nonneg _)

theorem entropy_le_cover_reference {Ω : Type*} (S : Finset Ω) (z : Ω) (hz : z ∈ S)
    (p cost : Ω → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x) (hP : ∑ x ∈ S, p x = 1)
    (hcost : ∀ x ∈ S, 0 ≤ cost x) (L : ℝ) (hL : 0 < L)
    (hZ : (∑ x ∈ S, Real.exp (-cost x)) ≤ Real.exp L) :
    (∑ x ∈ S, entropyTerm (p x)) ≤
      (L + (∑ x ∈ S, p x*cost x) +
        (∑ x ∈ S.erase z, p x)*Real.log (1+1/L))/Real.log 2 := by
  let a := Real.exp (-L)
  have ha : 0 < a := Real.exp_pos _
  have ha' : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let q : Ω → ℝ := fun x => if x = z then a else (1-a)*a*Real.exp (-cost x)
  have hq (x : Ω) : 0 < q x := by
    unfold q
    split <;> positivity
  have hqr : (∑ x ∈ S, q x) ≤ ∑ x ∈ S, p x := by
    rw [hP, ← Finset.sum_erase_add S q hz]
    rw [show q z = a by simp [q]]
    have hE : (∑ x ∈ S.erase z, q x) = (1-a)*a*∑ x ∈ S.erase z, Real.exp (-cost x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx))
    rw [hE]
    have hs : (∑ x ∈ S.erase z, Real.exp (-cost x)) ≤ Real.exp L :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Real.exp_nonneg _)).trans hZ
    calc
      _ ≤ (1-a)*a*Real.exp L + a :=
        add_le_add_left (mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr ha'.le) ha.le)) _
      _ = 1 := by
        have h := Real.exp_neg L
        dsimp [a]
        rw [mul_assoc, ← Real.exp_add]
        simp
  have he := entropyTerm_le_cross_entropy S p q hp
    (fun x _ => (hq x).le) (fun x _ _ => hq x) hqr
  refine he.trans ?_
  let c := Real.log (1+1/L)
  have hpw (x : Ω) (hx : x ∈ S) :
      -(p x * Real.log (q x)) ≤ p x * (L + cost x + if x = z then 0 else c) := by
    by_cases h : x = z
    · simp only [q, h, if_true, add_zero, a, Real.log_exp]
      nlinarith [mul_nonneg (hp z hz) (hcost z hz)]
    · simp only [q, h, if_false]
      rw [Real.log_mul (mul_pos (sub_pos.mpr ha') ha).ne' (Real.exp_pos _).ne',
        Real.log_mul (sub_pos.mpr ha').ne' ha.ne']
      have hn := neg_log_one_sub_exp_neg_le L hL
      change -Real.log (1-a) ≤ c at hn
      dsimp [a]
      rw [Real.log_exp, Real.log_exp]
      have hw := mul_le_mul_of_nonneg_left hn (hp x hx)
      dsimp [a] at hw
      linarith
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ∑ x ∈ S, p x * (L + cost x + if x = z then 0 else c) := Finset.sum_le_sum hpw
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP, one_mul, mul_ite, mul_zero]
      have hf : (∑ x ∈ S, if x=z then (0:ℝ) else p x*c) = (∑ x ∈ S.erase z, p x)*c := by
        rw [← Finset.sum_erase_add S (fun x => if x=z then (0:ℝ) else p x*c) hz, Finset.sum_mul]
        simp only [if_true, add_zero]
        exact Finset.sum_congr rfl (fun x hx => if_neg (Finset.ne_of_mem_erase hx))
      rw [hf]


def coverMarginal {Ω Ξ : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → Ξ) (y : Ξ) : ℝ :=
  ∑ x, if f x = y then w x else 0

theorem sum_coverMarginal_mul {Ω Ξ : Type*} [Fintype Ω] (S : Finset Ξ)
    (w : Ω → ℝ) (f : Ω → Ξ) (g : Ξ → ℝ) (hf : ∀ x, f x ∈ S) :
    (∑ y ∈ S, coverMarginal w f y * g y) = ∑ x, w x * g (f x) := by
  simp only [coverMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · exact fun h => (h (hf x)).elim

theorem band_reference_linear {Ω : Type*} [Fintype Ω] (S : Finset Ω) (z : Ω) (hz : z ∈ S)
    (p a : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : ∑ x ∈ S, p x = 1)
    (ha : ∀ x, 0 ≤ a x) (haz : ∀ x ∈ S, x ≠ z → 0 < a x)
    (L b γ : ℝ) (hb : 1 ≤ b) (hγ : 0 ≤ γ)
    (hL : Real.exp (-2*b) ≤ L)
    (hZ : (∑ x ∈ S, Real.exp (-(γ*a x))) ≤ Real.exp L)
    (hJ : (∑ x ∈ S, p x * (⌈a x/b⌉₊ : ℝ)) ≤ ((14/3 : ℝ)*L) / Real.log (3/2)) :
    (∑ x ∈ S, entropyTerm (p x)) ≤
      ((1 + (γ+2+Real.log 2)*((14/3 : ℝ)/Real.log (3/2)))/Real.log 2) * (b*L) := by
  have hL' : 0 < L := (Real.exp_pos _).trans_le hL
  have hb' : 0 < b := by linarith
  have hlog : Real.log (1+1/L) ≤ 2*b+Real.log 2 := by
    have hInv : 1/L ≤ Real.exp (2*b) := by
      calc
        _ ≤ 1/Real.exp (-2*b) := one_div_le_one_div_of_le (Real.exp_pos _) hL
        _ = _ := by rw [one_div, ← Real.exp_neg]; congr 1; ring
    have he : 1 ≤ Real.exp (2*b) := Real.one_le_exp (by linarith)
    have hh := Real.log_le_log (show 0 < 1+1/L by positivity)
      (show 1+1/L ≤ Real.exp (2*b)*2 by linarith)
    rwa [Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2:ℝ)≠0), Real.log_exp] at hh
  let K := (14/3 : ℝ)/Real.log (3/2)
  have hJ' : (∑ x ∈ S, p x * (⌈a x/b⌉₊ : ℝ)) ≤ K*L := hJ.trans_eq (by unfold K; ring)
  have hc : (∑ x ∈ S, p x*(γ*a x)) ≤ (γ*b)*(K*L) := by
    calc
      _ ≤ ∑ x ∈ S, γ*b*(p x*↑⌈a x/b⌉₊) := by
        apply Finset.sum_le_sum
        intro x hx
        have h := (div_le_iff₀ hb').mp (Nat.le_ceil (a x/b))
        have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (hp x) hγ)
        nlinarith
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hJ' (by positivity)
  have hv : (∑ x ∈ S.erase z, p x) ≤ K*L := by
    refine le_trans ?_ hJ'
    calc
      _ ≤ ∑ x ∈ S.erase z, p x * (⌈a x/b⌉₊ : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have h : (1 : ℝ) ≤ (⌈a x/b⌉₊ : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
            (div_pos (haz x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)) hb')).ne'
        simpa using mul_le_mul_of_nonneg_left h (hp x)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun x _ _ => by positivity [hp x])
  have hm : (∑ x ∈ S.erase z, p x)*Real.log (1+1/L) ≤ (K*L)*(b*(2+Real.log 2)) := by
    have hb₂ : 2*b+Real.log 2 ≤ b*(2+Real.log 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
    exact mul_le_mul hv (hlog.trans hb₂)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (by positivity [Real.log_pos (by norm_num : (1:ℝ)<3/2)])
  have he := entropy_le_cover_reference S z hz p (fun x => γ*a x) (fun x _ => hp x) hP
    (fun x _ => mul_nonneg hγ (ha x)) L hL' hZ
  refine he.trans ?_
  change _ ≤ ((1+(γ+2+Real.log 2)*K)/Real.log 2)*(b*L)
  rw [show ((1+(γ+2+Real.log 2)*K)/Real.log 2)*(b*L) =
    (b*L+(γ*b)*(K*L)+(K*L)*(b*(2+Real.log 2)))/Real.log 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hb hL'.le])
    (Real.log_nonneg (by norm_num))


def coverEntropyFactor (c : ℝ) : ℝ :=
  (1 + ((1 + Real.log 2/c)+2+Real.log 2)*((14/3 : ℝ)/Real.log (3/2)))/Real.log 2

theorem coverEntropyFactor_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ coverEntropyFactor c := by
  unfold coverEntropyFactor
  positivity [Real.log_pos (by norm_num : (1:ℝ)<2), Real.log_pos (by norm_num : (1:ℝ)<3/2)]

theorem covered_band_entropy {ι Ω : Type*} [Fintype Ω] {n : ℕ} (J : Finset ι)
    (scope : ι → Finset (Fin n)) (B : Finset (Fin n)) (a : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hB : B ⊆ J.biUnion scope)
    (hwidth : ∀ j ∈ J, c * (scope j).card ≤ a j) (ha : ∀ j, 1 ≤ a j)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1)
    (f : Ω → Finset (Fin n)) (hf : ∀ x, f x ⊆ B)
    (b L : ℝ) (hb : 1 ≤ b) (hL : Real.exp (-2*b) ≤ L)
    (hZ : ∑ j ∈ J, Real.exp (-a j) ≤ L)
    (ht : ∀ k : ℕ, shellTail w (fun x => ⌈cheapestCover J scope a (f x)/b⌉₊) k ≤
      (4/3 : ℝ)*Real.exp (2*L)*(Real.exp L-1)*Real.exp (-(k : ℝ))) :
    (∑ s ∈ B.powerset, entropyTerm (coverMarginal w f s)) ≤
      coverEntropyFactor c * (b*L) := by
  classical
  let C := cheapestCover J scope a
  let γ := 1+Real.log 2/c
  have hhf (x : Ω) : f x ∈ B.powerset := Finset.mem_powerset.mpr (hf x)
  have hp (s : Finset (Fin n)) : 0 ≤ coverMarginal w f s := by
    unfold coverMarginal
    exact Finset.sum_nonneg fun x _ => by split; exact hw x; exact le_rfl
  have hP : (∑ s ∈ B.powerset, coverMarginal w f s) = 1 := by
    simpa using (sum_coverMarginal_mul B.powerset w f (fun _ => 1) hhf).trans (by simpa)
  have hz : ∅ ∈ B.powerset := by simp
  have hL₀ : 0 < L := (Real.exp_pos _).trans_le hL
  have hcost (s : Finset (Fin n)) (hs : s ⊆ J.biUnion scope) : 0 ≤ C s :=
    cheapestCover_nonneg J scope a (fun j => zero_le_one.trans (ha j)) s hs
  have hcn (s : Finset (Fin n)) : 0 ≤ C s := by
    by_cases h : s ⊆ J.biUnion scope
    · exact hcost _ h
    · have hn : ¬ ((coverOptions J scope s).image fun V => ∑ j ∈ V,a j).Nonempty := by
        rintro ⟨z,hz⟩
        obtain ⟨V,hV,_⟩ := Finset.mem_image.mp hz
        obtain ⟨hV',hs'⟩ := Finset.mem_filter.mp hV
        exact h (hs'.trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.mp hV')))
      simp only [C, cheapestCover, dif_neg hn, le_refl]
  have hce (s : Finset (Fin n)) (hs : s ∈ B.powerset) (hne : s ≠ ∅) : 0 < C s := by
    obtain ⟨V,hV,hsv,he⟩ := (cheapestCover_spec J scope a s ((Finset.mem_powerset.mp hs).trans hB)).1
    have hVne : V.Nonempty := by
      by_contra hn
      have hV0 := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [hV0] at hsv
      exact hne hsv
    change 0 < cheapestCover J scope a s
    rw [he]
    obtain ⟨j,hj⟩ := hVne
    exact (zero_lt_one.trans_le (ha j)).trans_le
      (Finset.single_le_sum (fun j _ => zero_le_one.trans (ha j)) hj)
  have hZ' : (∑ s ∈ B.powerset, Real.exp (-(γ*C s))) ≤ Real.exp L := by
    have hz := (cover_partition_le J scope B a c hc hB hwidth).trans (Real.exp_le_exp.mpr hZ)
    simpa only [neg_mul] using hz
  have hJ := expected_shell_le_local_budget w hw hW (fun x => ⌈C (f x)/b⌉₊) L hL₀.le ht
  rw [← sum_coverMarginal_mul B.powerset w f (fun s => (⌈C s/b⌉₊ : ℝ)) hhf] at hJ
  exact band_reference_linear B.powerset ∅ hz (coverMarginal w f) C hp hP hcn hce L b γ hb
    (by dsimp [γ]; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]) hL hZ' hJ

#print axioms covered_band_entropy

theorem dyadic_band_subset_near {n m : ℕ} (d : Fin m → Clause n) (a : Fin m → ℝ) (k : ℕ) :
    bandVariables d a k ⊆ (nearBand d a k).biUnion (fun i => clauseScope (d i)) := by
  intro v hv
  obtain ⟨hk, j, hj⟩ := (Finset.mem_filter.mp hv).2
  have hj' : v ∈ clauseScope (d j) := (Finset.mem_filter.mp hj).2
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨v,hj',hk⟩⟩, hj'⟩

set_option maxHeartbeats 400000 in
theorem dnf_band_entropy {n m r : ℕ} (hr : 0 < r) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2)
    (p : Fin n → ℝ) (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η)
    (d : Fin m → Clause n) (hread : ReadAtMost d r) (ε : ℝ) (k : ℕ)
    (ha : ∀ i, 1 ≤ clauseCost p (d i)) :
    let a := fun j => clauseCost p (d j)
    let S := fun j => clauseScope (d j)
    let Γ := overlapNeighbors S
    let q := cappedAvoidWeight Γ a ε
    let E := fun j => Clause.Matches (d j)
    let β := eventMass (fun i => bitMass (p i)) (avoidProp E Finset.univ)
    let f := avoidIndicator E Finset.univ
    let w := fun s => (fourier p f s ^ 2) / β
    let B := bandVariables d a k
    let L := bandMajorant d a ε r k
    (∀ i, 0 ≤ q i ∧ q i ≤ 1/2) →
    (∀ i, eventMass (fun l => bitMass (p l)) (E i) ≤ q i * ∏ j ∈ Γ i, (1-q j)) →
    B.Nonempty →
    (∑ s ∈ B.powerset, entropyTerm (coverMarginal w (fun s => s ∩ B) s)) ≤
      coverEntropyFactor (-Real.log (1-η)) * (dyadicScale k*L) := by
  classical
  intro a S Γ q E β f w B L hq hfe hne
  let J := nearBand d a k
  let b := dyadicScale k
  have hb : 1 ≤ b := by unfold b dyadicScale; exact one_le_pow₀ (by norm_num)
  have hp' (i : Fin n) : 0 < p i ∧ p i < 1 := by constructor <;> linarith [(hp i).1, (hp i).2]
  have hβ : 0 < β := (scoped_event_conditional_bound (fun i => bitMass (p i))
    (biased_bit_nonneg (fun i => ⟨(hp' i).1.le,(hp' i).2.le⟩)) (fun i => bitMass_sum (p i))
    E S (fun j => clause_hasScope (d j)) q (fun i => ⟨(hq i).1, (hq i).2.trans_lt (by norm_num)⟩)
    hfe (fun _ => True) ∅ (by intro x y _; simp) Finset.univ).1
  have hw : ∀ s, 0 ≤ w s := fun s => div_nonneg (sq_nonneg _) hβ.le
  have hW : ∑ s, w s = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, indicator_spectral_mass p hp' f, fourier_empty]
    · exact div_self hβ.ne'
    · intro x
      dsimp [f, avoidIndicator]
      split <;> simp
  have hB := dyadic_band_subset_near d a k
  have hlocal (j : Fin m) : Real.exp (-a j) ≤ localMajorant r (a j) b (q j) (avoidInflation Γ q j) := by
    have hD : 1 ≤ avoidInflation Γ q j := by
      apply Finset.one_le_prod
      intro i _
      rw [← one_div, le_div_iff₀ (by linarith [(hq i).2])]
      linarith [(hq i).1]
    have hfac : 1 ≤ (4 : ℝ)^r * (avoidInflation Γ q j)^r * Real.exp ((r : ℝ)*a j/b) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hD))
        (Real.one_le_exp (by positivity [show 0 ≤ a j from zero_le_one.trans (ha j)]))
    unfold localMajorant
    exact (by simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hfac (Real.exp_pos (-a j)).le :
      Real.exp (-a j) ≤ _).trans (le_add_of_nonneg_left (hq j).1)
  have hZ : (∑ j ∈ J, Real.exp (-a j)) ≤ L := Finset.sum_le_sum fun j _ => hlocal j
  have hL : Real.exp (-2*b) ≤ L := by
    obtain ⟨v,hv⟩ := hne
    obtain ⟨hk,j,hj⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨_,i,hi,he⟩ := cheapestCost_spec d a v j (Finset.mem_filter.mp hj).2
    have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨v,hi,hk⟩⟩
    have hmin : 1 ≤ cheapestCost d a v := by rw [he]; exact ha i
    have hbnd := (dyadicIndex_bounds hmin).2
    rw [hk,he] at hbnd
    exact (Real.exp_le_exp.mpr (by linarith)).trans
      ((Finset.single_le_sum (f := fun j => Real.exp (-a j)) (fun _ _ => (Real.exp_pos _).le) hiJ).trans hZ)
  apply covered_band_entropy J S B a _ (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    hB (fun j _ => by simpa [mul_comm] using clause_cost_lower p (d j) η hη hp)
    ha w hw hW (fun s => s ∩ B) (fun _ => Finset.inter_subset_right) b L hb hL hZ
  intro i
  have hbe : 0 < b := zero_lt_one.trans_le hb
  have hequiv (s : Finset (Fin n)) :
      i < ⌈cheapestCover J S a (s ∩ B)/b⌉₊ ↔ ¬coveredAt J S B s a ((i : ℝ)*b) := by
    rw [← cheapestCover_le_iff_coveredAt J S B s a _ (Finset.inter_subset_right.trans hB)]
    rw [← not_le, Nat.ceil_le, div_le_iff₀ hbe]
  simp_rw [shellTail, hequiv]
  rw [← Finset.sum_filter]
  have ht := uncovered_band_tail_majorant hr η hη p hp d hread ε k ((i : ℝ)*b) (by positivity)
    (fun j => zero_le_one.trans (ha j)) hq hfe
  have hh : -((i : ℝ)*b)/b = -(i : ℝ) := by field_simp
  change _ ≤ Real.exp (2*L)*(4/3 : ℝ)*(Real.exp L-1) * Real.exp (-((i : ℝ)*b)/b) at ht
  rw [hh] at ht
  convert ht using 1; ring

#print axioms dnf_band_entropy

theorem entropy_le_component_marginals {Ω Ξ K : Type*} [Fintype Ω] [Fintype Ξ] [Fintype K]
    (w : Ω → ℝ) (f : K → Ω → Ξ) (hw : ∀ x, 0 ≤ w x)
    (hW : ∑ x,w x = 1)
    (hinj : Set.InjOn (fun x k => f k x) {x | 0 < w x}) :
    ∑ x, entropyTerm (w x) ≤ ∑ k, ∑ s, entropyTerm (coverMarginal w (f k) s) := by
  classical
  let P := fun k => coverMarginal w (f k)
  let F := fun (x : Ω) (k : K) => f k x
  let G := fun y : K → Ξ => ∏ k, P k (y k)
  let q := fun x => if 0 < w x then G (F x) else 0
  have hP (k : K) (y : Ξ) : 0 ≤ P k y := by
    apply Finset.sum_nonneg
    intro x _
    split <;> simp [hw]
  have hP1 (k : K) : ∑ y, P k y = 1 := by
    simpa [P] using (sum_coverMarginal_mul Finset.univ w (f k) (fun _ => 1) (fun _ => Finset.mem_univ _)).trans
      (by simpa using hW)
  have hPx (k : K) (x : Ω) : w x ≤ P k (f k x) := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset Ω))
      (f := fun y => if f k y = f k x then w y else 0) (fun y _ => by split <;> simp [hw]) (Finset.mem_univ x)
    simpa [P,coverMarginal] using h
  have hg : ∀ y, 0 ≤ G y := fun y => Finset.prod_nonneg (fun k _ => hP k (y k))
  have hq : ∀ x, 0 ≤ q x := by intro x; dsimp [q]; split; exact hg _; exact le_rfl
  have hqpos (x : Ω) (hx : 0 < w x) : 0 < q x := by
    simp only [q, if_pos hx, G, F]
    exact Finset.prod_pos (fun k _ => hx.trans_le (hPx k x))
  have hqMass : ∑ x,q x ≤ 1 := by
    dsimp [q]
    rw [← Finset.sum_filter, ← Finset.sum_image (f := G)]
    · calc
        _ ≤ ∑ y, G y := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun y _ _ => hg y)
        _ = 1 := by
          dsimp [G]
          rw [← Fintype.prod_sum]
          simp [hP1]
    · intro x hx y hy h
      exact hinj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  refine (entropyTerm_le_cross_entropy Finset.univ w q (fun x _ => hw x)
    (fun x _ => hq x) (fun x _ => hqpos x) (hW ▸ hqMass)).trans ?_
  have hlog (x : Ω) : -(w x * Real.log (q x))/Real.log 2 =
      ∑ k, w x * (-Real.log (P k (f k x))/Real.log 2) := by
    rcases (hw x).eq_or_lt with hz | hx
    · simp [← hz]
    simp only [q, if_pos hx, G, F]
    rw [Real.log_prod (fun k _ => (hx.trans_le (hPx k x)).ne')]
    simp only [← Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_neg_distrib]
    ring
  simp_rw [hlog]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [← sum_coverMarginal_mul Finset.univ w (f k) (fun s => -Real.log (P k s)/Real.log 2)
    (fun _ => Finset.mem_univ _)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s _
  change P k s * (-Real.log (P k s)/Real.log 2) = _
  unfold entropyTerm
  ring

#print axioms entropy_le_component_marginals

def dnfAvoidanceMass {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n) : ℝ :=
  eventMass (fun i => bitMass (p i)) (avoidProp (fun j => Clause.Matches (d j)) Finset.univ)

def dnfAvoidanceIndicator {n m : ℕ} (d : Fin m → Clause n) : Assignment n → ℝ :=
  avoidIndicator (fun j => Clause.Matches (d j)) Finset.univ

def dnfAvoidanceLaw {n m : ℕ} (p : Fin n → ℝ) (d : Fin m → Clause n) (s : Finset (Fin n)) : ℝ :=
  fourier p (dnfAvoidanceIndicator d) s ^ 2 / dnfAvoidanceMass p d

set_option maxHeartbeats 500000 in
theorem wide_dnf_avoidance_entropy (r : ℕ) (hr : 0 < r) (η : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧
      ∀ (n m : ℕ) (p : Fin n → ℝ) (d : Fin m → Clause n),
        (∀ i, η ≤ p i ∧ p i ≤ 1-η) → ReadAtMost d r →
        (∀ j, A ≤ clauseCost p (d j)) →
        0 < dnfAvoidanceMass p d ∧
        (∑ s, entropyTerm (dnfAvoidanceLaw p d s)) ≤
          C * ∑ j, clauseCost p (d j)*Real.exp (-clauseCost p (d j)) := by
  obtain ⟨A, ε, C, hA, hε, hC, hAll⟩ := exists_wide_clause_budget r η hη hη'
  let c := -Real.log (1-η)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hK := coverEntropyFactor_nonneg hc
  refine ⟨A, coverEntropyFactor c*C, hA, mul_nonneg hK hC, ?_⟩
  intro n m p d hp hd hmin
  obtain ⟨hQ, hf, hBudget⟩ := hAll n m p d hp hd hmin
  let a := fun j => clauseCost p (d j)
  let S := fun j => clauseScope (d j)
  let Γ := overlapNeighbors S
  let q := cappedAvoidWeight Γ a ε
  let E := fun j => Clause.Matches (d j)
  let f := dnfAvoidanceIndicator d
  let β := dnfAvoidanceMass p d
  let w := dnfAvoidanceLaw p d
  have hq (j : Fin m) : 0 ≤ q j ∧ q j ≤ 1/2 := ⟨(hQ j).1.le, (hQ j).2⟩
  have hp' (i : Fin n) : 0 < p i ∧ p i < 1 := by constructor <;> linarith [(hp i).1, (hp i).2]
  have hβ : 0 < β := (scoped_event_conditional_bound (fun i => bitMass (p i))
    (biased_bit_nonneg (fun i => ⟨(hp' i).1.le,(hp' i).2.le⟩)) (fun i => bitMass_sum (p i))
    E S (fun j => clause_hasScope (d j)) q
    (fun i => ⟨(hq i).1, (hq i).2.trans_lt (by norm_num)⟩)
    hf (fun _ => True) ∅ (by intro x y _; simp) Finset.univ).1
  refine ⟨hβ, ?_⟩
  have hw : ∀ s, 0 ≤ w s := fun s => div_nonneg (sq_nonneg _) hβ.le
  have hW : ∑ s, w s = 1 := by
    change ∑ s, fourier p f s ^ 2 / β = 1
    rw [← Finset.sum_div, indicator_spectral_mass p hp' f, fourier_empty]
    · exact div_self hβ.ne'
    · intro x
      dsimp [f,dnfAvoidanceIndicator,avoidIndicator]
      split <;> simp
  let U := (Finset.univ : Finset (Fin m)).biUnion S
  let T := U.image (fun v => dyadicIndex (cheapestCost d a v))
  let B := bandVariables d a
  let φ := fun (k : ↥T) (s : Finset (Fin n)) => s ∩ B k
  have hused (s : Finset (Fin n)) (hs : 0 < w s) : s ⊆ U := by
    intro v hv
    by_contra huv
    have hz := fourier_zero_of_ignores_bit p f s v hv (by
      intro y
      apply avoidIndicator_supported E S (fun j => clause_hasScope (d j))
      intro i hi
      have hne : i ≠ v := by rintro rfl; exact huv hi
      rw [joinBit_away v i hne, joinBit_away v i hne])
    change 0 < fourier p f s ^ 2 / β at hs
    simp [hz] at hs
  have hband (v : Fin n) (hv : v ∈ U) : ∃ k : ↥T, v ∈ B k := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    exact ⟨⟨_,Finset.mem_image_of_mem _ hv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩⟩⟩
  have hinj : Set.InjOn (fun x k => φ k x) {s | 0 < w s} := by
    intro x hx y hy he
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨k,hk⟩ := hband v (hused x hx hv)
      have h : φ k x = φ k y := congrFun he k
      have h' : v ∈ φ k y := h ▸ Finset.mem_inter.mpr ⟨hv,hk⟩
      exact (Finset.mem_inter.mp h').1
    · intro v hv
      obtain ⟨k,hk⟩ := hband v (hused y hy hv)
      have h : φ k x = φ k y := congrFun he k
      have h' : v ∈ φ k x := h.symm ▸ Finset.mem_inter.mpr ⟨hv,hk⟩
      exact (Finset.mem_inter.mp h').1
  refine (entropy_le_component_marginals w φ hw hW hinj).trans ?_
  have hnonempty (k : ↥T) : (B k).Nonempty := by
    obtain ⟨v,hv,hk⟩ := Finset.mem_image.mp k.property
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩⟩⟩
  calc
    _ ≤ ∑ k : ↥T, coverEntropyFactor c * (dyadicScale k*bandMajorant d a ε r k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_subset (Finset.subset_univ ((B k).powerset))]
      · exact dnf_band_entropy hr η hη hη' p hp d hd ε k (fun j => hA.trans (hmin j))
          hq hf (hnonempty k)
      · intro s _ hs
        have hzero : coverMarginal w (φ k) s = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          have hne : φ k t ≠ s := by
            rintro rfl
            exact hs (Finset.mem_powerset.mpr Finset.inter_subset_right)
          simp [hne]
        rw [hzero, entropyTerm_zero]
    _ = coverEntropyFactor c * (∑ k ∈ T, dyadicScale k * bandMajorant d a ε r k) := by
      rw [← Finset.mul_sum]
      congr 1
      change (∑ i ∈ T.attach, dyadicScale (i : ℕ) * bandMajorant d a ε r (i : ℕ)) = _
      exact Finset.sum_attach T (fun k => dyadicScale k * bandMajorant d a ε r k)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBudget T) hK

#print axioms wide_dnf_avoidance_entropy
end
end BoundedReadFourier
