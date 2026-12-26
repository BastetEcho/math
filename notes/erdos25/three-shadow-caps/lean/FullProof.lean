import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped BigOperators

namespace TriangleCaps

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

omit [DecidableEq α] [DecidableEq β] in
/-- Counting a finite incidence relation by either coordinate. -/
theorem sum_card_transpose (R : α → β → Prop) [DecidableRel R] :
    (∑ i : α, (univ.filter (R i)).card) =
    ∑ j : β, (univ.filter (fun i => R i j)).card := by
  calc
    _ = ∑ i : α, ∑ j : β, (if R i j then 1 else 0 : ℕ) := by simp
    _ = ∑ j : β, ∑ i : α, (if R i j then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by simp

variable {a b c : ℕ}

abbrev Slices (a b c : ℕ) := Fin a → Finset (Fin b × Fin c)

def volume (T : Slices a b c) : ℕ := ∑ i, (T i).card
def width (T : Slices a b c) (i : Fin a) : ℕ := ((T i).image Prod.fst).card
def height (T : Slices a b c) (i : Fin a) : ℕ := ((T i).image Prod.snd).card
def shadowAB (T : Slices a b c) : ℕ := ∑ i, width T i
def shadowAC (T : Slices a b c) : ℕ := ∑ i, height T i
def shadowBC (T : Slices a b c) : Finset (Fin b × Fin c) := univ.biUnion T
def fiber (T : Slices a b c) (p : Fin b × Fin c) : Finset (Fin a) :=
  univ.filter (fun i => p ∈ T i)
def slide (T : Slices a b c) : Slices a b c := fun i =>
  univ.filter (fun p => i.val < (fiber T p).card)

theorem slide_nested (T : Slices a b c) : Antitone (slide T) := by
  intro i j hij p hp
  simp only [slide, mem_filter, mem_univ, true_and] at hp ⊢
  exact lt_of_le_of_lt hij hp

theorem card_fiber_le (T : Slices a b c) (p : Fin b × Fin c) :
    (fiber T p).card ≤ a := by
  simpa using (Finset.card_le_univ (fiber T p))

theorem fiber_slide (T : Slices a b c) (p : Fin b × Fin c) :
    (fiber (slide T) p).card = (fiber T p).card := by
  have heq : fiber (slide T) p = univ.filter (fun i : Fin a => i.val < (fiber T p).card) := by
    ext i
    change i ∈ (univ.filter (fun j : Fin a => p ∈ slide T j)) ↔
      i ∈ (univ.filter (fun j : Fin a => j.val < (fiber T p).card))
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    change p ∈ univ.filter (fun q => i.val < (fiber T q).card) ↔ _
    rw [mem_filter]
    simp
  rw [heq, Fin.card_filter_val_lt, Nat.min_eq_right (card_fiber_le T p)]

theorem volume_slide (T : Slices a b c) : volume (slide T) = volume T := by
  have hc (V : Slices a b c) : volume V = ∑ p : Fin b × Fin c, (fiber V p).card := by
    unfold volume fiber
    rw [← sum_card_transpose (fun i p => p ∈ V i)]
    simp
  rw [hc, hc]
  simp_rw [fiber_slide]

theorem shadowBC_slide (T : Slices a b c) : shadowBC (slide T) ⊆ shadowBC T := by
  intro p hp
  simp only [shadowBC, mem_biUnion, mem_univ, true_and] at hp ⊢
  obtain ⟨i,hi⟩ := hp
  have hpos : 0 < (fiber T p).card := by
    simp only [slide, mem_filter, mem_univ, true_and] at hi
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  exact ⟨j, (mem_filter.mp hj).2⟩

def shadowBfiber (T : Slices a b c) (j : Fin b) : Finset (Fin a) :=
  univ.filter fun i => j ∈ (T i).image Prod.fst
def shadowCfiber (T : Slices a b c) (k : Fin c) : Finset (Fin a) :=
  univ.filter fun i => k ∈ (T i).image Prod.snd

theorem shadowBfiber_slide (T : Slices a b c) (j : Fin b) :
    (shadowBfiber (slide T) j).card ≤ (shadowBfiber T j).card := by
  have hsub : shadowBfiber (slide T) j ⊆
      univ.filter (fun i : Fin a => i.val < (shadowBfiber T j).card) := by
    intro i hi
    simp only [shadowBfiber, mem_filter, mem_univ, true_and, mem_image] at hi
    obtain ⟨p,hp,hpj⟩ := hi
    subst j
    have hlt : i.val < (fiber T p).card := by simpa [slide] using hp
    have hcard : (fiber T p).card ≤ (shadowBfiber T p.1).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [fiber, shadowBfiber, mem_filter, mem_univ, true_and] at hv ⊢
      exact mem_image.mpr ⟨p,hv,rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact lt_of_lt_of_le hlt hcard
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt]; exact min_le_right _ _)

theorem shadowCfiber_slide (T : Slices a b c) (k : Fin c) :
    (shadowCfiber (slide T) k).card ≤ (shadowCfiber T k).card := by
  have hsub : shadowCfiber (slide T) k ⊆
      univ.filter (fun i : Fin a => i.val < (shadowCfiber T k).card) := by
    intro i hi
    simp only [shadowCfiber, mem_filter, mem_univ, true_and, mem_image] at hi
    obtain ⟨p,hp,hpk⟩ := hi
    subst k
    have hlt : i.val < (fiber T p).card := by simpa [slide] using hp
    have hcard : (fiber T p).card ≤ (shadowCfiber T p.2).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [fiber, shadowCfiber, mem_filter, mem_univ, true_and] at hv ⊢
      exact mem_image.mpr ⟨p,hv,rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact lt_of_lt_of_le hlt hcard
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt]; exact min_le_right _ _)

theorem shadowAB_slide (T : Slices a b c) : shadowAB (slide T) ≤ shadowAB T := by
  have hc (V : Slices a b c) : shadowAB V = ∑ j, (shadowBfiber V j).card := by
    unfold shadowAB width shadowBfiber
    rw [← sum_card_transpose (fun i j => j ∈ (V i).image Prod.fst)]
    apply Finset.sum_congr rfl
    intro i hi
    have heq : (V i).image Prod.fst = univ.filter (fun j => j ∈ (V i).image Prod.fst) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
    exact congrArg Finset.card heq
  rw [hc, hc]
  exact Finset.sum_le_sum fun j _ => shadowBfiber_slide T j

theorem shadowAC_slide (T : Slices a b c) : shadowAC (slide T) ≤ shadowAC T := by
  have hc (V : Slices a b c) : shadowAC V = ∑ k, (shadowCfiber V k).card := by
    unfold shadowAC height shadowCfiber
    rw [← sum_card_transpose (fun i k => k ∈ (V i).image Prod.snd)]
    apply Finset.sum_congr rfl
    intro i hi
    have heq : (V i).image Prod.snd = univ.filter (fun k => k ∈ (V i).image Prod.snd) := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
    exact congrArg Finset.card heq
  rw [hc, hc]
  exact Finset.sum_le_sum fun k _ => shadowCfiber_slide T k

def capValue (r s : Fin a → ℕ) (z : ℕ) : ℕ :=
  ∑ i, min z (r i * s i)

def admissible (r s : Fin a → ℕ) (x y : ℕ) : Prop :=
  Antitone r ∧ Antitone s ∧ (∀ i, r i ≤ b) ∧ (∀ i, s i ≤ c) ∧
  (∑ i, r i) ≤ x ∧ (∑ i, s i) ≤ y

theorem cap_upper (T : Slices a b c) (x y z : ℕ)
    (hx : shadowAB T ≤ x) (hy : shadowAC T ≤ y) (hz : (shadowBC T).card ≤ z) :
    ∃ r s : Fin a → ℕ, admissible (b := b) (c := c) r s x y ∧
      volume T ≤ capValue r s z := by
  let U := slide T
  refine ⟨width U, height U, ?_, ?_⟩
  · refine ⟨?_,?_,?_,?_, (shadowAB_slide T).trans hx, (shadowAC_slide T).trans hy⟩
    · intro i j hij
      apply Finset.card_le_card
      exact Finset.image_mono Prod.fst (slide_nested T hij)
    · intro i j hij
      apply Finset.card_le_card
      exact Finset.image_mono Prod.snd (slide_nested T hij)
    · intro i
      simpa [width] using (Finset.card_le_univ ((U i).image Prod.fst))
    · intro i
      simpa [height] using (Finset.card_le_univ ((U i).image Prod.snd))
  · rw [← volume_slide T]
    unfold volume capValue
    apply Finset.sum_le_sum
    intro i hi
    apply le_min
    · have hsub : U i ⊆ shadowBC U := by
        intro p hp
        exact mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_le_card (shadowBC_slide T)).trans hz)
    · have hsub : U i ⊆ ((U i).image Prod.fst) ×ˢ ((U i).image Prod.snd) := by
        intro p hp
        exact mem_product.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_image.mpr ⟨p,hp,rfl⟩⟩
      simpa [width,height] using Finset.card_le_card hsub

omit [Fintype α] in
theorem extend_card {S L : Finset α} {z : ℕ} (h : S ⊆ L)
    (hs : S.card ≤ z) (hl : z ≤ L.card) :
    ∃ D : Finset α, S ⊆ D ∧ D ⊆ L ∧ D.card = z := by
  have hcard : z - S.card ≤ (L \ S).card := by
    rw [Finset.card_sdiff_of_subset h]
    omega
  obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S ∪ E, Finset.subset_union_left, Finset.union_subset h (hE.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint]
  · omega
  · refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    exact (mem_sdiff.mp (hE hv)).2 hu

/-- A common z-cell set realizes all the intersection capacities of a nested chain. -/
theorem chain_selection (R : Fin a → Finset α) (hR : Antitone R) (z : ℕ)
    (hz : z ≤ Fintype.card α) :
    ∃ D : Finset α, D.card = z ∧ ∀ i, (D ∩ R i).card = min z (R i).card := by
  let small : Finset (Fin a) := univ.filter fun i => (R i).card ≤ z
  let large : Finset (Fin a) := univ.filter fun i => z ≤ (R i).card
  let S := if h : small.Nonempty then R (small.min' h) else ∅
  let L := if h : large.Nonempty then R (large.max' h) else univ
  have hS : S.card ≤ z := by
    dsimp [S]
    split
    · rename_i h
      exact (mem_filter.mp (Finset.min'_mem small h)).2
    · simp
  have hL : z ≤ L.card := by
    dsimp [L]
    split
    · rename_i h
      exact (mem_filter.mp (Finset.max'_mem large h)).2
    · simpa using hz
  have hsmall (i : Fin a) (hi : (R i).card ≤ z) : R i ⊆ S := by
    have hm : i ∈ small := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hn : small.Nonempty := ⟨i,hm⟩
    dsimp [S]
    rw [dif_pos hn]
    exact hR (Finset.min'_le small i hm)
  have hlarge (i : Fin a) (hi : z ≤ (R i).card) : L ⊆ R i := by
    have hm : i ∈ large := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hn : large.Nonempty := ⟨i,hm⟩
    dsimp [L]
    rw [dif_pos hn]
    exact hR (Finset.le_max' large i hm)
  have hSL : S ⊆ L := by
    by_cases hs : small.Nonempty
    · by_cases hl : large.Nonempty
      · have hh : R (small.min' hs) ⊆ R (large.max' hl) := by
          rcases le_total (large.max' hl) (small.min' hs) with h|h
          · exact hR h
          · have hsub := hR h
            have hcard : (R (small.min' hs)).card ≤ (R (large.max' hl)).card :=
              le_trans (mem_filter.mp (Finset.min'_mem small hs)).2
                (mem_filter.mp (Finset.max'_mem large hl)).2
            exact (Finset.eq_of_subset_of_card_le hsub hcard).ge
        simpa [S,L,hs,hl] using hh
      · simp [L,hl]
    · simp [S,hs]
  obtain ⟨D,hSD,hDL,hD⟩ := extend_card hSL hS hL
  refine ⟨D,hD,?_⟩
  intro i
  rcases le_total (R i).card z with hi|hi
  · rw [Finset.inter_eq_right.mpr ((hsmall i hi).trans hSD), min_eq_right hi]
  · rw [Finset.inter_eq_left.mpr (hDL.trans (hlarge i hi)), min_eq_left hi,hD]

def rectangle (r s : Fin a → ℕ) (i : Fin a) : Finset (Fin b × Fin c) :=
  (univ.filter fun j : Fin b => j.val < r i) ×ˢ
  (univ.filter fun k : Fin c => k.val < s i)

theorem cap_attain (r s : Fin a → ℕ) (x y z : ℕ)
    (h : admissible (b := b) (c := c) r s x y) (hz : z ≤ b*c) :
    ∃ T : Slices a b c, shadowAB T ≤ x ∧ shadowAC T ≤ y ∧
      (shadowBC T).card ≤ z ∧ volume T = capValue r s z := by
  obtain ⟨hr,hs,hrb,hsc,hx,hy⟩ := h
  let R := rectangle (b := b) (c := c) r s
  have hR : Antitone R := by
    intro i j hij p hp
    simp only [R,rectangle,mem_product,mem_filter,mem_univ,true_and] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (hr hij),lt_of_lt_of_le hp.2 (hs hij)⟩
  have hrc (i : Fin a) : (R i).card = r i * s i := by
    simp [R, rectangle, Fin.card_filter_val_lt, min_eq_right (hrb i), min_eq_right (hsc i)]
  have hz' : z ≤ Fintype.card (Fin b × Fin c) := by simpa using hz
  obtain ⟨D,hD,hcap⟩ := chain_selection R hR z hz'
  let T : Slices a b c := fun i => D ∩ R i
  have hwidth (i : Fin a) : width T i ≤ r i := by
    have hsub : (T i).image Prod.fst ⊆ univ.filter (fun j : Fin b => j.val < r i) := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      have hp' := (mem_inter.mp hp).2
      exact (mem_product.mp hp').1
    exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt,min_eq_right (hrb i)])
  have hheight (i : Fin a) : height T i ≤ s i := by
    have hsub : (T i).image Prod.snd ⊆ univ.filter (fun k : Fin c => k.val < s i) := by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      have hp' := (mem_inter.mp hp).2
      exact (mem_product.mp hp').2
    exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt,min_eq_right (hsc i)])
  refine ⟨T, (Finset.sum_le_sum fun i _ => hwidth i).trans hx,
    (Finset.sum_le_sum fun i _ => hheight i).trans hy, ?_,?_⟩
  · rw [← hD]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hi).1
  · unfold volume capValue
    apply Finset.sum_congr rfl
    intro i hi
    rw [show T i = D ∩ R i from rfl, hcap, hrc]

/-- Both directions of the exact cap optimization, without enumerating grid subsets. -/
theorem exact_cap (x y z n : ℕ) (hz : z ≤ b*c) :
    (∃ T : Slices a b c, shadowAB T ≤ x ∧ shadowAC T ≤ y ∧
      (shadowBC T).card ≤ z ∧ n ≤ volume T) ↔
    (∃ r s : Fin a → ℕ, admissible (b := b) (c := c) r s x y ∧
      n ≤ capValue r s z) := by
  constructor
  · rintro ⟨T,hx,hy,hz,hn⟩
    obtain ⟨r,s,ha,hv⟩ := cap_upper T x y z hx hy hz
    exact ⟨r,s,ha,hn.trans hv⟩
  · rintro ⟨r,s,ha,hn⟩
    obtain ⟨T,hx,hy,hz',hv⟩ := cap_attain r s x y z ha hz
    exact ⟨T,hx,hy,hz',hv ▸ hn⟩

def table : Fin 31 → ℕ := ![0, 10, 15, 20, 24, 29, 31, 36, 38, 42, 45, 49, 50,
  55, 57, 60, 60, 65, 66, 70, 70, 75, 76, 78, 78, 83, 85, 87, 88, 90, 90]

def fixedCap (r0 r1 : Fin 4) (s0 s1 : Fin 6) (z : Fin 16) : Fin 31 :=
  ⟨min z.val (r0.val*s0.val) + min z.val (r1.val*s1.val), by
    have h0 := min_le_left z.val (r0.val*s0.val)
    have h1 := min_le_left z.val (r1.val*s1.val)
    omega⟩

def fixedCost (r0 r1 : Fin 4) (s0 s1 : Fin 6) (z : Fin 16) : ℕ :=
  5*(r0.val+r1.val) + 3*(s0.val+s1.val) + 2*z.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem table_monotone : ∀ n m : Fin 31, n ≤ m → table n ≤ table m := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem tuple_bound : ∀ (r0 r1 : Fin 4) (s0 s1 : Fin 6) (z : Fin 16),
    r1 ≤ r0 → s1 ≤ s0 → table (fixedCap r0 r1 s0 s1 z) ≤ fixedCost r0 r1 s0 s1 z := by
  decide

def choices : Fin 31 → Fin 4 × Fin 4 × Fin 6 × Fin 6 × Fin 16 :=
  ![(0,0,0,0,0),(1,0,1,0,1),(1,0,2,0,2),(1,0,3,0,3),
    (2,0,2,0,4),(2,0,3,0,5),(2,0,3,0,6),(2,0,4,0,7),
    (2,0,4,0,8),(3,0,3,0,9),(2,0,5,0,10),(3,0,4,0,11),
    (2,2,3,3,6),(2,2,4,3,7),(2,2,4,3,8),(2,2,4,4,8),
    (2,2,4,4,8),(2,2,5,4,9),(3,3,3,3,9),(2,2,5,5,10),
    (2,2,5,5,10),(3,3,4,3,12),(3,3,4,4,11),(3,3,4,4,12),
    (3,3,4,4,12),(3,3,5,4,13),(3,3,5,4,14),(3,3,5,4,15),
    (3,3,5,5,14),(3,3,5,5,15),(3,3,5,5,15)]

theorem choice_check : ∀ n : Fin 31,
    let (r0,r1,s0,s1,z) := choices n
    r1 ≤ r0 ∧ s1 ≤ s0 ∧ n ≤ fixedCap r0 r1 s0 s1 z ∧
      fixedCost r0 r1 s0 s1 z = table n := by decide

def shadowCost (T : Slices 2 3 5) : ℕ :=
  5*shadowAB T + 3*shadowAC T + 2*(shadowBC T).card

theorem table_lower (T : Slices 2 3 5) (n : Fin 31) (hn : n.val ≤ volume T) :
    table n ≤ shadowCost T := by
  obtain ⟨r,s,had,hvol⟩ := cap_upper T _ _ _ le_rfl le_rfl le_rfl
  obtain ⟨hr,hs,hrb,hsc,hx,hy⟩ := had
  let r0 : Fin 4 := ⟨r 0, by have := hrb 0; omega⟩
  let r1 : Fin 4 := ⟨r 1, by have := hrb 1; omega⟩
  let s0 : Fin 6 := ⟨s 0, by have := hsc 0; omega⟩
  let s1 : Fin 6 := ⟨s 1, by have := hsc 1; omega⟩
  let z : Fin 16 := ⟨(shadowBC T).card, by
    have hc := Finset.card_le_univ (shadowBC T)
    simp at hc
    omega⟩
  have hrord : r1 ≤ r0 := hr (by decide : (0 : Fin 2) ≤ 1)
  have hsord : s1 ≤ s0 := hs (by decide : (0 : Fin 2) ≤ 1)
  have hnc : n ≤ fixedCap r0 r1 s0 s1 z := by
    change n.val ≤ (fixedCap r0 r1 s0 s1 z).val
    simpa [fixedCap,capValue,Fin.sum_univ_two,r0,r1,s0,s1,z] using hn.trans hvol
  have hcost : fixedCost r0 r1 s0 s1 z ≤ shadowCost T := by
    simp only [Fin.sum_univ_two] at hx hy
    unfold fixedCost shadowCost
    dsimp [r0,r1,s0,s1,z]
    omega
  exact (table_monotone n _ hnc).trans ((tuple_bound r0 r1 s0 s1 z hrord hsord).trans hcost)

theorem table_attain (n : Fin 31) :
    ∃ T : Slices 2 3 5, n.val ≤ volume T ∧ shadowCost T = table n := by
  have hc := choice_check n
  rcases he : choices n with ⟨r0,r1,s0,s1,z⟩
  rw [he] at hc
  obtain ⟨hr,hs,hn,hcost⟩ := hc
  let r : Fin 2 → ℕ := ![r0.val,r1.val]
  let s : Fin 2 → ℕ := ![s0.val,s1.val]
  have ha : admissible (b := 3) (c := 5) r s (r0.val+r1.val) (s0.val+s1.val) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [r] at *
      omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [s] at *
      omega
    · intro i
      fin_cases i <;> simp [r] <;> omega
    · intro i
      fin_cases i <;> simp [s] <;> omega
    · simp [r,Fin.sum_univ_two]
    · simp [s,Fin.sum_univ_two]
  have hz : z.val ≤ 3*5 := by omega
  obtain ⟨T,hx,hy,hz',hv⟩ := cap_attain r s _ _ z.val ha hz
  have hnv : n.val ≤ volume T := by
    change n.val ≤ (fixedCap r0 r1 s0 s1 z).val at hn
    rw [hv]
    simpa [fixedCap,capValue,r,s,Fin.sum_univ_two] using hn
  have hle : shadowCost T ≤ table n := by
    rw [← hcost]
    unfold shadowCost fixedCost
    omega
  exact ⟨T,hnv,le_antisymm hle (table_lower T n hnv)⟩

theorem full_table (n : Fin 31) :
    (∀ T : Slices 2 3 5, n.val ≤ volume T → table n ≤ shadowCost T) ∧
    (∃ T : Slices 2 3 5, n.val ≤ volume T ∧ shadowCost T = table n) :=
  ⟨fun T h => table_lower T n h, table_attain n⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem gap_arithmetic : ∀ (r0 r1 : Fin 4) (s0 s1 : Fin 6),
    r1 ≤ r0 → s1 ≤ s0 → r0.val+r1.val ≤ 3 → s0.val+s1.val ≤ 6 →
      (fixedCap r0 r1 s0 s1 7).val ≤ 9 := by decide

theorem shadow_gap :
    (∀ T : Slices 2 3 5, shadowAB T ≤ 3 → shadowAC T ≤ 6 →
      (shadowBC T).card ≤ 7 → volume T ≤ 9) ∧
    (∃ T : Slices 2 3 5, shadowAB T ≤ 3 ∧ shadowAC T ≤ 6 ∧
      (shadowBC T).card ≤ 7 ∧ volume T = 9) := by
  constructor
  · intro T hx hy hz
    obtain ⟨r,s,had,hvol⟩ := cap_upper T 3 6 7 hx hy hz
    obtain ⟨hr,hs,hrb,hsc,hrsum,hssum⟩ := had
    let r0 : Fin 4 := ⟨r 0, by have := hrb 0; omega⟩
    let r1 : Fin 4 := ⟨r 1, by have := hrb 1; omega⟩
    let s0 : Fin 6 := ⟨s 0, by have := hsc 0; omega⟩
    let s1 : Fin 6 := ⟨s 1, by have := hsc 1; omega⟩
    have hnum := gap_arithmetic r0 r1 s0 s1
      (hr (by decide : (0 : Fin 2) ≤ 1)) (hs (by decide : (0 : Fin 2) ≤ 1))
      (by simpa [r0,r1,Fin.sum_univ_two] using hrsum)
      (by simpa [s0,s1,Fin.sum_univ_two] using hssum)
    exact hvol.trans (by simpa [fixedCap,capValue,r0,r1,s0,s1,Fin.sum_univ_two] using hnum)
  · let r : Fin 2 → ℕ := ![2,1]
    let s : Fin 2 → ℕ := ![3,3]
    have ha : admissible (b := 3) (c := 5) r s 3 6 := by
      exact ⟨by unfold r Antitone; decide, by unfold s Antitone; decide,
        by unfold r; decide, by unfold s; decide, by decide, by decide⟩
    obtain ⟨T,hx,hy,hz,hv⟩ := cap_attain r s 3 6 7 ha (by decide)
    exact ⟨T,hx,hy,hz,hv.trans (by decide)⟩

#print axioms cap_upper
#print axioms cap_attain
#print axioms exact_cap
#print axioms tuple_bound
#print axioms full_table
#print axioms shadow_gap
end TriangleCaps
