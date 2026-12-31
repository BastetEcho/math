import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

open Finset
namespace Board5460

set_option maxHeartbeats 0
set_option maxRecDepth 500000

abbrev p : Fin 5 → ℕ := ![2,3,5,7,13]
abbrev e : Fin 5 → ℕ := ![2,1,1,1,1]
abbrev n (i : Fin 5) := p i ^ e i
abbrev Point := ∀ i : Fin 5, Fin (n i)

def below (x y : Point) : Prop := ∀ i, (x i).val ≤ (y i).val
instance (x y : Point) : Decidable (below x y) := inferInstanceAs (Decidable (∀ i, (x i).val ≤ (y i).val))

def price (i : Fin 5) (r : ℕ) : ℕ :=
  if i = 0 then (if r = 0 then 11 else if r = 2 then 3 else 1)
  else if r = 0 then p i * (p i - 1) + 1 else 1

def weight (x : Point) : ℕ := ∏ i, price i (x i).val

def cost (S : Finset Point) : ℕ := ∑ x ∈ S, weight x

def boxEmb (v : Point) : (∀ i, Fin ((v i).val+1)) ↪ Point :=
  ⟨fun x i => ⟨(x i).val, by have h := (v i).isLt; omega⟩, by
    intro x y h
    funext i
    exact Fin.ext (congrArg (fun z : Point => (z i).val) h)⟩

def box (v : Point) : Finset Point := univ.map (boxEmb v)

theorem mem_box (v x : Point) : x ∈ box v ↔ below x v := by
  simp only [box,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨y,rfl⟩
    intro i
    exact Nat.lt_succ_iff.mp (y i).isLt
  · intro h
    exact ⟨fun i => ⟨(x i).val, Nat.lt_succ_of_le (h i)⟩,rfl⟩

def axPt (v : Point) (i : Fin 5) (t : Fin ((v i).val + 1)) : Point :=
  fun j => if h : j = i then ⟨t.val, by subst j; omega⟩ else ⟨0, by have h := (v j).isLt; omega⟩

def origin (v : Point) : Point := fun i => ⟨0, by have h := (v i).isLt; omega⟩
def ray (v : Point) (i : Fin 5) : Finset Point :=
  (univ.filter (fun t : Fin ((v i).val+1) => t.val ≠ 0)).image (axPt v i)
def axes (v : Point) : Finset Point :=
  insert (origin v) (univ.biUnion (ray v))

def down (D : Finset Point) : Prop := ∀ x ∈ D, ∀ y, below y x → y ∈ D

theorem cost_mono {S T : Finset Point} (h : S ⊆ T) : cost S ≤ cost T := by
  unfold cost
  exact sum_le_sum_of_subset h

theorem box_card (v : Point) : (box v).card = ∏ i, ((v i).val+1) := by
  simp [box,Fintype.card_pi]

theorem axes_subset_box (v : Point) : axes v ⊆ box v := by
  intro x hx
  apply (mem_box v x).2
  rcases mem_insert.mp hx with rfl | hx
  · intro j; exact Nat.zero_le _
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    intro j
    unfold axPt
    split
    · subst j; change t.val ≤ (v i).val; omega
    · simp

theorem ray_disjoint (v : Point) {i j : Fin 5} (hij : i ≠ j) : Disjoint (ray v i) (ray v j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,he⟩ := mem_image.mp hy
  have ha0 := (mem_filter.mp ha).2
  have H := congrArg (fun z : Point => (z i).val) he
  simp [axPt,hij] at H
  exact ha0 H.symm

theorem origin_not_ray (v : Point) (i : Fin 5) : origin v ∉ ray v i := by
  intro h
  obtain ⟨a,ha,he⟩ := mem_image.mp h
  have H := congrArg (fun z : Point => (z i).val) he
  simp [origin,axPt] at H
  exact (mem_filter.mp ha).2 (congrArg Fin.val H)

theorem ray_cost (v : Point) (i : Fin 5) :
    cost (ray v i) = ∑ t ∈ (univ.filter (fun t : Fin ((v i).val+1) => t.val ≠ 0)), weight (axPt v i t) := by
  unfold cost ray
  rw [sum_image]
  intro a ha b hb he
  apply Fin.ext
  simpa [axPt] using congrArg (fun z : Point => (z i).val) he

theorem axes_cost_eq (v : Point) : cost (axes v) =
    weight (origin v) + ∑ i, cost (ray v i) := by
  unfold cost axes
  rw [sum_insert]
  · rw [sum_biUnion]
    intro i hi j hj hij
    exact ray_disjoint v hij
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact origin_not_ray v i hi

def axisFormula (v : Point) : ℕ :=
  10916367 + 992397*((v 0).val + (if 2 ≤ (v 0).val then 2 else 0)) +
  1559481*(v 1).val + 519827*(v 2).val + 253869*(v 3).val + 69531*(v 4).val

theorem ray_cost_formula (v : Point) (i : Fin 5) :
    cost (ray v i) =
      (10916367 / price i 0) * ((v i).val + if i=0 ∧ 2 ≤ (v i).val then 2 else 0) := by
  -- the terms depend only on the value of v i; prove by finite cases
  rw [ray_cost]
  have hw (t : Fin ((v i).val+1)) :
      weight (axPt v i t) =
      (10916367 / price i 0) * price i t.val := by
    fin_cases i <;> simp [weight,Fin.prod_univ_succ,axPt,price,p,e] <;> ring
  simp_rw [hw,←mul_sum]
  congr 1
  fin_cases i
  all_goals
    generalize hv : v _ = a
    fin_cases a <;> decide

theorem axes_cost_formula (v : Point) : cost (axes v) = axisFormula v := by
  rw [axes_cost_eq]
  simp only [ray_cost_formula]
  simp [weight,origin,Fin.prod_univ_succ,Fin.sum_univ_succ,axisFormula,price,p,e]
  <;> ring

theorem enclosing (D : Finset Point) (hne : D.Nonempty) (hd : down D) :
    ∃ v, D ⊆ box v ∧ axes v ⊆ D := by
  classical
  let v : Point := fun i => (D.image fun x => x i).max' (hne.image _)
  refine ⟨v,?_,?_⟩
  · intro x hx
    apply (mem_box v x).2
    intro i
    exact Finset.le_max' (D.image fun x => x i) (x i) (mem_image_of_mem _ hx)
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨y,hy⟩ := hne
      exact hd y hy (origin v) (by intro j; simp [origin])
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      have hv : v i ∈ D.image (fun x => x i) := max'_mem _ _
      obtain ⟨y,hy,hyv⟩ := mem_image.mp hv
      apply hd y hy
      intro j
      unfold axPt
      split
      · subst j; have hh := t.isLt
        have he := congrArg Fin.val hyv
        change t.val ≤ (y i).val
        omega
      · simp

theorem cost_union_disjoint {S T : Finset Point} (h : Disjoint S T) :
    cost (S ∪ T) = cost S + cost T := by
  unfold cost
  exact sum_union h

def deficit (U : Finset Point) (t : ℕ) := ∑ x ∈ U, (t - weight x)

theorem completion_lower {S U : Finset Point} (h : S ⊆ U) (t : ℕ) :
    t * S.card ≤ cost S + deficit U t := by
  calc
    t * S.card = ∑ _x ∈ S, t := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, (weight x + (t-weight x)) := by
      apply sum_le_sum
      intro x hx
      omega
    _ = cost S + deficit S t := by rw [sum_add_distrib]; rfl
    _ ≤ cost S + deficit U t := Nat.add_le_add_left (sum_le_sum_of_subset h) _

theorem impossible_completion {S U : Finset Point} (k b t : ℕ)
    (h : S ⊆ U) (hc : k ≤ S.card) (hb : cost S ≤ b)
    (hbad : b + deficit U t < t*k) : False := by
  have H := completion_lower h t
  have H' := Nat.mul_le_mul_left t hc
  omega

def force (U : Finset Point) (c : Point) := U.filter (fun x => below x c)

theorem reject_cell {S U : Finset Point} (k b t : ℕ) (c : Point)
    (h : S ⊆ U) (hc : k ≤ S.card) (hb : cost S ≤ b)
    (hd : ∀ x ∈ S, ∀ y ∈ U, below y x → y ∈ S)
    (hbad : b + deficit (U \ force U c) t <
      cost (force U c) + t*(k-(force U c).card)) : c ∉ S := by
  intro hcS
  let L := force U c
  have hL : L ⊆ S := by
    intro x hx
    exact hd c hcS x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  let T := S \ L
  have hT : T ⊆ U \ L := by
    intro x hx
    exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hcT : k-L.card ≤ T.card := by
    rw [Finset.card_sdiff_of_subset hL]
    omega
  have hcEq : cost S = cost L + cost T := by
    have he : L ∪ T = S := by
      ext x; simp only [T,mem_union,mem_sdiff]
      exact ⟨by rintro (hx|hx); exact hL hx; exact hx.1, by intro hx; by_cases hh:x∈L; exact Or.inl hh; exact Or.inr ⟨hx,hh⟩⟩
    rw [← he,cost_union_disjoint]
    exact disjoint_sdiff
  have H := completion_lower hT t
  have H' := Nat.mul_le_mul_left t hcT
  change b + deficit (U \ L) t < cost L + t*(k-L.card) at hbad
  omega

def exclude (U : Finset Point) (c : Point) := U.filter (fun x => ¬below c x)

theorem exclude_sound {S U : Finset Point} (c : Point) (h : S ⊆ U)
    (hc : c ∈ U) (hnot : c ∉ S)
    (hd : ∀ x ∈ S, ∀ y ∈ U, below y x → y ∈ S) :
    S ⊆ exclude U c := by
  intro x hx
  exact mem_filter.mpr ⟨h hx,fun hle => hnot (hd x hx c hc hle)⟩

end Board5460

namespace Board5460
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 500000

def pt (a : Fin 4) (b : Fin 3) (c : Fin 5) (d : Fin 7) (f : Fin 13) : Point :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases f (fun i => Fin.elim0 i)))))

def others (U : Finset Point) (c : Point) := U.filter (fun x => ¬below x c)

theorem others_eq (U : Finset Point) (c : Point) : others U c = U \ force U c := by
  ext x; simp [others,force]; tauto

def check (U : Finset Point) (k b : ℕ) (cs : List (Point × ℕ)) (last : ℕ) : Bool :=
  match cs with
  | [] => decide (U.card < k ∨ b + deficit U last < last*k)
  | (c,t)::rest => decide (c ∈ U ∧ b + deficit (others U c) t < cost (force U c) + t*(k-(force U c).card)) &&
      check (exclude U c) k b rest last

theorem check_sound {U S : Finset Point} (k b : ℕ) (cs : List (Point × ℕ)) (last : ℕ)
    (h : S ⊆ U) (hc : k ≤ S.card) (hb : cost S ≤ b)
    (hd : ∀ x ∈ S, ∀ y ∈ U, below y x → y ∈ S)
    (hv : check U k b cs last = true) : False := by
  induction cs generalizing U with
  | nil =>
    simp [check] at hv
    rcases hv with hv | hv
    · have H := card_le_card h; omega
    · exact impossible_completion k b last h hc hb hv
  | cons step cs ih =>
    obtain ⟨c,t⟩ := step
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hn := reject_cell k b t c h hc hb hd (by rw [←others_eq]; exact hv.1.2)
    exact ih (exclude_sound c h hv.1.1 hn hd) (fun x hx y hy hle => hd x hx y (mem_filter.mp hy).1 hle) hv.2

def residual (v : Point) := box v \ axes v

def verify (v : Point) (cs : List (Point × ℕ)) (last : ℕ) : Bool :=
  check (residual v) (289 - (axes v).card) (14905800 - cost (axes v)) cs last

theorem verify_sound (v : Point) (D : Finset Point) (cs : List (Point × ℕ)) (last : ℕ)
    (hD : down D) (hbox : D ⊆ box v) (haxes : axes v ⊆ D)
    (hcard : 289 ≤ D.card) (hcost : cost D ≤ 14905800)
    (hv : verify v cs last = true) : False := by
  let S := D \ axes v
  have hS : S ⊆ residual v := by
    intro x hx
    exact mem_sdiff.mpr ⟨hbox (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hScard : 289 - (axes v).card ≤ S.card := by
    rw [Finset.card_sdiff_of_subset haxes]; omega
  have hScost : cost S ≤ 14905800 - cost (axes v) := by
    have he : axes v ∪ S = D := by
      ext x; simp only [S,mem_union,mem_sdiff]
      exact ⟨by rintro (hx|hx); exact haxes hx; exact hx.1, by intro hx; by_cases hh:x∈axes v; exact Or.inl hh; exact Or.inr ⟨hx,hh⟩⟩
    rw [← he,cost_union_disjoint disjoint_sdiff] at hcost
    change cost (axes v) + cost S ≤ 14905800 at hcost
    omega
  exact check_sound _ _ cs last hS hScard hScost (fun x hx y hy hle => mem_sdiff.mpr ⟨hD x (mem_sdiff.mp hx).1 y hle,(mem_sdiff.mp hy).2⟩) hv

def certificates : List (Point × List (Point × ℕ) × ℕ) := [
  (pt 0 0 3 5 12, [(pt 0 0 3 4 9, 1617), (pt 0 0 3 5 0, 3311), (pt 0 0 2 5 0, 3311)], 0),
  (pt 0 0 3 6 10, [(pt 0 0 1 1 0, 3311)], 0),
  (pt 0 0 3 6 11, [(pt 0 0 1 0 8, 1617)], 0),
  (pt 0 0 3 6 12, [], 1617),
  (pt 0 0 4 4 11, [], 12089),
  (pt 0 0 4 4 12, [], 3311),
  (pt 0 0 4 5 9, [], 12089),
  (pt 1 0 1 5 12, [(pt 1 0 1 4 10, 1617), (pt 1 0 1 5 5, 1617), (pt 1 0 1 3 12, 1617), (pt 1 0 1 4 7, 3311), (pt 1 0 1 5 0, 6321), (pt 1 0 0 4 0, 12089)], 0),
  (pt 1 0 1 6 10, [(pt 1 0 0 4 5, 3311)], 0),
  (pt 1 0 1 6 11, [(pt 0 0 1 5 10, 301), (pt 0 0 1 6 8, 1099), (pt 1 0 0 2 8, 1617), (pt 1 0 0 3 3, 23079)], 0),
  (pt 1 0 1 6 12, [(pt 0 0 0 6 11, 147), (pt 0 0 1 2 10, 1617), (pt 0 0 1 3 4, 1617)], 0),
  (pt 1 0 2 3 12, [(pt 1 0 2 2 8, 1617), (pt 1 0 2 3 0, 3311), (pt 1 0 1 2 0, 12089)], 0),
  (pt 1 0 2 4 9, [(pt 1 0 1 3 0, 6321)], 0),
  (pt 1 0 2 4 10, [(pt 1 0 1 2 7, 1617), (pt 1 0 1 3 2, 3311)], 0),
  (pt 1 0 2 4 11, [(pt 0 0 2 3 8, 301), (pt 0 0 2 4 5, 1099), (pt 1 0 0 3 9, 1617), (pt 1 0 0 4 6, 1617), (pt 1 0 1 0 11, 1617), (pt 1 0 1 1 6, 3311), (pt 1 0 1 2 1, 47257)], 0),
  (pt 1 0 2 4 12, [(pt 0 0 1 2 11, 147), (pt 0 0 1 3 7, 301), (pt 0 0 1 4 5, 1617), (pt 0 0 2 1 9, 1617), (pt 0 0 2 2 5, 3311), (pt 0 0 2 3 2, 6321), (pt 0 0 2 4 0, 47257)], 0),
  (pt 1 0 2 5 8, [(pt 0 0 1 2 5, 1617)], 0),
  (pt 1 0 2 5 9, [(pt 0 0 0 3 8, 1099), (pt 0 0 0 4 6, 3311), (pt 0 0 0 5 5, 12089), (pt 0 0 1 0 2, 23079)], 0),
  (pt 1 0 2 6 6, [], 23079),
  (pt 1 0 3 2 12, [], 3311),
  (pt 1 0 3 3 9, [], 3311)
]

#eval certificates.map (fun (v,cs,last) => verify v cs last)

end Board5460


namespace Board5460

theorem pt_eta (v : Point) : pt (v 0) (v 1) (v 2) (v 3) (v 4) = v := by
  funext i
  fin_cases i <;> rfl

theorem quick_cases : ∀ (a : Fin 4) (b : Fin 3) (c : Fin 5) (d : Fin 7) (f : Fin 13),
    (a.val+1)*(b.val+1)*(c.val+1)*(d.val+1)*(f.val+1)<289 ∨
    14905800 < axisFormula (pt a b c d f) ∨
    pt a b c d f ∈ certificates.map Prod.fst := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem classify (v : Point) : (box v).card < 289 ∨ 14905800 < cost (axes v) ∨
    v ∈ certificates.map Prod.fst := by
  have H := quick_cases (v 0) (v 1) (v 2) (v 3) (v 4)
  rw [pt_eta] at H
  rw [box_card,axes_cost_formula]
  simpa [Fin.prod_univ_succ,Nat.mul_assoc] using H

def witness : Finset Point := box (pt 0 0 3 5 11)

theorem witness_down : down witness := by
  intro x hx y hy
  apply (mem_box _ _).2
  intro i
  exact (hy i).trans (((mem_box _ _).1 hx) i)

#print axioms witness_down
end Board5460

namespace Board5460
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def vals (v : Point) (i : Fin 5) : List (Fin (n i)) :=
  (List.finRange ((v i).val+1)).map (Fin.castLE (by have h := (v i).isLt; omega))

theorem mem_vals (v : Point) (i : Fin 5) (x : Fin (n i)) :
    x ∈ vals v i ↔ x.val ≤ (v i).val := by
  simp only [vals,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨y,rfl⟩
    exact Nat.lt_succ_iff.mp y.isLt
  · intro h
    exact ⟨⟨x.val,Nat.lt_succ_of_le h⟩,Fin.ext rfl⟩

theorem vals_nodup (v : Point) (i : Fin 5) : (vals v i).Nodup := by
  unfold vals
  exact (List.nodup_finRange _).map (fun a b h => Fin.ext (congrArg (fun x : Fin (n i) => x.val) h))

def gridList (v : Point) : List Point :=
  ((vals v 0).product ((vals v 1).product ((vals v 2).product ((vals v 3).product (vals v 4))))).map
    (fun (a,b,c,d,f) => pt a b c d f)

theorem grid_mem (v x : Point) : x ∈ gridList v ↔ below x v := by
  simp only [gridList,List.mem_map]
  constructor
  · rintro ⟨⟨a,b,c,d,f⟩,ha,rfl⟩
    have h0 := List.mem_product.mp ha
    have h1 := List.mem_product.mp h0.2
    have h2 := List.mem_product.mp h1.2
    have h3 := List.mem_product.mp h2.2
    intro i
    fin_cases i
    · exact (mem_vals v 0 a).mp h0.1
    · exact (mem_vals v 1 b).mp h1.1
    · exact (mem_vals v 2 c).mp h2.1
    · exact (mem_vals v 3 d).mp h3.1
    · exact (mem_vals v 4 f).mp h3.2
  · intro h
    refine ⟨⟨x 0,x 1,x 2,x 3,x 4⟩,?_,pt_eta x⟩
    exact List.mem_product.mpr ⟨(mem_vals _ _ _).mpr (h 0),
      List.mem_product.mpr ⟨(mem_vals _ _ _).mpr (h 1),
      List.mem_product.mpr ⟨(mem_vals _ _ _).mpr (h 2),
      List.mem_product.mpr ⟨(mem_vals _ _ _).mpr (h 3),(mem_vals _ _ _).mpr (h 4)⟩⟩⟩⟩

theorem grid_nodup (v : Point) : (gridList v).Nodup := by
  unfold gridList
  apply List.Nodup.map
  · rintro ⟨a,b,c,d,f⟩ ⟨a',b',c',d',f'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    change a=a' at h0
    change b=b' at h1
    change c=c' at h2
    change d=d' at h3
    change f=f' at h4
    simp [h0,h1,h2,h3,h4]
  · exact (vals_nodup v 0).product ((vals_nodup v 1).product ((vals_nodup v 2).product ((vals_nodup v 3).product (vals_nodup v 4))))

theorem grid_finset (v : Point) : (gridList v).toFinset = box v := by
  ext x
  simp [grid_mem,mem_box]

def onAxis (x : Point) : Prop :=
  ∀ i j : Fin 5, (x i).val ≠ 0 → (x j).val ≠ 0 → i=j
instance (x : Point) : Decidable (onAxis x) := inferInstanceAs (Decidable (∀ i j : Fin 5, (x i).val ≠ 0 → (x j).val ≠ 0 → i=j))

theorem mem_axes_iff (v x : Point) : x ∈ axes v ↔ below x v ∧ onAxis x := by
  constructor
  · intro hx
    refine ⟨(mem_box _ _).1 (axes_subset_box v hx),?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · simp [onAxis,origin]
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      intro j k hj hk
      by_cases hj' : j=i
      · by_cases hk' : k=i
        · exact hj'.trans hk'.symm
        · simp [axPt,hk'] at hk
      · simp [axPt,hj'] at hj
  · rintro ⟨hbox,hax⟩
    by_cases hzero : ∀ i, (x i).val = 0
    · apply mem_insert.mpr
      left
      funext i
      exact Fin.ext (hzero i)
    · push_neg at hzero
      obtain ⟨i,hi⟩ := hzero
      apply mem_insert.mpr
      right
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,?_⟩
      apply mem_image.mpr
      let t : Fin ((v i).val+1) := ⟨(x i).val,Nat.lt_succ_of_le (hbox i)⟩
      refine ⟨t,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
      funext j
      apply Fin.ext
      unfold axPt
      split
      · subst j; rfl
      · rename_i hj
        have H : (x j).val=0 := by
          by_contra h; exact hj (hax j i h hi)
        exact H.symm

def residualList (v : Point) := (gridList v).filter (fun x => decide (¬onAxis x))
def axesList (v : Point) := (gridList v).filter (fun x => decide (onAxis x))

theorem residualList_eq (v : Point) : (residualList v).toFinset = residual v := by
  ext x
  simp [residualList,residual,grid_mem,mem_box,mem_axes_iff]
  tauto

theorem axesList_eq (v : Point) : (axesList v).toFinset = axes v := by
  ext x
  simp [axesList,grid_mem,mem_axes_iff]

theorem list_sum_eq (L : List Point) (h : L.Nodup) (f : Point → ℕ) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x :=
  (List.sum_toFinset f h).symm

theorem list_card_eq (L : List Point) (h : L.Nodup) : L.length = L.toFinset.card := by
  exact (List.toFinset_card_of_nodup h).symm

def listCost (L : List Point) := (L.map weight).sum
def listDeficit (L : List Point) (t : ℕ) := (L.map (fun x => t-weight x)).sum
def listForce (L : List Point) (c : Point) := L.filter (fun x => decide (below x c))
def listOthers (L : List Point) (c : Point) := L.filter (fun x => decide (¬below x c))
def listExclude (L : List Point) (c : Point) := L.filter (fun x => decide (¬below c x))

def checkList (L : List Point) (k b : ℕ) (cs : List (Point × ℕ)) (last : ℕ) : Bool :=
  match cs with
  | [] => decide (L.length < k ∨ b + listDeficit L last < last*k)
  | (c,t)::rest => decide (c ∈ L ∧ b + listDeficit (listOthers L c) t < listCost (listForce L c) + t*(k-(listForce L c).length)) &&
      checkList (listExclude L c) k b rest last

theorem checkList_eq (L : List Point) (h : L.Nodup) (k b : ℕ) (cs : List (Point × ℕ)) (last : ℕ) :
    checkList L k b cs last = check L.toFinset k b cs last := by
  induction cs generalizing L with
  | nil =>
    have HD : listDeficit L last = deficit L.toFinset last := list_sum_eq L h _
    apply Bool.eq_iff_iff.mpr
    simp only [checkList,check,decide_eq_true_eq]
    rw [list_card_eq L h,HD]
  | cons step cs ih =>
    obtain ⟨c,t⟩ := step
    have f1 : (listForce L c).toFinset = force L.toFinset c := by
      ext x; simp [listForce,force]
    have f2 : (listOthers L c).toFinset = others L.toFinset c := by
      ext x; simp [listOthers,others]
    have f3 : (listExclude L c).toFinset = exclude L.toFinset c := by
      ext x; simp [listExclude,exclude]
    have n1 : (listForce L c).Nodup := h.filter _
    have n2 : (listOthers L c).Nodup := h.filter _
    have n3 : (listExclude L c).Nodup := h.filter _
    have HC : listCost (listForce L c) = cost (force L.toFinset c) := by
      change ((listForce L c).map weight).sum = _
      rw [list_sum_eq _ n1,f1,cost]
    have HD : listDeficit (listOthers L c) t = deficit (others L.toFinset c) t := by
      change ((listOthers L c).map (fun x => t-weight x)).sum = _
      rw [list_sum_eq _ n2,f2,deficit]
    apply Bool.eq_iff_iff.mpr
    simp only [checkList,check,Bool.and_eq_true,decide_eq_true_eq]
    rw [HC,HD,list_card_eq _ n1,f1,ih _ n3,f3,List.mem_toFinset]

def verifyList (v : Point) (cs : List (Point × ℕ)) (last : ℕ) : Bool :=
  checkList (residualList v) (289 - (axesList v).length) (14905800 - axisFormula v) cs last

theorem verifyList_eq (v : Point) (cs : List (Point × ℕ)) (last : ℕ) : verifyList v cs last = verify v cs last := by
  have h1 : (residualList v).Nodup := (grid_nodup v).filter _
  have h2 : (axesList v).Nodup := (grid_nodup v).filter _
  rw [verifyList,checkList_eq _ h1,residualList_eq,list_card_eq _ h2,axesList_eq,←axes_cost_formula,verify]

#eval certificates.map (fun (v,cs,last) => verifyList v cs last)

end Board5460
