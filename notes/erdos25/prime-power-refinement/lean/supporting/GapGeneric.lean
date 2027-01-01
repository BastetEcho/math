import CertGeneric
open Finset
namespace Board5460
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

inductive GapCert where
  | finish (t : ℕ)
  | reject (c : Point) (t : ℕ) (rest : GapCert)
  | split (c : Point) (a b : GapCert)

def gapCheck (L : List Point) (k b : ℕ) : GapCert → Bool
  | .finish t => decide (L.length < k ∨ b + listDeficit L t < t*k)
  | .reject c t rest => decide (c ∈ L ∧ b + listDeficit (listOthers L c) t < listCost (listForce L c) + t*(k-(listForce L c).length)) && gapCheck (listExclude L c) k b rest
  | .split c a d => decide (c ∈ L) && gapCheck (listExclude L c) k b a &&
      (decide (b < listCost (listForce L c)) || gapCheck (listOthers L c) (k-(listForce L c).length) (b-listCost (listForce L c)) d)

theorem listForce_eq (L : List Point) (c : Point) : (listForce L c).toFinset = force L.toFinset c := by
  ext x; simp [listForce,force]

theorem listOthers_eq (L : List Point) (c : Point) : (listOthers L c).toFinset = others L.toFinset c := by
  ext x; simp [listOthers,others]

theorem listExclude_eq (L : List Point) (c : Point) : (listExclude L c).toFinset = exclude L.toFinset c := by
  ext x; simp [listExclude,exclude]

theorem listForce_cost (L : List Point) (h : L.Nodup) (c : Point) :
    listCost (listForce L c) = cost (force L.toFinset c) := by
  unfold listCost
  have H : (listForce L c).Nodup := h.filter _
  rw [list_sum_eq _ H,listForce_eq,cost]

theorem listForce_card (L : List Point) (h : L.Nodup) (c : Point) :
    (listForce L c).length = (force L.toFinset c).card := by
  have H : (listForce L c).Nodup := h.filter _
  rw [list_card_eq _ H,listForce_eq]

theorem listOthers_deficit (L : List Point) (h : L.Nodup) (c : Point) (t : ℕ) :
    listDeficit (listOthers L c) t = deficit (others L.toFinset c) t := by
  unfold listDeficit
  have H : (listOthers L c).Nodup := h.filter _
  rw [list_sum_eq _ H,listOthers_eq,deficit]

theorem gapCheck_sound (L : List Point) (hL : L.Nodup) (S : Finset Point) (k b : ℕ) (T : GapCert)
    (h : S ⊆ L.toFinset) (hc : k ≤ S.card) (hb : cost S ≤ b)
    (hd : ∀ x ∈ S, ∀ y ∈ L.toFinset, below y x → y ∈ S)
    (hv : gapCheck L k b T = true) : False := by
  induction T generalizing L S k b with
  | finish t =>
    simp only [gapCheck,decide_eq_true_eq] at hv
    rw [list_card_eq L hL,show listDeficit L t = deficit L.toFinset t from list_sum_eq L hL _] at hv
    rcases hv with hv | hv
    · have H := card_le_card h; omega
    · exact impossible_completion k b t h hc hb hv
  | reject c t rest ih =>
    simp only [gapCheck,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [List.mem_toFinset.symm,listOthers_deficit L hL,listForce_cost L hL,listForce_card L hL] at hv
    have hn := reject_cell k b t c h hc hb hd (by rw [←others_eq]; exact hv.1.2)
    have H := exclude_sound c h hv.1.1 hn hd
    apply ih (listExclude L c) (hL.filter _) S k b
    · rwa [listExclude_eq]
    · exact hc
    · exact hb
    · intro x hx y hy hle
      rw [listExclude_eq] at hy
      exact hd x hx y (mem_filter.mp hy).1 hle
    · exact hv.2
  | split c a d iha ihd =>
    simp only [gapCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hv
    have hcU : c ∈ L.toFinset := List.mem_toFinset.mpr hv.1.1
    by_cases hcS : c ∈ S
    · let F := force L.toFinset c
      have hF : F ⊆ S := by
        intro x hx
        exact hd c hcS x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      let A := S \ F
      have hA : A ⊆ (listOthers L c).toFinset := by
        rw [listOthers_eq,others_eq]
        intro x hx
        exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      have hcA : k-F.card ≤ A.card := by
        rw [Finset.card_sdiff_of_subset hF]
        omega
      have he : F ∪ A = S := by
        ext x; simp only [A,mem_union,mem_sdiff]
        exact ⟨by rintro (hx|hx); exact hF hx; exact hx.1, by intro hx; by_cases hh:x∈F; exact Or.inl hh; exact Or.inr ⟨hx,hh⟩⟩
      have hbA : cost F + cost A ≤ b := by
        rw [← he,cost_union_disjoint disjoint_sdiff] at hb
        exact hb
      rw [listForce_cost L hL,listForce_card L hL] at hv
      rcases hv.2 with hbad | hnext
      · change b < cost F at hbad; omega
      · apply ihd (listOthers L c) (hL.filter _) A (k-F.card) (b-cost F)
        · exact hA
        · exact hcA
        · omega
        · intro x hx y hy hle
          rw [listOthers_eq,others_eq] at hy
          exact mem_sdiff.mpr ⟨hd x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hle,(mem_sdiff.mp hy).2⟩
        · exact hnext
    · apply iha (listExclude L c) (hL.filter _) S k b
      · rw [listExclude_eq]
        exact exclude_sound c h hcU hcS hd
      · exact hc
      · exact hb
      · intro x hx y hy hle
        rw [listExclude_eq] at hy
        exact hd x hx y (mem_filter.mp hy).1 hle
      · exact hv.1.2

def gapVerify (v : Point) (T : GapCert) := gapCheck (residualList v) (289-(axesList v).length) (14956061-axisFormula v) T

theorem gapVerify_sound (v : Point) (D : Finset Point) (T : GapCert)
    (hD : down D) (hbox : D ⊆ box v) (haxes : axes v ⊆ D)
    (hcard : 289 ≤ D.card) (hcost : cost D ≤ 14956061)
    (hv : gapVerify v T = true) : False := by
  let S := D \ axes v
  have hS : S ⊆ residual v := by
    intro x hx
    exact mem_sdiff.mpr ⟨hbox (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hScard : 289 - (axes v).card ≤ S.card := by
    rw [Finset.card_sdiff_of_subset haxes]; omega
  have hScost : cost S ≤ 14956061 - cost (axes v) := by
    have he : axes v ∪ S = D := by
      ext x; simp only [S,mem_union,mem_sdiff]
      exact ⟨by rintro (hx|hx); exact haxes hx; exact hx.1, by intro hx; by_cases hh:x∈axes v; exact Or.inl hh; exact Or.inr ⟨hx,hh⟩⟩
    rw [← he,cost_union_disjoint disjoint_sdiff] at hcost
    change cost (axes v) + cost S ≤ 14956061 at hcost
    omega
  have h1 : (residualList v).Nodup := (grid_nodup v).filter _
  have h2 : (axesList v).Nodup := (grid_nodup v).filter _
  apply gapCheck_sound (residualList v) h1 S (289-(axesList v).length) (14956061-axisFormula v) T
  · rwa [residualList_eq]
  · rw [list_card_eq _ h2,axesList_eq]; exact hScard
  · rw [←axes_cost_formula]; exact hScost
  · intro x hx y hy hle
    rw [residualList_eq] at hy
    exact mem_sdiff.mpr ⟨hD x (mem_sdiff.mp hx).1 y hle,(mem_sdiff.mp hy).2⟩
  · exact hv

def gapCertificates : List (Point × GapCert) := [
  ((pt 0 0 3 5 12), (.reject (pt 0 0 3 5 12) 0 (.reject (pt 0 0 3 5 11) 0 (.split (pt 0 0 3 5 0) (.split (pt 0 0 3 4 0) (.finish 0) (.split (pt 0 0 2 5 0) (.finish 0) (.reject (pt 0 0 3 0 12) 1617 (.finish 3311)))) (.reject (pt 0 0 3 0 12) 1617 (.reject (pt 0 0 3 0 11) 1617 (.reject (pt 0 0 3 0 10) 1617 (.finish 3311)))))))),
  ((pt 0 0 3 6 10), (.reject (pt 0 0 3 6 0) 3311 (.finish 12089))),
  ((pt 0 0 3 6 11), (.reject (pt 0 0 3 6 0) 1617 (.reject (pt 0 0 3 5 0) 1617 (.finish 3311)))),
  ((pt 0 0 3 6 12), (.reject (pt 0 0 3 6 0) 1617 (.reject (pt 0 0 3 5 0) 1617 (.finish 3311)))),
  ((pt 0 0 4 4 11), (.finish 12089)),
  ((pt 0 0 4 4 12), (.finish 3311)),
  ((pt 0 0 4 5 9), (.finish 12089)),
  ((pt 1 0 1 5 12), (.reject (pt 1 0 1 5 12) 0 (.reject (pt 1 0 1 5 11) 0 (.split (pt 1 0 1 0 0) (.finish 0) (.split (pt 1 0 0 5 0) (.finish 0) (.reject (pt 1 0 1 4 12) 147 (.split (pt 0 0 1 5 0) (.finish 0) (.reject (pt 1 0 1 0 12) 1617 (.reject (pt 1 0 1 0 11) 1617 (.reject (pt 1 0 1 0 10) 1617 (.finish 6321))))))))))),
  ((pt 1 0 1 6 10), (.reject (pt 1 0 1 6 0) 3311 (.reject (pt 1 0 1 0 0) 12089 (.finish 0)))),
  ((pt 1 0 1 6 11), (.reject (pt 1 0 0 6 0) 1617 (.reject (pt 1 0 0 5 0) 3311 (.finish 0)))),
  ((pt 1 0 1 6 12), (.reject (pt 1 0 0 6 0) 1617 (.reject (pt 1 0 0 5 0) 1617 (.finish 3311)))),
  ((pt 1 0 2 3 12), (.reject (pt 1 0 2 3 12) 0 (.reject (pt 1 0 2 3 11) 0 (.reject (pt 1 0 2 3 10) 147 (.reject (pt 1 0 2 3 9) 301 (.reject (pt 1 0 2 3 8) 1617 (.split (pt 1 0 2 0 0) (.finish 0) (.split (pt 1 0 0 3 0) (.finish 0) (.reject (pt 1 0 2 2 12) 147 (.reject (pt 1 0 2 2 11) 1617 (.reject (pt 1 0 2 2 10) 1617 (.split (pt 0 0 2 3 0) (.finish 0) (.reject (pt 1 0 0 0 12) 3311 (.finish 6321)))))))))))))),
  ((pt 1 0 2 4 9), (.reject (pt 1 0 2 4 0) 3311 (.finish 47257))),
  ((pt 1 0 2 4 10), (.reject (pt 1 0 2 4 0) 1617 (.reject (pt 1 0 2 3 0) 3311 (.reject (pt 1 0 2 2 0) 3311 (.reject (pt 1 0 2 0 0) 12089 (.finish 0)))))),
  ((pt 1 0 2 4 11), (.reject (pt 1 0 2 4 0) 1617 (.reject (pt 1 0 2 3 0) 1617 (.reject (pt 1 0 2 2 0) 1617 (.reject (pt 1 0 2 1 0) 3311 (.reject (pt 1 0 2 0 0) 3311 (.finish 12089))))))),
  ((pt 1 0 2 4 12), (.reject (pt 1 0 2 4 0) 301 (.reject (pt 1 0 2 3 0) 301 (.reject (pt 1 0 2 2 0) 1617 (.reject (pt 1 0 2 0 0) 1617 (.reject (pt 1 0 1 0 0) 3311 (.finish 0))))))),
  ((pt 1 0 2 5 8), (.reject (pt 1 0 2 0 0) 3311 (.finish 0))),
  ((pt 1 0 2 5 9), (.reject (pt 1 0 2 0 0) 1617 (.finish 12089))),
  ((pt 1 0 2 5 10), (.reject (pt 1 0 2 0 0) 301 (.finish 3311))),
  ((pt 1 0 2 6 6), (.finish 23079)),
  ((pt 1 0 3 2 12), (.finish 3311)),
  ((pt 1 0 3 3 9), (.finish 3311)),
  ((pt 1 0 3 3 10), (.finish 1617))
]

theorem gap_quick_cases : ∀ (a : Fin 4) (b : Fin 3) (c : Fin 5) (d : Fin 7) (f : Fin 13),
    (a.val+1)*(b.val+1)*(c.val+1)*(d.val+1)*(f.val+1)<289 ∨
    14956061 < axisFormula (pt a b c d f) ∨
    pt a b c d f ∈ gapCertificates.map Prod.fst := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem gap_classify (v : Point) : (box v).card < 289 ∨ 14956061 < cost (axes v) ∨
    v ∈ gapCertificates.map Prod.fst := by
  have H := gap_quick_cases (v 0) (v 1) (v 2) (v 3) (v 4)
  rw [pt_eta] at H
  rw [box_card,axes_cost_formula]
  simpa [Fin.prod_univ_succ,Nat.mul_assoc] using H

#print axioms gapCheck_sound
#print axioms gapVerify_sound
#print axioms gap_classify
end Board5460
