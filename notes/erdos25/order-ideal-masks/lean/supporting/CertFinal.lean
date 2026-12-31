import CertGeneric
import Batch0
import Batch1
import Batch2
import Batch3
namespace Board5460
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem certificates_ok : certificates.all (fun (v,cs,last) => verify v cs last) = true := by
  have H : certificates.all (fun (v,cs,last) => verifyList v cs last) = true := by
    simp only [certificates,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
    exact ⟨cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10,cert11,cert12,cert13,cert14,cert15,cert16,cert17,cert18,cert19,cert20⟩
  simpa only [verifyList_eq] using H

theorem upper_bound (D : Finset Point) (hD : down D) (hc : cost D ≤ 14905800) :
    D.card ≤ 288 := by
  by_contra hn
  have hcard : 289 ≤ D.card := by omega
  have hne : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,ha⟩ := enclosing D hne hD
  rcases classify v with h | h | h
  · have H := card_le_card hv; omega
  · have H := cost_mono ha; omega
  · obtain ⟨⟨u,cs,last⟩,hu,rfl⟩ := List.mem_map.mp h
    have H := (List.all_eq_true.mp certificates_ok) _ hu
    exact verify_sound u D cs last hD hv ha hcard hc H

theorem witness_ok : witness.card = 288 ∧ cost witness = 14902272 := by
  rw [witness,←grid_finset,←list_card_eq _ (grid_nodup _),cost,←list_sum_eq _ (grid_nodup _)]
  constructor <;> decide

#print axioms upper_bound
#print axioms witness_ok
end Board5460

