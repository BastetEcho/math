import GapGeneric
import GapBatch0
import GapBatch1
import GapBatch2
import GapBatch3
namespace Board5460
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem gapCertificates_ok : gapCertificates.all (fun (v,t) => gapVerify v t) = true := by
  simp only [gapCertificates,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨gapCert0,gapCert1,gapCert2,gapCert3,gapCert4,gapCert5,gapCert6,gapCert7,gapCert8,gapCert9,gapCert10,gapCert11,gapCert12,gapCert13,gapCert14,gapCert15,gapCert16,gapCert17,gapCert18,gapCert19,gapCert20,gapCert21,gapCert22⟩

theorem gap_upper_bound (D : Finset Point) (hD : down D) (hc : cost D ≤ 14956061) :
    D.card ≤ 288 := by
  by_contra hn
  have hcard : 289 ≤ D.card := by omega
  have hne : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,ha⟩ := enclosing D hne hD
  rcases gap_classify v with h | h | h
  · have H := card_le_card hv; omega
  · have H := cost_mono ha; omega
  · obtain ⟨⟨u,t⟩,hu,rfl⟩ := List.mem_map.mp h
    have H := (List.all_eq_true.mp gapCertificates_ok) _ hu
    exact gapVerify_sound u D t hD hv ha hcard hc H

#print axioms gap_upper_bound
end Board5460
