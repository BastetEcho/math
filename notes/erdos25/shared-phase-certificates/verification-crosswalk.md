# Statement correspondence

Lean 4.33.1; Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Run the standalone file using `lake env lean FullProof.lean` in a pinned Mathlib environment.

| Manuscript result | Lean declaration (namespace PhaseCertificate) |
|---|---|
| Lemma 1, finite maximal inequality on arbitrary finite permutation, any finite horizon | maximal_count |
| Joint error-count bound for finite estimates with deterministic lower/upper prefix bounds | joint_error_count |
| Joint bound for nested, activated finite masks | activated_joint_bound |
| Full-cycle orbit sum and finite cyclic phase certificate | cyclic_full_sum, cyclic_joint_certificate |
| Actual original-activation congruence count equals nested mask count | shiftedCount_eq_activated, congruence_joint_certificate |
| Prefix periodic sum and equality of prefix mass between different divisible periods | prefix_cycle_sum, prefix_mass_reduce |
| **Theorem 1:** fixed-prefix certificate, independent of the full horizon period | **fixed_prefix_phase_certificate** |
| Section 3.1 finite positive-confidence mean inequality | positive_confidence_mean |
| Exact phase mean and upper bound by full periodic mass | sum_activatedCount, expected_shifted_le_mass |

In the main theorem, `L` is a positive full horizon period, `P` a positive fixed prefix period that divides L. The explicit hypotheses require every active rule modulus through H to divide L and every prefix rule modulus through K to divide P. The function `shiftedCount` examines n=i+1 with q positive and q≤i+1, testing (x.val+i) mod q = r q; this is one shared shift z=1−x, not independent residue choices. `inaccurate` counts a phase once if ANY N₀≤n≤H violates the tolerance. The exact count bound is bad phases / L ≤ δ/4 when target≥mass through H, target−prefix mass≤εδ/8, and K+P≤N₀ ε/4. Thus the prefix length requirement does not depend on L or H. The manuscript and Lean use the same target α, including targets larger than the finite-horizon mass.

All 11 audited declarations depend only on Lean's standard axioms propext, choice and Quot.sound. No sorry or admitted proofs. The audit file is included.

**Not formalized:** infinite Haar probability passage via increasing finite-horizon events; harmonic partial summation and the algorithmic equivalence; finite-cylinder algorithm for constructing a computable phase. Section 3 is explicitly a paper corollary. We do not claim efficient algorithms, an all-phase error guarantee, or a solution of the unrestricted problem. The periodic maximal inequality and almost-sure phase theorem have established antecedents cited in the manuscript.
