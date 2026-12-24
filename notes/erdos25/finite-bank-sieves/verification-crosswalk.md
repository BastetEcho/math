# Statement correspondence

Lean 4.33.1, Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The standalone file starts with the previously published gate-transfer code, then adds the following results. Run via `lake env lean FullProof.lean` from a Mathlib environment pinned to these versions.

| Manuscript claim | Lean declaration in GateTransfer |
|---|---|
| Finite periodic counts and finite changes | periodic_mask_card, periodic_mask_density, density_eventually_eq, finite_sieve_density |
| Theorem 1: ordinary density for summable divisor gates, finitely many rules per bounded set of banks | finite_bank_density_of_summable (uses finite_bank_density and summability to discharge the uniform finite-tail condition) |
| Finite odd-prime pools with arbitrarily large reciprocal sum | large_odd_prime_pool |
| Moduli distinct across banks | dyadicIndex_rule (the exponent of 2 determines the bank); within each bank multiplication by its positive gate is injective |
| Theorem 2, all three claims in one quantified statement | sparse_indispensable_dyadic_sieve |
| Divergence of the sum of the actual rule reciprocals | dyadic_rule_bill (arbitrarily large finite subsums) |
| Uniform existence and upper bound | dyadic_bank_density, dyadic_density_bound, sparse_divergent_dyadic_sieve |
| Each normalized rule has an exclusive congruence class after activation | dyadic_private_class |
| Removing a rule strictly decreases ordinary density | class_density, density_disjoint_add, dyadic_strict_drop |

The definition of `deleted` uses actual natural-integer moduli, positive modulus and the original activation inequality q ≤ n; `HasDensity` is epsilon-N convergence of the fraction in the positive interval [1,X]. The main example quantifies over **every** normalized compatible remainder function, not just the zero odd-prime residues. The formal reciprocal bound 1/(2^K : ℕ) is coerced to real division. The strict-decrease proof uses the exact density 1/L of a private class; it obtains the modified sieve by erasing just the selected prime from its bank.

The exact product formula in Section 3 is **not** formalized. Nor does this file formalize the prior coherent short-interval analytic estimate or prove the unrestricted Erdős conjecture. Prior bounded-prime-rank results already imply existence of ordinary density for this particular family; the formal proof is an elementary independent route that closes the earlier transfer hypotheses. No novelty claim for that existence case.

The audit output is included. All audited declarations use only propext, choice, Quot.sound. No sorry or admitted proof.
