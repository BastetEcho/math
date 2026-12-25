# Verification crosswalk

Toolchain: Lean 4.33.1, Mathlib v4.33.1 commit `0df444a360eaa60ab8c11dca51a86af692955474`.

| Manuscript claim | Exact Lean declaration |
| --- | --- |
| Definition of rich pool (arbitrarily large finite reciprocal sum with pairwise distinct odd primes and arbitrary lower exponent and prime cutoffs) | `Rich`, `Distinct`, `weight` |
| Full pool of valid pairs is rich | `valid_rich` |
| Richness survives a finite partition, and exponent restrictions | `rich_union`, `rich_partition_finset`, `rich_cut`, `rich_residue` |
| Finite bank with distinct odd primes has a wholly protected progression | `finite_survivor` |
| Extend a bank while retaining a progression protecting it and all future rules in a nested pool | `step_exists` |
| Countable induction; unbounded bank weights and protection of all future banks | `states`, `bank_weight`, `chosen_tail` |
| Theorem 1, with literal quantified residue assignments, unbounded finite sums of **distinct** moduli, and a class protected for every assignment | `countable_assignment_obstruction` |
| Exact finite survivor count when X ≥ z | `protected_progression_count` |

The main theorem uses the full untruncated sieve. Its protected progression also survives the size-dependent cutoff, immediately from set inclusion. The density interpretation and density-zero sparse-moduli corollary in Section 4 are not separate Lean limit theorems. No assumption about a density limit is inserted into the checked theorem.

A fresh Lean invocation of the file completed with no errors. The audited declarations `rich_union`, `valid_rich`, `finite_survivor`, `step_exists`, `countable_assignment_obstruction`, and `protected_progression_count` depend only on `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`.

To reproduce, from a Mathlib v4.33.1 checkout with its dependencies built: `lake env lean /absolute/path/to/lean/FullProof.lean`.
