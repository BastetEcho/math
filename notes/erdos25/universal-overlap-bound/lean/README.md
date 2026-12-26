# Lean verification

Lean 4.33.1; Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`.

Copy this file into a Lean project using the specified Mathlib revision and run `lake env lean FullProof.lean` (or run from the Mathlib checkout with the file path). No custom axioms, `sorry`, `admit`, or `native_decide`. The final commands print axiom dependencies.

## Statement crosswalk

- `finite_finner`: finite weighted Hölder/Finner inequality over arbitrary dependent finite alphabets and gate masks. Coordinate induction; weighted AM-GM with dummy remainder; nonnegative functions, real nonnegative weights.
- `finite_capacity`: Theorem 1 first inequality (Boolean survivor predicate, covering gate predicates, weight visibility bound).
- `deletion_bound`: Theorem 1 inversion.
- `common_cells_bound`: concave endpoint-packing and target-total monotonicity; no integer-weight hypothesis.
- `finite_common_capacity`: Theorem 2 with the sum across common cells (divide by M for the average). Input target k+s and 0<=s<1 are explicit.
- `half_weight_sharp`: checked binary witness, both densities and dependence/coverage.
- **Not formalized:** Section 3 (one-slope covariance, weak limits, relative entropy over countably many digits, asymptotic construction and sharpness). The finite theorems alone do not solve Erdős Problem 25.

All six audits report only propext, Classical.choice, Quot.sound.
