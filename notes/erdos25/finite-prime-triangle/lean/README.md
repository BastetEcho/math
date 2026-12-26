# Verification and scope

Lean 4.33.1, Mathlib v4.33.1. Run from a Mathlib checkout:

```sh
lake env lean /path/to/lean/FullProof.lean
```

The file is self-contained apart from Mathlib imports.

| Manuscript claim | Declaration | Status |
| --- | --- | --- |
| Any finite three-coordinate survivor set obeys the squared projection bound | `discrete_triangle` | checked |
| The bounded integer projection-size implication | `arithmetic_bound` | checked |
| Every survivor subset of the 2×3×5 grid with half capacity deletes at least 20 cells, with equality witness | `triangle_exact` | checked |
| Concrete inverse CRT coordinates on Fin 30 | `coords_left`, `coords_right` | checked |
| Mod 6, 10, 15 gate equality is equality on the corresponding pairs of coordinates | `gate_fibers` | checked |
| General LCM minimization and compression | Section 2 | paper only |
| Almost every common slope, limiting gate shares, infinite prime banks, and original cutoff asymptotic transfer | Section 3 | paper only |

In the verified model, a survivor subset is an arbitrary Boolean predicate `Fin 2 → Fin 3 → Fin 5 → Bool`; `score` equals 90 times the capacity and `deleted` counts the deleted cells. `triangle_exact` proves the lower bound at score ≥45 and exhibits score exactly 45 and deletion exactly 20. The CRT declarations independently check that the grid describes the intended residue relations; no analytic claim is encoded as an assumption or hidden in the finite statement.
