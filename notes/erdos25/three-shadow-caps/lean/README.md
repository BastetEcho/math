# Verification and scope

Lean 4.33.1, Mathlib v4.33.1. In a prepared Mathlib checkout run:

```sh
lake env lean /path/to/lean/FullProof.lean
```

| Manuscript claim | Declaration |
| --- | --- |
| Slide one coordinate, volume unchanged, shadows cannot increase | `volume_slide`, `shadowAB_slide`, `shadowAC_slide`, `shadowBC_slide` |
| Upper list bound | `cap_upper` |
| A common finite set realizes all nested rectangle intersection sizes | `chain_selection` |
| Each feasible list pair attains its volume within all caps | `cap_attain` |
| Finite optimization equivalence, arbitrary nonnegative side lengths and caps with z ≤ b·c | `exact_cap` |
| All 31 minimum weighted shadow costs in the 2×3×5 grid (lower bound and existence at volume at least n) | `full_table` |
| Caps (3,6,7) in that grid allow at most 9 points, attained | `shadow_gap` |

The model represents every possible grid survivor set by a family of finite BC slices. Both directions of the finite threshold equivalence are proved, not just the displayed numerical examples. Table entries use kernel `decide` for the bounded list-cost comparisons; attainment follows from the general checked theorem. The infinite one-slope equidistribution, reciprocal-divergence, activation and ordinary-density argument is not in this file and is not claimed checked. The earlier note's CRT proof remains separate.
